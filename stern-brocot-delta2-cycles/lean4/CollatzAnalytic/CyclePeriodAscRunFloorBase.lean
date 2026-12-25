/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.CycleAscRunWuFloorAndSuperBlockSchlickeweiCore
import CollatzAnalytic.TwoLogWuPadeKappa9

/-!
# Universal `FrontierCycleWitness` Wu `κ = 9` Height Bound & Period `ascRunCount` Floor (`#640` Base)

Proves unconditionally (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides):
1. `frontier_cycle_wordC_le_S_mul_two_pow`: `wordC W.S w ≤ W.S * 2 ^ W.S`.
2. `frontier_cycle_wu_kappa9_height_bound`: `(W.x_min : ℝ) ≤ C_wu * (W.S + 1) ^ 10`
   (tightening `W.hpoly_min` from exponent `15` to exponent `10`).
3. `frontier_cycle_period_ascRun_log_floor`:
   `c_run * Real.log (W.x_min : ℝ) ≤ ascRunCount W.S (shortcutParityWord W.x_min)`
   for every `W : FrontierCycleWitness` with `M₁ ≤ W.x_min`.
-/

namespace CollatzAnalytic.CyclePeriodAscRunFloorBase

noncomputable section

open scoped BigOperators Classical
open Filter Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.Tier3AFrontierProblem
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.UnconditionalBlockCountWuFloorCore
open CollatzAnalytic.AscRunSeparationFamilyBase
open CollatzAnalytic.CycleAscRunWuFloorAndSuperBlockSchlickeweiCore
open CollatzAnalytic.TwoLogWuPadeKappa9

lemma wu_kappa9_two_pow_sub_three_pow_shared {S N : ℕ} {C₉ : ℝ}
    (hC9_pos : 0 < C₉)
    (hmeas : ∀ (s a : ℕ), 1 ≤ s → a ≤ s →
      1 ≤ |(s : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3| * (C₉ * (s : ℝ) ^ (9 : ℝ)))
    (hS : 1 ≤ S) (hNS : N ≤ S) (hlt : (3 : ℤ) ^ N < (2 : ℤ) ^ S) :
    (2 : ℝ) ^ S / (max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ)) ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ N := by
  have hS9_ge1 : (1 : ℝ) ≤ (S : ℝ) ^ (9 : ℕ) := one_le_pow₀ (by exact_mod_cast hS)
  by_cases hbig : 2 * (3 : ℝ) ^ N ≤ (2 : ℝ) ^ S
  · have hm : (2 : ℝ) ^ S / (max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ)) ≤ (2 : ℝ) ^ S / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by nlinarith [le_max_left (2 : ℝ) (2 * C₉)])
    linarith
  · push Not at hbig
    have hgap_pos : 0 < (S : ℝ) * Real.log 2 - (N : ℝ) * Real.log 3 := by
      have hl := Real.log_lt_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ N)
        (by exact_mod_cast hlt : (3 : ℝ) ^ N < (2 : ℝ) ^ S)
      rw [Real.log_pow, Real.log_pow] at hl; linarith
    have hlb_log : 1 / (C₉ * (S : ℝ) ^ (9 : ℕ)) ≤ (S : ℝ) * Real.log 2 - (N : ℝ) * Real.log 3 := by
      have h := hmeas S N hS hNS
      rw [abs_of_pos hgap_pos, show (S : ℝ) ^ (9 : ℝ) = (S : ℝ) ^ (9 : ℕ) from by simp] at h
      exact (div_le_iff₀ (by positivity)).mpr h
    have hexp_eq : (2 : ℝ) ^ S = (3 : ℝ) ^ N * Real.exp ((S : ℝ) * Real.log 2 - (N : ℝ) * Real.log 3) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      field_simp [(by positivity : (3 : ℝ) ^ N ≠ 0)]
    have hsub_lb : (3 : ℝ) ^ N * ((S : ℝ) * Real.log 2 - (N : ℝ) * Real.log 3) ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ N := by
      have he := Real.add_one_le_exp ((S : ℝ) * Real.log 2 - (N : ℝ) * Real.log 3)
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) N, hexp_eq]
    calc (2 : ℝ) ^ S / (max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ))
        ≤ (2 : ℝ) ^ S / (2 * C₉ * (S : ℝ) ^ (9 : ℕ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      _ = ((2 : ℝ) ^ S / 2) * (1 / (C₉ * (S : ℝ) ^ (9 : ℕ))) := by ring
      _ ≤ (3 : ℝ) ^ N * ((S : ℝ) * Real.log 2 - (N : ℝ) * Real.log 3) :=
          mul_le_mul (by linarith) hlb_log (by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ N := hsub_lb

private lemma onesTotal_le_len (n : ℕ) (w : ℕ → Bool) : onesTotal n w ≤ n := by
  unfold onesTotal
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

private lemma iterShortcut_block_eq_wordC_loc (n x : ℕ) :
    2 ^ n * iterShortcut n x =
      3 ^ onesTotal n (shortcutParityWord x) * x + wordC n (shortcutParityWord x) := by
  induction n generalizing x with
  | zero => simp [iterShortcut, onesTotal, wordC]
  | succ n ih =>
      have hsub := ih (shortcutStep x)
      have hword : shortcutParityWord (shortcutStep x) = fun k => shortcutParityWord x (k + 1) := by
        ext k; unfold shortcutParityWord; rw [show k + 1 = 1 + k by omega, iterShortcut_add]; rfl
      rw [hword] at hsub
      have hstep : 2 * shortcutStep x =
          (if shortcutParityWord x 0 then 3 else 1) * x +
            (if shortcutParityWord x 0 then 1 else 0) := by
        unfold shortcutStep shortcutParityWord
        change 2 * (if x % 2 = 0 then x / 2 else (3 * x + 1) / 2) =
          (if (x % 2 == 1) = true then 3 else 1) * x + (if (x % 2 == 1) = true then 1 else 0)
        by_cases he : x % 2 = 0
        · simp [he]; omega
        · have ho : x % 2 = 1 := by omega
          simp [ho]; omega
      have h1 : iterShortcut (n + 1) x = iterShortcut n (shortcutStep x) := rfl
      have hones := onesTotal_append 1 n (shortcutParityWord x)
      have hwc := wordC_append 1 n (shortcutParityWord x)
      rw [Nat.add_comm 1 n] at hones hwc
      rw [h1, hones, hwc, show onesTotal 1 (shortcutParityWord x) =
          if shortcutParityWord x 0 then 1 else 0 by
            cases h : shortcutParityWord x 0
            · simp [onesTotal, h]
            · simp [onesTotal, Finset.filter_singleton, h],
        show wordC 1 (shortcutParityWord x) = if shortcutParityWord x 0 then 1 else 0 by
          cases h : shortcutParityWord x 0
          · simp [wordC, h]
          · simp [wordC, onesAfter, h]
            intro x1 hx1 hx0; omega]
      cases hw : shortcutParityWord x 0 with
      | false =>
          simp only [hw, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, one_mul, pow_one, mul_zero] at hstep ⊢
          calc 2 ^ (n + 1) * iterShortcut n (shortcutStep x)
              = 2 * (2 ^ n * iterShortcut n (shortcutStep x)) := by rw [pow_succ']; ring
            _ = 2 * (3 ^ onesTotal n (fun k => shortcutParityWord x (k + 1)) * shortcutStep x +
                  wordC n (fun k => shortcutParityWord x (k + 1))) := by rw [hsub]
            _ = 3 ^ onesTotal n (fun k => shortcutParityWord x (k + 1)) * (2 * shortcutStep x) +
                  2 * wordC n (fun k => shortcutParityWord x (k + 1)) := by ring
            _ = 3 ^ onesTotal n (fun k => shortcutParityWord x (k + 1)) * x +
                  2 * wordC n (fun k => shortcutParityWord x (k + 1)) := by rw [hstep]
      | true =>
          simp only [hw, ↓reduceIte, pow_one] at hstep ⊢
          calc 2 ^ (n + 1) * iterShortcut n (shortcutStep x)
              = 2 * (2 ^ n * iterShortcut n (shortcutStep x)) := by rw [pow_succ']; ring
            _ = 2 * (3 ^ onesTotal n (fun k => shortcutParityWord x (k + 1)) * shortcutStep x +
                  wordC n (fun k => shortcutParityWord x (k + 1))) := by rw [hsub]
            _ = 3 ^ onesTotal n (fun k => shortcutParityWord x (k + 1)) * (2 * shortcutStep x) +
                  2 * wordC n (fun k => shortcutParityWord x (k + 1)) := by ring
            _ = 3 ^ onesTotal n (fun k => shortcutParityWord x (k + 1)) * (3 * x + 1) +
                  2 * wordC n (fun k => shortcutParityWord x (k + 1)) := by rw [hstep]
            _ = 3 ^ (1 + onesTotal n (fun k => shortcutParityWord x (k + 1))) * x +
                  (3 ^ onesTotal n (fun k => shortcutParityWord x (k + 1)) * 1 +
                    2 * wordC n (fun k => shortcutParityWord x (k + 1))) := by
                  rw [Nat.add_comm 1 _, pow_succ]; ring

/-- Along any `FrontierCycleWitness`, `wordC W.S w ≤ W.S * 2 ^ W.S`. -/
theorem frontier_cycle_wordC_le_S_mul_two_pow (W : FrontierCycleWitness) :
    wordC W.S (shortcutParityWord W.x_min) ≤ W.S * 2 ^ W.S := by
  let w := shortcutParityWord W.x_min
  unfold wordC
  calc ∑ k ∈ Finset.range W.S, (if w k then 3 ^ onesAfter W.S w k * 2 ^ k else 0)
      ≤ ∑ _k ∈ Finset.range W.S, 2 ^ W.S := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_lt : k < W.S := Finset.mem_range.mp hk
        split_ifs
        · have hshift : onesAfter W.S w k =
              onesTotal (W.S - (k + 1)) (shortcutParityWord (iterShortcut (k + 1) W.x_min)) := by
            unfold onesAfter onesTotal
            have hbi : Finset.Ioo k W.S = (Finset.range (W.S - (k + 1))).image (fun j => j + (k + 1)) := by
              ext i; simp only [Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
              constructor
              · intro hi; exact ⟨i - (k + 1), by omega, by omega⟩
              · rintro ⟨j, hj, rfl⟩; omega
            rw [hbi, Finset.filter_image,
              Finset.card_image_of_injective _ (fun _ _ h => by omega)]
            congr 1; ext j
            simp only [Finset.mem_filter, and_congr_right_iff]
            intro _
            have hite : iterShortcut (j + (k + 1)) W.x_min = iterShortcut j (iterShortcut (k + 1) W.x_min) := by
              rw [Nat.add_comm j (k + 1), iterShortcut_add]
            dsimp only [w, shortcutParityWord]
            rw [hite]
          have hblk := iterShortcut_block_eq_wordC_loc (W.S - (k + 1)) (iterShortcut (k + 1) W.x_min)
          rw [← iterShortcut_add, show (k + 1) + (W.S - (k + 1)) = W.S by omega, W.hcyc] at hblk
          have h3_le_2 : 3 ^ onesAfter W.S w k ≤ 2 ^ (W.S - (k + 1)) := by
            rw [hshift]
            have hmin_k : W.x_min ≤ iterShortcut (k + 1) W.x_min := W.hmin (k + 1)
            have hmul : 3 ^ onesTotal (W.S - (k + 1)) (shortcutParityWord (iterShortcut (k + 1) W.x_min)) *
                W.x_min ≤ 2 ^ (W.S - (k + 1)) * W.x_min :=
              (Nat.mul_le_mul_left _ hmin_k).trans ((Nat.le_add_right _ _).trans hblk.symm.le)
            exact Nat.le_of_mul_le_mul_right hmul (by have := W.hx_ge3; omega)
          calc 3 ^ onesAfter W.S w k * 2 ^ k
              ≤ 2 ^ (W.S - (k + 1)) * 2 ^ k := Nat.mul_le_mul_right _ h3_le_2
            _ = 2 ^ (W.S - 1) := by rw [← pow_add, show W.S - (k + 1) + k = W.S - 1 by omega]
            _ ≤ 2 ^ W.S := Nat.pow_le_pow_right (by decide) (by omega)
        · exact Nat.zero_le _
    _ = W.S * 2 ^ W.S := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **Sharp `0`-Axiom Wu `κ = 9` Height Bound on All `FrontierCycleWitness` Cycles:**
Tightens `W.hpoly_min` from exponent `15` to exponent `10`. -/
theorem frontier_cycle_wu_kappa9_height_bound :
    ∃ C_wu : ℝ, 0 < C_wu ∧
      ∀ W : FrontierCycleWitness,
        (W.x_min : ℝ) ≤ C_wu * ((W.S + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
  obtain ⟨C₉, _, hC9_pos, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  refine ⟨max 2 (2 * C₉), by positivity, fun W => ?_⟩
  let m := onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1))
  have hcyc_eq := W.hs_unit_all_shifts 0 W.hS
  simp only [iterShortcut, Nat.add_zero] at hcyc_eq
  have hword_eq : wordC W.S (fun k => (iterShortcut k W.x_min % 2 == 1)) =
      wordC W.S (shortcutParityWord W.x_min) := rfl
  rw [hword_eq] at hcyc_eq
  have hwc_le : wordC W.S (shortcutParityWord W.x_min) ≤ W.S * 2 ^ W.S :=
    frontier_cycle_wordC_le_S_mul_two_pow W
  have hprod_le : (2 ^ W.S - 3 ^ m) * W.x_min ≤ W.S * 2 ^ W.S := by
    have h_eq : (2 ^ W.S - 3 ^ m) * W.x_min = wordC W.S (shortcutParityWord W.x_min) := hcyc_eq
    exact h_eq.le.trans hwc_le
  have hm_le : m ≤ W.S := onesTotal_le_len W.S _
  have hlt_Z : (3 : ℤ) ^ m < (2 : ℤ) ^ W.S := by exact_mod_cast W.h3m_lt_2S
  have hgap := wu_kappa9_two_pow_sub_three_pow_shared hC9_pos hmeas W.hS hm_le hlt_Z
  have hprod_R : ((2 : ℝ) ^ W.S - (3 : ℝ) ^ m) * (W.x_min : ℝ) ≤ (W.S : ℝ) * (2 : ℝ) ^ W.S := by
    have hsub : ((2 ^ W.S - 3 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ W.S - (3 : ℝ) ^ m := by
      rw [Nat.cast_sub W.h3m_lt_2S.le]; push_cast; rfl
    have hcast : ((2 ^ W.S - 3 ^ m : ℕ) : ℝ) * (W.x_min : ℝ) ≤ (W.S : ℝ) * (2 : ℝ) ^ W.S := by
      exact_mod_cast hprod_le
    rwa [hsub] at hcast
  have h1 := (mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg W.x_min)).trans hprod_R
  have hden_pos : 0 < max 2 (2 * C₉) * (W.S : ℝ) ^ (9 : ℕ) := by
    have : (0 : ℝ) < (W.S : ℝ) := by exact_mod_cast W.hS
    positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hden_pos.le
  rw [show max 2 (2 * C₉) * (W.S : ℝ) ^ (9 : ℕ) *
      ((2 : ℝ) ^ W.S / (max 2 (2 * C₉) * (W.S : ℝ) ^ (9 : ℕ)) * (W.x_min : ℝ)) =
      (2 : ℝ) ^ W.S * (W.x_min : ℝ) by
        field_simp [hden_pos.ne', Nat.cast_ne_zero.mpr (by have := W.hS; omega : W.S ≠ 0)]] at h2
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ W.S := by positivity
  have hS10 : (W.x_min : ℝ) ≤ max 2 (2 * C₉) * (W.S : ℝ) ^ (10 : ℕ) := by
    have hsimp : (W.x_min : ℝ) * (2 : ℝ) ^ W.S ≤
        (max 2 (2 * C₉) * (W.S : ℝ) ^ (10 : ℕ)) * (2 : ℝ) ^ W.S := by
      calc (W.x_min : ℝ) * (2 : ℝ) ^ W.S = (2 : ℝ) ^ W.S * (W.x_min : ℝ) := mul_comm _ _
        _ ≤ max 2 (2 * C₉) * (W.S : ℝ) ^ (9 : ℕ) * ((W.S : ℝ) * (2 : ℝ) ^ W.S) := h2
        _ = (max 2 (2 * C₉) * (W.S : ℝ) ^ (10 : ℕ)) * (2 : ℝ) ^ W.S := by rw [pow_succ]; ring
    exact le_of_mul_le_mul_right hsimp h2S_pos
  exact hS10.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg W.S) (by exact_mod_cast Nat.le_succ W.S) 10) (by positivity))

private lemma ascRunCount_periodic_le {S L : ℕ} {w : ℕ → Bool}
    (hS : 1 ≤ S) (hper : ∀ k : ℕ, w (k + S) = w k) :
    ascRunCount L w ≤ (L / S + 1) * (ascRunCount S w + 1) := by
  have hmod : ∀ k : ℕ, w k = w (k % S) := fun k => by
    have hq : ∀ q r : ℕ, w (r + q * S) = w r := fun q r => by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
    conv_lhs => rw [show k = k % S + (k / S) * S by rw [mul_comm]; exact (Nat.mod_add_div k S).symm]
    exact hq (k / S) (k % S)
  set P := (Finset.range (L - 1)).filter (fun t =>
    w t = true ∧ w (t + 1) = true ∧ (t = 0 ∨ w (t - 1) = false))
  set B := (Finset.range (S - 1)).filter (fun r =>
    w r = true ∧ w (r + 1) = true ∧ (r = 0 ∨ w (r - 1) = false))
  set T := (Finset.range (L / S + 1)) ×ˢ (insert (S - 1) B)
  have hsub : P.image (fun t => (t / S, t % S)) ⊆ T := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
    rcases Finset.mem_filter.mp ht with ⟨htL, hwt, hwt1, hpre⟩
    have ht_lt : t < L := lt_of_lt_of_le (Finset.mem_range.mp htL) (Nat.sub_le L 1)
    have hq_le : t / S ≤ L / S := Nat.div_le_div_right ht_lt.le
    have hr_lt : t % S < S := Nat.mod_lt t hS
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le), ?_⟩
    by_cases hlast : t % S = S - 1
    · rw [hlast]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_, ?_⟩)
      · rwa [← hmod t]
      · have hmod1 : (t + 1) % S = t % S + 1 := by
          have := Nat.mod_add_div t S
          have h1 : t + 1 = (t % S + 1) + (t / S) * S := by nlinarith
          rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [← hmod1, ← hmod (t + 1)]; exact hwt1
      · by_cases hr0 : t % S = 0
        · exact Or.inl hr0
        · right
          have ht_pos : 1 ≤ t := by
            by_contra h0; have : t = 0 := by omega
            subst this; simp at hr0
          have hprev : w (t - 1) = false := hpre.resolve_left (by omega)
          have hmod_m1 : (t - 1) % S = t % S - 1 := by
            have := Nat.mod_add_div t S
            have h1 : t - 1 = (t % S - 1) + (t / S) * S := by rw [mul_comm (t / S) S]; omega
            rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [← hmod_m1, ← hmod (t - 1)]; exact hprev
  have hinj : Set.InjOn (fun t => (t / S, t % S)) (P : Set ℕ) := fun a _ b _ h => by
    simp only [Prod.mk.injEq] at h
    have ha := Nat.div_add_mod a S
    have hb := Nat.div_add_mod b S
    nlinarith
  change P.card ≤ (L / S + 1) * (B.card + 1)
  calc P.card = (P.image (fun t => (t / S, t % S))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ T.card := Finset.card_le_card hsub
    _ = (L / S + 1) * (insert (S - 1) B).card := by simp [T, Finset.card_product]
    _ ≤ (L / S + 1) * (B.card + 1) := Nat.mul_le_mul_left _ (Finset.card_insert_le _ _)

/-- **Unconditional `0`-Axiom Universal Cycle Circuit-Count Lower Bound (`#640` Pillar 1):**
Every sufficiently large `FrontierCycleWitness` satisfies
`c_run * log (W.x_min) ≤ ascRunCount W.S (shortcutParityWord W.x_min)`. -/
theorem frontier_cycle_period_ascRun_log_floor :
    ∃ (c_run : ℝ) (M₁ : ℕ), 0 < c_run ∧ 4 ≤ M₁ ∧
      ∀ W : FrontierCycleWitness, M₁ ≤ W.x_min →
        c_run * Real.log (W.x_min : ℝ) ≤
          (ascRunCount W.S (shortcutParityWord W.x_min) : ℝ) := by
  obtain ⟨C₉, M₀, hC9_pos, hM₀, h637⟩ := frontier_cycle_wu_horizon_forces_log_ascRun
  obtain ⟨C_wu, hCwu_pos, hwu⟩ := frontier_cycle_wu_kappa9_height_bound
  set C_wrap : ℝ := 2 * ((3 * C_wu / (2 * C₉)) ^ ((1 : ℝ) / 10) + 1)
  have hCwrap_pos : 0 < C_wrap := by dsimp [C_wrap]; positivity
  set M₁ : ℕ := max M₀ (Nat.ceil (Real.exp (80 * (C_wrap + 1))) + 4)
  refine ⟨1 / (80 * (C_wrap + 1)), M₁, by positivity, le_trans hM₀ (le_max_left _ _), fun W hM₁ => ?_⟩
  have hlog_ge : 80 * (C_wrap + 1) ≤ Real.log (W.x_min : ℝ) := by
    have hce : Real.exp (80 * (C_wrap + 1)) ≤ (W.x_min : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast (Nat.le_add_right _ 4).trans ((le_max_right _ _).trans hM₁))
    have hl := Real.log_le_log (Real.exp_pos _) hce; rwa [Real.log_exp] at hl
  obtain ⟨_, _, hasc_L⟩ := h637 W ((le_max_left _ _).trans hM₁)
  set L := Nat.floor ((3 * (W.x_min : ℝ) / (2 * C₉)) ^ ((1 : ℝ) / 10))
  have hL_le : (L : ℝ) ≤ C_wrap * (W.S : ℝ) := by
    have hfl : (L : ℝ) ≤ (3 * (W.x_min : ℝ) / (2 * C₉)) ^ ((1 : ℝ) / 10) :=
      Nat.floor_le (by positivity)
    have hS1 : ((W.S + 1 : ℕ) : ℝ) ≤ 2 * (W.S : ℝ) := by
      have := W.hS; exact_mod_cast (by omega : W.S + 1 ≤ 2 * W.S)
    have hrp : (3 * (W.x_min : ℝ) / (2 * C₉)) ^ ((1 : ℝ) / 10) ≤
        (3 * C_wu / (2 * C₉)) ^ ((1 : ℝ) / 10) * ((W.S + 1 : ℕ) : ℝ) := by
      have h1 : 3 * (W.x_min : ℝ) / (2 * C₉) ≤
          (3 * C_wu / (2 * C₉)) * ((W.S + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
        have hx := hwu W
        have hpos2 : (0 : ℝ) < 2 * C₉ := by positivity
        calc 3 * (W.x_min : ℝ) / (2 * C₉)
            ≤ 3 * (C_wu * ((W.S + 1 : ℕ) : ℝ) ^ (10 : ℕ)) / (2 * C₉) :=
              div_le_div_of_nonneg_right (by linarith) hpos2.le
          _ = (3 * C_wu / (2 * C₉)) * ((W.S + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by ring
      have hp := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rwa [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast ((W.S + 1 : ℕ) : ℝ) 10, ← Real.rpow_mul (by positivity),
        show ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    calc (L : ℝ) ≤ (3 * C_wu / (2 * C₉)) ^ ((1 : ℝ) / 10) * ((W.S + 1 : ℕ) : ℝ) := hfl.trans hrp
      _ ≤ (3 * C_wu / (2 * C₉)) ^ ((1 : ℝ) / 10) * (2 * (W.S : ℝ)) :=
          mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ ≤ C_wrap * (W.S : ℝ) := by dsimp [C_wrap]; nlinarith [show (0 : ℝ) ≤ (W.S : ℝ) by positivity]
  have hdiv_le : ((L / W.S + 1 : ℕ) : ℝ) ≤ C_wrap + 1 := by
    have h1 : ((L / W.S : ℕ) : ℝ) ≤ (L : ℝ) / (W.S : ℝ) := by
      have hS_pos : (0 : ℝ) < (W.S : ℝ) := by exact_mod_cast W.hS
      rw [le_div_iff₀ hS_pos]
      exact_mod_cast Nat.div_mul_le_self L W.S
    have h2 : (L : ℝ) / (W.S : ℝ) ≤ C_wrap :=
      (div_le_iff₀ (by exact_mod_cast W.hS : (0 : ℝ) < (W.S : ℝ))).mpr hL_le
    push_cast; linarith
  have hper_w : ∀ k : ℕ, shortcutParityWord W.x_min (k + W.S) = shortcutParityWord W.x_min k :=
    fun k => by unfold shortcutParityWord; rw [iterShortcut_periodic_add W.hcyc k]
  have hper_le : (ascRunCount L (shortcutParityWord W.x_min) : ℝ) ≤
      (C_wrap + 1) * ((ascRunCount W.S (shortcutParityWord W.x_min) : ℝ) + 1) := by
    have hnat : (ascRunCount L (shortcutParityWord W.x_min) : ℝ) ≤
        ((L / W.S + 1 : ℕ) : ℝ) * ((ascRunCount W.S (shortcutParityWord W.x_min) : ℝ) + 1) := by
      exact_mod_cast ascRunCount_periodic_le W.hS hper_w
    exact hnat.trans (mul_le_mul_of_nonneg_right hdiv_le (by positivity))
  have h1_le_asc : 1 ≤ ascRunCount W.S (shortcutParityWord W.x_min) := by
    by_contra h0; push Not at h0
    have heq0 : ascRunCount W.S (shortcutParityWord W.x_min) = 0 := by omega
    rw [heq0, Nat.cast_zero, zero_add, mul_one] at hper_le
    linarith
  have h2_le : (ascRunCount W.S (shortcutParityWord W.x_min) : ℝ) + 1 ≤
      2 * (ascRunCount W.S (shortcutParityWord W.x_min) : ℝ) := by
    have : (1 : ℝ) ≤ (ascRunCount W.S (shortcutParityWord W.x_min) : ℝ) := by exact_mod_cast h1_le_asc
    linarith
  have htot : (1 / 40 : ℝ) * Real.log (W.x_min : ℝ) ≤
      2 * (C_wrap + 1) * (ascRunCount W.S (shortcutParityWord W.x_min) : ℝ) :=
    hasc_L.trans (hper_le.trans (by nlinarith [hCwrap_pos]))
  rw [show (1 / (80 * (C_wrap + 1))) * Real.log (W.x_min : ℝ) =
      ((1 / 40 : ℝ) * Real.log (W.x_min : ℝ)) / (2 * (C_wrap + 1)) by
        field_simp [show (C_wrap + 1 : ℝ) ≠ 0 by positivity]; ring,
    div_le_iff₀ (by positivity)]
  linarith

end

end CollatzAnalytic.CyclePeriodAscRunFloorBase

/- APAF Bioinformatics | CyclePeriodAscRunFloorBase.lean | Approved | 2026-12-24 -/
