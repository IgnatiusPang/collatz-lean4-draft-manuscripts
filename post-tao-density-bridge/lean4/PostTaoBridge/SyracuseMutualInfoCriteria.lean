/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.SyracuseKLRegularity

/-!
# Campaign 15 Phase 2B.2: Finite-Slice Orlicz-to-`(KL + MI)` Decomposition & Mutual-Information Criteria

Formalises the finite-`Finset` conditional-density Orlicz decomposition and the two constant-insensitive
criteria bounding finite-slice Syracuse mutual information `I_{F_s}(R_s; A_s)`:

1. **`slice_orlicz_le_kl_plus_mutual_info`:**
   - Pointwise bound `u * log(1 + u) ≤ (if u = 0 then 0 else u * log u) + 1` for `0 ≤ u`;
   - Exact finite-`Finset` conditional-density bound bounding the `q_F(a)`-weighted Orlicz integral
     by `1 + syrUniformKL s (syrSlicePi s F p) + syrSliceMI s F p`;
   - Sub-probability monotonicity `syrUniformKL s pi_F ≤ syrUniformKL s pi_s + 1 / exp 1` whenever
     `0 ≤ pi_F ≤ pi_s`.
2. **`weighted_renyi_and_log_peak_bound_mutual_info`:**
   - Proves Jensen's weighted Rényi-`H₂` bound
     `syrSliceMI s F p ≤ syrSliceEntropyA s F p + M_F * log(syrWeightedCollision s F p / M_F)`
     (cancelling `(1 / 2) * log s` for *any* constant `C₃ > 0` in `≤ C₃ / √s`);
   - Proves the `D_KL`-cancelling log-peak bound
     `syrUniformKL s pi_F + syrSliceMI s F p ≤ syrSliceEntropyA s F p - (M_F / 2) * log s + syrLogPeakExpect s F p peak`.
-/

namespace PostTaoBridge.SyracuseMutualInfoCriteria

open scoped BigOperators Classical
open Real
open PostTaoBridge.SyracuseKLRegularity

/-! ## 1. Finite-Slice `(R_s, A_s)` Marginals, Mutual Information, & Collision Functionals -/

/-- Slice `ZMod (3^s)` marginal `π_F(w) = ∑_{a ∈ F} p(a, w)`. -/
noncomputable def syrSlicePi (s : ℕ) (F : Finset ℕ) (p : ℕ → ZMod (3 ^ s) → ℝ)
    (w : ZMod (3 ^ s)) : ℝ :=
  ∑ a ∈ F, p a w

/-- Slice halving-sum marginal `q_F(a) = ∑_{w} p(a, w)`. -/
noncomputable def syrSliceQ (s : ℕ) (_F : Finset ℕ) (p : ℕ → ZMod (3 ^ s) → ℝ) (a : ℕ) : ℝ :=
  ∑ w : ZMod (3 ^ s), p a w

/-- Finite-slice Shannon functional `-∑_{a ∈ F} q_F(a) * log(q_F(a))`. -/
noncomputable def syrSliceEntropyA (s : ℕ) (F : Finset ℕ) (p : ℕ → ZMod (3 ^ s) → ℝ) : ℝ :=
  -∑ a ∈ F, if syrSliceQ s F p a = 0 then 0 else syrSliceQ s F p a * Real.log (syrSliceQ s F p a)

/-- Finite-slice mutual-information functional `∑_{a ∈ F} ∑_w p(a, w) * log(p(a, w) / (π_F(w) * q_F(a)))`. -/
noncomputable def syrSliceMI (s : ℕ) (F : Finset ℕ) (p : ℕ → ZMod (3 ^ s) → ℝ) : ℝ :=
  ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
    if p a w = 0 then 0
    else p a w * Real.log (p a w / (syrSlicePi s F p w * syrSliceQ s F p a))

/-- `π_F`-weighted collision functional `∑_w (∑_{a ∈ F} p(a, w)^2) / π_F(w)`. -/
noncomputable def syrWeightedCollision (s : ℕ) (F : Finset ℕ) (p : ℕ → ZMod (3 ^ s) → ℝ) : ℝ :=
  ∑ w : ZMod (3 ^ s),
    if syrSlicePi s F p w = 0 then 0
    else (∑ a ∈ F, (p a w) ^ 2) / syrSlicePi s F p w

/-- `π_F`-weighted log-peak expectation `∑_w π_F(w) * log(√s * 3^s * peak(w))`. -/
noncomputable def syrLogPeakExpect (s : ℕ) (F : Finset ℕ) (p : ℕ → ZMod (3 ^ s) → ℝ)
    (peak : ZMod (3 ^ s) → ℝ) : ℝ :=
  ∑ w : ZMod (3 ^ s),
    if syrSlicePi s F p w = 0 then 0
    else syrSlicePi s F p w * Real.log (Real.sqrt (s : ℝ) * (3 : ℝ) ^ s * peak w)

/-! ## 2. Finite-`Finset` Conditional-Density Orlicz Bound (`≤ 1 + KL + MI`) -/

private lemma ulog_one_add_le_ulogu_add_one {u : ℝ} (hu : 0 ≤ u) :
    u * Real.log (1 + u) ≤ (if u = 0 then 0 else u * Real.log u) + 1 := by
  by_cases h0 : u = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm h0)
    have h1u : 1 + u = u * (1 + 1 / u) := by field_simp [hu_pos.ne']; ring
    rw [h1u, Real.log_mul hu_pos.ne' (by positivity), mul_add]
    have hlog_inv : Real.log (1 + 1 / u) ≤ 1 / u :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    have hmul := mul_le_mul_of_nonneg_left hlog_inv hu
    have hcancel : u * (1 / u) = 1 := by field_simp [hu_pos.ne']
    linarith

/-- **Principal Declaration 1 (`slice_orlicz_le_kl_plus_mutual_info`):**
1. Pointwise: `u * log(1 + u) ≤ (if u = 0 then 0 else u * log u) + 1` for all `0 ≤ u`.
2. Finite-`Finset` conditional-density Orlicz decomposition: for any `s : ℕ`, `F : Finset ℕ`,
   and non-negative `p : ℕ → ZMod (3^s) → ℝ` with total slice mass `M_F ≤ 1`,
   `∑_{a ∈ F} q_F(a) * (3^(-s) * ∑_w f(a,w) * log(1 + f(a,w))) ≤ 1 + syrUniformKL s (syrSlicePi s F p) + syrSliceMI s F p`,
   and whenever `0 ≤ pi_F ≤ pi_s`, `syrUniformKL s pi_F ≤ syrUniformKL s pi_s + 1 / exp 1`. -/
theorem slice_orlicz_le_kl_plus_mutual_info :
    (∀ u : ℝ, 0 ≤ u → u * Real.log (1 + u) ≤ (if u = 0 then 0 else u * Real.log u) + 1) ∧
    (∀ (s : ℕ) (F : Finset ℕ) (p : ℕ → ZMod (3 ^ s) → ℝ),
      (∀ a ∈ F, ∀ w, 0 ≤ p a w) →
      (∑ a ∈ F, syrSliceQ s F p a) ≤ 1 →
      (∑ a ∈ F, syrSliceQ s F p a *
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          let f := if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a
          f * Real.log (1 + f))) ≤
        1 + syrUniformKL s (syrSlicePi s F p) + syrSliceMI s F p) ∧
    (∀ (s : ℕ) (pi_F pi_s : ZMod (3 ^ s) → ℝ),
      (∀ w, 0 ≤ pi_F w ∧ pi_F w ≤ pi_s w) →
      syrUniformKL s pi_F ≤ syrUniformKL s pi_s + 1 / Real.exp 1) := by
  refine ⟨fun u hu => ulog_one_add_le_ulogu_add_one hu, ?_, ?_⟩
  · intro s F p hp_nn hmass
    have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
    have h3s_pos : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
    have h3s_ne : (3 : ℝ) ^ s ≠ 0 := h3s_pos.ne'
    have hterm_a : ∀ a ∈ F,
        syrSliceQ s F p a * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          let f := if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a
          f * Real.log (1 + f)) ≤
        syrSliceQ s F p a +
          ∑ w : ZMod (3 ^ s),
            if p a w = 0 then 0
            else p a w * Real.log ((3 : ℝ) ^ s * syrSlicePi s F p w) +
              p a w * Real.log (p a w / (syrSlicePi s F p w * syrSliceQ s F p a)) := by
      intro a ha
      set qa := syrSliceQ s F p a
      have hqa_nn : 0 ≤ qa := Finset.sum_nonneg fun w _ => hp_nn a ha w
      by_cases hqa0 : qa = 0
      · have hp0_all : ∀ w : ZMod (3 ^ s), p a w = 0 := by
          intro w
          have hle : p a w ≤ qa :=
            Finset.single_le_sum (fun u _ => hp_nn a ha u) (Finset.mem_univ w)
          linarith [hp_nn a ha w]
        simp [qa, hqa0, hp0_all]
      · have hqa_pos : 0 < qa := lt_of_le_of_ne hqa_nn (Ne.symm hqa0)
        rw [Finset.mul_sum, Finset.mul_sum]
        have hconst_sum : qa = ∑ _w : ZMod (3 ^ s), qa * (1 / (3 : ℝ) ^ s) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          push_cast
          field_simp [h3s_ne]
        conv_rhs => enter [1]; rw [hconst_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun w _ => ?_
        set f := (3 : ℝ) ^ s * p a w / qa
        have hf_eq : (if qa = 0 then 0 else (3 : ℝ) ^ s * p a w / qa) = f := by simp [hqa0, f]
        rw [hf_eq]
        have hpaw_nn : 0 ≤ p a w := hp_nn a ha w
        have hf_nn : 0 ≤ f := div_nonneg (mul_nonneg h3s_pos.le hpaw_nn) hqa_pos.le
        have hu := ulog_one_add_le_ulogu_add_one hf_nn
        have hmul_u := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 1 / (3 : ℝ) ^ s)) hqa_pos.le
        by_cases hp0 : p a w = 0
        · have hf0 : f = 0 := by dsimp [f]; rw [hp0, mul_zero, zero_div]
          simp [hp0, hf0] at hmul_u ⊢
          linarith
        · have hp_pos : 0 < p a w := lt_of_le_of_ne hpaw_nn (Ne.symm hp0)
          have hf_pos : 0 < f := div_pos (mul_pos h3s_pos hp_pos) hqa_pos
          have hf_ne : f ≠ 0 := hf_pos.ne'
          have hpi_ge : p a w ≤ syrSlicePi s F p w :=
            Finset.single_le_sum (fun b hb => hp_nn b hb w) ha
          have hpi_pos : 0 < syrSlicePi s F p w := lt_of_lt_of_le hp_pos hpi_ge
          simp only [hf_ne, hp0, ↓reduceIte] at hmul_u ⊢
          have hscale_f : qa * (1 / (3 : ℝ) ^ s * (f * Real.log f + 1)) =
              qa * (1 / (3 : ℝ) ^ s) + p a w * Real.log f := by
            dsimp [f]
            field_simp [h3s_ne, hqa_pos.ne']
            ring
          have hlog_split : Real.log f =
              Real.log ((3 : ℝ) ^ s * syrSlicePi s F p w) +
                Real.log (p a w / (syrSlicePi s F p w * qa)) := by
            rw [← Real.log_mul (by positivity) (by positivity)]
            congr 1
            dsimp [f]
            field_simp [hpi_pos.ne', hqa_pos.ne']
          rw [hscale_f, hlog_split, mul_add] at hmul_u
          linarith
    have hsum_F := Finset.sum_le_sum hterm_a
    rw [Finset.sum_add_distrib] at hsum_F
    have hsplit_inner : ∀ a ∈ F, ∀ w : ZMod (3 ^ s),
        (if p a w = 0 then (0 : ℝ)
         else p a w * Real.log ((3 : ℝ) ^ s * syrSlicePi s F p w) +
           p a w * Real.log (p a w / (syrSlicePi s F p w * syrSliceQ s F p a))) =
        (p a w * (if syrSlicePi s F p w = 0 then 0 else Real.log ((3 : ℝ) ^ s * syrSlicePi s F p w))) +
          (if p a w = 0 then 0
           else p a w * Real.log (p a w / (syrSlicePi s F p w * syrSliceQ s F p a))) := by
      intro a ha w
      by_cases hp0 : p a w = 0
      · simp [hp0]
      · have hp_pos : 0 < p a w := lt_of_le_of_ne (hp_nn a ha w) (Ne.symm hp0)
        have hpi_pos : 0 < syrSlicePi s F p w :=
          lt_of_lt_of_le hp_pos (Finset.single_le_sum (fun b hb => hp_nn b hb w) ha)
        simp [hp0, hpi_pos.ne']
    have hkl_mi_eq :
        (∑ a ∈ F, ∑ w : ZMod (3 ^ s),
          if p a w = 0 then (0 : ℝ)
          else p a w * Real.log ((3 : ℝ) ^ s * syrSlicePi s F p w) +
            p a w * Real.log (p a w / (syrSlicePi s F p w * syrSliceQ s F p a))) =
        syrUniformKL s (syrSlicePi s F p) + syrSliceMI s F p := by
      have hcongr : (∑ a ∈ F, ∑ w : ZMod (3 ^ s),
          if p a w = 0 then (0 : ℝ)
          else p a w * Real.log ((3 : ℝ) ^ s * syrSlicePi s F p w) +
            p a w * Real.log (p a w / (syrSlicePi s F p w * syrSliceQ s F p a))) =
          ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
            ((p a w * (if syrSlicePi s F p w = 0 then 0 else Real.log ((3 : ℝ) ^ s * syrSlicePi s F p w))) +
              (if p a w = 0 then 0
               else p a w * Real.log (p a w / (syrSlicePi s F p w * syrSliceQ s F p a)))) :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun w _ => hsplit_inner a ha w
      rw [hcongr]
      simp_rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      unfold syrUniformKL
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_mul]
      change syrSlicePi s F p w * _ = _
      by_cases hpi0 : syrSlicePi s F p w = 0 <;> simp [hpi0]
    linarith [hsum_F, hmass, hkl_mi_eq]
  · intro s pi_F pi_s hle
    have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
    have hpt : ∀ w : ZMod (3 ^ s),
        (if pi_F w = 0 then (0 : ℝ) else pi_F w * Real.log ((3 : ℝ) ^ s * pi_F w)) ≤
          (if pi_s w = 0 then 0 else pi_s w * Real.log ((3 : ℝ) ^ s * pi_s w)) +
            1 / ((3 : ℝ) ^ s * Real.exp 1) := by
      intro w
      have h1 := (hle w).1
      have h2 := (hle w).2
      have herr_pos : (0 : ℝ) ≤ 1 / ((3 : ℝ) ^ s * Real.exp 1) := by positivity
      by_cases hf0 : pi_F w = 0
      · simp only [hf0, ↓reduceIte]
        by_cases hp0 : pi_s w = 0
        · simp only [hp0, ↓reduceIte, zero_add]; exact herr_pos
        · have hp_pos : 0 < pi_s w := lt_of_le_of_ne (le_trans h1 h2) (Ne.symm hp0)
          simp only [hp0, ↓reduceIte]
          set u := (3 : ℝ) ^ s * pi_s w
          have hu_pos : 0 < u := by dsimp [u]; positivity
          have hlog_inv : Real.log ((u * Real.exp 1)⁻¹) ≤ (u * Real.exp 1)⁻¹ - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          rw [Real.log_inv, Real.log_mul hu_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog_inv
          have hge : -(u * Real.exp 1)⁻¹ ≤ Real.log u := by linarith
          have hmul := mul_le_mul_of_nonneg_left hge hp_pos.le
          have hlhs : pi_s w * -(u * Real.exp 1)⁻¹ = -(1 / ((3 : ℝ) ^ s * Real.exp 1)) := by
            dsimp [u]; field_simp [hp_pos.ne', (Real.exp_pos 1).ne']
          linarith
      · have hf_pos : 0 < pi_F w := lt_of_le_of_ne h1 (Ne.symm hf0)
        have hp_pos : 0 < pi_s w := lt_of_lt_of_le hf_pos h2
        have hp_ne : pi_s w ≠ 0 := hp_pos.ne'
        simp only [hf0, hp_ne, ↓reduceIte]
        have hlog_mono : Real.log ((3 : ℝ) ^ s * pi_F w) ≤ Real.log ((3 : ℝ) ^ s * pi_s w) :=
          Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h2 (by positivity))
        rcases le_or_gt 1 ((3 : ℝ) ^ s * pi_s w) with hbig | hsmall
        · have hlog_nn : 0 ≤ Real.log ((3 : ℝ) ^ s * pi_s w) := Real.log_nonneg hbig
          have hm1 : pi_F w * Real.log ((3 : ℝ) ^ s * pi_F w) ≤ pi_F w * Real.log ((3 : ℝ) ^ s * pi_s w) :=
            mul_le_mul_of_nonneg_left hlog_mono hf_pos.le
          have hm2 : pi_F w * Real.log ((3 : ℝ) ^ s * pi_s w) ≤ pi_s w * Real.log ((3 : ℝ) ^ s * pi_s w) :=
            mul_le_mul_of_nonneg_right h2 hlog_nn
          linarith
        · have hf_lt1 : (3 : ℝ) ^ s * pi_F w ≤ 1 :=
            (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hsmall.le
          have hlog_np : Real.log ((3 : ℝ) ^ s * pi_F w) ≤ 0 :=
            Real.log_nonpos (by positivity) hf_lt1
          have hlhs_np : pi_F w * Real.log ((3 : ℝ) ^ s * pi_F w) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hf_pos.le hlog_np
          set u := (3 : ℝ) ^ s * pi_s w
          have hu_pos : 0 < u := by dsimp [u]; positivity
          have hlog_inv : Real.log ((u * Real.exp 1)⁻¹) ≤ (u * Real.exp 1)⁻¹ - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          rw [Real.log_inv, Real.log_mul hu_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog_inv
          have hge : -(u * Real.exp 1)⁻¹ ≤ Real.log u := by linarith
          have hmul := mul_le_mul_of_nonneg_left hge hp_pos.le
          have hrhs_lb : pi_s w * -(u * Real.exp 1)⁻¹ = -(1 / ((3 : ℝ) ^ s * Real.exp 1)) := by
            dsimp [u]; field_simp [hp_pos.ne', (Real.exp_pos 1).ne']
          linarith
    unfold syrUniformKL
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun w _ => hpt w
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul] at hsum
    have hcancel : ((3 ^ s : ℕ) : ℝ) * (1 / ((3 : ℝ) ^ s * Real.exp 1)) = 1 / Real.exp 1 := by
      push_cast; field_simp [(Real.exp_pos 1).ne']
    linarith

/-! ## 3. Constant-Insensitive Weighted Rényi-`H₂` & `D_KL`-Cancelling Log-Peak Criteria -/

/-- **Principal Declaration 2 (`weighted_renyi_and_log_peak_bound_mutual_info`):**
1. **Weighted Rényi-`H₂` bound:** For any `s : ℕ`, `F : Finset ℕ`, and non-negative `p` with positive
   total mass `M_F = ∑_{a ∈ F} q_F(a) > 0`,
   `syrSliceMI s F p ≤ syrSliceEntropyA s F p + M_F * log(syrWeightedCollision s F p / M_F)`.
2. **`D_KL`-cancelling log-peak bound:** For `1 ≤ s` and any upper envelope `p(a, w) ≤ peak(w)` (`0 < peak(w)`),
   `syrUniformKL s (syrSlicePi s F p) + syrSliceMI s F p ≤ syrSliceEntropyA s F p - (M_F / 2) * log s + syrLogPeakExpect s F p peak`. -/
theorem weighted_renyi_and_log_peak_bound_mutual_info :
    (∀ (s : ℕ) (F : Finset ℕ) (p : ℕ → ZMod (3 ^ s) → ℝ),
      (∀ a ∈ F, ∀ w, 0 ≤ p a w) →
      0 < (∑ a ∈ F, syrSliceQ s F p a) →
      let M_F := ∑ a ∈ F, syrSliceQ s F p a
      syrSliceMI s F p ≤
        syrSliceEntropyA s F p + M_F * Real.log (syrWeightedCollision s F p / M_F)) ∧
    (∀ (s : ℕ) (F : Finset ℕ) (p : ℕ → ZMod (3 ^ s) → ℝ) (peak : ZMod (3 ^ s) → ℝ),
      1 ≤ s →
      (∀ a ∈ F, ∀ w, 0 ≤ p a w) →
      (∀ w, 0 < peak w) →
      (∀ a ∈ F, ∀ w, p a w ≤ peak w) →
      let M_F := ∑ a ∈ F, syrSliceQ s F p a
      syrUniformKL s (syrSlicePi s F p) + syrSliceMI s F p ≤
        syrSliceEntropyA s F p - (M_F / 2) * Real.log (s : ℝ) + syrLogPeakExpect s F p peak) := by
  constructor
  · intro s F p hp_nn hM_pos M_F
    have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
    obtain ⟨a₀, ha₀_mem, hqa₀_pos⟩ : ∃ a ∈ F, 0 < syrSliceQ s F p a := by
      by_contra hall
      push Not at hall
      have h0 : ∑ a ∈ F, syrSliceQ s F p a = 0 :=
        Finset.sum_eq_zero fun a ha => le_antisymm (hall a ha) (Finset.sum_nonneg fun w _ => hp_nn a ha w)
      linarith
    obtain ⟨w₀, _, hpw₀_pos⟩ : ∃ w ∈ (Finset.univ : Finset (ZMod (3 ^ s))), 0 < p a₀ w := by
      by_contra hall
      push Not at hall
      have h0 : syrSliceQ s F p a₀ = 0 :=
        Finset.sum_eq_zero fun w _ => le_antisymm (hall w (Finset.mem_univ w)) (hp_nn a₀ ha₀_mem w)
      linarith
    have hcol_pos : 0 < syrWeightedCollision s F p := by
      unfold syrWeightedCollision
      have hpi_w0 : 0 < syrSlicePi s F p w₀ :=
        lt_of_lt_of_le hpw₀_pos (Finset.single_le_sum (fun b hb => hp_nn b hb w₀) ha₀_mem)
      have hterm_pos : 0 < (if syrSlicePi s F p w₀ = 0 then 0 else (∑ a ∈ F, (p a w₀) ^ 2) / syrSlicePi s F p w₀) := by
        simp only [hpi_w0.ne', ↓reduceIte]
        have hsq_pos : 0 < ∑ a ∈ F, (p a w₀) ^ 2 :=
          lt_of_lt_of_le (sq_pos_of_pos hpw₀_pos)
            (Finset.single_le_sum (fun b _ => sq_nonneg (p b w₀)) ha₀_mem)
        exact div_pos hsq_pos hpi_w0
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (f := fun w : ZMod (3 ^ s) =>
          if syrSlicePi s F p w = 0 then 0 else (∑ a ∈ F, (p a w) ^ 2) / syrSlicePi s F p w)
          (fun w _ => by
            split_ifs with hz
            · exact le_rfl
            · exact div_nonneg (Finset.sum_nonneg fun a _ => sq_nonneg _)
                (Finset.sum_nonneg fun a ha => hp_nn a ha w)) (Finset.mem_univ w₀))
    set R := syrWeightedCollision s F p / M_F
    have hR_pos : 0 < R := div_pos hcol_pos hM_pos
    have hmi_decomp : syrSliceMI s F p - syrSliceEntropyA s F p =
        ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
          if p a w = 0 then 0 else p a w * Real.log (p a w / syrSlicePi s F p w) := by
      unfold syrSliceMI syrSliceEntropyA
      rw [sub_neg_eq_add]
      have hent_expand : (∑ a ∈ F, if syrSliceQ s F p a = 0 then 0
          else syrSliceQ s F p a * Real.log (syrSliceQ s F p a)) =
          ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
            if p a w = 0 then 0 else p a w * Real.log (syrSliceQ s F p a) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        by_cases hq0 : syrSliceQ s F p a = 0
        · have hp0 : ∀ w, p a w = 0 := fun w =>
            le_antisymm ((Finset.single_le_sum (fun u _ => hp_nn a ha u) (Finset.mem_univ w)).trans_eq hq0)
              (hp_nn a ha w)
          simp [hq0, hp0]
        · simp only [hq0, ↓reduceIte]
          have hcongr : ∑ w : ZMod (3 ^ s),
              (if p a w = 0 then 0 else p a w * Real.log (syrSliceQ s F p a)) =
              ∑ w : ZMod (3 ^ s), p a w * Real.log (syrSliceQ s F p a) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hp0 : p a w = 0 <;> simp [hp0]
          rw [hcongr, ← Finset.sum_mul]; rfl
      rw [hent_expand, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hp0 : p a w = 0
      · simp [hp0]
      · have hp_pos : 0 < p a w := lt_of_le_of_ne (hp_nn a ha w) (Ne.symm hp0)
        have hpi_pos : 0 < syrSlicePi s F p w :=
          lt_of_lt_of_le hp_pos (Finset.single_le_sum (fun b hb => hp_nn b hb w) ha)
        have hq_pos : 0 < syrSliceQ s F p a :=
          lt_of_lt_of_le hp_pos (Finset.single_le_sum (fun u _ => hp_nn a ha u) (Finset.mem_univ w))
        simp only [hp0, ↓reduceIte]
        rw [← mul_add, ← Real.log_mul (by positivity) hq_pos.ne']
        congr 2
        field_simp [hpi_pos.ne', hq_pos.ne']
    have hjensen : ∀ a ∈ F, ∀ w : ZMod (3 ^ s),
        (if p a w = 0 then (0 : ℝ) else p a w * Real.log (p a w / syrSlicePi s F p w)) ≤
          p a w * Real.log R +
            ((if syrSlicePi s F p w = 0 then 0 else (p a w) ^ 2 / (R * syrSlicePi s F p w)) - p a w) := by
      intro a ha w
      by_cases hp0 : p a w = 0
      · simp [hp0]
      · have hp_pos : 0 < p a w := lt_of_le_of_ne (hp_nn a ha w) (Ne.symm hp0)
        have hpi_pos : 0 < syrSlicePi s F p w :=
          lt_of_lt_of_le hp_pos (Finset.single_le_sum (fun b hb => hp_nn b hb w) ha)
        simp only [hp0, hpi_pos.ne', ↓reduceIte]
        have hlog : Real.log ((p a w / syrSlicePi s F p w) / R) ≤
            (p a w / syrSlicePi s F p w) / R - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div (by positivity) hR_pos.ne'] at hlog
        have hle_log : Real.log (p a w / syrSlicePi s F p w) ≤
            Real.log R + ((p a w / syrSlicePi s F p w) / R - 1) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hle_log hp_pos.le
        have hrhs_eq : p a w * (Real.log R + ((p a w / syrSlicePi s F p w) / R - 1)) =
            p a w * Real.log R + ((p a w) ^ 2 / (R * syrSlicePi s F p w) - p a w) := by
          field_simp [hpi_pos.ne', hR_pos.ne']
        linarith
    have hsum_j := Finset.sum_le_sum (s := F) fun a ha =>
      Finset.sum_le_sum (s := Finset.univ) fun w _ => hjensen a ha w
    have hrhs_sum :
        (∑ a ∈ F, ∑ w : ZMod (3 ^ s),
          (p a w * Real.log R +
            ((if syrSlicePi s F p w = 0 then 0 else (p a w) ^ 2 / (R * syrSlicePi s F p w)) - p a w))) =
        M_F * Real.log R := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have htot_p : (∑ a ∈ F, ∑ w : ZMod (3 ^ s), p a w) = M_F := rfl
      have htot_sq : (∑ a ∈ F, ∑ w : ZMod (3 ^ s),
          if syrSlicePi s F p w = 0 then 0 else (p a w) ^ 2 / (R * syrSlicePi s F p w)) = M_F := by
        rw [Finset.sum_comm]
        have hw_eq : ∀ w : ZMod (3 ^ s),
            (∑ a ∈ F, if syrSlicePi s F p w = 0 then (0 : ℝ) else (p a w) ^ 2 / (R * syrSlicePi s F p w)) =
              (1 / R) * (if syrSlicePi s F p w = 0 then 0 else (∑ a ∈ F, (p a w) ^ 2) / syrSlicePi s F p w) := by
          intro w
          by_cases hz : syrSlicePi s F p w = 0
          · simp [hz]
          · simp only [hz, ↓reduceIte]
            rw [← Finset.sum_div]
            field_simp [hz, hR_pos.ne']
        simp_rw [hw_eq, ← Finset.mul_sum]
        change (1 / R) * syrWeightedCollision s F p = M_F
        dsimp [R]
        field_simp [hcol_pos.ne', hM_pos.ne']
      rw [htot_p, htot_sq, sub_self, add_zero]
    linarith [hmi_decomp, hsum_j, hrhs_sum]
  · intro s F p peak hs hp_nn hpeak_pos hpeak_le M_F
    have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
    have hs_posR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hsqrt_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_posR
    have hkl_dbl : syrUniformKL s (syrSlicePi s F p) =
        ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
          if p a w = 0 then 0 else p a w * Real.log ((3 : ℝ) ^ s * syrSlicePi s F p w) := by
      unfold syrUniformKL
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hpi0 : syrSlicePi s F p w = 0
      · have hp0 : ∀ a ∈ F, p a w = 0 := fun a ha =>
          le_antisymm ((Finset.single_le_sum (fun b hb => hp_nn b hb w) ha).trans_eq hpi0) (hp_nn a ha w)
        simp only [hpi0, ↓reduceIte]
        symm
        exact Finset.sum_eq_zero fun a ha => by simp [hp0 a ha]
      · simp only [hpi0, ↓reduceIte]
        have hcongr : ∑ a ∈ F,
            (if p a w = 0 then 0 else p a w * Real.log ((3 : ℝ) ^ s * syrSlicePi s F p w)) =
            ∑ a ∈ F, p a w * Real.log ((3 : ℝ) ^ s * syrSlicePi s F p w) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hp0 : p a w = 0 <;> simp [hp0]
        rw [hcongr, ← Finset.sum_mul]; rfl
    have hlhs_comb : syrUniformKL s (syrSlicePi s F p) + syrSliceMI s F p - syrSliceEntropyA s F p =
        ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
          if p a w = 0 then 0 else p a w * Real.log ((3 : ℝ) ^ s * p a w) := by
      rw [hkl_dbl]
      unfold syrSliceMI syrSliceEntropyA
      rw [sub_neg_eq_add]
      have hent_dbl : (∑ a ∈ F, if syrSliceQ s F p a = 0 then 0
          else syrSliceQ s F p a * Real.log (syrSliceQ s F p a)) =
          ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
            if p a w = 0 then 0 else p a w * Real.log (syrSliceQ s F p a) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        by_cases hq0 : syrSliceQ s F p a = 0
        · have hp0 : ∀ w, p a w = 0 := fun w =>
            le_antisymm ((Finset.single_le_sum (fun u _ => hp_nn a ha u) (Finset.mem_univ w)).trans_eq hq0)
              (hp_nn a ha w)
          simp [hq0, hp0]
        · simp only [hq0, ↓reduceIte]
          have hcongr : ∑ w : ZMod (3 ^ s),
              (if p a w = 0 then 0 else p a w * Real.log (syrSliceQ s F p a)) =
              ∑ w : ZMod (3 ^ s), p a w * Real.log (syrSliceQ s F p a) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hp0 : p a w = 0 <;> simp [hp0]
          rw [hcongr, ← Finset.sum_mul]; rfl
      rw [hent_dbl, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hp0 : p a w = 0
      · simp [hp0]
      · have hp_pos : 0 < p a w := lt_of_le_of_ne (hp_nn a ha w) (Ne.symm hp0)
        have hpi_pos : 0 < syrSlicePi s F p w :=
          lt_of_lt_of_le hp_pos (Finset.single_le_sum (fun b hb => hp_nn b hb w) ha)
        have hq_pos : 0 < syrSliceQ s F p a :=
          lt_of_lt_of_le hp_pos (Finset.single_le_sum (fun u _ => hp_nn a ha u) (Finset.mem_univ w))
        simp only [hp0, ↓reduceIte]
        rw [← mul_add, ← mul_add,
          ← Real.log_mul (by positivity) (by positivity),
          ← Real.log_mul (by positivity) hq_pos.ne']
        congr 2
        field_simp [hpi_pos.ne', hq_pos.ne']
    have hpt_peak : ∀ a ∈ F, ∀ w : ZMod (3 ^ s),
        (if p a w = 0 then (0 : ℝ) else p a w * Real.log ((3 : ℝ) ^ s * p a w)) ≤
          (if syrSlicePi s F p w = 0 then 0
           else p a w * Real.log (Real.sqrt (s : ℝ) * (3 : ℝ) ^ s * peak w)) -
            (p a w / 2) * Real.log (s : ℝ) := by
      intro a ha w
      by_cases hp0 : p a w = 0
      · simp [hp0]
      · have hp_pos : 0 < p a w := lt_of_le_of_ne (hp_nn a ha w) (Ne.symm hp0)
        have hpi_pos : 0 < syrSlicePi s F p w :=
          lt_of_lt_of_le hp_pos (Finset.single_le_sum (fun b hb => hp_nn b hb w) ha)
        have hpk_pos : 0 < peak w := hpeak_pos w
        simp only [hp0, hpi_pos.ne', ↓reduceIte]
        have hmono : Real.log ((3 : ℝ) ^ s * p a w) ≤ Real.log ((3 : ℝ) ^ s * peak w) :=
          Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (hpeak_le a ha w) (by positivity))
        have hlog_sqrt : Real.log (Real.sqrt (s : ℝ)) = (1 / 2 : ℝ) * Real.log (s : ℝ) := by
          rw [Real.log_sqrt hs_posR.le]; ring
        have hlog_eq : Real.log ((3 : ℝ) ^ s * peak w) =
            Real.log (Real.sqrt (s : ℝ) * (3 : ℝ) ^ s * peak w) - (1 / 2 : ℝ) * Real.log (s : ℝ) := by
          have hmul_eq : Real.sqrt (s : ℝ) * (3 : ℝ) ^ s * peak w =
              Real.sqrt (s : ℝ) * ((3 : ℝ) ^ s * peak w) := by ring
          rw [hmul_eq, Real.log_mul hsqrt_pos.ne' (by positivity), hlog_sqrt]
          ring
        rw [hlog_eq] at hmono
        have hmul := mul_le_mul_of_nonneg_left hmono hp_pos.le
        linarith
    have hsum_pk := Finset.sum_le_sum (s := F) fun a ha =>
      Finset.sum_le_sum (s := Finset.univ) fun w _ => hpt_peak a ha w
    have hrhs_pk :
        (∑ a ∈ F, ∑ w : ZMod (3 ^ s),
          ((if syrSlicePi s F p w = 0 then 0
            else p a w * Real.log (Real.sqrt (s : ℝ) * (3 : ℝ) ^ s * peak w)) -
            (p a w / 2) * Real.log (s : ℝ))) =
        syrLogPeakExpect s F p peak - (M_F / 2) * Real.log (s : ℝ) := by
      simp_rw [Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]
        unfold syrLogPeakExpect
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hz : syrSlicePi s F p w = 0
        · simp [hz]
        · simp only [hz, ↓reduceIte, ← Finset.sum_mul]
          rfl
      · have hterm : ∀ a ∈ F,
            (∑ w : ZMod (3 ^ s), (p a w / 2) * Real.log (s : ℝ)) =
              (syrSliceQ s F p a / 2) * Real.log (s : ℝ) := by
          intro a _
          have h1 : ∀ w : ZMod (3 ^ s), (p a w / 2) * Real.log (s : ℝ) =
              p a w * ((1 / 2 : ℝ) * Real.log (s : ℝ)) := fun _ => by ring
          simp_rw [h1, ← Finset.sum_mul]
          unfold syrSliceQ
          ring
        rw [Finset.sum_congr rfl hterm]
        have h2 : ∀ a ∈ F, (syrSliceQ s F p a / 2) * Real.log (s : ℝ) =
            syrSliceQ s F p a * ((1 / 2 : ℝ) * Real.log (s : ℝ)) := fun _ _ => by ring
        rw [Finset.sum_congr rfl h2, ← Finset.sum_mul]
        dsimp [M_F]
        ring
    linarith [hlhs_comb, hsum_pk, hrhs_pk]

end PostTaoBridge.SyracuseMutualInfoCriteria

/- APAF Bioinformatics | SyracuseMutualInfoCriteria.lean | Approved | 2026-12-07 -/
