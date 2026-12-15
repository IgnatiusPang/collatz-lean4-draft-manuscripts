/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.TwistedZModFourierCore
import CollatzSynthesis.TwistedZModKLCore
import CollatzSynthesis.TwistedMultiscaleL1Core

/-!
# `CollatzSynthesis.ModularSliceEntropyCore`
-/

namespace CollatzSynthesis.Tier3BClosure

open scoped BigOperators Classical
open CollatzLean CollatzAnalytic CollatzSynthesis
noncomputable section

/-- De la Vallee-Poussin `L log L` Young function `Ψ(u) = u * log(1 + u)`. -/
def orliczPsi (u : ℝ) : ℝ :=
  u * Real.log (1 + u)

/-- Normalised modular slice Radon-Nikodym density `(3^s * p_s(a, w)) / q_s(a)`. -/
def modularSliceDensity (s a : ℕ) (w : ZMod (3 ^ s)) : ℝ :=
  let F := canonicalDriftSlice s
  let p := boundedJointLaw s (3 * s + 1)
  if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a

/-- Finite-slice Shannon functional `-∑_{a ∈ F} q_F(a) * log(q_F(a))`. -/
def syrSliceEntropyA (s : ℕ) (F : Finset ℕ) (p : ℕ → ZMod (3 ^ s) → ℝ) : ℝ :=
  -∑ a ∈ F, if syrSliceQ s F p a = 0 then 0 else syrSliceQ s F p a * Real.log (syrSliceQ s F p a)

/-- Finite-slice mutual-information functional `∑_{a ∈ F} ∑_w p(a, w) * log(p(a, w) / (π_F(w) * q_F(a)))`. -/
def syrSliceMI (s : ℕ) (F : Finset ℕ) (p : ℕ → ZMod (3 ^ s) → ℝ) : ℝ :=
  ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
    if p a w = 0 then 0
    else p a w * Real.log (p a w / (syrSlicePi s F p w * syrSliceQ s F p a))

/-- `π_F`-weighted collision functional `∑_w (∑_{a ∈ F} p(a, w)^2) / π_F(w)`. -/
def syrWeightedCollision (s : ℕ) (F : Finset ℕ) (p : ℕ → ZMod (3 ^ s) → ℝ) : ℝ :=
  ∑ w : ZMod (3 ^ s),
    if syrSlicePi s F p w = 0 then 0
    else (∑ a ∈ F, (p a w) ^ 2) / syrSlicePi s F p w

/-- Explicit `s`-independent constant from the discrete Gaussian Gibbs inequality at variance scale `V`. -/
def gibbsGaussianConst (V : ℝ) : ℝ :=
  Real.log (8 * Real.sqrt V + 8) + 1 / 4 + 1 / Real.exp 1

private lemma t22Ent_ulog_one_add_le_ulogu_add_one {u : ℝ} (hu : 0 ≤ u) :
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

theorem slice_orlicz_le_kl_plus_mutual_info :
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
  refine ⟨?_, ?_⟩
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
      · have hp0_all : ∀ w : ZMod (3 ^ s), p a w = 0 := fun w => by
          have hle : p a w ≤ qa :=
            Finset.single_le_sum (fun u _ => hp_nn a ha u) (Finset.mem_univ w)
          linarith [hp_nn a ha w]
        simp [qa, hqa0, hp0_all]
      · have hqa_pos : 0 < qa := lt_of_le_of_ne hqa_nn (Ne.symm hqa0)
        rw [Finset.mul_sum, Finset.mul_sum]
        have hconst_sum : qa = ∑ _w : ZMod (3 ^ s), qa * (1 / (3 : ℝ) ^ s) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          push_cast; field_simp [h3s_ne]
        conv_rhs => enter [1]; rw [hconst_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun w _ => ?_
        set f := (3 : ℝ) ^ s * p a w / qa
        have hf_eq : (if qa = 0 then 0 else (3 : ℝ) ^ s * p a w / qa) = f := by simp [hqa0, f]
        rw [hf_eq]
        have hpaw_nn : 0 ≤ p a w := hp_nn a ha w
        have hf_nn : 0 ≤ f := div_nonneg (mul_nonneg h3s_pos.le hpaw_nn) hqa_pos.le
        have hu := t22Ent_ulog_one_add_le_ulogu_add_one hf_nn
        have hmul_u := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 1 / (3 : ℝ) ^ s)) hqa_pos.le
        by_cases hp0 : p a w = 0
        · have hf0 : f = 0 := by dsimp [f]; rw [hp0, mul_zero, zero_div]
          simp [hp0, hf0] at hmul_u ⊢; linarith
        · have hp_pos : 0 < p a w := lt_of_le_of_ne hpaw_nn (Ne.symm hp0)
          have hf_pos : 0 < f := div_pos (mul_pos h3s_pos hp_pos) hqa_pos
          have hf_ne : f ≠ 0 := hf_pos.ne'
          have hpi_ge : p a w ≤ syrSlicePi s F p w :=
            Finset.single_le_sum (fun b hb => hp_nn b hb w) ha
          have hpi_pos : 0 < syrSlicePi s F p w := lt_of_lt_of_le hp_pos hpi_ge
          simp only [hf_ne, hp0, ↓reduceIte] at hmul_u ⊢
          have hscale_f : qa * (1 / (3 : ℝ) ^ s * (f * Real.log f + 1)) =
              qa * (1 / (3 : ℝ) ^ s) + p a w * Real.log f := by
            dsimp [f]; field_simp [h3s_ne, hqa_pos.ne']; ring
          have hlog_split : Real.log f =
              Real.log ((3 : ℝ) ^ s * syrSlicePi s F p w) +
                Real.log (p a w / (syrSlicePi s F p w * qa)) := by
            rw [← Real.log_mul (by positivity) (by positivity)]
            congr 1; dsimp [f]; field_simp [hpi_pos.ne', hqa_pos.ne']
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

theorem weighted_renyi_bound_mutual_info (s : ℕ) (F : Finset ℕ)
    (p : ℕ → ZMod (3 ^ s) → ℝ)
    (hp_nn : ∀ a ∈ F, ∀ w, 0 ≤ p a w)
    (hM_pos : 0 < (∑ a ∈ F, syrSliceQ s F p a)) :
    let M_F := ∑ a ∈ F, syrSliceQ s F p a
    syrSliceMI s F p ≤
      syrSliceEntropyA s F p + M_F * Real.log (syrWeightedCollision s F p / M_F) := by
  intro M_F
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  obtain ⟨a₀, ha₀_mem, hqa₀_pos⟩ : ∃ a ∈ F, 0 < syrSliceQ s F p a := by
    by_contra hall; push Not at hall
    have h0 : ∑ a ∈ F, syrSliceQ s F p a = 0 :=
      Finset.sum_eq_zero fun a ha => le_antisymm (hall a ha) (Finset.sum_nonneg fun w _ => hp_nn a ha w)
    linarith
  obtain ⟨w₀, _, hpw₀_pos⟩ : ∃ w ∈ (Finset.univ : Finset (ZMod (3 ^ s))), 0 < p a₀ w := by
    by_contra hall; push Not at hall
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
      congr 2; field_simp [hpi_pos.ne', hq_pos.ne']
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
          rw [← Finset.sum_div]; field_simp [hz, hR_pos.ne']
      simp_rw [hw_eq, ← Finset.mul_sum]
      change (1 / R) * syrWeightedCollision s F p = M_F
      dsimp [R]; field_simp [hcol_pos.ne', hM_pos.ne']
    rw [htot_p, htot_sq, sub_self, add_zero]
  linarith [hmi_decomp, hsum_j, hrhs_sum]

private lemma t22Ent_nat_le_sq (b : ℕ) : (b : ℝ) ≤ (b : ℝ) ^ 2 := by
  rcases b with _ | k
  · simp
  · have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith

private lemma t22Ent_geom_half_sum_le_two (K : ℕ) :
    (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k) ≤ 2 := by
  have hid : ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
  rw [hid K]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K by positivity]

private lemma t22Ent_gaussian_finset_sum_bound (s : ℕ) (V : ℝ) (F : Finset ℕ)
    (hs : 1 ≤ s) (hV : 0 < V) :
    (∑ a ∈ F, Real.exp (-(((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ)))) ≤
      (8 * Real.sqrt V + 8) * Real.sqrt (s : ℝ) := by
  have hs_posR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have h4Vs_pos : 0 < 4 * V * (s : ℝ) := by positivity
  set σ : ℝ := Real.sqrt (4 * V * (s : ℝ))
  have hσ_sq : σ ^ 2 = 4 * V * (s : ℝ) := Real.sq_sqrt h4Vs_pos.le
  set L : ℕ := Nat.ceil σ + 1
  have hL_pos : 1 ≤ L := by omega
  have hσ_le_L : σ ≤ (L : ℝ) := by
    have hc : σ ≤ (Nat.ceil σ : ℝ) := Nat.le_ceil σ
    dsimp [L]; push_cast; linarith
  let shellIdx : ℕ → ℕ := fun a => Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) / L
  have hpt : ∀ a : ℕ,
      Real.exp (-(((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ))) ≤
        (1 / 2 : ℝ) ^ shellIdx a := by
    intro a
    set b := shellIdx a
    have hbL_le : b * L ≤ Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) := by
      dsimp [b, shellIdx]; rw [mul_comm]; exact Nat.mul_div_le _ L
    have hbL_R : (b : ℝ) * (L : ℝ) ≤ |(a : ℝ) - 2 * (s : ℝ)| := by
      have hcast : ((b * L : ℕ) : ℝ) ≤ ((Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) : ℕ) : ℝ) := by
        exact_mod_cast hbL_le
      have habs : ((Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) : ℕ) : ℝ) = |(a : ℝ) - 2 * (s : ℝ)| := by
        have hZ : (((Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) : ℕ) : ℤ) : ℝ) =
            |(((a : ℤ) - 2 * (s : ℤ) : ℤ) : ℝ)| := by
          rw [← Int.cast_abs, Int.natCast_natAbs]
        simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hZ
        exact hZ
      push_cast at hcast; linarith
    have hbσ : (b : ℝ) * σ ≤ |(a : ℝ) - 2 * (s : ℝ)| :=
      le_trans (mul_le_mul_of_nonneg_left hσ_le_L (Nat.cast_nonneg b)) hbL_R
    have hsq_le : ((b : ℝ) * σ) ^ 2 ≤ ((a : ℝ) - 2 * (s : ℝ)) ^ 2 := by
      rw [← sq_abs ((a : ℝ) - 2 * (s : ℝ))]; exact pow_le_pow_left₀ (by positivity) hbσ 2
    have hb_sq_div : (b : ℝ) ^ 2 ≤ ((a : ℝ) - 2 * (s : ℝ)) ^ 2 / (4 * V * (s : ℝ)) := by
      rw [le_div_iff₀ h4Vs_pos]
      calc (b : ℝ) ^ 2 * (4 * V * (s : ℝ))
          = (b : ℝ) ^ 2 * σ ^ 2 := by rw [hσ_sq]
        _ = ((b : ℝ) * σ) ^ 2 := by ring
        _ ≤ ((a : ℝ) - 2 * (s : ℝ)) ^ 2 := hsq_le
    have hb_le_div : (b : ℝ) ≤ ((a : ℝ) - 2 * (s : ℝ)) ^ 2 / (4 * V * (s : ℝ)) :=
      (t22Ent_nat_le_sq b).trans hb_sq_div
    have hexp_le : Real.exp (-(((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ))) ≤
        Real.exp (-(b : ℝ)) := by
      rw [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg hb_le_div)
    have hexp1_inv : Real.exp (-1) ≤ 1 / 2 := by
      have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg]
      simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2_le
    have hexp_b : Real.exp (-(b : ℝ)) ≤ (1 / 2 : ℝ) ^ b := by
      have heq : Real.exp (-(b : ℝ)) = (Real.exp (-1)) ^ b := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [heq]; exact pow_le_pow_left₀ (Real.exp_nonneg _) hexp1_inv b
    exact hexp_le.trans hexp_b
  set K := F.sup shellIdx + 1
  let fib : ℕ → Finset ℕ := fun k => F.filter (fun a => shellIdx a = k)
  have hfib_card : ∀ k : ℕ, (fib k).card ≤ 2 * L := by
    intro k
    let I_hi := Finset.Ico (2 * s + k * L) (2 * s + (k + 1) * L)
    let I_lo := Finset.Ico (2 * s + 1 - (k + 1) * L) (2 * s + 1 - k * L)
    have hsub : fib k ⊆ I_hi ∪ I_lo := by
      intro a ha
      rw [Finset.mem_filter] at ha
      set d := Int.natAbs ((a : ℤ) - 2 * (s : ℤ))
      have hd_div : d / L = k := ha.2
      have hd_eq : d = if 2 * s ≤ a then a - 2 * s else 2 * s - a := by
        dsimp [d]; split_ifs <;> omega
      have hd_lo : k * L ≤ d := by
        have hdm := Nat.div_add_mod d L; rw [hd_div, mul_comm] at hdm; omega
      have hd_hi : d < k * L + L := by
        have hdm := Nat.div_add_mod d L; have hrm := Nat.mod_lt d hL_pos
        rw [hd_div, mul_comm] at hdm; omega
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico, add_one_mul]
      by_cases hge : 2 * s ≤ a
      · simp only [hge, ↓reduceIte] at hd_eq; left; omega
      · simp only [hge, ↓reduceIte] at hd_eq; right; omega
    calc (fib k).card ≤ (I_hi ∪ I_lo).card := Finset.card_le_card hsub
      _ ≤ I_hi.card + I_lo.card := Finset.card_union_le _ _
      _ ≤ L + L := by simp only [I_hi, I_lo, Nat.card_Ico]; have := add_one_mul k L; omega
      _ = 2 * L := by omega
  have hpart : F = (Finset.range K).biUnion fib := by
    ext a; simp only [fib, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    refine ⟨fun ha => ⟨shellIdx a, ?_, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
    have hle : shellIdx a ≤ F.sup shellIdx := Finset.le_sup ha
    dsimp [K]; omega
  have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint fib := by
    intro i _ j _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro a h1 h2; rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hsum_step1 : (∑ a ∈ F, Real.exp (-(((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ)))) ≤
      ∑ a ∈ F, (1 / 2 : ℝ) ^ shellIdx a := Finset.sum_le_sum fun a _ => hpt a
  have hsum_step2 : (∑ a ∈ F, (1 / 2 : ℝ) ^ shellIdx a) ≤ 4 * (L : ℝ) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    have hfib_sum : ∀ k ∈ Finset.range K,
        (∑ a ∈ fib k, (1 / 2 : ℝ) ^ shellIdx a) ≤ (2 * (L : ℝ)) * (1 / 2 : ℝ) ^ k := by
      intro k _
      have hc : ∀ a ∈ fib k, (1 / 2 : ℝ) ^ shellIdx a = (1 / 2 : ℝ) ^ k := fun a ha => by
        rw [(Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_card k) (by positivity)
    calc (∑ k ∈ Finset.range K, ∑ a ∈ fib k, (1 / 2 : ℝ) ^ shellIdx a)
        ≤ ∑ k ∈ Finset.range K, (2 * (L : ℝ)) * (1 / 2 : ℝ) ^ k := Finset.sum_le_sum hfib_sum
      _ = (2 * (L : ℝ)) * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (L : ℝ)) * 2 := mul_le_mul_of_nonneg_left (t22Ent_geom_half_sum_le_two K) (by positivity)
      _ = 4 * (L : ℝ) := by ring
  have hL_ub : (L : ℝ) ≤ (2 * Real.sqrt V + 2) * Real.sqrt (s : ℝ) := by
    have hceil_lt : (Nat.ceil σ : ℝ) < σ + 1 := Nat.ceil_lt_add_one (Real.sqrt_pos.mpr h4Vs_pos).le
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hσ_split : σ = 2 * Real.sqrt V * Real.sqrt (s : ℝ) := by
      dsimp [σ]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), hsqrt4]
    have h1_le_sq : (1 : ℝ) ≤ Real.sqrt (s : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hs)
    dsimp [L]; push_cast; linarith
  linarith

theorem slice_halving_gibbs_gaussian_entropy_bound
    (s : ℕ) (V : ℝ) (F : Finset ℕ) (p : ℕ → ZMod (3 ^ s) → ℝ)
    (hs : 1 ≤ s) (hV : 0 < V) (hp_nn : ∀ a ∈ F, ∀ w, 0 ≤ p a w)
    (hM_le1 : (∑ a ∈ F, syrSliceQ s F p a) ≤ 1)
    (hvar : (∑ a ∈ F, syrSliceQ s F p a * ((a : ℝ) - 2 * (s : ℝ)) ^ 2) ≤ V * (s : ℝ)) :
    let M_F := ∑ a ∈ F, syrSliceQ s F p a
    syrSliceEntropyA s F p ≤ (M_F / 2) * Real.log (s : ℝ) + gibbsGaussianConst V := by
  intro M_F
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  have hs_posR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have h8_gt1 : 1 < 8 * Real.sqrt V + 8 := by linarith [Real.sqrt_nonneg V]
  have hC_pos : 0 < gibbsGaussianConst V := by
    unfold gibbsGaussianConst; have := Real.log_pos h8_gt1; positivity
  have hq_nn : ∀ a ∈ F, 0 ≤ syrSliceQ s F p a := fun a ha =>
    Finset.sum_nonneg fun w _ => hp_nn a ha w
  have hM_nn : 0 ≤ M_F := Finset.sum_nonneg hq_nn
  by_cases hM0 : M_F = 0
  · have hq0_all : ∀ a ∈ F, syrSliceQ s F p a = 0 := fun a ha =>
      le_antisymm ((Finset.single_le_sum hq_nn ha).trans_eq hM0) (hq_nn a ha)
    have hent0 : syrSliceEntropyA s F p = 0 := by
      unfold syrSliceEntropyA
      rw [Finset.sum_eq_zero fun a ha => by simp [hq0_all a ha], neg_zero]
    rw [hent0, hM0, zero_div, zero_mul, zero_add]; exact hC_pos.le
  · have hM_pos : 0 < M_F := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    have hF_ne : F.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty; simp [M_F] at hM0
    let wt : ℕ → ℝ := fun a => Real.exp (-(((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ)))
    set Z := ∑ a ∈ F, wt a
    have hZ_pos : 0 < Z := Finset.sum_pos (fun a _ => Real.exp_pos _) hF_ne
    have hZ_ub : Z ≤ (8 * Real.sqrt V + 8) * Real.sqrt (s : ℝ) :=
      t22Ent_gaussian_finset_sum_bound s V F hs hV
    have hpt_gibbs : ∀ a ∈ F,
        -(if syrSliceQ s F p a = 0 then (0 : ℝ)
          else syrSliceQ s F p a * Real.log (syrSliceQ s F p a)) ≤
        syrSliceQ s F p a * (((a : ℝ) - 2 * (s : ℝ)) ^ 2 / (4 * V * (s : ℝ))) +
          syrSliceQ s F p a * Real.log Z -
          syrSliceQ s F p a * Real.log M_F +
          M_F * (wt a / Z) - syrSliceQ s F p a := by
      intro a ha
      set qa := syrSliceQ s F p a
      by_cases hqa0 : qa = 0
      · simp only [hqa0, ↓reduceIte, neg_zero, zero_mul, add_zero, sub_zero]
        have : 0 < wt a := Real.exp_pos _; positivity
      · have hqa_pos : 0 < qa := lt_of_le_of_ne (hq_nn a ha) (Ne.symm hqa0)
        simp only [hqa0, ↓reduceIte]
        have hwt_pos : 0 < wt a := Real.exp_pos _
        have hkl := Real.log_le_sub_one_of_pos (show 0 < (M_F * (wt a / Z)) / qa by positivity)
        rw [Real.log_div (by positivity) hqa_pos.ne',
          Real.log_mul hM_pos.ne' (by positivity),
          Real.log_div hwt_pos.ne' hZ_pos.ne'] at hkl
        have hlog_wt : Real.log (wt a) = -(((a : ℝ) - 2 * (s : ℝ)) ^ 2 / (4 * V * (s : ℝ))) := by
          dsimp [wt]; rw [Real.log_exp]; ring
        rw [hlog_wt] at hkl
        have hmul := mul_le_mul_of_nonneg_left hkl hqa_pos.le
        have hrhs : qa * ((M_F * (wt a / Z)) / qa - 1) = M_F * (wt a / Z) - qa := by
          field_simp [hqa_pos.ne']
        linarith
    have hent_eq : syrSliceEntropyA s F p =
        ∑ a ∈ F, -(if syrSliceQ s F p a = 0 then (0 : ℝ)
          else syrSliceQ s F p a * Real.log (syrSliceQ s F p a)) := by
      unfold syrSliceEntropyA; rw [Finset.sum_neg_distrib]
    have hsum_g := Finset.sum_le_sum hpt_gibbs
    rw [← hent_eq] at hsum_g
    have hrhs_simp :
        (∑ a ∈ F,
          (syrSliceQ s F p a * (((a : ℝ) - 2 * (s : ℝ)) ^ 2 / (4 * V * (s : ℝ))) +
            syrSliceQ s F p a * Real.log Z - syrSliceQ s F p a * Real.log M_F +
            M_F * (wt a / Z) - syrSliceQ s F p a)) =
        (∑ a ∈ F, syrSliceQ s F p a * ((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ)) +
          M_F * Real.log Z - M_F * Real.log M_F := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      have hwt_sum : (∑ a ∈ F, wt a / Z) = 1 := by
        rw [← Finset.sum_div]; exact div_self hZ_pos.ne'
      have hvar_div : (∑ a ∈ F, syrSliceQ s F p a * (((a : ℝ) - 2 * (s : ℝ)) ^ 2 / (4 * V * (s : ℝ)))) =
          (∑ a ∈ F, syrSliceQ s F p a * ((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ)) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hwt_sum, mul_one, hvar_div]; dsimp [M_F]; ring
    have hvar_term :
        (∑ a ∈ F, syrSliceQ s F p a * ((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity : 0 < 4 * V * (s : ℝ))]; linarith
    have hZ_term : M_F * Real.log Z ≤
        (M_F / 2) * Real.log (s : ℝ) + Real.log (8 * Real.sqrt V + 8) := by
      have hlogZ := Real.log_le_log hZ_pos hZ_ub
      rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr hs_posR).ne',
        Real.log_sqrt hs_posR.le] at hlogZ
      have hm := mul_le_mul_of_nonneg_left hlogZ hM_pos.le
      have hc_pos : 0 < Real.log (8 * Real.sqrt V + 8) := Real.log_pos h8_gt1
      nlinarith
    have hM_term : -M_F * Real.log M_F ≤ 1 / Real.exp 1 := by
      have hkl := Real.log_le_sub_one_of_pos (show 0 < (Real.exp 1)⁻¹ / M_F by positivity)
      rw [Real.log_div (by positivity) hM_pos.ne', Real.log_inv, Real.log_exp] at hkl
      have hm := mul_le_mul_of_nonneg_left hkl hM_pos.le
      have hrhs : M_F * ((Real.exp 1)⁻¹ / M_F - 1) = 1 / Real.exp 1 - M_F := by
        field_simp [hM_pos.ne']
      linarith
    unfold gibbsGaussianConst
    linarith [hsum_g, hrhs_simp, hvar_term, hZ_term, hM_term]

end
end CollatzSynthesis.Tier3BClosure

/- APAF Bioinformatics | ModularSliceEntropyCore.lean | Approved | 2026-12-07 -/
