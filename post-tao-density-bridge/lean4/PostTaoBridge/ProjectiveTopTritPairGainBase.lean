/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.ProjectiveTopTritBase

/-!
# Track A6 (Module 3A-ii): `pairCap3` Convolution Contraction (`topTritDeficit_conv3_le`)

Proves finite `Fin 3` convolution entropy gain via `three_adic_pair_cap_attainment` and
`three_simplex_fair_pair_entropy_gain`, lifting it via `tritLift3_add_carry` and
`condEntropy3_concave_finset` to `topTritDeficit_conv3_le`.
-/

namespace PostTaoBridge.ProjectiveTopTritPairGainBase

open scoped BigOperators Classical
open Real
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.ThreeAdicEntropyCalculusBase
open PostTaoBridge.ThreeAdicSimplexPinskerCore
open PostTaoBridge.FiniteCondEntropyCore
open PostTaoBridge.ProjectiveTopTritBase

noncomputable section

/-! ## 3. Concavity & `pairCap3` Convolution Contraction (`topTritDeficit_conv3_le`) -/

private lemma neg_mul_log_concave_finset {ι : Type*} (I : Finset ι) (w x : ι → ℝ)
    (hw_nn : ∀ i ∈ I, 0 ≤ w i) (hw_sum : ∑ i ∈ I, w i = 1) (hx_nn : ∀ i ∈ I, 0 ≤ x i) :
    (∑ i ∈ I, w i * (if x i = 0 then (0 : ℝ) else -(x i * Real.log (x i)))) ≤
      if (∑ i ∈ I, w i * x i) = 0 then (0 : ℝ)
      else -((∑ i ∈ I, w i * x i) * Real.log (∑ i ∈ I, w i * x i)) := by
  set M : ℝ := ∑ i ∈ I, w i * x i
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i hi => mul_nonneg (hw_nn i hi) (hx_nn i hi)
  by_cases hM0 : M = 0
  · simp only [hM0, ↓reduceIte]
    have hzero : ∀ i ∈ I, w i * (if x i = 0 then (0 : ℝ) else -(x i * Real.log (x i))) = 0 := by
      intro i hi
      by_cases hwi : w i = 0
      · simp [hwi]
      · have hwi_pos : 0 < w i := lt_of_le_of_ne (hw_nn i hi) (Ne.symm hwi)
        have hle : w i * x i ≤ M := Finset.single_le_sum (fun j hj => mul_nonneg (hw_nn j hj) (hx_nn j hj)) hi
        have hxi0 : x i = 0 := by nlinarith [hx_nn i hi]
        simp [hxi0]
    exact (Finset.sum_eq_zero hzero).le
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    simp only [hM0, ↓reduceIte]
    have hpt : ∀ i ∈ I,
        w i * (if x i = 0 then (0 : ℝ) else -(x i * Real.log (x i))) +
          w i * x i * Real.log M ≤ w i * (M - x i) := by
      intro i hi
      by_cases hxi0 : x i = 0
      · simp [hxi0]; exact mul_nonneg (hw_nn i hi) hM_nn
      · have hxi_pos : 0 < x i := lt_of_le_of_ne (hx_nn i hi) (Ne.symm hxi0)
        simp only [hxi0, ↓reduceIte]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hM_pos hxi_pos)
        rw [Real.log_div hM_pos.ne' hxi_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg (hw_nn i hi) (hx_nn i hi))
        have heq : w i * x i * (M / x i - 1) = w i * (M - x i) := by
          field_simp [hxi_pos.ne']
        linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
    have hR : ∑ i ∈ I, w i * (M - x i) = 0 := by
      have hexp : ∀ i ∈ I, w i * (M - x i) = w i * M - w i * x i := fun i _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
      change M - M = 0
      ring
    linarith

lemma finEntropy_concave_finset {ι : Type*} {α : Type*} [Fintype α] (I : Finset ι)
    (w : ι → ℝ) (p : ι → α → ℝ)
    (hw_nn : ∀ i ∈ I, 0 ≤ w i) (hw_sum : ∑ i ∈ I, w i = 1) (hp_nn : ∀ i ∈ I, ∀ a, 0 ≤ p i a) :
    ∑ i ∈ I, w i * finEntropy (p i) ≤ finEntropy (fun a => ∑ i ∈ I, w i * p i a) := by
  have hswap : ∑ i ∈ I, w i * finEntropy (p i) =
      ∑ a : α, ∑ i ∈ I, w i * (if p i a = 0 then (0 : ℝ) else -(p i a * Real.log (p i a))) := by
    have hinner : ∀ i ∈ I, w i * finEntropy (p i) =
        ∑ a : α, w i * (if p i a = 0 then (0 : ℝ) else -(p i a * Real.log (p i a))) := by
      intro i _
      unfold finEntropy
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  rw [hswap]
  have hfin : finEntropy (fun a => ∑ i ∈ I, w i * p i a) =
      ∑ a : α, if (∑ i ∈ I, w i * p i a) = 0 then (0 : ℝ) else
        -((∑ i ∈ I, w i * p i a) * Real.log (∑ i ∈ I, w i * p i a)) := by
    unfold finEntropy
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  rw [hfin]
  exact Finset.sum_le_sum fun a _ =>
    neg_mul_log_concave_finset I w (fun i => p i a) hw_nn hw_sum (fun i hi => hp_nn i hi a)

/-- Cyclic shift on `Fin 3`. -/
def shiftFin3 (c : Fin 3) (p : Fin 3 → ℝ) (t : Fin 3) : ℝ := p (t - c)

/-- Cyclic convolution on `Fin 3`. -/
def convFin3 (p q : Fin 3 → ℝ) (t : Fin 3) : ℝ := ∑ i : Fin 3, q i * p (t - i)

private lemma fin3_conv_pair_cap_gain (p q : Fin 3 → ℝ)
    (hp_nn : ∀ t, 0 ≤ p t) (hp_sum : ∑ t : Fin 3, p t = 1)
    (hq_nn : ∀ t, 0 ≤ q t) (hq_sum : ∑ t : Fin 3, q t = 1) :
    finEntropy p + (1 / 8 : ℝ) * pairCap3Coset (q 0) (q 1) (q 2) * (Real.log 3 - finEntropy p) ≤
      finEntropy (convFin3 p q) := by
  obtain ⟨w01, w02, w12, r0, r1, r2, hw01, hw02, hw12, hr0, hr1, hr2, hq0, hq1, hq2, hcap⟩ :=
    three_adic_pair_cap_attainment (hq_nn 0) (hq_nn 1) (hq_nn 2)
  have hsum_q : q 0 + q 1 + q 2 = 1 := by simpa [Fin.sum_univ_three] using hq_sum
  let w : Fin 6 → ℝ
    | 0 => w01
    | 1 => w02
    | 2 => w12
    | 3 => r0
    | 4 => r1
    | 5 => r2
  let f01 : Fin 3 → ℝ := fun t => (p t + p (t - 1)) / 2
  let f02 : Fin 3 → ℝ := fun t => (p t + p (t - 2)) / 2
  let f12 : Fin 3 → ℝ := fun t => (p (t - 1) + p (t - 2)) / 2
  let f : Fin 6 → Fin 3 → ℝ
    | 0 => f01
    | 1 => f02
    | 2 => f12
    | 3 => p
    | 4 => shiftFin3 1 p
    | 5 => shiftFin3 2 p
  have hw_nn : ∀ i : Fin 6, 0 ≤ w i := by
    intro i; fin_cases i <;> assumption
  have hw_sum : ∑ i : Fin 6, w i = 1 := by
    rw [Fin.sum_univ_six]
    dsimp [w]
    linarith [hq0, hq1, hq2, hsum_q]
  have hf_nn : ∀ i : Fin 6, ∀ t : Fin 3, 0 ≤ f i t := by
    intro i t
    fin_cases i
    · exact div_nonneg (add_nonneg (hp_nn _) (hp_nn _)) (by norm_num)
    · exact div_nonneg (add_nonneg (hp_nn _) (hp_nn _)) (by norm_num)
    · exact div_nonneg (add_nonneg (hp_nn _) (hp_nn _)) (by norm_num)
    · exact hp_nn _
    · exact hp_nn _
    · exact hp_nn _
  have hcomb : convFin3 p q = fun t => ∑ i : Fin 6, w i * f i t := by
    ext t
    unfold convFin3
    rw [Fin.sum_univ_three, Fin.sum_univ_six]
    dsimp [w, f, f01, f02, f12, shiftFin3]
    rw [show t - (0 : Fin 3) = t by simp, hq0, hq1, hq2]
    ring
  rw [hcomb]
  have hconc := finEntropy_concave_finset (Finset.univ : Finset (Fin 6)) w f
    (fun i _ => hw_nn i) hw_sum (fun i _ => hf_nn i)
  have hf01 : finEntropy p + (1 / 8 : ℝ) * (Real.log 3 - finEntropy p) ≤ finEntropy f01 := by
    have hg := three_simplex_fair_pair_entropy_gain p 1 hp_nn hp_sum (by decide)
    dsimp [f01]; linarith
  have hf02 : finEntropy p + (1 / 8 : ℝ) * (Real.log 3 - finEntropy p) ≤ finEntropy f02 := by
    have hg := three_simplex_fair_pair_entropy_gain p 2 hp_nn hp_sum (by decide)
    dsimp [f02]; linarith
  have hf12 : finEntropy f12 = finEntropy f01 := by
    have heq : f12 = fun t => f01 (t - 1) := by
      ext t; simp only [f12, f01]; congr 1
      have hs : (t - 1) - 1 = t - 2 := by
        fin_cases t <;> decide
      rw [hs, add_comm]
    rw [heq]
    exact finEntropy_comp_equiv (Equiv.subRight 1) f01
  have hs1 : finEntropy (shiftFin3 1 p) = finEntropy p :=
    finEntropy_comp_equiv (Equiv.subRight 1) p
  have hs2 : finEntropy (shiftFin3 2 p) = finEntropy p :=
    finEntropy_comp_equiv (Equiv.subRight 2) p
  have hsum_ge : finEntropy p + (1 / 8 : ℝ) * pairCap3Coset (q 0) (q 1) (q 2) * (Real.log 3 - finEntropy p) ≤
      ∑ i : Fin 6, w i * finEntropy (f i) := by
    rw [Fin.sum_univ_six]
    dsimp [w, f]
    have h12 : finEntropy p + (1 / 8 : ℝ) * (Real.log 3 - finEntropy p) ≤ finEntropy f12 := by
      linarith [hf01, hf12]
    have hlhs : (w01 + w02 + w12) * (finEntropy p + (1 / 8 : ℝ) * (Real.log 3 - finEntropy p)) +
        (r0 + r1 + r2) * finEntropy p ≤
        w01 * finEntropy f01 + w02 * finEntropy f02 + w12 * finEntropy f12 +
          r0 * finEntropy p + r1 * finEntropy (shiftFin3 1 p) + r2 * finEntropy (shiftFin3 2 p) := by
      rw [hs1, hs2]
      nlinarith
    have hid : (w01 + w02 + w12) * (finEntropy p + (1 / 8 : ℝ) * (Real.log 3 - finEntropy p)) +
        (r0 + r1 + r2) * finEntropy p =
        (w01 + w02 + w12 + r0 + r1 + r2) * finEntropy p +
          (1 / 8 : ℝ) * (w01 + w02 + w12) * (Real.log 3 - finEntropy p) := by ring
    have hw_tot : w01 + w02 + w12 + r0 + r1 + r2 = 1 := by linarith [hq0, hq1, hq2, hsum_q]
    rw [hid, hw_tot, hcap, one_mul] at hlhs
    exact hlhs
  exact hsum_ge.trans hconc

/-- Lift of a `Fin 3` simplex vector `p` onto a single coset fibre `u : ZMod (3^s)`. -/
def liftOnFibre (s : ℕ) (u : ZMod (3 ^ s)) (p : Fin 3 → ℝ) (w : ZMod (3 ^ (s + 1))) : ℝ :=
  ∑ t : Fin 3, if w = tritLift3 s u t then p t else 0

private lemma tritLift3_inj (s : ℕ) (u : ZMod (3 ^ s)) :
    Function.Injective (tritLift3 s u) := by
  intro t₁ t₂ heq
  have hv := congrArg ZMod.val heq
  rw [tritLift3_val, tritLift3_val] at hv
  have hmul : 3 ^ s * t₁.val = 3 ^ s * t₂.val := by omega
  have ht : t₁.val = t₂.val :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) hmul
  exact Fin.ext ht

private lemma liftOnFibre_apply (s : ℕ) (u : ZMod (3 ^ s)) (p : Fin 3 → ℝ) (t : Fin 3) :
    liftOnFibre s u p (tritLift3 s u t) = p t := by
  unfold liftOnFibre
  refine Eq.trans (Finset.sum_eq_single t
    (fun t' _ ht' => by split_ifs with h <;> [exact absurd (tritLift3_inj s u h.symm) ht'; rfl])
    (fun h => absurd (Finset.mem_univ _) h)) ?_
  split_ifs with h <;> [rfl; exact absurd rfl h]

private lemma liftOnFibre_eq_zero_of_proj_ne (s : ℕ) (u : ZMod (3 ^ s)) (p : Fin 3 → ℝ)
    {w : ZMod (3 ^ (s + 1))} (hw : projMod3Pow (s + 1) s (Nat.le_succ s) w ≠ u) :
    liftOnFibre s u p w = 0 := by
  unfold liftOnFibre
  refine Finset.sum_eq_zero fun t _ => ?_
  split_ifs with heq
  · exfalso; apply hw; rw [heq, projMod3Pow_tritLift3]
  · rfl

private lemma liftOnFibre_nonneg (s : ℕ) (u : ZMod (3 ^ s)) {p : Fin 3 → ℝ}
    (hp_nn : ∀ t, 0 ≤ p t) (w : ZMod (3 ^ (s + 1))) : 0 ≤ liftOnFibre s u p w := by
  unfold liftOnFibre
  exact Finset.sum_nonneg fun t _ => by split_ifs <;> [exact hp_nn t; exact le_rfl]

private lemma liftOnFibre_sum_eq_one (s : ℕ) (u : ZMod (3 ^ s)) {p : Fin 3 → ℝ}
    (hp_sum : ∑ t : Fin 3, p t = 1) :
    ∑ w : ZMod (3 ^ (s + 1)), liftOnFibre s u p w = 1 := by
  have := base_neZero_three_pow s
  have := base_neZero_three_pow (s + 1)
  rw [sum_zmod_succ_eq_tritLift3 s]
  rw [Finset.sum_eq_single u]
  · simp only [liftOnFibre_apply]
    rw [← Fin.sum_univ_three p]; exact hp_sum
  · intro v _ hv
    have hz : ∀ t : Fin 3, liftOnFibre s u p (tritLift3 s v t) = 0 := fun t =>
      liftOnFibre_eq_zero_of_proj_ne s u p (by rw [projMod3Pow_tritLift3]; exact hv)
    simp only [hz, add_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma topTritGain_liftOnFibre (s : ℕ) (u : ZMod (3 ^ s)) {p : Fin 3 → ℝ}
    (hp_nn : ∀ t, 0 ≤ p t) (hp_sum : ∑ t : Fin 3, p t = 1) :
    topTritGain s (liftOnFibre s u p) = finEntropy p := by
  have := base_neZero_three_pow s
  have := base_neZero_three_pow (s + 1)
  rw [topTritGain_eq_weighted_fibre_entropy s (liftOnFibre_nonneg s u hp_nn)]
  have hmrg : ∀ v : ZMod (3 ^ s),
      marginal3 (s + 1) s (Nat.le_succ s) (liftOnFibre s u p) v = if v = u then 1 else 0 := by
    intro v
    rw [marginal3_succ_tritLift3]
    by_cases hv : v = u
    · subst hv; simp only [liftOnFibre_apply, ↓reduceIte]; rw [← Fin.sum_univ_three p]; exact hp_sum
    · simp only [hv, ↓reduceIte]
      have hz : ∀ t : Fin 3, liftOnFibre s u p (tritLift3 s v t) = 0 := fun t =>
        liftOnFibre_eq_zero_of_proj_ne s u p (by rw [projMod3Pow_tritLift3]; exact hv)
      simp only [hz, add_zero]
  rw [Finset.sum_eq_single u]
  · have hm1 : marginal3 (s + 1) s (Nat.le_succ s) (liftOnFibre s u p) u = 1 := by
      rw [hmrg u]; simp
    have hfp : fibreProb s (liftOnFibre s u p) u = p := by
      ext t; unfold fibreProb; rw [hm1]; simp [liftOnFibre_apply]
    rw [hm1, one_mul, hfp]
  · intro v _ hv; rw [hmrg v]; simp [hv]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma tritLift3_add_carry (s : ℕ) (u v : ZMod (3 ^ s)) :
    ∃ c : Fin 3, ∀ t₁ t₂ : Fin 3,
      tritLift3 s u t₁ + tritLift3 s v t₂ = tritLift3 s (u + v) (t₁ + t₂ + c) := by
  have := base_neZero_three_pow s
  have := base_neZero_three_pow (s + 1)
  let q : ℕ := (u.val + v.val) / 3 ^ s
  let c : Fin 3 := Fin.ofNat 3 q
  refine ⟨c, fun t₁ t₂ => ?_⟩
  unfold tritLift3
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
  have hmod : u.val + v.val = ((u + v).val) + 3 ^ s * q := by
    have hval : (u + v).val = (u.val + v.val) % 3 ^ s := ZMod.val_add u v
    dsimp [q]; rw [hval, Nat.mod_add_div]
  have hfin : (t₁ + t₂ + c).val = (t₁.val + t₂.val + q) % 3 := by
    simp only [Fin.val_add, Fin.val_ofNat, c, Nat.mod_add_mod, Nat.add_mod_mod]
  let k : ℕ := (t₁.val + t₂.val + q) / 3
  have hk : t₁.val + t₂.val + q = (t₁ + t₂ + c).val + 3 * k := by
    rw [hfin]; dsimp [k]; exact (Nat.mod_add_div _ 3).symm
  have hsum : (u.val + 3 ^ s * t₁.val) + (v.val + 3 ^ s * t₂.val) =
      ((u + v).val + 3 ^ s * (t₁ + t₂ + c).val) + (3 ^ (s + 1)) * k := by
    rw [pow_succ 3 s]
    calc (u.val + 3 ^ s * t₁.val) + (v.val + 3 ^ s * t₂.val)
        = (u.val + v.val) + 3 ^ s * (t₁.val + t₂.val) := by ring
      _ = (u + v).val + 3 ^ s * (t₁.val + t₂.val + q) := by rw [hmod]; ring
      _ = ((u + v).val + 3 ^ s * (t₁ + t₂ + c).val) + (3 ^ s * 3) * k := by rw [hk]; ring
  rw [Nat.ModEq, hsum, Nat.add_mul_mod_self_left]

private lemma conv3_liftOnFibre (s : ℕ) (u v : ZMod (3 ^ s)) (p q : Fin 3 → ℝ) :
    ∃ c : Fin 3,
      conv3 (s + 1) (liftOnFibre s u p) (liftOnFibre s v q) =
        liftOnFibre s (u + v) (shiftFin3 c (convFin3 p q)) := by
  have := base_neZero_three_pow s
  have := base_neZero_three_pow (s + 1)
  obtain ⟨c, hc⟩ := tritLift3_add_carry s u v
  refine ⟨c, ?_⟩
  ext w
  rw [conv3, sum_zmod_succ_eq_tritLift3 s]
  rw [Finset.sum_eq_single u]
  · by_cases hw : projMod3Pow (s + 1) s (Nat.le_succ s) w = u + v
    · have hrepr : ∃ t₀ : Fin 3, w = tritLift3 s (u + v) t₀ := by
        obtain ⟨⟨u', t₀⟩, rfl⟩ := (zmod3PowSuccEquiv s).surjective w
        have hu' : u' = u + v := by simpa [zmod3PowSuccEquiv, projMod3Pow_tritLift3] using hw
        exact ⟨t₀, by simp [zmod3PowSuccEquiv, hu']⟩
      obtain ⟨t₀, rfl⟩ := hrepr
      rw [liftOnFibre_apply]
      have hterm : ∀ t₁ : Fin 3,
          liftOnFibre s u p (tritLift3 s u t₁) *
            liftOnFibre s v q (tritLift3 s (u + v) t₀ - tritLift3 s u t₁) =
          q (t₀ - t₁ - c) * p t₁ := by
        intro t₁
        rw [liftOnFibre_apply]
        have hsub : tritLift3 s (u + v) t₀ - tritLift3 s u t₁ = tritLift3 s v (t₀ - t₁ - c) := by
          have hadd := hc t₁ (t₀ - t₁ - c)
          have hfin : t₁ + (t₀ - t₁ - c) + c = t₀ := by abel
          rw [hfin] at hadd
          exact (eq_sub_of_add_eq' hadd).symm
        rw [hsub, liftOnFibre_apply]
        ring
      have ht' : (p 0 * liftOnFibre s v q (tritLift3 s (u + v) t₀ - tritLift3 s u 0) +
          liftOnFibre s u p (tritLift3 s u 1) * liftOnFibre s v q (tritLift3 s (u + v) t₀ - tritLift3 s u 1) +
          liftOnFibre s u p (tritLift3 s u 2) * liftOnFibre s v q (tritLift3 s (u + v) t₀ - tritLift3 s u 2)) =
          ∑ t₁ : Fin 3, q (t₀ - t₁ - c) * p t₁ := by
        rw [Fin.sum_univ_three]
        have h0 := hterm 0; rw [liftOnFibre_apply] at h0
        have h1 := hterm 1; have h2 := hterm 2
        rw [h0, h1, h2]
      rw [ht']
      unfold shiftFin3 convFin3
      have hbij : ∑ t₁ : Fin 3, q (t₀ - t₁ - c) * p t₁ =
          ∑ i : Fin 3, q i * p (t₀ - c - i) := by
        refine Fintype.sum_equiv (Equiv.subLeft (t₀ - c))
          (fun t₁ => q (t₀ - t₁ - c) * p t₁) (fun i => q i * p (t₀ - c - i)) fun t₁ => ?_
        have h1 : t₀ - t₁ - c = t₀ - c - t₁ := by abel
        have h2 : t₀ - c - (t₀ - c - t₁) = t₁ := by abel
        simp only [Equiv.subLeft_apply, h1, h2]
      exact hbij.trans (liftOnFibre_apply s (u + v) (fun t => ∑ i : Fin 3, q i * p (t - c - i)) t₀).symm
    · rw [liftOnFibre_eq_zero_of_proj_ne s (u + v) _ hw]
      have hz : ∀ t₁ : Fin 3, liftOnFibre s u p (tritLift3 s u t₁) *
          liftOnFibre s v q (w - tritLift3 s u t₁) = 0 := fun t₁ => by
        have hproj_sub : projMod3Pow (s + 1) s (Nat.le_succ s) (w - tritLift3 s u t₁) ≠ v := by
          intro heq
          apply hw
          rw [map_sub, projMod3Pow_tritLift3, sub_eq_iff_eq_add] at heq
          exact heq.trans (add_comm v u)
        rw [liftOnFibre_eq_zero_of_proj_ne s v q hproj_sub, mul_zero]
      rw [hz 0, hz 1, hz 2]; norm_num
  · intro u' _ hu'
    have hz : ∀ t₁ : Fin 3,
        liftOnFibre s u p (tritLift3 s u' t₁) * liftOnFibre s v q (w - tritLift3 s u' t₁) = 0 :=
      fun t₁ => by
        rw [liftOnFibre_eq_zero_of_proj_ne s u p (by rw [projMod3Pow_tritLift3]; exact hu'), zero_mul]
    simp only [hz, add_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem topTritDeficit_conv3_le (s : ℕ) {μ ν : ZMod (3 ^ (s + 1)) → ℝ}
    (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_sum : ∑ x : ZMod (3 ^ (s + 1)), μ x = 1)
    (hν_nn : ∀ y, 0 ≤ ν y) (hν_sum : ∑ y : ZMod (3 ^ (s + 1)), ν y = 1) :
    topTritDeficit s (conv3 (s + 1) μ ν) ≤
      (1 - (1 / 8 : ℝ) * pairCap3 (s + 1) s le_rfl ν) * topTritDeficit s μ := by
  have := base_neZero_three_pow s
  have := base_neZero_three_pow (s + 1)
  let mμ := marginal3 (s + 1) s (Nat.le_succ s) μ
  let mν := marginal3 (s + 1) s (Nat.le_succ s) ν
  have hmμ_nn : ∀ u, 0 ≤ mμ u := fun u => by
    unfold mμ marginal3; exact Finset.sum_nonneg fun w _ => by split_ifs <;> [exact hμ_nn w; exact le_rfl]
  have hmν_nn : ∀ v, 0 ≤ mν v := fun v => by
    unfold mν marginal3; exact Finset.sum_nonneg fun w _ => by split_ifs <;> [exact hν_nn w; exact le_rfl]
  have hmμ_sum : ∑ u : ZMod (3 ^ s), mμ u = 1 := marginal3_sum_eq_one_of_prob (Nat.le_succ s) hμ_sum
  have hmν_sum : ∑ v : ZMod (3 ^ s), mν v = 1 := marginal3_sum_eq_one_of_prob (Nat.le_succ s) hν_sum
  have hdecomp : ∀ (ρ : ZMod (3 ^ (s + 1)) → ℝ) (hρ_nn : ∀ w, 0 ≤ ρ w) (w : ZMod (3 ^ (s + 1))),
      ∑ u : ZMod (3 ^ s), marginal3 (s + 1) s (Nat.le_succ s) ρ u *
        liftOnFibre s u (fibreProb s ρ u) w = ρ w := by
    intro ρ hρ_nn w
    obtain ⟨⟨u₀, t₀⟩, rfl⟩ := (zmod3PowSuccEquiv s).surjective w
    have hw_eq : (zmod3PowSuccEquiv s) (u₀, t₀) = tritLift3 s u₀ t₀ := rfl
    rw [hw_eq, Finset.sum_eq_single u₀]
    · rw [liftOnFibre_apply]
      by_cases hm0 : marginal3 (s + 1) s (Nat.le_succ s) ρ u₀ = 0
      · have hzero : ρ (tritLift3 s u₀ t₀) = 0 := by
          have hm_eq := marginal3_succ_tritLift3 s ρ u₀
          have hle : ρ (tritLift3 s u₀ t₀) ≤ marginal3 (s + 1) s (Nat.le_succ s) ρ u₀ := by
            rw [hm_eq, ← Fin.sum_univ_three (fun t : Fin 3 => ρ (tritLift3 s u₀ t))]
            exact Finset.single_le_sum (fun t _ => hρ_nn _) (Finset.mem_univ t₀)
          linarith [hρ_nn (tritLift3 s u₀ t₀)]
        rw [hm0, zero_mul, hzero]
      · unfold fibreProb; simp [hm0]
        field_simp [hm0]
    · intro u _ hu
      rw [liftOnFibre_eq_zero_of_proj_ne s u _ (by rw [projMod3Pow_tritLift3]; exact hu.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  let compDist : (ZMod (3 ^ s) × ZMod (3 ^ s)) → ZMod (3 ^ (s + 1)) → ℝ :=
    fun uv => conv3 (s + 1) (liftOnFibre s uv.1 (fibreProb s μ uv.1))
      (liftOnFibre s uv.2 (fibreProb s ν uv.2))
  let wt : (ZMod (3 ^ s) × ZMod (3 ^ s)) → ℝ := fun uv => mμ uv.1 * mν uv.2
  have hconv_mix : conv3 (s + 1) μ ν =
      fun w => ∑ uv : ZMod (3 ^ s) × ZMod (3 ^ s), wt uv * compDist uv w := by
    ext w
    unfold conv3 compDist wt
    have hsplit_x : ∀ x : ZMod (3 ^ (s + 1)), μ x * ν (w - x) =
        ∑ u : ZMod (3 ^ s), ∑ v : ZMod (3 ^ s),
          (mμ u * mν v) * (liftOnFibre s u (fibreProb s μ u) x *
            liftOnFibre s v (fibreProb s ν v) (w - x)) := by
      intro x
      have hx := hdecomp μ hμ_nn x
      have hy := hdecomp ν hν_nn (w - x)
      conv_lhs => rw [← hx, ← hy]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    simp_rw [hsplit_x]
    dsimp only [wt, compDist, conv3]
    rw [Fintype.sum_prod_type]
    dsimp only
    have hcongr_uv : (∑ u : ZMod (3 ^ s), ∑ v : ZMod (3 ^ s),
        mμ u * mν v * ∑ x : ZMod (3 ^ (s + 1)),
          liftOnFibre s u (fibreProb s μ u) x *
            liftOnFibre s v (fibreProb s ν v) (w - x)) =
        ∑ u : ZMod (3 ^ s), ∑ v : ZMod (3 ^ s), ∑ x : ZMod (3 ^ (s + 1)),
          mμ u * mν v *
            (liftOnFibre s u (fibreProb s μ u) x *
              liftOnFibre s v (fibreProb s ν v) (w - x)) :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
    rw [hcongr_uv, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
  have hwt_nn : ∀ uv : ZMod (3 ^ s) × ZMod (3 ^ s), 0 ≤ wt uv :=
    fun uv => mul_nonneg (hmμ_nn uv.1) (hmν_nn uv.2)
  have hwt_sum : ∑ uv : ZMod (3 ^ s) × ZMod (3 ^ s), wt uv = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [wt, ← Finset.mul_sum, hmν_sum, mul_one, hmμ_sum]
  have hcd_nn : ∀ uv, ∀ w, 0 ≤ compDist uv w := fun uv w =>
    conv3_nonneg (s + 1) (liftOnFibre_nonneg s uv.1 (fibreProb_nonneg s hμ_nn uv.1))
      (liftOnFibre_nonneg s uv.2 (fibreProb_nonneg s hν_nn uv.2)) w
  have hcd_sum : ∀ uv, ∑ w : ZMod (3 ^ (s + 1)), compDist uv w = 1 := fun uv =>
    conv3_sum_eq_one (s + 1) (liftOnFibre_sum_eq_one s uv.1 (fibreProb_sum_eq_one s uv.1))
      (liftOnFibre_sum_eq_one s uv.2 (fibreProb_sum_eq_one s uv.2))
  have hconc := condEntropy3_concave_finset s (Finset.univ : Finset (ZMod (3 ^ s) × ZMod (3 ^ s)))
    wt compDist (fun uv _ => hwt_nn uv) hwt_sum (fun uv _ => hcd_nn uv) (fun uv _ => hcd_sum uv)
  rw [← hconv_mix] at hconc
  have hfib_gain : ∀ uv : ZMod (3 ^ s) × ZMod (3 ^ s),
      finEntropy (fibreProb s μ uv.1) +
        (1 / 8 : ℝ) * pairCap3Coset (fibreProb s ν uv.2 0) (fibreProb s ν uv.2 1) (fibreProb s ν uv.2 2) *
          (Real.log 3 - finEntropy (fibreProb s μ uv.1)) ≤
        topTritGain s (compDist uv) := by
    intro uv
    obtain ⟨c, hc⟩ := conv3_liftOnFibre s uv.1 uv.2 (fibreProb s μ uv.1) (fibreProb s ν uv.2)
    have hcomp_eq : compDist uv = liftOnFibre s (uv.1 + uv.2)
        (shiftFin3 c (convFin3 (fibreProb s μ uv.1) (fibreProb s ν uv.2))) := hc
    have hc_nn : ∀ t : Fin 3, 0 ≤ shiftFin3 c (convFin3 (fibreProb s μ uv.1) (fibreProb s ν uv.2)) t := by
      intro t; unfold shiftFin3 convFin3
      exact Finset.sum_nonneg fun i _ => mul_nonneg (fibreProb_nonneg s hν_nn uv.2 i)
        (fibreProb_nonneg s hμ_nn uv.1 _)
    have hc_sum : ∑ t : Fin 3, shiftFin3 c (convFin3 (fibreProb s μ uv.1) (fibreProb s ν uv.2)) t = 1 := by
      have hsh := Fintype.sum_equiv (Equiv.subRight c)
        (fun t => convFin3 (fibreProb s μ uv.1) (fibreProb s ν uv.2) (t - c))
        (convFin3 (fibreProb s μ uv.1) (fibreProb s ν uv.2)) (fun _ => rfl)
      unfold shiftFin3; rw [hsh]
      unfold convFin3; rw [Finset.sum_comm]
      have hin : ∀ i : Fin 3, ∑ t : Fin 3, fibreProb s ν uv.2 i * fibreProb s μ uv.1 (t - i) =
          fibreProb s ν uv.2 i := fun i => by
        rw [← Finset.mul_sum]
        have hbi : ∑ t : Fin 3, fibreProb s μ uv.1 (t - i) = ∑ t : Fin 3, fibreProb s μ uv.1 t :=
          Fintype.sum_equiv (Equiv.subRight i) _ _ (fun _ => rfl)
        rw [hbi, fibreProb_sum_eq_one s uv.1, mul_one]
      rw [Finset.sum_congr rfl fun i _ => hin i, fibreProb_sum_eq_one s uv.2]
    rw [hcomp_eq, topTritGain_liftOnFibre s (uv.1 + uv.2) hc_nn hc_sum]
    have hsh_ent : finEntropy (shiftFin3 c (convFin3 (fibreProb s μ uv.1) (fibreProb s ν uv.2))) =
        finEntropy (convFin3 (fibreProb s μ uv.1) (fibreProb s ν uv.2)) :=
      finEntropy_comp_equiv (Equiv.subRight c) _
    rw [hsh_ent]
    exact fin3_conv_pair_cap_gain _ _ (fibreProb_nonneg s hμ_nn uv.1) (fibreProb_sum_eq_one s uv.1)
      (fibreProb_nonneg s hν_nn uv.2) (fibreProb_sum_eq_one s uv.2)
  have hsum_lower : topTritGain s μ +
      (1 / 8 : ℝ) * pairCap3 (s + 1) s le_rfl ν * topTritDeficit s μ ≤
      topTritGain s (conv3 (s + 1) μ ν) := by
    have hpair_scale : ∀ v : ZMod (3 ^ s),
        mν v * pairCap3Coset (fibreProb s ν v 0) (fibreProb s ν v 1) (fibreProb s ν v 2) =
          pairCap3Coset (ν (tritLift3 s v 0)) (ν (tritLift3 s v 1)) (ν (tritLift3 s v 2)) := by
      intro v
      by_cases hm0 : mν v = 0
      · have hzero : ∀ t : Fin 3, ν (tritLift3 s v t) = 0 := fun t => by
          have hm_eq := marginal3_succ_tritLift3 s ν v
          have hle : ν (tritLift3 s v t) ≤ mν v := by
            rw [show mν v = ∑ x : Fin 3, ν (tritLift3 s v x) by rw [Fin.sum_univ_three]; exact hm_eq]
            exact Finset.single_le_sum (fun x _ => hν_nn _) (Finset.mem_univ t)
          linarith [hν_nn (tritLift3 s v t)]
        rw [hm0, zero_mul, hzero 0, hzero 1, hzero 2]
        unfold pairCap3Coset; simp
      · have hm_pos : 0 < mν v := lt_of_le_of_ne (hmν_nn v) (Ne.symm hm0)
        have hfp : ∀ t : Fin 3, fibreProb s ν v t = ν (tritLift3 s v t) / mν v := fun t => by
          unfold fibreProb; dsimp only; split_ifs with h <;> [exact absurd h hm0; rfl]
        rw [hfp 0, hfp 1, hfp 2]
        unfold pairCap3Coset
        rw [mul_min_of_nonneg _ _ hm_pos.le]
        congr 1
        · field_simp [hm0]
        · rw [max_div_div_right hm_pos.le, max_div_div_right hm_pos.le]
          field_simp [hm0]
    have hpair_sum : pairCap3 (s + 1) s le_rfl ν =
        ∑ v : ZMod (3 ^ s), mν v *
          pairCap3Coset (fibreProb s ν v 0) (fibreProb s ν v 1) (fibreProb s ν v 2) := by
      rw [Finset.sum_congr rfl fun v _ => hpair_scale v]
      unfold pairCap3
      have hm_id : marginal3 (s + 1) (s + 1) le_rfl ν = ν := by
        ext w; unfold marginal3; simp
      rw [hm_id]
    have hprod_alg : ∑ uv : ZMod (3 ^ s) × ZMod (3 ^ s), wt uv *
        (finEntropy (fibreProb s μ uv.1) +
          (1 / 8 : ℝ) * pairCap3Coset (fibreProb s ν uv.2 0) (fibreProb s ν uv.2 1) (fibreProb s ν uv.2 2) *
            (Real.log 3 - finEntropy (fibreProb s μ uv.1))) =
        topTritGain s μ + (1 / 8 : ℝ) * pairCap3 (s + 1) s le_rfl ν * topTritDeficit s μ := by
      rw [Fintype.sum_prod_type]
      have hterm : ∀ u v : ZMod (3 ^ s),
          wt (u, v) * (finEntropy (fibreProb s μ u) +
            (1 / 8 : ℝ) * pairCap3Coset (fibreProb s ν v 0) (fibreProb s ν v 1) (fibreProb s ν v 2) *
              (Real.log 3 - finEntropy (fibreProb s μ u))) =
          mν v * (mμ u * finEntropy (fibreProb s μ u)) +
            (1 / 8 : ℝ) * (mν v * pairCap3Coset (fibreProb s ν v 0) (fibreProb s ν v 1) (fibreProb s ν v 2)) *
              (mμ u * (Real.log 3 - finEntropy (fibreProb s μ u))) := fun u v => by
        dsimp [wt]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hpart1 : (∑ u : ZMod (3 ^ s), ∑ v : ZMod (3 ^ s),
          mν v * (mμ u * finEntropy (fibreProb s μ u))) = topTritGain s μ := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, hmν_sum, one_mul]
        exact (topTritGain_eq_weighted_fibre_entropy s hμ_nn).symm
      have hpart2 : (∑ u : ZMod (3 ^ s), ∑ v : ZMod (3 ^ s),
          1 / 8 * (mν v * pairCap3Coset (fibreProb s ν v 0) (fibreProb s ν v 1) (fibreProb s ν v 2)) *
            (mμ u * (Real.log 3 - finEntropy (fibreProb s μ u)))) =
          1 / 8 * pairCap3 (s + 1) s le_rfl ν * topTritDeficit s μ := by
        have hfact : ∀ u v : ZMod (3 ^ s),
            1 / 8 * (mν v * pairCap3Coset (fibreProb s ν v 0) (fibreProb s ν v 1) (fibreProb s ν v 2)) *
              (mμ u * (Real.log 3 - finEntropy (fibreProb s μ u))) =
            (mμ u * (Real.log 3 - finEntropy (fibreProb s μ u))) *
              (1 / 8 * (mν v * pairCap3Coset (fibreProb s ν v 0) (fibreProb s ν v 1) (fibreProb s ν v 2))) :=
          fun u v => by ring
        simp_rw [hfact, ← Finset.mul_sum, ← Finset.sum_mul]
        have hdef_sum : ∑ u : ZMod (3 ^ s), mμ u * (Real.log 3 - finEntropy (fibreProb s μ u)) =
            topTritDeficit s μ := by
          have hx : ∀ u, mμ u * (Real.log 3 - finEntropy (fibreProb s μ u)) =
              mμ u * Real.log 3 - mμ u * finEntropy (fibreProb s μ u) := fun u => by ring
          simp_rw [hx, Finset.sum_sub_distrib]
          rw [← Finset.sum_mul, hmμ_sum, one_mul,
            show (∑ u : ZMod (3 ^ s), mμ u * finEntropy (fibreProb s μ u)) = topTritGain s μ from
              (topTritGain_eq_weighted_fibre_entropy s hμ_nn).symm]
          rfl
        rw [hdef_sum, ← hpair_sum]
        ring
      rw [hpart1, hpart2]
    have hsum_le : ∑ uv : ZMod (3 ^ s) × ZMod (3 ^ s), wt uv *
        (finEntropy (fibreProb s μ uv.1) +
          (1 / 8 : ℝ) * pairCap3Coset (fibreProb s ν uv.2 0) (fibreProb s ν uv.2 1) (fibreProb s ν uv.2 2) *
            (Real.log 3 - finEntropy (fibreProb s μ uv.1))) ≤
        ∑ uv : ZMod (3 ^ s) × ZMod (3 ^ s), wt uv * topTritGain s (compDist uv) :=
      Finset.sum_le_sum fun uv _ => mul_le_mul_of_nonneg_left (hfib_gain uv) (hwt_nn uv)
    exact (hprod_alg ▸ hsum_le).trans hconc
  unfold topTritDeficit at hsum_lower ⊢
  linarith

end
end PostTaoBridge.ProjectiveTopTritPairGainBase

/- APAF Bioinformatics | ProjectiveTopTritPairGainBase.lean | Approved | 2026-12-13 -/
