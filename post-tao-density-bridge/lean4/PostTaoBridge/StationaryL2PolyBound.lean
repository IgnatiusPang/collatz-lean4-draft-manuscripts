/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib
import PostTaoBridge.StationaryLpBucketBound

/-!
# Track A5 (Module 1): Unconditional Critical Stationary `L^2` Polynomial Bound

Proves unconditionally (zero Fourier assumptions required) that the normalised stationary
Syracuse measure `3^s * π_s` satisfies a polynomial `L^2` growth bound
`(1 / 3^s) ∑_{w : ZMod (3^s)} (3^s * π_s(w))^2 ≤ 22 * (s + 1)^5` for all `s ≥ 1`,
resolving the critical `q = 2` endpoint where `syracuseLpPhi 2 = 1` without `1 / (1 - Φ(q))` blowup.
-/

namespace PostTaoBridge.StationaryL2PolyBound

open scoped BigOperators Classical
open Real
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.SubcriticalLpGreenTauberianBridge
open PostTaoBridge.StationaryLpBucketBound

noncomputable section

private lemma exactPrefixGood_tail_le_l2 (s d : ℕ) (hs : 1 ≤ s) (hd : 1 ≤ d) :
    geomRealTupleExpect s (fun l => if ¬ ExactPrefixGood (d - 1) l then (1 : ℝ) else 0) ≤
      (s : ℝ) * (2 : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) := by
  have hsum := exactPrefixGood_tail_le_phi_sum (q := 2) (by norm_num) s d hs hd
  have hphi2 : syracuseLpPhi 2 = 1 := by unfold syracuseLpPhi; norm_num
  have hico : ∑ _r ∈ Finset.Icc 1 s, (syracuseLpPhi 2) ^ _r = (s : ℝ) := by
    simp [hphi2, Nat.card_Icc]
  have hexp : -(2 - 1 : ℝ) * ((d - 1 : ℕ) : ℝ) = -((d - 1 : ℕ) : ℝ) := by ring
  rwa [hico, hexp] at hsum

private lemma stationary_l2_add_sq_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- **Principal Declaration (`stationary_l2_poly_bound`):**
    Unconditionally (zero Fourier assumptions), the normalised stationary Syracuse measure
    satisfies `(1 / 3^s) * ∑ w : ZMod (3^s), (3^s * π_s(w))^2 ≤ 22 * (s + 1)^5` for all `s ≥ 1`. -/
theorem stationary_l2_poly_bound :
    ∃ C_2 : ℝ, 0 < C_2 ∧ ∀ s : ℕ, 1 ≤ s →
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) ^ 2 ≤
        C_2 * ((s + 1 : ℕ) : ℝ) ^ 5 := by
  refine ⟨22, by norm_num, fun s hs => ?_⟩
  have := neZero_three_pow s
  let g_core : ℕ → ZMod (3 ^ s) → ℝ := fun d w =>
    (3 : ℝ) ^ s * geomRealTupleExpect s (fun l =>
      if IsExactBucket d l ∧ l.sum ≤ 5 * s ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0)
  let g_tail : ZMod (3 ^ s) → ℝ := fun w =>
    (3 : ℝ) ^ s * geomRealTupleExpect s (fun l =>
      if 5 * s < l.sum ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0)
  have hgc_nn : ∀ d w, 0 ≤ g_core d w := fun d w => by
    dsimp [g_core]
    exact mul_nonneg (by positivity) (geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
  have hgt_nn : ∀ w, 0 ≤ g_tail w := fun w => by
    dsimp [g_tail]
    exact mul_nonneg (by positivity) (geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
  have hdecomp : ∀ w : ZMod (3 ^ s),
      (3 : ℝ) ^ s * stationarySyracuseMeasure s w =
        (∑ d ∈ Finset.range (s + 1), g_core d w) + g_tail w := by
    intro w
    rw [stLp_stationary_eq_geomReal s hs w]
    have hsplit : geomRealTupleExpect s (fun l => if syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
        (∑ d ∈ Finset.range (s + 1), geomRealTupleExpect s (fun l =>
          if IsExactBucket d l ∧ l.sum ≤ 5 * s ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0)) +
          geomRealTupleExpect s (fun l =>
            if 5 * s < l.sum ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) := by
      rw [← geomRealTupleExpect_finset_sum_of_bd (Finset.range (s + 1)) s 1 (by norm_num) _
          (fun _ _ _ _ _ => by split_ifs <;> norm_num),
        ← geomRealTupleExpect_add_of_bd s (s + 1 : ℝ) (by positivity) _ _
          (fun _ _ _ => ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num,
            (Finset.sum_le_sum fun _ _ => (by split_ifs <;> norm_num : _ ≤ (1 : ℝ))).trans (by simp)⟩)
          (fun _ _ _ => ⟨by split_ifs <;> norm_num, by
            split_ifs
            · exact_mod_cast Nat.le_add_left 1 s
            · exact by positivity⟩)]
      refine geomRealTupleExpect_congr_len s _ _ fun l hlen hpos => ?_
      by_cases hw : syracIterOffset (halfMod3Pow s) l = w
      · by_cases h5 : l.sum ≤ 5 * s
        · have hpg_s : ExactPrefixGood s l := exactPrefixGood_of_ge_len le_rfl hlen hpos
          obtain ⟨d₀, hd₀_mem, hbk₀⟩ := exists_isExactBucket_le hpg_s
          have hsum_d : (∑ d ∈ Finset.range (s + 1),
              if IsExactBucket d l ∧ l.sum ≤ 5 * s ∧ syracIterOffset (halfMod3Pow s) l = w
              then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single d₀
              (fun d _ hne => ite_eq_right_iff.mpr fun h => absurd (isExactBucket_unique h.1 hbk₀) hne)
              (fun h => absurd hd₀_mem h)]
            simp [hbk₀, h5, hw]
          have h5n : ¬ (5 * s < l.sum ∧ syracIterOffset (halfMod3Pow s) l = w) := by omega
          have hzero : (if 5 * s < l.sum ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h => absurd h h5n
          have hlhs : (if syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h => absurd hw h
          rw [hlhs, hsum_d, hzero, add_zero]
        · have h5n : 5 * s < l.sum := by omega
          simp [hw, h5, h5n]
      · simp [hw]
    rw [hsplit, mul_add, Finset.mul_sum]
  have hlinf_core : ∀ d ∈ Finset.range (s + 1), ∀ w : ZMod (3 ^ s),
      g_core d w ≤ (5 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ d := fun d _ w => by
    dsimp [g_core]
    have hexp_split : geomRealTupleExpect s (fun l =>
        if IsExactBucket d l ∧ l.sum ≤ 5 * s ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
        ∑ S ∈ Finset.Icc s (5 * s), geomRealTupleExpect s (fun l =>
          if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) := by
      rw [← geomRealTupleExpect_finset_sum_of_bd (Finset.Icc s (5 * s)) s 1 (by norm_num) _
        (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
      refine geomRealTupleExpect_congr_len s _ _ fun l hlen hpos => ?_
      by_cases hcond : IsExactBucket d l ∧ l.sum ≤ 5 * s ∧ syracIterOffset (halfMod3Pow s) l = w
      · have hls_ge : s ≤ l.sum := by
          have hlen_sum : ∀ l₀ : List ℕ, (∀ a ∈ l₀, 1 ≤ a) → l₀.length ≤ l₀.sum := by
            intro l₀; induction l₀ with
            | nil => intro _; simp
            | cons a t ih =>
              intro h
              have ha1 := h a (by simp)
              have ht := ih fun x hx => h x (by simp [hx])
              simp; omega
          rw [← hlen]; exact hlen_sum l hpos
        have hS_mem : l.sum ∈ Finset.Icc s (5 * s) := Finset.mem_Icc.mpr ⟨hls_ge, hcond.2.1⟩
        rw [Finset.sum_eq_single l.sum
          (fun _ _ hne => ite_eq_right_iff.mpr fun h => absurd h.2.1.symm hne)
          (fun h => absurd hS_mem h)]
        simp [hcond]
      · rw [Finset.sum_eq_zero fun S hS => ite_eq_right_iff.mpr fun h =>
          absurd ⟨h.1, by rw [h.2.1]; exact (Finset.mem_Icc.mp hS).2, h.2.2⟩ hcond]
        simp [hcond]
    rw [hexp_split, Finset.mul_sum]
    calc ∑ S ∈ Finset.Icc s (5 * s), (3 : ℝ) ^ s * geomRealTupleExpect s (fun l =>
          if IsExactBucket d l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0)
        ≤ ∑ _S ∈ Finset.Icc s (5 * s), ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d :=
          Finset.sum_le_sum fun S _ => stLp_bucket_density_le s d S w
      _ = (((Finset.Icc s (5 * s)).card : ℕ) : ℝ) * (((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 * ((s + 1 : ℕ) : ℝ)) * (((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.Icc s (5 * s)).card ≤ 5 * (s + 1) := by rw [Nat.card_Icc]; omega
          exact_mod_cast hcard
      _ = (5 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ d := by ring
  have hl1_core : ∀ d ∈ Finset.range (s + 1),
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_core d w ≤
        2 * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(d : ℝ)) := fun d _ => by
    have hsum_w : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_core d w ≤
        geomRealTupleExpect s (fun l => if IsExactBucket d l then (1 : ℝ) else 0) := by
      dsimp [g_core]
      rw [← Finset.mul_sum, ← geomRealTupleExpect_finset_sum_of_bd Finset.univ s 1 (by norm_num) _
        (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
      have hws : ∀ l : List ℕ, (∑ w : ZMod (3 ^ s),
          if IsExactBucket d l ∧ l.sum ≤ 5 * s ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
          if IsExactBucket d l ∧ l.sum ≤ 5 * s then (1 : ℝ) else 0 := fun l => by
        by_cases hls : IsExactBucket d l ∧ l.sum ≤ 5 * s
        · have heq : (∑ w : ZMod (3 ^ s),
              if IsExactBucket d l ∧ l.sum ≤ 5 * s ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
              ∑ w : ZMod (3 ^ s), if w = syracIterOffset (halfMod3Pow s) l then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun _ _ => by simp [hls, eq_comm]
          rw [heq, Finset.sum_ite_eq' Finset.univ]; simp [hls]
        · rw [Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hls]; simp [hls]
      simp_rw [hws]
      rw [← mul_assoc, show (1 / (3 : ℝ) ^ s) * (3 : ℝ) ^ s = 1 by
        field_simp [show (3 : ℝ) ^ s ≠ 0 by positivity], one_mul]
      exact geomRealTupleExpect_mono_of_bd s 1 (by norm_num) _ _
        (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
        (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
        (fun l _ _ => by by_cases hbk : IsExactBucket d l <;> simp [hbk]; split_ifs <;> norm_num)
    refine hsum_w.trans ?_
    by_cases hd0 : d = 0
    · subst hd0
      have hle1 : geomRealTupleExpect s (fun l => if IsExactBucket 0 l then (1 : ℝ) else 0) ≤ 1 :=
        geomRealTupleExpect_le_const s 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num
      have hs1_ge : (1 : ℝ) ≤ 2 * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((0 : ℕ) : ℝ)) := by
        simp; exact_mod_cast (by omega : 1 ≤ 2 * (s + 1))
      exact hle1.trans hs1_ge
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hbad_le : geomRealTupleExpect s (fun l => if IsExactBucket d l then (1 : ℝ) else 0) ≤
          geomRealTupleExpect s (fun l => if ¬ ExactPrefixGood (d - 1) l then (1 : ℝ) else 0) :=
        geomRealTupleExpect_mono_of_bd s 1 (by norm_num) _ _
          (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
          (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
          (fun l _ _ => by
            by_cases hbk : IsExactBucket d l
            · simp [hbk, hbk.2.resolve_left hd0]
            · split_ifs <;> norm_num)
      have htail := hbad_le.trans (exactPrefixGood_tail_le_l2 s d hs hd1)
      have hexp : (2 : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) = 2 * (2 : ℝ) ^ (-(d : ℝ)) := by
        rw [Nat.cast_sub hd1, Nat.cast_one, show -((d : ℝ) - 1) = 1 + -(d : ℝ) by ring,
          Real.rpow_add (by norm_num), Real.rpow_one]
      rw [hexp] at htail
      have hs_le : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ s
      calc geomRealTupleExpect s (fun l => if IsExactBucket d l then (1 : ℝ) else 0)
          ≤ (s : ℝ) * (2 * (2 : ℝ) ^ (-(d : ℝ))) := htail
        _ = 2 * (s : ℝ) * (2 : ℝ) ^ (-(d : ℝ)) := by ring
        _ ≤ 2 * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(d : ℝ)) := by gcongr
  have hl2_core : ∀ d ∈ Finset.range (s + 1),
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_core d w) ^ 2 ≤
        10 * ((s + 1 : ℕ) : ℝ) ^ 3 := fun d hd => by
    let M_d : ℝ := 5 * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ d
    have hpt : ∑ w : ZMod (3 ^ s), (g_core d w) ^ 2 ≤ M_d * ∑ w : ZMod (3 ^ s), g_core d w := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w _ => ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right (hlinf_core d hd w) (hgc_nn d w)
    have h2id : (2 : ℝ) ^ d * (2 : ℝ) ^ (-(d : ℝ)) = 1 := by
      rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    calc (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_core d w) ^ 2
        ≤ (1 / (3 : ℝ) ^ s) * (M_d * ∑ w : ZMod (3 ^ s), g_core d w) :=
          mul_le_mul_of_nonneg_left hpt (by positivity)
      _ = M_d * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_core d w) := by ring
      _ ≤ M_d * (2 * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(d : ℝ))) :=
          mul_le_mul_of_nonneg_left (hl1_core d hd) (by positivity)
      _ = 10 * ((s + 1 : ℕ) : ℝ) ^ 3 * ((2 : ℝ) ^ d * (2 : ℝ) ^ (-(d : ℝ))) := by
          dsimp [M_d]; ring
      _ = 10 * ((s + 1 : ℕ) : ℝ) ^ 3 := by rw [h2id, mul_one]
  have hcore_tot : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
      (∑ d ∈ Finset.range (s + 1), g_core d w) ^ 2 ≤ 10 * ((s + 1 : ℕ) : ℝ) ^ 5 := by
    have hcs : ∀ w : ZMod (3 ^ s),
        (∑ d ∈ Finset.range (s + 1), g_core d w) ^ 2 ≤
          ((s + 1 : ℕ) : ℝ) * ∑ d ∈ Finset.range (s + 1), (g_core d w) ^ 2 := fun w => by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (s + 1))
        (fun _ => (1 : ℝ)) (fun d => g_core d w)
      simpa using h1
    calc (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (∑ d ∈ Finset.range (s + 1), g_core d w) ^ 2
        ≤ (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
            ((s + 1 : ℕ) : ℝ) * ∑ d ∈ Finset.range (s + 1), (g_core d w) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hcs w) (by positivity)
      _ = ((s + 1 : ℕ) : ℝ) * ∑ d ∈ Finset.range (s + 1),
            ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_core d w) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]
          ring_nf
      _ ≤ ((s + 1 : ℕ) : ℝ) * ∑ _d ∈ Finset.range (s + 1), (10 * ((s + 1 : ℕ) : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hl2_core) (by positivity)
      _ = 10 * ((s + 1 : ℕ) : ℝ) ^ 5 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hl1_tail : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_tail w ≤ (32 / 81 : ℝ) ^ s := by
    dsimp [g_tail]
    rw [← Finset.mul_sum, ← geomRealTupleExpect_finset_sum_of_bd Finset.univ s 1 (by norm_num) _
      (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
    have hsum_eq : (fun l => ∑ w : ZMod (3 ^ s),
        if 5 * s < l.sum ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
        fun l => if 5 * s < l.sum then (1 : ℝ) else 0 := funext fun l => by
      by_cases h5 : 5 * s < l.sum
      · have heq : (∑ w : ZMod (3 ^ s),
            if 5 * s < l.sum ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
            ∑ w : ZMod (3 ^ s), if w = syracIterOffset (halfMod3Pow s) l then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun _ _ => by simp [h5, eq_comm]
        rw [heq, Finset.sum_ite_eq' Finset.univ]; simp [h5]
      · rw [Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd h.1 h5]; simp [h5]
    rw [hsum_eq, ← mul_assoc, show (1 / (3 : ℝ) ^ s) * (3 : ℝ) ^ s = 1 by
      field_simp [show (3 : ℝ) ^ s ≠ 0 by positivity], one_mul]
    exact geomRealTupleExpect_sum_gt_five_s_le s
  have htail_tot : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_tail w) ^ 2 ≤ ((s + 1 : ℕ) : ℝ) ^ 5 := by
    have hlinf_tail : ∀ w : ZMod (3 ^ s), g_tail w ≤ (32 / 27 : ℝ) ^ s := fun w => by
      have hsum_bd : ∑ u : ZMod (3 ^ s), g_tail u ≤ (3 : ℝ) ^ s * (32 / 81 : ℝ) ^ s := by
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
        have := mul_le_mul_of_nonneg_left hl1_tail h3pos.le
        rwa [← mul_assoc, show (3 : ℝ) ^ s * (1 / (3 : ℝ) ^ s) = 1 by field_simp [h3pos.ne'], one_mul] at this
      calc g_tail w ≤ ∑ u : ZMod (3 ^ s), g_tail u := Finset.single_le_sum (fun u _ => hgt_nn u) (Finset.mem_univ w)
        _ ≤ (3 : ℝ) ^ s * (32 / 81 : ℝ) ^ s := hsum_bd
        _ = (32 / 27 : ℝ) ^ s := by rw [← mul_pow]; ring_nf
    have hpt_bd : ∑ w : ZMod (3 ^ s), (g_tail w) ^ 2 ≤ (32 / 27 : ℝ) ^ s * ∑ w : ZMod (3 ^ s), g_tail w := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w _ => ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right (hlinf_tail w) (hgt_nn w)
    have hpow1 : (32 / 27 : ℝ) ^ s * (32 / 81 : ℝ) ^ s ≤ 1 := by
      rw [← mul_pow]
      exact (pow_le_one₀ (by positivity) (by norm_num)).trans le_rfl
    have htail_1 : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_tail w) ^ 2 ≤ 1 := calc
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_tail w) ^ 2
          ≤ (1 / (3 : ℝ) ^ s) * ((32 / 27 : ℝ) ^ s * ∑ w : ZMod (3 ^ s), g_tail w) :=
            mul_le_mul_of_nonneg_left hpt_bd (by positivity)
      _ = (32 / 27 : ℝ) ^ s * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g_tail w) := by ring
      _ ≤ (32 / 27 : ℝ) ^ s * (32 / 81 : ℝ) ^ s := mul_le_mul_of_nonneg_left hl1_tail (by positivity)
      _ ≤ 1 := hpow1
    have hs1_5 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast Nat.succ_pos s)
    exact htail_1.trans hs1_5
  calc (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) ^ 2
      ≤ (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          (2 * (∑ d ∈ Finset.range (s + 1), g_core d w) ^ 2 + 2 * (g_tail w) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
        rw [hdecomp w]; exact stationary_l2_add_sq_le _ _
    _ = 2 * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (∑ d ∈ Finset.range (s + 1), g_core d w) ^ 2) +
          2 * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g_tail w) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ 2 * (10 * ((s + 1 : ℕ) : ℝ) ^ 5) + 2 * ((s + 1 : ℕ) : ℝ) ^ 5 :=
        add_le_add (mul_le_mul_of_nonneg_left hcore_tot (by norm_num))
          (mul_le_mul_of_nonneg_left htail_tot (by norm_num))
    _ = 22 * ((s + 1 : ℕ) : ℝ) ^ 5 := by ring

end
end PostTaoBridge.StationaryL2PolyBound

/- APAF Bioinformatics | StationaryL2PolyBound.lean | Approved | 2026-12-10 -/
