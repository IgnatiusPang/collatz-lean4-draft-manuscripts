/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PostTaoBridge.OddCWienerHopfP3Renewal

/-!
# All Odd `p ≥ 5` Record-Epoch Renewal Laws (`PT #319` Part 4)

Builds on `OddCWienerHopfP3Renewal`:

1. **All odd `p ≥ 5` conditioned downward record tail** `p_ge5_desc_record_geom_tail_and_shell_bound`
   and **unconditional shell union bound** `uDownP p ^ m + (p / 2)^(-θ) * α^θ` (plus exact
   infinite-model geometric mean `uDownP p / (1 - uDownP p)`).
2. **All odd `p ≥ 5` pointwise and `Geom_1(1/2)`-capped linear ascending renewal lower bound**
   `p_ge5_asc_record_linear_renewal_lower`:
   `((log_2 p - 2) / log_2(p / 2)) * K ≤ (ascRecMeanTrunc p D K 1).1`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCWienerHopfPge5Renewal

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCLundbergRuinSharpness
open PostTaoBridge.OddCTwoBarrierOvershootBase
open PostTaoBridge.OddCTwoBarrierRuinAndWald
open PostTaoBridge.OddCTwoBarrierRuinWaldAndOccupationCore
open PostTaoBridge.OddCWienerHopfBase
open PostTaoBridge.OddCWienerHopfCramerSharpening
open PostTaoBridge.OddCWienerHopfDownwardSharpening
open PostTaoBridge.OddCWienerHopfP3Renewal

/-! ## 1. All Odd `p ≥ 5` Conditioned Downward Record Tail -/

/-- Joint barrier for odd `p ≥ 5` strict descending records: `uDownP p` at `lam = 1`, `GDownP` below. -/
noncomputable def GdownRec (p : ℕ) (lam : ℝ) : ℝ :=
  if lam = 1 then uDownP p else GDownP p lam

/-- Conditioned finite-shell geometric tail for strict descending records (all odd `p ≥ 5`),
unconditional shell union bound, and exact infinite-model geometric mean. -/
theorem p_ge5_desc_record_geom_tail_and_shell_bound {p c : ℕ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) :
    (∀ (K R x0 a m : ℕ) (lam β : ℝ),
      x0 % 2 = 1 → a % 2 = 1 → 1 ≤ m → 0 < β → β ≤ lam → lam ≤ 1 → (p : ℝ) ^ K ≤ β * (2 : ℝ) ^ R →
      (((Finset.range (2 ^ R)).filter
        (fun j => m ≤ descRecFrom p c (x0 + 2 * a * j) lam K ∧
          ∀ t ≤ K, β * (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t ≤ (p : ℝ) ^ t)).card : ℝ) ≤
        (2 : ℝ) ^ R * GdownRec p lam * uDownP p ^ (m - 1)) ∧
    (∀ (M K m : ℕ) (α : ℝ), 1 ≤ M → 1 ≤ m → 0 < α → α < 1 →
      (p : ℝ) ^ K ≤ α * (2 : ℝ) ^ (M - 1) →
      (((dyadicOddShell M).filter (fun x => m ≤ numDescRec p c x K ∧
          ∀ t ≤ K, α * (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ uDownP p ^ m ∧
      (((dyadicOddShell M).filter (fun x => m ≤ numDescRec p c x K)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤
        uDownP p ^ m + ((p : ℝ) / 2) ^ (-(thetaMinusP p)) * α ^ (thetaMinusP p)) ∧
    ((∑' m : ℕ, uDownP p ^ (m + 1)) = uDownP p / (1 - uDownP p) ∧
      ∀ K : ℕ, ∑ m ∈ Finset.Icc 1 K, uDownP p ^ m ≤ uDownP p / (1 - uDownP p)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hu_pos : 0 < uDownP p :=
    lt_trans (by positivity) (uDownP_sum_id_and_strict_bounds hp hp5).2.1
  have hu_lt1 : uDownP p < 1 :=
    lt_trans (uDownP_sum_id_and_strict_bounds hp hp5).2.2.1
      (uDownP_sum_id_and_strict_bounds hp hp5).2.2.2
  have hjoint : ∀ (K R x0 a m : ℕ) (lam β : ℝ),
      x0 % 2 = 1 → a % 2 = 1 → 1 ≤ m → 0 < β → β ≤ lam → lam ≤ 1 → (p : ℝ) ^ K ≤ β * (2 : ℝ) ^ R →
      (((Finset.range (2 ^ R)).filter
        (fun j => m ≤ descRecFrom p c (x0 + 2 * a * j) lam K ∧
          ∀ t ≤ K, β * (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t ≤ (p : ℝ) ^ t)).card : ℝ) ≤
        (2 : ℝ) ^ R * GdownRec p lam * uDownP p ^ (m - 1) := by
    intro K
    induction K with
    | zero =>
        intro R _ _ m lam β _ _ hm1 _ _ _ _
        rw [Finset.filter_eq_empty_iff.mpr fun j _ ⟨h, _⟩ => by simp [descRecFrom] at h; omega]
        simp only [Finset.card_empty, Nat.cast_zero]
        have hG0 : 0 ≤ GdownRec p lam := by
          unfold GdownRec GDownP; split_ifs; exact hu_pos.le; norm_num
          exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
        positivity
    | succ K ih =>
        intro R x0 a m lam β hx0 ha hm1 hβ0 hβlam hlam1 hcond
        set S := (Finset.range (2 ^ R)).filter
          (fun j => m ≤ descRecFrom p c (x0 + 2 * a * j) lam (K + 1) ∧
            ∀ t ≤ K + 1, β * (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t ≤ (p : ℝ) ^ t)
        have hpart : S ⊆ (Finset.Icc 1 R).biUnion
            (fun v => S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)) := by
          intro j hj
          have hodd : (x0 + 2 * a * j) % 2 = 1 := by
            rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0]
          have hv1 := (syrOddStepP_spec hp hc hodd).1
          have hvR : padicValNat 2 (p * (x0 + 2 * a * j) + c) ≤ R := by
            by_contra hgt
            have hfl := (Finset.mem_filter.mp hj).2.2 1 (by omega)
            simp only [syrValSumP, add_zero, pow_one] at hfl
            have h2gt : (2 : ℝ) ^ (R + 1) ≤ (2 : ℝ) ^ padicValNat 2 (p * (x0 + 2 * a * j) + c) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hp_le : (p : ℝ) ≤ (p : ℝ) ^ (K + 1) := by
              simpa only [pow_one] using pow_le_pow_right₀
                (by exact_mod_cast (by omega : 1 ≤ p) : (1 : ℝ) ≤ p) (Nat.succ_le_succ (Nat.zero_le K))
            rw [pow_succ'] at h2gt; nlinarith
          exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_Icc.mpr ⟨hv1, hvR⟩, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
        obtain ⟨hfib, _⟩ := two_adic_step_partition (p := p) (c := c) (x0 := x0) (a := a)
          (R := R) hp hc hx0 ha
        have hfib_bd : ∀ v ∈ Finset.Icc 1 R,
            ((S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
              (2 : ℝ) ^ R * uDownP p ^ (m - 1) *
                ((1 / (2 : ℝ) ^ v) *
                  if 1 < lam * (2 : ℝ) ^ v / (p : ℝ) then 1
                  else GDownP p (lam * (2 : ℝ) ^ v / (p : ℝ))) := fun v hv => by
          obtain ⟨hv1, hvR⟩ := Finset.mem_Icc.mp hv
          obtain ⟨yv, hyv_odd, f, hf_map, hf_surj⟩ := hfib v hv
          set lam' : ℝ := lam * (2 : ℝ) ^ v / (p : ℝ)
          set β' : ℝ := β * (2 : ℝ) ^ v / (p : ℝ)
          have h2R : (2 : ℝ) ^ (R - v) = (2 : ℝ) ^ R * (1 / (2 : ℝ) ^ v) := by
            have hmul : (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) = (2 : ℝ) ^ R := by
              rw [← pow_add, Nat.add_sub_of_le hvR]
            field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]; linarith
          by_cases hβ'_gt1 : 1 < β'
          · have hemp : S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v) = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun j hj hvj => by
                have hfl := (Finset.mem_filter.mp hj).2.2 1 (by omega)
                simp only [syrValSumP, hvj, add_zero, pow_one] at hfl
                have := (one_lt_div hp_pos).mp hβ'_gt1; linarith
            rw [hemp]; simp only [Finset.card_empty, Nat.cast_zero]
            have hlam'_nn : 0 ≤ lam' := div_nonneg (mul_nonneg (le_trans hβ0.le hβlam) (by positivity)) hp_pos.le
            have hG_nn : 0 ≤ GDownP p lam' := by
              unfold GDownP; split_ifs; norm_num
              exact mul_nonneg (by positivity) (Real.rpow_nonneg hlam'_nn _)
            split_ifs
            · exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hu_pos.le _)) (by positivity)
            · exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hu_pos.le _))
                (mul_nonneg (by positivity) hG_nn)
          · push Not at hβ'_gt1
            have hcond' : (p : ℝ) ^ K ≤ β' * (2 : ℝ) ^ (R - v) := by
              have hmul : (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) = (2 : ℝ) ^ R := by
                rw [← pow_add, Nat.add_sub_of_le hvR]
              dsimp [β']; rw [div_mul_eq_mul_div, mul_assoc, hmul, le_div_iff₀ hp_pos]
              rw [pow_succ'] at hcond; linarith
            have hfl_shift : ∀ j q : ℕ, padicValNat 2 (p * (x0 + 2 * a * j) + c) = v →
                syrOddStepP p c (x0 + 2 * a * j) = yv + 2 * (p * a) * q →
                (∀ t ≤ K + 1, β * (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t ≤ (p : ℝ) ^ t) →
                ∀ t' ≤ K, β' * (2 : ℝ) ^ syrValSumP p c (yv + 2 * (p * a) * q) t' ≤ (p : ℝ) ^ t' :=
              fun j q hvj hstep hfl t' ht' => by
                have h1 := hfl (t' + 1) (by omega)
                simp only [syrValSumP, hvj, hstep, pow_add, pow_succ'] at h1
                dsimp [β']; rw [div_mul_eq_mul_div, div_le_iff₀ hp_pos]; linarith
            have hβ'_le_lam' : β' ≤ lam' := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hβlam (by positivity)) hp_pos.le
            by_cases hrec : 1 < lam'
            · simp only [hrec, ↓reduceIte, mul_one]
              by_cases hm_eq1 : m = 1
              · subst hm_eq1; simp only [Nat.sub_self, pow_zero, mul_one]
                have hsub_f : S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v) ⊆
                    (Finset.range (2 ^ (R - v))).image f := fun j hj => by
                  obtain ⟨hjS, hvj⟩ := Finset.mem_filter.mp hj
                  obtain ⟨q, hq, hfq⟩ := hf_surj j (Finset.mem_range.mp (Finset.mem_filter.mp hjS).1) hvj
                  exact Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hq, hfq⟩
                rw [← h2R]
                exact_mod_cast le_trans (Finset.card_le_card hsub_f)
                  (le_trans Finset.card_image_le (by simp))
              · have hsub_f : S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v) ⊆
                    ((Finset.range (2 ^ (R - v))).filter
                      (fun q => m - 1 ≤ descRecFrom p c (yv + 2 * (p * a) * q) 1 K ∧
                        ∀ t' ≤ K, β' * (2 : ℝ) ^ syrValSumP p c (yv + 2 * (p * a) * q) t' ≤ (p : ℝ) ^ t')).image f := by
                  intro j hj
                  obtain ⟨hjS, hvj⟩ := Finset.mem_filter.mp hj
                  obtain ⟨hjR, hmj, hfl⟩ := Finset.mem_filter.mp hjS
                  obtain ⟨q, hq, hfq⟩ := hf_surj j (Finset.mem_range.mp hjR) hvj
                  have hstep := (hf_map q hq).2.2; rw [hfq] at hstep
                  refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,
                    ?_, hfl_shift j q hvj hstep hfl⟩, hfq⟩
                  simp only [descRecFrom, hvj, hstep] at hmj
                  simp only [show 1 < lam * (2 : ℝ) ^ v / (p : ℝ) from hrec, ↓reduceIte] at hmj; omega
                have hcard_r : ((S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
                    (((Finset.range (2 ^ (R - v))).filter
                      (fun q => m - 1 ≤ descRecFrom p c (yv + 2 * (p * a) * q) 1 K ∧
                        ∀ t' ≤ K, β' * (2 : ℝ) ^ syrValSumP p c (yv + 2 * (p * a) * q) t' ≤ (p : ℝ) ^ t')).card : ℝ) :=
                  Nat.cast_le.mpr (le_trans (Finset.card_le_card hsub_f) Finset.card_image_le)
                have hih := ih (R - v) yv (p * a) (m - 1) 1 β' hyv_odd (by rw [Nat.mul_mod, hp, ha])
                  (by omega) (by positivity) hβ'_gt1 le_rfl hcond'
                have hG1 : GdownRec p 1 = uDownP p := by unfold GdownRec; simp
                have hpow_m : uDownP p * uDownP p ^ (m - 1 - 1) = uDownP p ^ (m - 1) := by
                  conv_rhs => rw [show m - 1 = (m - 1 - 1) + 1 by omega, pow_succ']
                rw [hG1, mul_assoc, hpow_m, h2R] at hih
                linarith
            · push Not at hrec; simp only [not_lt.mpr hrec, ↓reduceIte]
              have hsub_f : S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v) ⊆
                  ((Finset.range (2 ^ (R - v))).filter
                    (fun q => m ≤ descRecFrom p c (yv + 2 * (p * a) * q) lam' K ∧
                      ∀ t' ≤ K, β' * (2 : ℝ) ^ syrValSumP p c (yv + 2 * (p * a) * q) t' ≤ (p : ℝ) ^ t')).image f := by
                intro j hj
                obtain ⟨hjS, hvj⟩ := Finset.mem_filter.mp hj
                obtain ⟨hjR, hmj, hfl⟩ := Finset.mem_filter.mp hjS
                obtain ⟨q, hq, hfq⟩ := hf_surj j (Finset.mem_range.mp hjR) hvj
                have hstep := (hf_map q hq).2.2; rw [hfq] at hstep
                refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,
                  ?_, hfl_shift j q hvj hstep hfl⟩, hfq⟩
                simp only [descRecFrom, hvj, hstep] at hmj
                simp only [show ¬ (1 < lam * (2 : ℝ) ^ v / (p : ℝ)) from not_lt.mpr hrec,
                  ↓reduceIte] at hmj; exact hmj
              have hcard_r : ((S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
                  (((Finset.range (2 ^ (R - v))).filter
                    (fun q => m ≤ descRecFrom p c (yv + 2 * (p * a) * q) lam' K ∧
                      ∀ t' ≤ K, β' * (2 : ℝ) ^ syrValSumP p c (yv + 2 * (p * a) * q) t' ≤ (p : ℝ) ^ t')).card : ℝ) :=
                Nat.cast_le.mpr (le_trans (Finset.card_le_card hsub_f) Finset.card_image_le)
              have hih := ih (R - v) yv (p * a) m lam' β' hyv_odd (by rw [Nat.mul_mod, hp, ha])
                hm1 (by positivity) hβ'_le_lam' hrec hcond'
              have hG_le : GdownRec p lam' ≤ GDownP p lam' := by
                unfold GdownRec GDownP
                split_ifs with h1' h2'
                · linarith
                · exact absurd (h1' ▸ le_rfl) h2'
                · exact le_rfl
                · exact le_rfl
              rw [h2R] at hih
              have h1 := mul_le_mul_of_nonneg_left hG_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ R * (1 / (2 : ℝ) ^ v))
              have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ uDownP p ^ (m - 1))
              linarith
        have hbi : (S.card : ℝ) ≤ ∑ v ∈ Finset.Icc 1 R,
            ((S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hpart) Finset.card_biUnion_le
        have hsum_bd := le_trans hbi (Finset.sum_le_sum hfib_bd)
        rw [← Finset.mul_sum] at hsum_bd
        have hsum_le_G : ∑ v ∈ Finset.Icc 1 R, (1 / (2 : ℝ) ^ v) *
            (if 1 < lam * (2 : ℝ) ^ v / (p : ℝ) then 1
              else GDownP p (lam * (2 : ℝ) ^ v / (p : ℝ))) ≤ GdownRec p lam := by
          have hex_m : ∃ v : ℕ, 1 ≤ v ∧ 1 ≤ lam * (2 : ℝ) ^ v / (p : ℝ) := by
            refine ⟨R + 1, by omega, (one_le_div hp_pos).mpr ?_⟩
            have hp_le : (p : ℝ) ≤ (p : ℝ) ^ (K + 1) := by
              simpa only [pow_one] using pow_le_pow_right₀
                (by exact_mod_cast (by omega : 1 ≤ p) : (1 : ℝ) ≤ p) (Nat.succ_le_succ (Nat.zero_le K))
            have h2 : (2 : ℝ) ^ (R + 1) = 2 * (2 : ℝ) ^ R := pow_succ' 2 R
            have hbl : β * (2 : ℝ) ^ R ≤ lam * (2 : ℝ) ^ R :=
              mul_le_mul_of_nonneg_right hβlam (by positivity)
            nlinarith
          set mc := Nat.find hex_m
          have ⟨hmc1, hmc_ge⟩ := Nat.find_spec hex_m
          have hmc_min : ∀ v : ℕ, 1 ≤ v → v < mc → lam * (2 : ℝ) ^ v / (p : ℝ) < 1 := fun v hv1 hvm => by
            by_contra hge; push Not at hge; exact Nat.find_min hex_m hvm ⟨hv1, hge⟩
          have hsplit : ∑ v ∈ Finset.Icc 1 R, (1 / (2 : ℝ) ^ v) *
              (if 1 < lam * (2 : ℝ) ^ v / (p : ℝ) then 1
                else GDownP p (lam * (2 : ℝ) ^ v / (p : ℝ))) ≤
              (∑ v ∈ Finset.Icc 1 (mc - 1), (1 / (2 : ℝ) ^ v) * GDownP p ((2 : ℝ) ^ v * lam / (p : ℝ))) +
              1 / (2 : ℝ) ^ (mc - 1) := by
            have hsub_u : Finset.Icc 1 R ⊆ Finset.Icc 1 (mc - 1) ∪ Finset.Icc mc (max R mc) := by
              intro v hv; simp only [Finset.mem_Icc, Finset.mem_union] at hv ⊢; omega
            have hle_u := Finset.sum_le_sum_of_subset_of_nonneg (f := fun v => (1 / (2 : ℝ) ^ v) *
              (if 1 < lam * (2 : ℝ) ^ v / (p : ℝ) then 1
                else GDownP p (lam * (2 : ℝ) ^ v / (p : ℝ)))) hsub_u fun v _ _ => by
              split_ifs
              · positivity
              · refine mul_nonneg (by positivity) ?_
                unfold GDownP; split_ifs; norm_num
                exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
                  (Real.rpow_nonneg (div_nonneg (mul_nonneg (le_trans hβ0.le hβlam) (by positivity))
                    (by positivity)) _)
            rw [Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 => by
              simp only [Finset.mem_Icc] at h1 h2; omega)] at hle_u
            have hl : ∑ v ∈ Finset.Icc 1 (mc - 1), (1 / (2 : ℝ) ^ v) *
                (if 1 < lam * (2 : ℝ) ^ v / (p : ℝ) then 1
                  else GDownP p (lam * (2 : ℝ) ^ v / (p : ℝ))) =
                ∑ v ∈ Finset.Icc 1 (mc - 1), (1 / (2 : ℝ) ^ v) * GDownP p ((2 : ℝ) ^ v * lam / (p : ℝ)) :=
              Finset.sum_congr rfl fun v hv => by
                have hlt := hmc_min v (Finset.mem_Icc.mp hv).1 (by have := (Finset.mem_Icc.mp hv).2; omega)
                simp only [not_lt.mpr hlt.le, ↓reduceIte]; rw [mul_comm lam]
            have hr : ∑ v ∈ Finset.Icc mc (max R mc), (1 / (2 : ℝ) ^ v) *
                (if 1 < lam * (2 : ℝ) ^ v / (p : ℝ) then 1
                  else GDownP p (lam * (2 : ℝ) ^ v / (p : ℝ))) ≤ 1 / (2 : ℝ) ^ (mc - 1) := by
              have hle1 : ∀ v ∈ Finset.Icc mc (max R mc),
                  (if 1 < lam * (2 : ℝ) ^ v / (p : ℝ) then (1 : ℝ)
                    else GDownP p (lam * (2 : ℝ) ^ v / (p : ℝ))) ≤ 1 := fun v _ => by
                split_ifs; exact le_rfl
                unfold GDownP; split_ifs with h1'; exact le_rfl
                have hp2 : (1 : ℝ) < (p : ℝ) / 2 := by
                  have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
                  linarith
                have hθ0 := (qDown_sign_of_root hp5).1
                have ha1 : ((p : ℝ) / 2) ^ (-(thetaMinusP p)) ≤ 1 := by
                  have := Real.rpow_le_rpow_of_exponent_le hp2.le (by linarith : -(thetaMinusP p) ≤ 0)
                  simpa only [Real.rpow_zero] using this
                have ha2 : (lam * (2 : ℝ) ^ v / (p : ℝ)) ^ (thetaMinusP p) ≤ 1 :=
                  Real.rpow_le_one
                    (div_nonneg (mul_nonneg (le_trans hβ0.le hβlam) (by positivity)) (by positivity))
                    (by linarith) hθ0.le
                exact le_trans (mul_le_mul_of_nonneg_left ha2 (by positivity))
                  (by linarith)
              calc _ ≤ ∑ v ∈ Finset.Icc mc (max R mc), (1 / (2 : ℝ) ^ v) * 1 :=
                    Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hle1 v hv) (by positivity)
                _ = ∑ v ∈ Finset.Icc ((mc - 1) + 1) (max R mc), 1 / (2 : ℝ) ^ v := by
                    simp only [mul_one]; rw [Nat.sub_add_cancel hmc1]
                _ = 1 / (2 : ℝ) ^ (mc - 1) - 1 / (2 : ℝ) ^ (max R mc) :=
                    geom_half_tail_sum (by omega)
                _ ≤ 1 / (2 : ℝ) ^ (mc - 1) := by linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (max R mc) by positivity]
            linarith
          by_cases hlam_eq1 : lam = 1
          · subst hlam_eq1; unfold GdownRec; simp only [↓reduceIte]
            have hmc_eq : mc = Nat.log 2 p + 1 := by
              have h2kp : 2 ^ Nat.log 2 p < p := by
                have hle : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
                have hne : 2 ^ Nat.log 2 p ≠ p := fun heq => by
                  have hge1 : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by omega)
                  have : p % 2 = 0 := by rw [← heq, show Nat.log 2 p = (Nat.log 2 p - 1) + 1 by omega,
                    pow_succ', Nat.mul_mod_right]
                  omega
                exact lt_of_le_of_ne hle hne
              have hle_mc : mc ≤ Nat.log 2 p + 1 := Nat.find_min' hex_m ⟨by omega, by
                rw [one_mul, one_le_div hp_pos]
                exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le⟩
              by_contra hne
              have hlt : mc ≤ Nat.log 2 p := by omega
              have hge_p : (p : ℝ) ≤ (2 : ℝ) ^ mc := by
                have := (one_le_div hp_pos).mp hmc_ge; linarith
              have hnat : 2 ^ mc < p := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hlt) h2kp
              have : (2 : ℝ) ^ mc < (p : ℝ) := by exact_mod_cast hnat
              linarith
            rw [hmc_eq, Nat.add_sub_cancel] at hsplit
            have hid := (uDownP_sum_id_and_strict_bounds hp hp5).1
            simp only [mul_one] at hsplit; linarith
          · have hlam_lt1 : lam < 1 := lt_of_le_of_ne hlam1 hlam_eq1
            unfold GdownRec; simp only [hlam_eq1, ↓reduceIte]
            have hres := (p_ge5_G_down_residual_identity hp5 (by linarith) hlam_lt1 hmc1
              (by simpa [mul_comm] using hmc_ge) (fun v hv1 hvm => by
                simpa [mul_comm] using hmc_min v hv1 hvm)).2
            linarith
        calc (S.card : ℝ) ≤ (2 : ℝ) ^ R * uDownP p ^ (m - 1) * GdownRec p lam :=
              le_trans hsum_bd (mul_le_mul_of_nonneg_left hsum_le_G (by positivity))
          _ = _ := by ring
  refine ⟨hjoint, fun M K m α hM hm1 hα0 hα1 hcond => ?_, ?_, fun K => geom_Icc_pow_le hu_pos.le hu_lt1 K⟩
  · have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM)
    have hcond_bd : (((dyadicOddShell M).filter (fun x => m ≤ numDescRec p c x K ∧
        ∀ t ≤ K, α * (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ uDownP p ^ m := by
      rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM]; push_cast
      rw [div_le_iff₀ (by positivity)]
      have hbd := hjoint K (M - 1) (2 ^ M + 1) 1 m 1 α
        (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) hm1 hα0 hα1.le le_rfl hcond
      have hG1 : GdownRec p 1 = uDownP p := by unfold GdownRec; simp
      rw [hG1] at hbd
      have hpow : uDownP p * uDownP p ^ (m - 1) = uDownP p ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have heq_f : ((Finset.range (2 ^ (M - 1))).filter
          (fun x => m ≤ numDescRec p c (2 ^ M + 1 + 2 * x) K ∧
            ∀ t ≤ K, α * (2 : ℝ) ^ syrValSumP p c (2 ^ M + 1 + 2 * x) t ≤ (p : ℝ) ^ t)).card =
          ((Finset.range (2 ^ (M - 1))).filter
          (fun j => m ≤ descRecFrom p c (2 ^ M + 1 + 2 * 1 * j) 1 K ∧
            ∀ t ≤ K, α * (2 : ℝ) ^ syrValSumP p c (2 ^ M + 1 + 2 * 1 * j) t ≤ (p : ℝ) ^ t)).card :=
        Finset.card_bij (fun j _ => j)
          (fun j hj => Finset.mem_filter.mpr (by simpa only [numDescRec, mul_one] using Finset.mem_filter.mp hj))
          (fun _ _ _ _ h => h)
          (fun j hj => ⟨j, Finset.mem_filter.mpr (by simpa only [numDescRec, mul_one] using Finset.mem_filter.mp hj), rfl⟩)
      rw [heq_f]
      calc _ ≤ (2 : ℝ) ^ (M - 1) * (uDownP p * uDownP p ^ (m - 1)) := by linarith
        _ = uDownP p ^ m * (2 : ℝ) ^ (M - 1) := by rw [hpow, mul_comm]
    refine ⟨hcond_bd, ?_⟩
    have hbad_sub : (dyadicOddShell M).filter (fun x => m ≤ numDescRec p c x K) ⊆
        (dyadicOddShell M).filter (fun x => m ≤ numDescRec p c x K ∧
          ∀ t ≤ K, α * (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t) ∪
        (dyadicOddShell M).filter (fun x => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
          (p : ℝ) ^ t ≤ α * (2 : ℝ) ^ syrValSumP p c x t) := fun x hx => by
      obtain ⟨hxS, hmx⟩ := Finset.mem_filter.mp hx
      by_cases hall : ∀ t ≤ K, α * (2 : ℝ) ^ syrValSumP p c x t ≤ (p : ℝ) ^ t
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, hmx, hall⟩)
      · push Not at hall; obtain ⟨t, htK, hlt⟩ := hall
        have ht1 : 1 ≤ t := by
          by_contra h0; have : t = 0 := by omega
          subst this; simp [syrValSumP] at hlt; linarith
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxS, t, ht1, htK, hlt.le⟩)
    have hbad_bd : (((dyadicOddShell M).filter (fun x => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
        (p : ℝ) ^ t ≤ α * (2 : ℝ) ^ syrValSumP p c x t)).card : ℝ) /
        ((dyadicOddShell M).card : ℝ) ≤ ((p : ℝ) / 2) ^ (-(thetaMinusP p)) * α ^ (thetaMinusP p) := by
      rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM]; push_cast
      rw [div_le_iff₀ (by positivity)]
      have hbd := p_ge5_downward_cramer_cylinder hp hp5 hc K (M - 1) (2 ^ M + 1) 1 α
        (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide) hα0 hα1 hcond
      unfold GDownP at hbd; simp only [not_le.mpr hα1, ↓reduceIte] at hbd; linarith
    have hun := Nat.cast_le (α := ℝ) |>.mpr (le_trans (Finset.card_le_card hbad_sub) (Finset.card_union_le _ _))
    rw [Nat.cast_add] at hun
    have hdiv := div_le_div_of_nonneg_right hun hS_pos.le
    rw [add_div] at hdiv; linarith
  · have heq : (fun m : ℕ => uDownP p ^ (m + 1)) = fun m : ℕ => uDownP p * uDownP p ^ m :=
      funext fun m => pow_succ' _ _
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hu_pos.le hu_lt1, div_eq_mul_inv]

/-! ## 2. All Odd `p ≥ 5` Linear Ascending Renewal Lower Bound -/

/-- Valuation-word ascending record counter starting from barrier `lam`. -/
noncomputable def ascRecWord (p : ℕ) (lam : ℝ) : List ℕ → ℕ
  | [] => 0
  | v :: vs =>
      let lam' := lam * (2 : ℝ) ^ v / (p : ℝ)
      if lam' < 1 then 1 + ascRecWord p 1 vs else ascRecWord p lam' vs

/-- Exact finite-support `Geom_1(1/2)`-capped ascending renewal expectation `(E[N_rec^+], E[log_2 R])`. -/
noncomputable def ascRecMeanTrunc (p D : ℕ) : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (0, 0)
  | K + 1, lam =>
      let step := fun v : ℕ =>
        let lam' := lam * (2 : ℝ) ^ v / (p : ℝ)
        if lam' < 1 then (1 + (ascRecMeanTrunc p D K 1).1,
            Real.logb 2 ((p : ℝ) / (lam * (2 : ℝ) ^ v)) + (ascRecMeanTrunc p D K 1).2)
        else (ascRecMeanTrunc p D K lam')
      let w : ℕ → ℝ := fun v => if v ≤ D then (1 / 2 : ℝ) ^ v else (1 / 2 : ℝ) ^ D
      (∑ v ∈ Finset.Icc 1 (D + 1), w v * (step v).1,
       ∑ v ∈ Finset.Icc 1 (D + 1), w v * (step v).2)

/-- Exact pointwise and `Geom_1(1/2)`-capped linear ascending renewal lower bound for all `p ≥ 5`:
`((log_2 p - 2) / log_2(p / 2)) * K ≤ E[N_rec^+(K)]`. -/
theorem p_ge5_asc_record_linear_renewal_lower {p : ℕ} (hp5 : 5 ≤ p) :
    (∀ (vs : List ℕ) (lam : ℝ), (∀ v ∈ vs, 1 ≤ v) → 1 ≤ lam →
      Real.logb 2 ((p : ℝ) ^ vs.length / (2 : ℝ) ^ vs.sum) - Real.logb 2 lam ≤
        Real.logb 2 ((p : ℝ) / 2) * (ascRecWord p lam vs : ℝ)) ∧
    (∀ (c x K : ℕ), p % 2 = 1 → c % 2 = 1 → x % 2 = 1 →
      Real.logb 2 ((p : ℝ) ^ K / (2 : ℝ) ^ syrValSumP p c x K) ≤
        Real.logb 2 ((p : ℝ) / 2) * (numAscRec p c x K : ℝ)) ∧
    (∀ (D K : ℕ), 1 ≤ D →
      ((Real.logb 2 (p : ℝ) - 2) / Real.logb 2 ((p : ℝ) / 2)) * (K : ℝ) ≤
        (ascRecMeanTrunc p D K 1).1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlogp2_pos : 0 < Real.logb 2 ((p : ℝ) / 2) :=
    Real.logb_pos (by norm_num) (by
      have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
      linarith)
  have hword : ∀ (vs : List ℕ) (lam : ℝ), (∀ v ∈ vs, 1 ≤ v) → 1 ≤ lam →
      Real.logb 2 ((p : ℝ) ^ vs.length / (2 : ℝ) ^ vs.sum) - Real.logb 2 lam ≤
        Real.logb 2 ((p : ℝ) / 2) * (ascRecWord p lam vs : ℝ) := by
    intro vs; induction vs with
    | nil =>
        intro lam _ hlam; simp only [List.length_nil, List.sum_nil, pow_zero, div_one,
          Real.logb_one, ascRecWord, Nat.cast_zero, mul_zero]
        linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hlam]
    | cons v vs ih =>
        intro lam hpos hlam
        have hv1 : 1 ≤ v := hpos v (by simp)
        have hlam_pos : 0 < lam := by linarith
        set lam' : ℝ := lam * (2 : ℝ) ^ v / (p : ℝ)
        have hstep_log : Real.logb 2 ((p : ℝ) ^ (vs.length + 1) / (2 : ℝ) ^ (v + vs.sum)) - Real.logb 2 lam =
            Real.logb 2 ((p : ℝ) ^ vs.length / (2 : ℝ) ^ vs.sum) - Real.logb 2 lam' := by
          dsimp [lam']
          rw [pow_succ', pow_add, Real.logb_div (by positivity) (by positivity),
            Real.logb_div (by positivity) (by positivity),
            Real.logb_div (by positivity) (by positivity),
            Real.logb_mul hp_pos.ne' (by positivity), Real.logb_mul hlam_pos.ne' (by positivity),
            Real.logb_mul (by positivity) (by positivity)]; ring
        simp only [List.length_cons, List.sum_cons, ascRecWord]
        rw [hstep_log]
        by_cases hrec : lam' < 1
        · simp only [show lam * (2 : ℝ) ^ v / (p : ℝ) < 1 from hrec, ↓reduceIte,
            Nat.cast_add, Nat.cast_one]
          have hjump : -Real.logb 2 lam' ≤ Real.logb 2 ((p : ℝ) / 2) := by
            have h2v : (2 : ℝ) ≤ (2 : ℝ) ^ v :=
              le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) hv1)
            have hinv : 1 / lam' ≤ (p : ℝ) / 2 := by
              dsimp [lam']; rw [one_div_div]
              exact div_le_div_of_nonneg_left hp_pos.le (by norm_num) (by nlinarith)
            calc -Real.logb 2 lam' = Real.logb 2 (1 / lam') := by
                  rw [Real.logb_div one_ne_zero (by positivity), Real.logb_one, zero_sub]
              _ ≤ Real.logb 2 ((p : ℝ) / 2) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hinv
          have hih := ih 1 (fun u hu => hpos u (by simp [hu])) le_rfl
          rw [Real.logb_one, sub_zero] at hih; linarith
        · simp only [show ¬ (lam * (2 : ℝ) ^ v / (p : ℝ) < 1) from hrec, ↓reduceIte]
          exact ih lam' (fun u hu => hpos u (by simp [hu])) (not_lt.mp hrec)
  have horb_pt : ∀ (c x K : ℕ), p % 2 = 1 → c % 2 = 1 → x % 2 = 1 →
      Real.logb 2 ((p : ℝ) ^ K / (2 : ℝ) ^ syrValSumP p c x K) ≤
        Real.logb 2 ((p : ℝ) / 2) * (numAscRec p c x K : ℝ) := fun c x K hp hc hx => by
    have hgen : ∀ (k y : ℕ) (lam : ℝ), y % 2 = 1 → 1 ≤ lam →
        Real.logb 2 ((p : ℝ) ^ k / (2 : ℝ) ^ syrValSumP p c y k) - Real.logb 2 lam ≤
          Real.logb 2 ((p : ℝ) / 2) * (ascRecFrom p c y lam k : ℝ) := fun k => by
      induction k with
      | zero =>
          intro y lam _ hlam; simp [syrValSumP, ascRecFrom]
          linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hlam]
      | succ k ih =>
          intro y lam hy hlam
          have hsp := syrOddStepP_spec hp hc hy
          set v := padicValNat 2 (p * y + c)
          set lam' : ℝ := lam * (2 : ℝ) ^ v / (p : ℝ)
          have hstep_log : Real.logb 2 ((p : ℝ) ^ (k + 1) / (2 : ℝ) ^ (v + syrValSumP p c (syrOddStepP p c y) k)) -
                Real.logb 2 lam =
              Real.logb 2 ((p : ℝ) ^ k / (2 : ℝ) ^ syrValSumP p c (syrOddStepP p c y) k) -
                Real.logb 2 lam' := by
            dsimp [lam']
            rw [pow_succ', pow_add, Real.logb_div (by positivity) (by positivity),
              Real.logb_div (by positivity) (by positivity),
              Real.logb_div (by positivity) (by positivity),
              Real.logb_mul hp_pos.ne' (by positivity), Real.logb_mul (by positivity) (by positivity),
              Real.logb_mul (by positivity) (by positivity)]; ring
          simp only [syrValSumP, ascRecFrom]; rw [hstep_log]
          by_cases hrec : lam' < 1
          · simp only [show lam * (2 : ℝ) ^ padicValNat 2 (p * y + c) / (p : ℝ) < 1 from hrec,
              ↓reduceIte, Nat.cast_add, Nat.cast_one]
            have h2v : (2 : ℝ) ≤ (2 : ℝ) ^ v :=
              le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) hsp.1)
            have hjump : -Real.logb 2 lam' ≤ Real.logb 2 ((p : ℝ) / 2) := by
              have hinv : 1 / lam' ≤ (p : ℝ) / 2 := by
                dsimp [lam']; rw [one_div_div]
                exact div_le_div_of_nonneg_left hp_pos.le (by norm_num) (by nlinarith)
              calc -Real.logb 2 lam' = Real.logb 2 (1 / lam') := by
                    rw [Real.logb_div one_ne_zero (by positivity), Real.logb_one, zero_sub]
                _ ≤ Real.logb 2 ((p : ℝ) / 2) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hinv
            have hih := ih (syrOddStepP p c y) 1 hsp.2.2 le_rfl
            rw [Real.logb_one, sub_zero] at hih; linarith
          · simp only [show ¬ (lam * (2 : ℝ) ^ padicValNat 2 (p * y + c) / (p : ℝ) < 1) from hrec,
              ↓reduceIte]
            exact ih (syrOddStepP p c y) lam' hsp.2.2 (not_lt.mp hrec)
    simpa [numAscRec, Real.logb_one] using hgen K x 1 hx le_rfl
  refine ⟨hword, horb_pt, fun D K _ => ?_⟩
  let w : ℕ → ℝ := fun v => if v ≤ D then (1 / 2 : ℝ) ^ v else (1 / 2 : ℝ) ^ D
  have hw_nn : ∀ v : ℕ, 0 ≤ w v := fun v => by dsimp [w]; split_ifs <;> positivity
  have hw_sum : ∑ v ∈ Finset.Icc 1 (D + 1), w v = 1 := by
    rw [show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by
      ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have h1 : w (D + 1) = (1 / 2 : ℝ) ^ D := by dsimp [w]; simp
    have h2 : ∑ v ∈ Finset.Icc 1 D, w v = 1 - 1 / (2 : ℝ) ^ D := by
      have heq : ∑ v ∈ Finset.Icc 1 D, w v = ∑ v ∈ Finset.Icc 1 D, (1 / (2 : ℝ) ^ v) :=
        Finset.sum_congr rfl fun v hv => by dsimp [w]; simp [(Finset.mem_Icc.mp hv).2]
      rw [heq]; simpa using geom_half_tail_sum (a := 0) (R := D) (Nat.zero_le D)
    rw [h1, h2, one_div_pow]; ring
  have hw_mean_le : ∑ v ∈ Finset.Icc 1 (D + 1), w v * (v : ℝ) ≤ 2 := by
    rw [show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by
      ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have h1 : w (D + 1) = (1 / 2 : ℝ) ^ D := by dsimp [w]; simp
    have ht : ∀ n : ℕ, (1 / 2 : ℝ) ^ n * ((n : ℝ) + 2) +
        ∑ v ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ v * (v : ℝ) = 2 := fun n => by
      induction n with
      | zero => simp
      | succ n ihn =>
          rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp)]
          push_cast; rw [pow_succ]; linarith
    have h2 : ∑ v ∈ Finset.Icc 1 D, w v * (v : ℝ) = ∑ v ∈ Finset.Icc 1 D, (1 / 2 : ℝ) ^ v * (v : ℝ) :=
      Finset.sum_congr rfl fun v hv => by dsimp [w]; simp [(Finset.mem_Icc.mp hv).2]
    rw [h1, h2]; push_cast; linarith [ht D, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ D by positivity]
  have hind : ∀ (n : ℕ) (lam : ℝ), 1 ≤ lam →
      (n : ℝ) * (Real.logb 2 (p : ℝ) - 2) - Real.logb 2 lam ≤ (ascRecMeanTrunc p D n lam).2 ∧
      (ascRecMeanTrunc p D n lam).2 ≤ Real.logb 2 ((p : ℝ) / 2) * (ascRecMeanTrunc p D n lam).1 := by
    intro n; induction n with
    | zero =>
        intro lam hlam; simp only [ascRecMeanTrunc, Nat.cast_zero, zero_mul, zero_sub, mul_zero]
        exact ⟨by linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hlam], le_rfl⟩
    | succ n ih =>
        intro lam hlam
        have hlam_pos : 0 < lam := by linarith
        refine ⟨?_, ?_⟩
        · have hpt : ∀ v ∈ Finset.Icc 1 (D + 1),
              (n : ℝ) * (Real.logb 2 (p : ℝ) - 2) + Real.logb 2 (p : ℝ) - (v : ℝ) - Real.logb 2 lam ≤
                (if lam * (2 : ℝ) ^ v / (p : ℝ) < 1 then
                  (1 + (ascRecMeanTrunc p D n 1).1,
                    Real.logb 2 ((p : ℝ) / (lam * (2 : ℝ) ^ v)) + (ascRecMeanTrunc p D n 1).2)
                else ascRecMeanTrunc p D n (lam * (2 : ℝ) ^ v / (p : ℝ))).2 := fun v hv => by
            set lam' := lam * (2 : ℝ) ^ v / (p : ℝ)
            have hl_eq : Real.logb 2 (p : ℝ) - (v : ℝ) - Real.logb 2 lam = -Real.logb 2 lam' := by
              dsimp [lam']
              rw [Real.logb_div (by positivity) hp_pos.ne',
                Real.logb_mul hlam_pos.ne' (by positivity),
                Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; ring
            by_cases hrec : lam' < 1
            · simp only [hrec, ↓reduceIte]
              have hih1 := (ih 1 le_rfl).1; rw [Real.logb_one, sub_zero] at hih1
              have hlog_inv : Real.logb 2 ((p : ℝ) / (lam * (2 : ℝ) ^ v)) = -Real.logb 2 lam' := by
                dsimp [lam']; rw [Real.logb_div hp_pos.ne' (by positivity),
                  Real.logb_div (by positivity) hp_pos.ne']; ring
              linarith
            · simp only [hrec, ↓reduceIte]
              linarith [(ih lam' (not_lt.mp hrec)).1]
          have hs := Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hpt v hv) (hw_nn v)
          have hlin : ∑ v ∈ Finset.Icc 1 (D + 1),
              w v * ((n : ℝ) * (Real.logb 2 (p : ℝ) - 2) + Real.logb 2 (p : ℝ) - (v : ℝ) - Real.logb 2 lam) =
              (∑ v ∈ Finset.Icc 1 (D + 1), w v) *
                ((n : ℝ) * (Real.logb 2 (p : ℝ) - 2) + Real.logb 2 (p : ℝ) - Real.logb 2 lam) -
              ∑ v ∈ Finset.Icc 1 (D + 1), w v * (v : ℝ) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun v _ => by ring
          rw [hlin, hw_sum, one_mul] at hs
          change _ ≤ ∑ v ∈ Finset.Icc 1 (D + 1), w v * _
          rw [Nat.cast_add, Nat.cast_one]; linarith [hw_mean_le]
        · have hpt : ∀ v ∈ Finset.Icc 1 (D + 1),
              (if lam * (2 : ℝ) ^ v / (p : ℝ) < 1 then
                (1 + (ascRecMeanTrunc p D n 1).1,
                  Real.logb 2 ((p : ℝ) / (lam * (2 : ℝ) ^ v)) + (ascRecMeanTrunc p D n 1).2)
              else ascRecMeanTrunc p D n (lam * (2 : ℝ) ^ v / (p : ℝ))).2 ≤
              Real.logb 2 ((p : ℝ) / 2) *
                (if lam * (2 : ℝ) ^ v / (p : ℝ) < 1 then
                  (1 + (ascRecMeanTrunc p D n 1).1,
                    Real.logb 2 ((p : ℝ) / (lam * (2 : ℝ) ^ v)) + (ascRecMeanTrunc p D n 1).2)
                else ascRecMeanTrunc p D n (lam * (2 : ℝ) ^ v / (p : ℝ))).1 := fun v hv => by
            have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
            by_cases hrec : lam * (2 : ℝ) ^ v / (p : ℝ) < 1
            · simp only [hrec, ↓reduceIte]
              have h2v : (2 : ℝ) ≤ (2 : ℝ) ^ v :=
                le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) hv1)
              have hj : Real.logb 2 ((p : ℝ) / (lam * (2 : ℝ) ^ v)) ≤ Real.logb 2 ((p : ℝ) / 2) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity)
                  (div_le_div_of_nonneg_left hp_pos.le (by norm_num) (by nlinarith))
              linarith [(ih 1 le_rfl).2]
            · simp only [hrec, ↓reduceIte]
              exact (ih _ (not_lt.mp hrec)).2
          have hs := Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hpt v hv) (hw_nn v)
          change ∑ v ∈ Finset.Icc 1 (D + 1), w v * _ ≤
            Real.logb 2 ((p : ℝ) / 2) * ∑ v ∈ Finset.Icc 1 (D + 1), w v * _
          rw [Finset.mul_sum]
          exact le_trans hs (le_of_eq (Finset.sum_congr rfl fun v _ => by ring))
  have ⟨h1, h2⟩ := hind K 1 le_rfl
  rw [Real.logb_one, sub_zero] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ hlogp2_pos]; linarith


end PostTaoBridge.OddCWienerHopfPge5Renewal

/- APAF Bioinformatics | OddCWienerHopfPge5Renewal.lean | Approved | 2026-12-28 -/
