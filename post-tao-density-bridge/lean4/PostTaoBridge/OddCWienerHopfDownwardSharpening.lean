/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import PostTaoBridge.OddCWienerHopfCramerSharpening

/-!
# All Odd `p ≥ 5` Downward Barrier & Closed-Form `u_p` Sharpening (`PT #319`)

Builds on `OddCWienerHopfCramerSharpening`:

1. **All odd `p ≥ 5` downward superharmonic barrier** `GDownP p α` (`1` for `α ≥ 1`,
   `(p / 2)^(-θ) * α^θ` for `0 < α < 1`) and closed-form sharpened downward escape bound
   `uDownP p = (p / 2)^(-θ) - 2^(-k_p) * ((2^(k_p + 1) / p)^θ - 1)` (`k_p = Nat.log 2 p`).
2. **Exact telescoping residual identity** `p_ge5_G_down_residual_identity`.
3. **Zero-overflow-loss finite-shell bound** `p_ge5_downward_cramer_cylinder`.
4. **Closed-form sharpened bracket** `p_ge5_p_desc_closed_form_bracket`:
   `2^(-k_p) ≤ p_desc(p) ≤ uDownP p < (p / 2)^(-θ) < 1`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCWienerHopfDownwardSharpening

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCWienerHopfCramerSharpening

/-! ## 1. Reusable Single-Step Valuation Tail Helper -/

private lemma single_val_card_real {p c R x0 a v : ℕ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1)
    (hv1 : 1 ≤ v) (hvR : v ≤ R) :
    (((Finset.range (2 ^ R)).filter
      (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) =
      (2 : ℝ) ^ R * (1 / (2 : ℝ) ^ v) := by
  have hc_eq : ((Finset.range (2 ^ R)).filter
      (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card = 2 ^ (R - v) := by
    simpa [matchesValWord] using cylinder_word_card (p := p) (c := c) hp hc [v] R x0 a
      (by simp [hv1]) (by simp [hvR]) hx0 ha
  rw [hc_eq]
  have hmul : (2 : ℝ) ^ (R - v) * (2 : ℝ) ^ v = (2 : ℝ) ^ R := by
    rw [← pow_add, Nat.sub_add_cancel hvR]
  field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]; exact_mod_cast hmul

private lemma val_ge_card_le_real {p c R x0 a m : ℕ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1)
    (hm1 : 1 ≤ m) (hm_le : m ≤ R + 1) :
    (((Finset.range (2 ^ R)).filter
      (fun j => m ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c))).card : ℝ) ≤
      (2 : ℝ) ^ R * (1 / (2 : ℝ) ^ (m - 1)) := by
  obtain ⟨_, hov_le⟩ := two_adic_step_partition (p := p) (c := c) (x0 := x0) (a := a)
    (R := R) hp hc hx0 ha
  set Sge := (Finset.range (2 ^ R)).filter
    (fun j => m ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c))
  have hsub_ge : Sge ⊆ ((Finset.Icc m R).biUnion
      (fun v => (Finset.range (2 ^ R)).filter
        (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v))) ∪
    (Finset.range (2 ^ R)).filter
      (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c)) := fun j hj => by
    obtain ⟨hjR, hmj⟩ := Finset.mem_filter.mp hj
    by_cases hleR : padicValNat 2 (p * (x0 + 2 * a * j) + c) ≤ R
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨_, Finset.mem_Icc.mpr ⟨hmj, hleR⟩, Finset.mem_filter.mpr ⟨hjR, rfl⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjR, by omega⟩)
  have hsum_v : ∑ v ∈ Finset.Icc m R, (1 / (2 : ℝ) ^ v) =
      1 / (2 : ℝ) ^ (m - 1) - 1 / (2 : ℝ) ^ R := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    exact geom_half_tail_sum (by omega)
  have hle_u : (Sge.card : ℝ) ≤
      (∑ v ∈ Finset.Icc m R, (((Finset.range (2 ^ R)).filter
        (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ)) + 1 := by
    have hnat : Sge.card ≤
        (∑ v ∈ Finset.Icc m R, ((Finset.range (2 ^ R)).filter
          (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card) + 1 :=
      le_trans (Finset.card_le_card hsub_ge)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_biUnion_le hov_le))
    exact_mod_cast hnat
  rw [Finset.sum_congr rfl fun v hv => single_val_card_real hp hc hx0 ha
      (by have := (Finset.mem_Icc.mp hv).1; omega) (Finset.mem_Icc.mp hv).2,
    ← Finset.mul_sum, hsum_v] at hle_u
  have hcancel : (2 : ℝ) ^ R * (1 / (2 : ℝ) ^ (m - 1) - 1 / (2 : ℝ) ^ R) + 1 =
      (2 : ℝ) ^ R * (1 / (2 : ℝ) ^ (m - 1)) := by
    field_simp [(by positivity : (2 : ℝ) ^ R ≠ 0)]; ring
  linarith

/-! ## 2. Downward Barrier `GDownP`, Residual Identity, & Closed-Form `uDownP` -/

/-- Downward superharmonic barrier `G_p^-(α)` for all `p ≥ 5`. -/
noncomputable def GDownP (p : ℕ) (α : ℝ) : ℝ :=
  if 1 ≤ α then 1 else ((p : ℝ) / 2) ^ (-(thetaMinusP p)) * α ^ (thetaMinusP p)

/-- Closed-form sharpened downward escape upper bound `u_p < (p / 2)^(-θ_-(p)) < 1`. -/
noncomputable def uDownP (p : ℕ) : ℝ :=
  let θ := thetaMinusP p
  let kp := Nat.log 2 p
  ((p : ℝ) / 2) ^ (-θ) -
    (1 / (2 : ℝ) ^ kp) * (((2 : ℝ) ^ (kp + 1) / (p : ℝ)) ^ θ - 1)

/-- Exact telescoping superharmonic residual identity for `GDownP p` on `(0, 1)`. -/
theorem p_ge5_G_down_residual_identity {p m : ℕ} {α : ℝ}
    (hp5 : 5 ≤ p) (hα0 : 0 < α) (hα1 : α < 1) (hm1 : 1 ≤ m)
    (hcross : 1 ≤ (2 : ℝ) ^ m * α / (p : ℝ))
    (hmin : ∀ v : ℕ, 1 ≤ v → v < m → (2 : ℝ) ^ v * α / (p : ℝ) < 1) :
    let θ := thetaMinusP p
    (∑ v ∈ Finset.Icc 1 (m - 1), (1 / (2 : ℝ) ^ v) * GDownP p ((2 : ℝ) ^ v * α / (p : ℝ))) +
      (1 / (2 : ℝ) ^ (m - 1)) - GDownP p α =
      (1 / (2 : ℝ) ^ (m - 1)) * (1 - ((2 : ℝ) ^ m * α / (p : ℝ)) ^ θ) ∧
    (∑ v ∈ Finset.Icc 1 (m - 1), (1 / (2 : ℝ) ^ v) * GDownP p ((2 : ℝ) ^ v * α / (p : ℝ))) +
      (1 / (2 : ℝ) ^ (m - 1)) ≤ GDownP p α := by
  intro θ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have ⟨hθ0, _, hdef, _, _⟩ := thetaMinusP_char_mono_tendsto_and_duality.1 p hp5
  have h2_id : (2 : ℝ) ^ (1 - θ) - 1 = (p : ℝ) ^ (-θ) := by
    dsimp [θ]; rw [Real.rpow_neg hp_pos.le]; exact eq_inv_of_mul_eq_one_right hdef
  have hterm : ∀ v ∈ Finset.Icc 1 (m - 1),
      (1 / (2 : ℝ) ^ v) * GDownP p ((2 : ℝ) ^ v * α / (p : ℝ)) =
        (((p : ℝ) / 2) ^ (-θ) * α ^ θ) *
          ((2 : ℝ) ^ (-(1 - θ) * ((v - 1 : ℕ) : ℝ)) - (2 : ℝ) ^ (-(1 - θ) * (v : ℝ))) := by
    intro v hv
    obtain ⟨hv1, hvm⟩ := Finset.mem_Icc.mp hv
    have hlt1 := hmin v hv1 (by omega)
    unfold GDownP; simp only [not_le.mpr hlt1, ↓reduceIte]
    have hsplit_r : ((2 : ℝ) ^ v * α / (p : ℝ)) ^ θ =
        (2 : ℝ) ^ (θ * (v : ℝ)) * α ^ θ * (p : ℝ) ^ (-θ) := by
      rw [Real.div_rpow (by positivity) hp_pos.le, Real.mul_rpow (by positivity) hα0.le,
        ← Real.rpow_natCast (2 : ℝ) v, ← Real.rpow_mul (by norm_num),
        div_eq_mul_inv, ← Real.rpow_neg hp_pos.le, mul_comm (v : ℝ) θ]
    have h2v_comb : (1 / (2 : ℝ) ^ v) * (2 : ℝ) ^ (θ * (v : ℝ)) =
        (2 : ℝ) ^ (-(1 - θ) * (v : ℝ)) := by
      rw [one_div, ← Real.rpow_natCast (2 : ℝ) v, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add (by norm_num)]; congr 1; ring
    have htel_v : (2 : ℝ) ^ (-(1 - θ) * ((v - 1 : ℕ) : ℝ)) - (2 : ℝ) ^ (-(1 - θ) * (v : ℝ)) =
        (p : ℝ) ^ (-θ) * (2 : ℝ) ^ (-(1 - θ) * (v : ℝ)) := by
      rw [← h2_id, sub_mul, one_mul, ← Real.rpow_add (by norm_num)]
      congr 1; congr 1; rw [Nat.cast_sub hv1, Nat.cast_one]; ring
    rw [hsplit_r, htel_v]
    calc (1 / (2 : ℝ) ^ v) * (((p : ℝ) / 2) ^ (-θ) * ((2 : ℝ) ^ (θ * (v : ℝ)) * α ^ θ * (p : ℝ) ^ (-θ)))
        = (((p : ℝ) / 2) ^ (-θ) * α ^ θ) * ((p : ℝ) ^ (-θ) * ((1 / (2 : ℝ) ^ v) * (2 : ℝ) ^ (θ * (v : ℝ)))) := by ring
      _ = _ := by rw [h2v_comb]
  have htel_sum : ∀ n : ℕ,
      ∑ v ∈ Finset.Icc 1 n, ((2 : ℝ) ^ (-(1 - θ) * ((v - 1 : ℕ) : ℝ)) - (2 : ℝ) ^ (-(1 - θ) * (v : ℝ))) =
        1 - (2 : ℝ) ^ (-(1 - θ) * (n : ℝ)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
  have hsum_eq : ∑ v ∈ Finset.Icc 1 (m - 1),
      (1 / (2 : ℝ) ^ v) * GDownP p ((2 : ℝ) ^ v * α / (p : ℝ)) =
      (((p : ℝ) / 2) ^ (-θ) * α ^ θ) * (1 - (2 : ℝ) ^ (-(1 - θ) * ((m - 1 : ℕ) : ℝ))) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, htel_sum (m - 1)]
  have hcross_alg : (((p : ℝ) / 2) ^ (-θ) * α ^ θ) * (2 : ℝ) ^ (-(1 - θ) * ((m - 1 : ℕ) : ℝ)) =
      (1 / (2 : ℝ) ^ (m - 1)) * ((2 : ℝ) ^ m * α / (p : ℝ)) ^ θ := by
    have hpow_m : ((2 : ℝ) ^ m * α / (p : ℝ)) ^ θ =
        (2 : ℝ) ^ θ * (2 : ℝ) ^ (θ * ((m - 1 : ℕ) : ℝ)) * α ^ θ * (p : ℝ) ^ (-θ) := by
      rw [Real.div_rpow (by positivity) hp_pos.le, Real.mul_rpow (by positivity) hα0.le,
        ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
        div_eq_mul_inv, ← Real.rpow_neg hp_pos.le,
        show (m : ℝ) * θ = θ + θ * ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm1, Nat.cast_one]; ring,
        Real.rpow_add (by norm_num)]
    have hp2 : ((p : ℝ) / 2) ^ (-θ) = (p : ℝ) ^ (-θ) * (2 : ℝ) ^ θ := by
      rw [Real.div_rpow hp_pos.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
        neg_neg]
    have h2m : (1 / (2 : ℝ) ^ (m - 1)) * (2 : ℝ) ^ (θ * ((m - 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ (-(1 - θ) * ((m - 1 : ℕ) : ℝ)) := by
      rw [one_div, ← Real.rpow_natCast (2 : ℝ) (m - 1), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [hpow_m, hp2]
    calc (p : ℝ) ^ (-θ) * (2 : ℝ) ^ θ * α ^ θ * (2 : ℝ) ^ (-(1 - θ) * ((m - 1 : ℕ) : ℝ))
        = (p : ℝ) ^ (-θ) * (2 : ℝ) ^ θ * α ^ θ *
            ((1 / (2 : ℝ) ^ (m - 1)) * (2 : ℝ) ^ (θ * ((m - 1 : ℕ) : ℝ))) := by rw [h2m]
      _ = _ := by ring
  have hG_alpha : GDownP p α = ((p : ℝ) / 2) ^ (-θ) * α ^ θ := by
    unfold GDownP; simp only [not_le.mpr hα1, ↓reduceIte]; rfl
  have hid : (∑ v ∈ Finset.Icc 1 (m - 1), (1 / (2 : ℝ) ^ v) * GDownP p ((2 : ℝ) ^ v * α / (p : ℝ))) +
      (1 / (2 : ℝ) ^ (m - 1)) - GDownP p α =
      (1 / (2 : ℝ) ^ (m - 1)) * (1 - ((2 : ℝ) ^ m * α / (p : ℝ)) ^ θ) := by
    rw [hsum_eq, hG_alpha]; linarith [hcross_alg]
  have hle0 : (1 / (2 : ℝ) ^ (m - 1)) * (1 - ((2 : ℝ) ^ m * α / (p : ℝ)) ^ θ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (Real.one_le_rpow hcross hθ0.le))
  exact ⟨hid, by linarith⟩

/-- Zero-overflow-loss finite-shell downward Cramér-Lundberg bound for all odd `p ≥ 5`:
`hitFrac_-(K, R, α) ≤ (p / 2)^(-θ) * α^θ` for all `α ∈ (0, 1)` and `p^K ≤ α * 2^R`. -/
theorem p_ge5_downward_cramer_cylinder {p c : ℕ} (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) :
    ∀ (K R x0 a : ℕ) (α : ℝ), x0 % 2 = 1 → a % 2 = 1 → 0 < α → α < 1 →
      (p : ℝ) ^ K ≤ α * (2 : ℝ) ^ R →
      (((Finset.range (2 ^ R)).filter
        (fun j => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
          (p : ℝ) ^ t ≤ α * (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t)).card : ℝ) ≤
        (2 : ℝ) ^ R * GDownP p α := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  intro K
  induction K with
  | zero =>
      intro R _ _ α _ _ hα0 hα1 _
      rw [Finset.filter_eq_empty_iff.mpr fun j _ ⟨t, ht1, ht0, _⟩ => by omega]
      simp; unfold GDownP; simp only [not_le.mpr hα1, ↓reduceIte]; positivity
  | succ K ih =>
      intro R x0 a α hx0 ha hα0 hα1 hcond
      set S := (Finset.range (2 ^ R)).filter
        (fun j => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K + 1 ∧
          (p : ℝ) ^ t ≤ α * (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t)
      have hex_R1 : 1 ≤ (2 : ℝ) ^ (R + 1) * α / (p : ℝ) := by
        rw [one_le_div hp_pos]
        have h1 : (p : ℝ) ≤ (p : ℝ) ^ (K + 1) := by
          simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p) : (1 : ℝ) ≤ p)
            (Nat.succ_le_succ (Nat.zero_le K))
        have h2 : (2 : ℝ) ^ (R + 1) * α = 2 * (α * (2 : ℝ) ^ R) := by rw [pow_succ']; ring
        nlinarith
      have hex_m : ∃ v : ℕ, 1 ≤ v ∧ 1 ≤ (2 : ℝ) ^ v * α / (p : ℝ) := ⟨R + 1, by omega, hex_R1⟩
      set m := Nat.find hex_m
      have ⟨hm1, hm_ge⟩ := Nat.find_spec hex_m
      have hm_min : ∀ v : ℕ, 1 ≤ v → v < m → (2 : ℝ) ^ v * α / (p : ℝ) < 1 := fun v hv1 hvm => by
        by_contra hge; push Not at hge; exact Nat.find_min hex_m hvm ⟨hv1, hge⟩
      have hm_le_R1 : m ≤ R + 1 := Nat.find_min' hex_m ⟨by omega, hex_R1⟩
      set Sge := S.filter (fun j => m ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c))
      have hpart : S ⊆
          ((Finset.Icc 1 (m - 1)).biUnion
            (fun v => S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v))) ∪ Sge := by
        intro j hj
        have hodd : (x0 + 2 * a * j) % 2 = 1 := by
          rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0]
        have hv_pos := (syrOddStepP_spec hp hc hodd).1
        by_cases hlt : padicValNat 2 (p * (x0 + 2 * a * j) + c) < m
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨padicValNat 2 (p * (x0 + 2 * a * j) + c), Finset.mem_Icc.mpr ⟨hv_pos, by omega⟩,
              Finset.mem_filter.mpr ⟨hj, rfl⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, by omega⟩)
      obtain ⟨hfib, _⟩ := two_adic_step_partition (p := p) (c := c) (x0 := x0) (a := a)
        (R := R) hp hc hx0 ha
      have hfib_bd : ∀ v ∈ Finset.Icc 1 (m - 1),
          ((S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
            (2 : ℝ) ^ R * ((1 / (2 : ℝ) ^ v) * GDownP p ((2 : ℝ) ^ v * α / (p : ℝ))) := fun v hv => by
        obtain ⟨hv1, hvm⟩ := Finset.mem_Icc.mp hv
        have hvR : v ≤ R := by omega
        obtain ⟨yv, hyv_odd, f, hf_map, hf_surj⟩ := hfib v (Finset.mem_Icc.mpr ⟨hv1, hvR⟩)
        set α' : ℝ := (2 : ℝ) ^ v * α / (p : ℝ)
        have hα'_lt1 : α' < 1 := hm_min v hv1 (by omega)
        have hcond' : (p : ℝ) ^ K ≤ α' * (2 : ℝ) ^ (R - v) := by
          have h2R : (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) = (2 : ℝ) ^ R := by
            rw [← pow_add, Nat.add_sub_of_le hvR]
          dsimp [α']; rw [div_mul_eq_mul_div, le_div_iff₀ hp_pos]
          have heq_l : (2 : ℝ) ^ v * α * (2 : ℝ) ^ (R - v) = α * (2 : ℝ) ^ R := by
            calc _ = α * ((2 : ℝ) ^ v * (2 : ℝ) ^ (R - v)) := by ring
              _ = α * (2 : ℝ) ^ R := by rw [h2R]
          rw [pow_succ'] at hcond; linarith
        have hsub_f : S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v) ⊆
            ((Finset.range (2 ^ (R - v))).filter (fun q =>
              ∃ t' : ℕ, 1 ≤ t' ∧ t' ≤ K ∧
                (p : ℝ) ^ t' ≤ α' * (2 : ℝ) ^ syrValSumP p c (yv + 2 * (p * a) * q) t')).image f := by
          intro j hj
          obtain ⟨hjS, hvj⟩ := Finset.mem_filter.mp hj
          obtain ⟨hjR, t, ht1, htK, hle⟩ := Finset.mem_filter.mp hjS
          obtain ⟨q, hq, hfq⟩ := hf_surj j (Finset.mem_range.mp hjR) hvj
          have hstep := (hf_map q hq).2.2; rw [hfq] at hstep
          have ht2 : 2 ≤ t := by
            by_contra hlt; have : t = 1 := by omega
            subst this; simp only [syrValSumP, hvj, add_zero, pow_one] at hle
            have : 1 ≤ α' := (one_le_div hp_pos).mpr (by linarith)
            linarith
          refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,
            t - 1, by omega, by omega, ?_⟩, hfq⟩
          have hS_split : syrValSumP p c (x0 + 2 * a * j) t =
              v + syrValSumP p c (yv + 2 * (p * a) * q) (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, syrValSumP]
            rw [hvj, hstep]
          rw [hS_split, pow_add] at hle
          conv_lhs at hle => rw [show t = (t - 1) + 1 by omega, pow_succ']
          dsimp [α']; rw [div_mul_eq_mul_div, le_div_iff₀ hp_pos]; linarith
        have hih := ih (R - v) yv (p * a) α' hyv_odd (by rw [Nat.mul_mod, hp, ha])
          (by positivity) hα'_lt1 hcond'
        have h2R : (2 : ℝ) ^ (R - v) = (2 : ℝ) ^ R * (1 / (2 : ℝ) ^ v) := by
          have hmul : (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) = (2 : ℝ) ^ R := by
            rw [← pow_add, Nat.add_sub_of_le hvR]
          field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]; linarith
        rw [h2R, mul_assoc] at hih
        exact le_trans (by exact_mod_cast le_trans (Finset.card_le_card hsub_f) Finset.card_image_le) hih
      have hge_bd : (Sge.card : ℝ) ≤ (2 : ℝ) ^ R * (1 / (2 : ℝ) ^ (m - 1)) := by
        have hsub : Sge ⊆ (Finset.range (2 ^ R)).filter
            (fun j => m ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c)) := fun j hj =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1,
            (Finset.mem_filter.mp hj).2⟩
        exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
          (val_ge_card_le_real hp hc hx0 ha hm1 hm_le_R1)
      have hres := (p_ge5_G_down_residual_identity hp5 hα0 hα1 hm1 hm_ge hm_min).2
      have hbi : (S.card : ℝ) ≤
          (∑ v ∈ Finset.Icc 1 (m - 1),
            ((S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ)) +
          (Sge.card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hpart)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right Finset.card_biUnion_le _))
      have htot := add_le_add (Finset.sum_le_sum hfib_bd) hge_bd
      rw [← Finset.mul_sum, ← mul_add] at htot
      exact le_trans (le_trans hbi htot) (mul_le_mul_of_nonneg_left hres (by positivity))

/-- Closed-form sum identity and strict ordering for `uDownP p` (`p ≥ 5`). -/
lemma uDownP_sum_id_and_strict_bounds {p : ℕ} (hp : p % 2 = 1) (hp5 : 5 ≤ p) :
    let kp := Nat.log 2 p
    let θ := thetaMinusP p
    (1 / (2 : ℝ) ^ kp +
      ∑ v ∈ Finset.Icc 1 kp, (1 / (2 : ℝ) ^ v) * GDownP p ((2 : ℝ) ^ v / (p : ℝ)) = uDownP p) ∧
    (1 / (2 : ℝ) ^ kp < uDownP p ∧ uDownP p < ((p : ℝ) / 2) ^ (-θ) ∧
      ((p : ℝ) / 2) ^ (-θ) < 1) := by
  intro kp θ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hθ0 : 0 < θ := (qDown_sign_of_root hp5).1
  have h2kp_lt : 2 ^ kp < p := by
    have hle : 2 ^ kp ≤ p := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
    have hne : 2 ^ kp ≠ p := fun heq => by
      have : p % 2 = 0 := by
        rw [← heq]
        have h2 : 1 ≤ kp := Nat.le_log_of_pow_le (by decide) (by omega)
        rw [show kp = (kp - 1) + 1 by omega, pow_succ', Nat.mul_mod_right]
      omega
    exact lt_of_le_of_ne hle hne
  have hp_lt_2kp1 : p < 2 ^ (kp + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  have hkp_ge2 : 2 ≤ kp := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsum_id : 1 / (2 : ℝ) ^ kp +
      ∑ v ∈ Finset.Icc 1 kp, (1 / (2 : ℝ) ^ v) * GDownP p ((2 : ℝ) ^ v / (p : ℝ)) = uDownP p := by
    have ⟨_, _, hdef, _, _⟩ := thetaMinusP_char_mono_tendsto_and_duality.1 p hp5
    have h2_id : (2 : ℝ) ^ (1 - θ) - 1 = (p : ℝ) ^ (-θ) := by
      dsimp [θ]; rw [Real.rpow_neg hp_pos.le]; exact eq_inv_of_mul_eq_one_right hdef
    have hterm : ∀ v ∈ Finset.Icc 1 kp,
        (1 / (2 : ℝ) ^ v) * GDownP p ((2 : ℝ) ^ v / (p : ℝ)) =
          ((p : ℝ) / 2) ^ (-θ) *
            ((2 : ℝ) ^ (-(1 - θ) * ((v - 1 : ℕ) : ℝ)) - (2 : ℝ) ^ (-(1 - θ) * (v : ℝ))) := fun v hv => by
      obtain ⟨hv1, hvkp⟩ := Finset.mem_Icc.mp hv
      have hv_lt : (2 : ℝ) ^ v / (p : ℝ) < 1 :=
        (div_lt_one hp_pos).mpr (by exact_mod_cast lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hvkp) h2kp_lt)
      unfold GDownP; simp only [not_le.mpr hv_lt, ↓reduceIte]
      have hsplit_r : ((2 : ℝ) ^ v / (p : ℝ)) ^ θ = (2 : ℝ) ^ (θ * (v : ℝ)) * (p : ℝ) ^ (-θ) := by
        rw [Real.div_rpow (by positivity) hp_pos.le, ← Real.rpow_natCast (2 : ℝ) v,
          ← Real.rpow_mul (by norm_num), div_eq_mul_inv, ← Real.rpow_neg hp_pos.le, mul_comm (v : ℝ) θ]
      have h2v_comb : (1 / (2 : ℝ) ^ v) * (2 : ℝ) ^ (θ * (v : ℝ)) = (2 : ℝ) ^ (-(1 - θ) * (v : ℝ)) := by
        rw [one_div, ← Real.rpow_natCast (2 : ℝ) v, ← Real.rpow_neg (by norm_num),
          ← Real.rpow_add (by norm_num)]; congr 1; ring
      have htel_v : (2 : ℝ) ^ (-(1 - θ) * ((v - 1 : ℕ) : ℝ)) - (2 : ℝ) ^ (-(1 - θ) * (v : ℝ)) =
          (p : ℝ) ^ (-θ) * (2 : ℝ) ^ (-(1 - θ) * (v : ℝ)) := by
        rw [← h2_id, sub_mul, one_mul, ← Real.rpow_add (by norm_num)]
        congr 1; congr 1; rw [Nat.cast_sub hv1, Nat.cast_one]; ring
      change (1 / (2 : ℝ) ^ v) * (((p : ℝ) / 2) ^ (-θ) * ((2 : ℝ) ^ v / (p : ℝ)) ^ θ) = _
      rw [hsplit_r, htel_v]
      calc (1 / (2 : ℝ) ^ v) * (((p : ℝ) / 2) ^ (-θ) * ((2 : ℝ) ^ (θ * (v : ℝ)) * (p : ℝ) ^ (-θ)))
          = ((p : ℝ) / 2) ^ (-θ) * ((p : ℝ) ^ (-θ) * ((1 / (2 : ℝ) ^ v) * (2 : ℝ) ^ (θ * (v : ℝ)))) := by ring
        _ = _ := by rw [h2v_comb]
    have htel_sum : ∀ n : ℕ,
        ∑ v ∈ Finset.Icc 1 n, ((2 : ℝ) ^ (-(1 - θ) * ((v - 1 : ℕ) : ℝ)) - (2 : ℝ) ^ (-(1 - θ) * (v : ℝ))) =
          1 - (2 : ℝ) ^ (-(1 - θ) * (n : ℝ)) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
    have hcross : ((p : ℝ) / 2) ^ (-θ) * (2 : ℝ) ^ (-(1 - θ) * (kp : ℝ)) =
        (1 / (2 : ℝ) ^ kp) * ((2 : ℝ) ^ (kp + 1) / (p : ℝ)) ^ θ := by
      rw [Real.div_rpow hp_pos.le (by norm_num), Real.div_rpow (by positivity) hp_pos.le,
        ← Real.rpow_natCast (2 : ℝ) (kp + 1), ← Real.rpow_mul (by norm_num),
        div_eq_mul_inv ((p : ℝ) ^ (-θ)), div_eq_mul_inv ((2 : ℝ) ^ _),
        ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hp_pos.le,
        neg_neg, one_div, ← Real.rpow_natCast (2 : ℝ) kp, ← Real.rpow_neg (by norm_num),
        show (2 : ℝ) ^ (-(kp : ℝ)) * ((2 : ℝ) ^ (((kp + 1 : ℕ) : ℝ) * θ) * (p : ℝ) ^ (-θ)) =
          (p : ℝ) ^ (-θ) * ((2 : ℝ) ^ (-(kp : ℝ)) * (2 : ℝ) ^ (((kp + 1 : ℕ) : ℝ) * θ)) by ring,
        show (p : ℝ) ^ (-θ) * (2 : ℝ) ^ θ * (2 : ℝ) ^ (-(1 - θ) * (kp : ℝ)) =
          (p : ℝ) ^ (-θ) * ((2 : ℝ) ^ θ * (2 : ℝ) ^ (-(1 - θ) * (kp : ℝ))) by ring,
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, htel_sum kp]
    unfold uDownP; linarith [hcross]
  have hlt_env : uDownP p < ((p : ℝ) / 2) ^ (-θ) := by
    have hgt1 : 1 < ((2 : ℝ) ^ (kp + 1) / (p : ℝ)) ^ θ :=
      Real.one_lt_rpow ((one_lt_div hp_pos).mpr (by exact_mod_cast hp_lt_2kp1)) hθ0
    have hpos_t : 0 < (1 / (2 : ℝ) ^ kp) * (((2 : ℝ) ^ (kp + 1) / (p : ℝ)) ^ θ - 1) :=
      mul_pos (by positivity) (by linarith)
    change ((p : ℝ) / 2) ^ (-θ) -
        (1 / (2 : ℝ) ^ kp) * (((2 : ℝ) ^ (kp + 1) / (p : ℝ)) ^ θ - 1) < ((p : ℝ) / 2) ^ (-θ)
    linarith
  have henv_lt1 : ((p : ℝ) / 2) ^ (-θ) < 1 := by
    have hp2_gt1 : (1 : ℝ) < (p : ℝ) / 2 := by
      have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
      linarith
    simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hp2_gt1 (by linarith : -θ < 0)
  have hlb_strict : 1 / (2 : ℝ) ^ kp < uDownP p := by
    rw [← hsum_id]
    have hpos : 0 < ∑ v ∈ Finset.Icc 1 kp, (1 / (2 : ℝ) ^ v) * GDownP p ((2 : ℝ) ^ v / (p : ℝ)) :=
      Finset.sum_pos (fun v hv => by
        have hnat : 2 ^ v < p :=
          lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp hv).2) h2kp_lt
        have hlt1 : (2 : ℝ) ^ v / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by exact_mod_cast hnat)
        unfold GDownP; simp only [not_le.mpr hlt1, ↓reduceIte]; positivity)
        ⟨1, Finset.mem_Icc.mpr ⟨by decide, by omega⟩⟩
    linarith
  exact ⟨hsum_id, hlb_strict, hlt_env, henv_lt1⟩

/-- Exact closed-form sharpened downward escape bracket for all odd `p ≥ 5`:
`2^(-k_p) ≤ p_desc(p) ≤ uDownP p < (p / 2)^(-θ_-(p)) < 1` (`k_p = Nat.log 2 p`). -/
theorem p_ge5_p_desc_closed_form_bracket {p c K R x0 a : ℕ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1)
    (hK : 1 ≤ K) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1) (hcond : (p : ℝ) ^ K ≤ (2 : ℝ) ^ R) :
    let kp := Nat.log 2 p
    let θ := thetaMinusP p
    (1 / (2 : ℝ) ^ kp +
      ∑ v ∈ Finset.Icc 1 kp, (1 / (2 : ℝ) ^ v) * GDownP p ((2 : ℝ) ^ v / (p : ℝ)) = uDownP p) ∧
    (1 / (2 : ℝ) ^ kp < uDownP p ∧ uDownP p < ((p : ℝ) / 2) ^ (-θ) ∧
      ((p : ℝ) / 2) ^ (-θ) < 1) ∧
    (1 / (2 : ℝ) ^ kp ≤
      (((Finset.range (2 ^ R)).filter
        (fun j => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
          (p : ℝ) ^ t ≤ (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t)).card : ℝ) / (2 : ℝ) ^ R) ∧
    ((((Finset.range (2 ^ R)).filter
        (fun j => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
          (p : ℝ) ^ t ≤ (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t)).card : ℝ) / (2 : ℝ) ^ R ≤
      uDownP p) := by
  intro kp θ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have ⟨hsum_id, hstrict⟩ := uDownP_sum_id_and_strict_bounds hp hp5
  have h2kp_lt : 2 ^ kp < p := by
    have hle : 2 ^ kp ≤ p := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
    have hne : 2 ^ kp ≠ p := fun heq => by
      have : p % 2 = 0 := by
        rw [← heq]
        have h2 : 1 ≤ kp := Nat.le_log_of_pow_le (by decide) (by omega)
        rw [show kp = (kp - 1) + 1 by omega, pow_succ', Nat.mul_mod_right]
      omega
    exact lt_of_le_of_ne hle hne
  have hp_lt_2kp1 : p < 2 ^ (kp + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  have hkp_lt_R : kp < R := by
    have h1 : 2 ^ kp < 2 ^ R := by
      have h2r : (2 : ℝ) ^ kp < (p : ℝ) := by exact_mod_cast h2kp_lt
      have : (2 : ℝ) ^ kp < (2 : ℝ) ^ R :=
        lt_of_lt_of_le h2r (le_trans (by
          simpa using pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p) : (1 : ℝ) ≤ p) hK) hcond)
      exact_mod_cast this
    by_contra hge; exact absurd (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : R ≤ kp)) (by omega)
  set S := (Finset.range (2 ^ R)).filter
    (fun j => ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
      (p : ℝ) ^ t ≤ (2 : ℝ) ^ syrValSumP p c (x0 + 2 * a * j) t)
  have hlb : 1 / (2 : ℝ) ^ kp ≤ (S.card : ℝ) / (2 : ℝ) ^ R := by
    rw [le_div_iff₀ (by positivity)]
    have hsub_lb : ((Finset.Icc (kp + 1) R).biUnion
        (fun v => (Finset.range (2 ^ R)).filter
          (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v))) ∪
      (Finset.range (2 ^ R)).filter
        (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c)) ⊆ S := fun j hj => by
      have hmem_v : j ∈ Finset.range (2 ^ R) ∧ kp + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c) := by
        rcases Finset.mem_union.mp hj with h1 | h2
        · obtain ⟨v, hv, hjv⟩ := Finset.mem_biUnion.mp h1
          exact ⟨(Finset.mem_filter.mp hjv).1, (Finset.mem_filter.mp hjv).2.symm ▸ (Finset.mem_Icc.mp hv).1⟩
        · exact ⟨(Finset.mem_filter.mp h2).1, le_trans (by omega) (Finset.mem_filter.mp h2).2⟩
      refine Finset.mem_filter.mpr ⟨hmem_v.1, 1, by decide, hK, ?_⟩
      simp only [syrValSumP, add_zero, pow_one]
      exact le_trans (by exact_mod_cast hp_lt_2kp1.le : (p : ℝ) ≤ (2 : ℝ) ^ (kp + 1))
        (pow_le_pow_right₀ (by norm_num) hmem_v.2)
    have hdisj_v : Set.PairwiseDisjoint (↑(Finset.Icc (kp + 1) R))
        (fun v => (Finset.range (2 ^ R)).filter
          (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)) := fun _ _ _ _ hne =>
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hdisj_ov : Disjoint ((Finset.Icc (kp + 1) R).biUnion
        (fun v => (Finset.range (2 ^ R)).filter
          (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)))
        ((Finset.range (2 ^ R)).filter
          (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c))) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => by
        obtain ⟨_, hv, hjv⟩ := Finset.mem_biUnion.mp h1
        have := (Finset.mem_filter.mp hjv).2; have := (Finset.mem_Icc.mp hv).2
        have := (Finset.mem_filter.mp h2).2; omega
    have hov_eq1 : (1 : ℝ) ≤ (((Finset.range (2 ^ R)).filter
        (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c))).card : ℝ) := by
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.range (2 ^ R))
        (p := fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c))
      have hbi_eq : (Finset.range (2 ^ R)).filter
          (fun j => ¬ R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c)) =
          (Finset.Icc 1 R).biUnion (fun v => (Finset.range (2 ^ R)).filter
            (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
        constructor
        · intro ⟨hj, hn⟩
          have hodd : (x0 + 2 * a * j) % 2 = 1 := by
            rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0]
          exact ⟨_, ⟨(syrOddStepP_spec hp hc hodd).1, by omega⟩, hj, rfl⟩
        · rintro ⟨_, ⟨_, hvR⟩, hj, hv⟩; exact ⟨hj, by omega⟩
      have hcomp_r : (((Finset.range (2 ^ R)).filter
          (fun j => ¬ R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c))).card : ℝ) = (2 : ℝ) ^ R - 1 := by
        rw [hbi_eq, Finset.card_biUnion fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)]
        push_cast
        rw [Finset.sum_congr rfl fun v hv => single_val_card_real hp hc hx0 ha
          (Finset.mem_Icc.mp hv).1 (Finset.mem_Icc.mp hv).2, ← Finset.mul_sum,
          geom_half_tail_sum (a := 0) (R := R) (Nat.zero_le R)]
        field_simp [(by positivity : (2 : ℝ) ^ R ≠ 0)]
      have htot_r : (((Finset.range (2 ^ R)).filter
          (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c))).card : ℝ) +
          (((Finset.range (2 ^ R)).filter
          (fun j => ¬ R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c))).card : ℝ) = (2 : ℝ) ^ R := by
        rw [← Nat.cast_add, htot, Finset.card_range]; norm_cast
      linarith
    have hcard_ge := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hsub_lb)
    rw [Finset.card_union_of_disjoint hdisj_ov, Finset.card_biUnion hdisj_v,
      Nat.cast_add, Nat.cast_sum] at hcard_ge
    rw [Finset.sum_congr rfl fun v hv => single_val_card_real hp hc hx0 ha
      (by have := (Finset.mem_Icc.mp hv).1; omega) (Finset.mem_Icc.mp hv).2,
      ← Finset.mul_sum, geom_half_tail_sum (by omega)] at hcard_ge
    have hcancel : (2 : ℝ) ^ R * (1 / (2 : ℝ) ^ kp - 1 / (2 : ℝ) ^ R) + 1 =
        (1 / (2 : ℝ) ^ kp) * (2 : ℝ) ^ R := by
      field_simp [(by positivity : (2 : ℝ) ^ R ≠ 0)]; ring
    linarith
  have hub : (S.card : ℝ) / (2 : ℝ) ^ R ≤ uDownP p := by
    rw [div_le_iff₀ (by positivity)]
    obtain ⟨hfib, _⟩ := two_adic_step_partition (p := p) (c := c) (x0 := x0) (a := a)
      (R := R) hp hc hx0 ha
    set Sge := S.filter (fun j => kp + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c))
    have hpart : S ⊆
        ((Finset.Icc 1 kp).biUnion
          (fun v => S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v))) ∪ Sge := by
      intro j hj
      have hodd : (x0 + 2 * a * j) % 2 = 1 := by
        rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0]
      have hv1 := (syrOddStepP_spec hp hc hodd).1
      by_cases hle : padicValNat 2 (p * (x0 + 2 * a * j) + c) ≤ kp
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨_, Finset.mem_Icc.mpr ⟨hv1, hle⟩, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, by omega⟩)
    have hfib_bd : ∀ v ∈ Finset.Icc 1 kp,
        ((S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) ≤
          (2 : ℝ) ^ R * ((1 / (2 : ℝ) ^ v) * GDownP p ((2 : ℝ) ^ v / (p : ℝ))) := fun v hv => by
      obtain ⟨hv1, hvkp⟩ := Finset.mem_Icc.mp hv
      have hvR : v ≤ R := by omega
      obtain ⟨yv, hyv_odd, f, hf_map, hf_surj⟩ := hfib v (Finset.mem_Icc.mpr ⟨hv1, hvR⟩)
      set α' : ℝ := (2 : ℝ) ^ v / (p : ℝ)
      have hα'_lt1 : α' < 1 := (div_lt_one hp_pos).mpr
        (by exact_mod_cast lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hvkp) h2kp_lt)
      have hcond' : (p : ℝ) ^ (K - 1) ≤ α' * (2 : ℝ) ^ (R - v) := by
        have h2R : (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) = (2 : ℝ) ^ R := by
          rw [← pow_add, Nat.add_sub_of_le hvR]
        have hpK : (p : ℝ) * (p : ℝ) ^ (K - 1) = (p : ℝ) ^ K := by
          conv_rhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
        dsimp [α']; rw [div_mul_eq_mul_div, h2R, le_div_iff₀ hp_pos]; linarith
      have hsub_f : S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v) ⊆
          ((Finset.range (2 ^ (R - v))).filter (fun q =>
            ∃ t' : ℕ, 1 ≤ t' ∧ t' ≤ K - 1 ∧
              (p : ℝ) ^ t' ≤ α' * (2 : ℝ) ^ syrValSumP p c (yv + 2 * (p * a) * q) t')).image f := by
        intro j hj
        obtain ⟨hjS, hvj⟩ := Finset.mem_filter.mp hj
        obtain ⟨hjR, t, ht1, htK, hle⟩ := Finset.mem_filter.mp hjS
        obtain ⟨q, hq, hfq⟩ := hf_surj j (Finset.mem_range.mp hjR) hvj
        have hstep := (hf_map q hq).2.2; rw [hfq] at hstep
        have ht2 : 2 ≤ t := by
          by_contra hlt; have : t = 1 := by omega
          subst this; simp only [syrValSumP, hvj, add_zero, pow_one] at hle
          have : 1 ≤ α' := (one_le_div hp_pos).mpr (by linarith)
          linarith
        refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,
          t - 1, by omega, by omega, ?_⟩, hfq⟩
        have hS_split : syrValSumP p c (x0 + 2 * a * j) t =
            v + syrValSumP p c (yv + 2 * (p * a) * q) (t - 1) := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega, syrValSumP]
          rw [hvj, hstep]
        rw [hS_split, pow_add] at hle
        conv_lhs at hle => rw [show t = (t - 1) + 1 by omega, pow_succ']
        dsimp [α']; rw [div_mul_eq_mul_div, le_div_iff₀ hp_pos]; linarith
      have hbd := p_ge5_downward_cramer_cylinder hp hp5 hc (K - 1) (R - v) yv (p * a) α'
        hyv_odd (by rw [Nat.mul_mod, hp, ha]) (by positivity) hα'_lt1 hcond'
      have h2R : (2 : ℝ) ^ (R - v) = (2 : ℝ) ^ R * (1 / (2 : ℝ) ^ v) := by
        have hmul : (2 : ℝ) ^ v * (2 : ℝ) ^ (R - v) = (2 : ℝ) ^ R := by
          rw [← pow_add, Nat.add_sub_of_le hvR]
        field_simp [(by positivity : (2 : ℝ) ^ v ≠ 0)]; linarith
      rw [h2R, mul_assoc] at hbd
      exact le_trans (by exact_mod_cast le_trans (Finset.card_le_card hsub_f) Finset.card_image_le) hbd
    have hge_bd : (Sge.card : ℝ) ≤ (2 : ℝ) ^ R * (1 / (2 : ℝ) ^ kp) := by
      have hsub : Sge ⊆ (Finset.range (2 ^ R)).filter
          (fun j => kp + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c)) := fun j hj =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1,
          (Finset.mem_filter.mp hj).2⟩
      have hcard_r : (Sge.card : ℝ) ≤ (((Finset.range (2 ^ R)).filter
          (fun j => kp + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c))).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have hv_bd := val_ge_card_le_real (p := p) (c := c) (R := R) (x0 := x0) (a := a)
        (m := kp + 1) hp hc hx0 ha (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hv_bd
      exact le_trans hcard_r hv_bd
    have hbi : (S.card : ℝ) ≤
        (∑ v ∈ Finset.Icc 1 kp,
          ((S.filter (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ)) +
        (Sge.card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hpart)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right Finset.card_biUnion_le _))
    have htot := add_le_add (Finset.sum_le_sum hfib_bd) hge_bd
    rw [← Finset.mul_sum, ← mul_add] at htot
    calc (S.card : ℝ) ≤ (2 : ℝ) ^ R *
          ((∑ v ∈ Finset.Icc 1 kp, (1 / (2 : ℝ) ^ v) * GDownP p ((2 : ℝ) ^ v / (p : ℝ))) +
            1 / (2 : ℝ) ^ kp) := le_trans hbi htot
      _ = uDownP p * (2 : ℝ) ^ R := by rw [add_comm, hsum_id, mul_comm]
  exact ⟨hsum_id, hstrict, hlb, hub⟩

end PostTaoBridge.OddCWienerHopfDownwardSharpening

/- APAF Bioinformatics | OddCWienerHopfDownwardSharpening.lean | Approved | 2026-12-28 -/
