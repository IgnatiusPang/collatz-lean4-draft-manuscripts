/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseCore
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.SyracuseGeomExpectation
import CollatzAnalytic.Section6ZModFourier
import CollatzSynthesis.FirstPassageBijection
import CollatzSynthesis.FirstPassageStabParams
import CollatzSynthesis.FirstPassageNoneTail

/-!
# `CollatzSynthesis.FirstPassageCoarseCoupling`
-/

namespace CollatzSynthesis

open scoped BigOperators
open Filter CollatzLean CollatzAnalytic
noncomputable section

def GoodCoarseFinset (B z : ℕ) : Finset (List ℕ) :=
  open Classical in
  let L := Nat.log 2 B
  (boundedLists (tk_coarse L) (tK_sum L)).filter (fun l₁ => CoarseValid B z l₁)

theorem mem_goodCoarseFinset_iff {B z : ℕ} {l₁ : List ℕ} :
    l₁ ∈ GoodCoarseFinset B z ↔
      l₁ ∈ boundedLists (tk_coarse (Nat.log 2 B)) (tK_sum (Nat.log 2 B)) ∧ CoarseValid B z l₁ := by
  classical
  unfold GoodCoarseFinset
  simp

def K_coarse (B z : ℕ) : ℝ :=
  let L := Nat.log 2 B
  let k_c := tk_coarse L
  letI := neZero_three_pow k_c
  ∑ l₁ ∈ GoodCoarseFinset B z,
    syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c)) * ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ))

theorem K_coarse_nonneg (B z : ℕ) : 0 ≤ K_coarse B z := by
  unfold K_coarse
  refine Finset.sum_nonneg fun l₁ _ => mul_nonneg (syracIterDist_nonneg _ _ _) (by positivity)

private theorem card_Ico_mod_eq_le (a b Q r : ℕ) (hQ : 1 ≤ Q) :
    (((Finset.Ico a b).filter (fun z => z % Q = r)).card : ℝ) ≤ (b : ℝ) / (Q : ℝ) + 1 := by
  let f : ℕ → ℕ := fun z => z / Q
  have hinj : Set.InjOn f (((Finset.Ico a b).filter (fun z => z % Q = r)) : Set ℕ) := by
    intro x hx y hy heq
    have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hx_div := Nat.div_add_mod x Q
    have hy_div := Nat.div_add_mod y Q
    dsimp [f] at heq
    rw [← hx_div, ← hy_div, heq, hx', hy']
  have himg : Set.MapsTo f (((Finset.Ico a b).filter (fun z => z % Q = r)) : Set ℕ)
      ((Finset.range (b / Q + 1)) : Set ℕ) := by
    intro z hz
    have hzb := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).1).2
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hzb.le)
  have hcard : ((Finset.Ico a b).filter (fun z => z % Q = r)).card ≤ b / Q + 1 := by
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn f himg hinj
  have hdiv_r : ((b / Q : ℕ) : ℝ) ≤ (b : ℝ) / (Q : ℝ) := by
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    rw [le_div_iff₀ hQpos]
    exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le b Q : b / Q * Q ≤ b)
  have hcard_r : (((Finset.Ico a b).filter (fun z => z % Q = r)).card : ℝ) ≤ ((b / Q : ℕ) : ℝ) + 1 := by
    exact_mod_cast hcard
  linarith

private theorem z_mod_three_pow_unique {k₁ k₂ S₁ sc : ℕ} {w : ZMod (3 ^ k₂)} :
    ∃ r₀ : ℕ, ∀ z : ℕ,
      (let z_mid := (2 ^ S₁ * z - sc) / 3 ^ k₁
       sc ≤ 2 ^ S₁ * z ∧ 3 ^ k₁ ∣ (2 ^ S₁ * z - sc) ∧
         (z_mid : ZMod (3 ^ k₂)) = w) →
      z % 3 ^ (k₁ + k₂) = r₀ := by
  have : NeZero (3 ^ (k₁ + k₂)) := neZero_three_pow (k₁ + k₂)
  have : NeZero (3 ^ k₂) := neZero_three_pow k₂
  let P (z : ℕ) : Prop :=
    let z_mid := (2 ^ S₁ * z - sc) / 3 ^ k₁
    sc ≤ 2 ^ S₁ * z ∧ 3 ^ k₁ ∣ (2 ^ S₁ * z - sc) ∧ (z_mid : ZMod (3 ^ k₂)) = w
  by_cases hex : ∃ z₀ : ℕ, P z₀
  · rcases hex with ⟨z₀, hz₀⟩
    refine ⟨z₀ % 3 ^ (k₁ + k₂), fun z hz => ?_⟩
    have hcop : Nat.Coprime (2 ^ S₁) (3 ^ (k₁ + k₂)) :=
      (by decide : Nat.Coprime 2 3).pow S₁ (k₁ + k₂)
    have hunit : IsUnit ((2 ^ S₁ : ℕ) : ZMod (3 ^ (k₁ + k₂))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop
    have heq_rhs : ∀ u : ℕ, P u →
        ((2 ^ S₁ : ℕ) : ZMod (3 ^ (k₁ + k₂))) * (u : ZMod (3 ^ (k₁ + k₂))) =
          ((3 ^ k₁ * w.val + sc : ℕ) : ZMod (3 ^ (k₁ + k₂))) := by
      intro u ⟨hle, hdvd, hw⟩
      set z_mid := (2 ^ S₁ * u - sc) / 3 ^ k₁
      have hdiv_eq : 3 ^ k₁ * z_mid + sc = 2 ^ S₁ * u := by
        calc 3 ^ k₁ * z_mid + sc
            = 3 ^ k₁ * ((2 ^ S₁ * u - sc) / 3 ^ k₁) + sc := rfl
          _ = (2 ^ S₁ * u - sc) + sc := by rw [Nat.mul_div_cancel' hdvd]
          _ = 2 ^ S₁ * u := Nat.sub_add_cancel hle
      have hzmod_eq : (z_mid : ZMod (3 ^ k₂)) = (w.val : ZMod (3 ^ k₂)) := by
        simpa using hw
      have hmod_val : z_mid % 3 ^ k₂ = w.val := by
        have := congrArg ZMod.val hzmod_eq
        simpa [ZMod.val_natCast, ZMod.val_lt] using this
      have hdiv_zmid : z_mid = w.val + 3 ^ k₂ * (z_mid / 3 ^ k₂) := by
        calc z_mid = 3 ^ k₂ * (z_mid / 3 ^ k₂) + z_mid % 3 ^ k₂ := (Nat.div_add_mod z_mid (3 ^ k₂)).symm
          _ = w.val + 3 ^ k₂ * (z_mid / 3 ^ k₂) := by rw [hmod_val, add_comm]
      have hnat_eq : 2 ^ S₁ * u = (3 ^ k₁ * w.val + sc) + 3 ^ (k₁ + k₂) * (z_mid / 3 ^ k₂) := by
        calc 2 ^ S₁ * u = 3 ^ k₁ * z_mid + sc := hdiv_eq.symm
          _ = 3 ^ k₁ * (w.val + 3 ^ k₂ * (z_mid / 3 ^ k₂)) + sc := by conv_lhs => rw [hdiv_zmid]
          _ = (3 ^ k₁ * w.val + sc) + (3 ^ k₁ * 3 ^ k₂) * (z_mid / 3 ^ k₂) := by ring
          _ = (3 ^ k₁ * w.val + sc) + 3 ^ (k₁ + k₂) * (z_mid / 3 ^ k₂) := by rw [← pow_add]
      have hcast := congrArg (Nat.cast : ℕ → ZMod (3 ^ (k₁ + k₂))) hnat_eq
      have hmod0 : ((3 ^ (k₁ + k₂) : ℕ) : ZMod (3 ^ (k₁ + k₂))) = 0 := ZMod.natCast_self _
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hmod0, zero_mul, add_zero] at hcast
      exact hcast
    have hmul_eq : ((2 ^ S₁ : ℕ) : ZMod (3 ^ (k₁ + k₂))) * (z : ZMod (3 ^ (k₁ + k₂))) =
        ((2 ^ S₁ : ℕ) : ZMod (3 ^ (k₁ + k₂))) * (z₀ : ZMod (3 ^ (k₁ + k₂))) := by
      rw [heq_rhs z hz, heq_rhs z₀ hz₀]
    have hz_eq : (z : ZMod (3 ^ (k₁ + k₂))) = (z₀ : ZMod (3 ^ (k₁ + k₂))) :=
      hunit.mul_left_cancel hmul_eq
    have hv := congrArg ZMod.val hz_eq
    simpa [ZMod.val_natCast] using hv
  · refine ⟨0, fun z hz => absurd ⟨z, hz⟩ hex⟩

theorem sum_K_coarse_le {B : ℕ} (hL : 2 ^ 32 ≤ Nat.log 2 B) :
    ∑ z ∈ Finset.Icc 0 B, K_coarse B z ≤ 50 * (tt_log (Nat.log 2 B) : ℝ) := by
  classical
  set L : ℕ := Nat.log 2 B
  set k_c : ℕ := tk_coarse L
  let K_s : ℕ := tK_sum L
  let Q : ℕ := 3 ^ (2 * k_c)
  let a₀ : ℕ := max 1 (3 * B / 2 ^ tD_jump L + 1)
  have : NeZero (3 ^ k_c) := neZero_three_pow k_c
  have : NeZero (3 ^ (k_c + k_c)) := neZero_three_pow (k_c + k_c)
  have hQ_eq : Q = 3 ^ (k_c + k_c) := by dsimp [Q]; ring_nf
  have ha₀_pos : 1 ≤ a₀ := le_max_left 1 _
  have hB_pos : B ≠ 0 := by intro h0; subst h0; exact absurd hL (by decide)
  have hB1 : 1 ≤ B := Nat.pos_of_ne_zero hB_pos
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 hB_pos
  have ha₀_le_B : a₀ ≤ B + 1 := by
    have h2D : 4 ≤ 2 ^ tD_jump L := by
      have : 2 ≤ tD_jump L := by dsimp [tD_jump, tt_log]; omega
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ tD_jump L := Nat.pow_le_pow_right (by decide) this
    have hdiv : 3 * B / 2 ^ tD_jump L < B := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
      nlinarith
    omega
  have hk_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
  have hlog_ba : Real.log (((B + 1 : ℕ) : ℝ) / (a₀ : ℝ)) ≤ (tD_jump L : ℝ) * Real.log 2 + 1 := by
    have ha₀_r_pos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr ha₀_pos
    have h3B_lt : (3 * B : ℝ) < (2 : ℝ) ^ tD_jump L * (a₀ : ℝ) := by
      have hdiv_lt : 3 * B < 2 ^ tD_jump L * (3 * B / 2 ^ tD_jump L + 1) := by
        have := Nat.lt_div_mul_add (by positivity : 0 < 2 ^ tD_jump L) (a := 3 * B)
        linarith [mul_comm (2 ^ tD_jump L) (3 * B / 2 ^ tD_jump L + 1)]
      have ha_ge : 3 * B / 2 ^ tD_jump L + 1 ≤ a₀ := le_max_right _ _
      have hnat : 3 * B < 2 ^ tD_jump L * a₀ := lt_of_lt_of_le hdiv_lt (Nat.mul_le_mul_left _ ha_ge)
      exact_mod_cast hnat
    have hB1_le : ((B + 1 : ℕ) : ℝ) / (a₀ : ℝ) ≤ 2 * (2 : ℝ) ^ tD_jump L := by
      rw [div_le_iff₀ ha₀_r_pos]
      have hB_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
      have ha₀_ge1 : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀_pos
      have h2D_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ tD_jump L := one_le_pow₀ (by norm_num)
      push_cast; nlinarith
    calc Real.log (((B + 1 : ℕ) : ℝ) / (a₀ : ℝ))
        ≤ Real.log (2 * (2 : ℝ) ^ tD_jump L) :=
          Real.log_le_log (div_pos (by positivity) ha₀_r_pos) hB1_le
      _ = Real.log 2 + (tD_jump L : ℝ) * Real.log 2 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ 1 + (tD_jump L : ℝ) * Real.log 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      _ = (tD_jump L : ℝ) * Real.log 2 + 1 := by ring
  have hQ_div_a₀ : 4 * (Q : ℝ) / (a₀ : ℝ) ≤ 1 := by
    have h1m := million_mul_tt_log_le hL
    have hk_le_L : 200 * k_c ≤ L := by
      dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
    have hexpQ : 4 * k_c + tD_jump L + 4 ≤ L := by
      dsimp [tD_jump]; omega
    have hQ_nat : Q ≤ 2 ^ (4 * k_c) := by
      dsimp [Q]; calc 3 ^ (2 * k_c) ≤ 4 ^ (2 * k_c) := Nat.pow_le_pow_left (by decide) _
        _ = (2 ^ 2) ^ (2 * k_c) := by norm_num
        _ = 2 ^ (4 * k_c) := by rw [← pow_mul]; congr 1; ring
    have ha₀_ge : B ≤ 2 ^ tD_jump L * a₀ := by
      have hdiv_lt : 3 * B < 2 ^ tD_jump L * (3 * B / 2 ^ tD_jump L + 1) := by
        have := Nat.lt_div_mul_add (by positivity : 0 < 2 ^ tD_jump L) (a := 3 * B)
        linarith [mul_comm (2 ^ tD_jump L) (3 * B / 2 ^ tD_jump L + 1)]
      have hnat : 3 * B ≤ 2 ^ tD_jump L * a₀ := le_of_lt (lt_of_lt_of_le hdiv_lt (Nat.mul_le_mul_left _ (le_max_right _ _)))
      omega
    have hnat_bd : 4 * Q ≤ a₀ := by
      have h1 : 4 * Q * 2 ^ tD_jump L ≤ 2 ^ L := by
        calc 4 * Q * 2 ^ tD_jump L ≤ 2 ^ 2 * 2 ^ (4 * k_c) * 2 ^ tD_jump L := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hQ_nat)
          _ = 2 ^ (4 * k_c + tD_jump L + 2) := by rw [pow_add, pow_add]; ring
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ tD_jump L * (4 * Q) ≤ 2 ^ tD_jump L * a₀ := by
        rw [mul_comm (2 ^ tD_jump L) (4 * Q)]
        exact le_trans h1 (le_trans h2L ha₀_ge)
      exact Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos (by decide))
    have ha₀_r_pos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr ha₀_pos
    rw [div_le_one ha₀_r_pos]
    exact_mod_cast hnat_bd
  let L_c : Finset (List ℕ) := (boundedLists k_c K_s).filter (fun l₁ => CoarseTupleGood L l₁)
  have hterm_le : ∀ z ∈ Finset.Icc 0 B, ∀ l₁ ∈ GoodCoarseFinset B z,
      syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c)) * ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ)) ≤
        ∑ w : ZMod (3 ^ k_c),
          if (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then
            syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ) * (z : ℝ)⁻¹))
          else 0 := by
    intro z _ l₁ hl₁
    have hcv : CoarseValid B z l₁ := (mem_goodCoarseFinset_iff.mp hl₁).2
    have hp := coarseValid_zMid_props hL hcv
    dsimp only at hp
    have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hcv.1
    have hzmid_pos : (0 : ℝ) < (zMidOf L z l₁ : ℝ) := Nat.cast_pos.mpr hp.1
    have hfrac : (3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ) ≤
        (1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ) * (z : ℝ)⁻¹) := by
      have h2zm : (2 : ℝ) ^ l₁.sum * (z : ℝ) ≤ 2 * (3 : ℝ) ^ k_c * (zMidOf L z l₁ : ℝ) := by
        exact_mod_cast hp.2.2.2.2.2.2
      have hQ_r : (Q : ℝ) = (3 : ℝ) ^ k_c * (3 : ℝ) ^ k_c := by
        dsimp [Q]; rw [show 2 * k_c = k_c + k_c by omega, pow_add]; push_cast; ring
      have hmul : (3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ) * ((2 : ℝ) ^ l₁.sum * (z : ℝ)) ≤
          (2 * (3 : ℝ) ^ k_c * (3 : ℝ) ^ k_c) := by
        calc (3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ) * ((2 : ℝ) ^ l₁.sum * (z : ℝ))
            ≤ (3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ) * (2 * (3 : ℝ) ^ k_c * (zMidOf L z l₁ : ℝ)) :=
              mul_le_mul_of_nonneg_left h2zm (by positivity)
          _ = 2 * (3 : ℝ) ^ k_c * (3 : ℝ) ^ k_c := by field_simp [hzmid_pos.ne']
      calc (3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ)
          = ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ) * ((2 : ℝ) ^ l₁.sum * (z : ℝ))) *
              ((1 / 2 : ℝ) ^ l₁.sum * (z : ℝ)⁻¹) := by
            rw [one_div, inv_pow]; field_simp [hz_pos.ne']
        _ ≤ (2 * (3 : ℝ) ^ k_c * (3 : ℝ) ^ k_c) * ((1 / 2 : ℝ) ^ l₁.sum * (z : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ) * (z : ℝ)⁻¹) := by rw [hQ_r]; ring
    rw [Finset.sum_ite_eq Finset.univ ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c))]
    simp only [Finset.mem_univ, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left hfrac (syracIterDist_nonneg _ _ _)
  have hz_bound : ∀ l₁ ∈ L_c, ∀ w : ZMod (3 ^ k_c),
      (∑ z ∈ Finset.Icc 0 B,
        if CoarseValid B z l₁ ∧ (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then
          (z : ℝ)⁻¹
        else 0) ≤ 22 * (tt_log L : ℝ) / (Q : ℝ) := by
    intro l₁ hl₁ w
    have hcg : CoarseTupleGood L l₁ := (Finset.mem_filter.mp hl₁).2
    obtain ⟨r₀, hr₀⟩ := z_mod_three_pow_unique (k₁ := k_c) (k₂ := k_c) (S₁ := l₁.sum)
      (sc := syracIterScaledNat l₁.sum l₁) (w := w)
    have hsub_z : (Finset.Icc 0 B).filter (fun z => CoarseValid B z l₁ ∧ (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w) ⊆
        (Finset.Ico a₀ (B + 1)).filter (fun z => z % Q = r₀ % Q) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hz_icc, hcv, hw⟩
      have hzp := coarseValid_zMid_props hL hcv
      have heq_sc : 3 ^ k_c * zMidOf L z l₁ + syracIterScaledNat l₁.sum l₁ = 2 ^ l₁.sum * z := hzp.2.2.2.2.1
      have hz_ico : z ∈ Finset.Ico a₀ (B + 1) := by
        rw [Finset.mem_Ico]
        have hzB := (Finset.mem_Icc.mp hz_icc).2
        have hjump_comm : 3 * B < z * 2 ^ tD_jump L := by
          rw [mul_comm z]; exact hcv.2.2.2.1
        have hdiv : 3 * B / 2 ^ tD_jump L + 1 ≤ z :=
          Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hjump_comm)
        exact ⟨max_le hcv.1 hdiv, Nat.lt_succ_of_le hzB⟩
      have hdvd : 3 ^ k_c ∣ (2 ^ l₁.sum * z - syracIterScaledNat l₁.sum l₁) := by
        refine ⟨zMidOf L z l₁, ?_⟩
        rw [← heq_sc, Nat.add_sub_cancel, mul_comm]
      have hsc_le : syracIterScaledNat l₁.sum l₁ ≤ 2 ^ l₁.sum * z :=
        le_trans (Nat.le_add_left _ _) heq_sc.le
      have hz_mod := hr₀ z ⟨hsc_le, hdvd, hw⟩
      rw [← hQ_eq] at hz_mod
      exact Finset.mem_filter.mpr ⟨hz_ico, by rw [← hz_mod, Nat.mod_mod]⟩
    have hsum_step := sum_mod_step_inv_le (a := a₀) (b := B + 1) (Q := Q) ha₀_pos ha₀_le_B
      (Nat.pow_pos (by decide)) r₀
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have ha₀_r_pos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr ha₀_pos
    have hsum_le : (∑ z ∈ Finset.Icc 0 B,
        if CoarseValid B z l₁ ∧ (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then (z : ℝ)⁻¹ else 0) ≤
        (1 / (Q : ℝ)) * Real.log (((B + 1 : ℕ) : ℝ) / (a₀ : ℝ)) + 2 / (a₀ : ℝ) := by
      rw [← Finset.sum_filter]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_z
        (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))) ?_
      refine le_trans hsum_step (le_of_eq ?_)
      field_simp [hQpos.ne', ha₀_r_pos.ne']
    have hlog_le : Real.log (((B + 1 : ℕ) : ℝ) / (a₀ : ℝ)) ≤ 20 * (tt_log L : ℝ) + 1 := by
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hdj : (tD_jump L : ℝ) = 20 * (tt_log L : ℝ) := by dsimp [tD_jump]; push_cast; ring
      have : (tD_jump L : ℝ) * Real.log 2 ≤ 20 * (tt_log L : ℝ) * 1 := by
        rw [← hdj]
        exact mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
      linarith
    have hterm2 : 2 / (a₀ : ℝ) ≤ (1 / 2) / (Q : ℝ) := by
      have ha₀_r_pos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr ha₀_pos
      have h4Q_le : 4 * (Q : ℝ) ≤ (a₀ : ℝ) := (div_le_one ha₀_r_pos).mp hQ_div_a₀
      rw [div_le_div_iff₀ ha₀_r_pos hQpos]
      linarith
    have hterm1 : (1 / (Q : ℝ)) * Real.log (((B + 1 : ℕ) : ℝ) / (a₀ : ℝ)) ≤
        (20 * (tt_log L : ℝ) + 1) / (Q : ℝ) := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hlog_le hQpos.le
    have htt_ge : (1 : ℝ) ≤ (tt_log L : ℝ) := by exact_mod_cast (by dsimp [tt_log]; omega : 1 ≤ tt_log L)
    calc (∑ z ∈ Finset.Icc 0 B,
          if CoarseValid B z l₁ ∧ (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then (z : ℝ)⁻¹ else 0)
        ≤ (1 / (Q : ℝ)) * Real.log (((B + 1 : ℕ) : ℝ) / (a₀ : ℝ)) + 2 / (a₀ : ℝ) := hsum_le
      _ ≤ (20 * (tt_log L : ℝ) + 1) / (Q : ℝ) + (1 / 2) / (Q : ℝ) := add_le_add hterm1 hterm2
      _ = (20 * (tt_log L : ℝ) + 3 / 2) / (Q : ℝ) := by ring
      _ ≤ 22 * (tt_log L : ℝ) / (Q : ℝ) := div_le_div_of_nonneg_right (by linarith) hQpos.le
  have hKc_le : ∑ z ∈ Finset.Icc 0 B, K_coarse B z ≤
      ∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ k_c),
        syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ))) *
          ∑ z ∈ Finset.Icc 0 B,
            (if CoarseValid B z l₁ ∧ (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then (z : ℝ)⁻¹ else 0) := by
    calc ∑ z ∈ Finset.Icc 0 B, K_coarse B z
        ≤ ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ L_c,
            if CoarseValid B z l₁ then
              ∑ w : ZMod (3 ^ k_c),
                if (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then
                  syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ) * (z : ℝ)⁻¹))
                else 0
            else 0 := by
          refine Finset.sum_le_sum fun z hz => ?_
          unfold K_coarse
          have hsub_gl : GoodCoarseFinset B z ⊆ L_c := by
            intro l₁ hl₁
            rcases mem_goodCoarseFinset_iff.mp hl₁ with ⟨hmem, hcv⟩
            exact Finset.mem_filter.mpr ⟨hmem, hcv.2.2.2.2.1⟩
          have h1 : ∑ l₁ ∈ GoodCoarseFinset B z,
              syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c)) * ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ)) ≤
              ∑ l₁ ∈ GoodCoarseFinset B z,
                if CoarseValid B z l₁ then
                  ∑ w : ZMod (3 ^ k_c),
                    if (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then
                      syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ) * (z : ℝ)⁻¹))
                    else 0
                else 0 := by
            refine Finset.sum_le_sum fun l₁ hl₁ => ?_
            have hcv := (mem_goodCoarseFinset_iff.mp hl₁).2
            simp only [hcv, ↓reduceIte]
            exact hterm_le z hz l₁ hl₁
          have h2 : ∑ l₁ ∈ GoodCoarseFinset B z,
              (if CoarseValid B z l₁ then
                ∑ w : ZMod (3 ^ k_c),
                  if (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then
                    syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ) * (z : ℝ)⁻¹))
                  else 0
              else 0) ≤
              ∑ l₁ ∈ L_c,
                if CoarseValid B z l₁ then
                  ∑ w : ZMod (3 ^ k_c),
                    if (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then
                      syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ) * (z : ℝ)⁻¹))
                    else 0
                else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub_gl fun l₁ _ _ => ?_
            split_ifs
            · exact Finset.sum_nonneg fun w _ => by
                split_ifs
                · exact mul_nonneg (syracIterDist_nonneg _ _ _) (by positivity)
                · exact le_rfl
            · exact le_rfl
          exact le_trans h1 h2
      _ = ∑ l₁ ∈ L_c, ∑ z ∈ Finset.Icc 0 B, ∑ w : ZMod (3 ^ k_c),
            if CoarseValid B z l₁ ∧ (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then
              syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ))) * (z : ℝ)⁻¹
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun z _ => ?_
          by_cases hcv : CoarseValid B z l₁
          · simp only [hcv, true_and, ↓reduceIte]
            refine Finset.sum_congr rfl fun w _ => ?_
            split_ifs <;> ring
          · simp [hcv]
      _ = ∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ k_c), ∑ z ∈ Finset.Icc 0 B,
            if CoarseValid B z l₁ ∧ (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then
              syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ))) * (z : ℝ)⁻¹
            else 0 := by
          refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_comm
      _ = ∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ k_c),
            syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ))) *
              ∑ z ∈ Finset.Icc 0 B,
                (if CoarseValid B z l₁ ∧ (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then (z : ℝ)⁻¹ else 0) := by
          refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          split_ifs <;> ring
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hfactor :
      (∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ k_c),
        syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ))) *
          (22 * (tt_log L : ℝ) / (Q : ℝ))) =
        (∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum) * (∑ w : ZMod (3 ^ k_c), syracIterDist k_c k_c w) *
          (44 * (tt_log L : ℝ)) := by
    have h44 : ∀ l₁ : List ℕ, ∀ w : ZMod (3 ^ k_c),
        syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ))) * (22 * (tt_log L : ℝ) / (Q : ℝ)) =
          ((1 / 2 : ℝ) ^ l₁.sum * (syracIterDist k_c k_c w * (44 * (tt_log L : ℝ)))) := by
      intro l₁ w; field_simp [hQpos.ne']; ring
    simp_rw [h44, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hbd_main : ∑ z ∈ Finset.Icc 0 B, K_coarse B z ≤
      (∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum) * (∑ w : ZMod (3 ^ k_c), syracIterDist k_c k_c w) *
        (44 * (tt_log L : ℝ)) := by
    refine le_trans hKc_le (le_trans ?_ hfactor.le)
    refine Finset.sum_le_sum fun l₁ hl₁ => Finset.sum_le_sum fun w _ => ?_
    exact mul_le_mul_of_nonneg_left (hz_bound l₁ hl₁ w)
      (mul_nonneg (syracIterDist_nonneg _ _ _) (by positivity))
  have hw_sum : ∑ w : ZMod (3 ^ k_c), syracIterDist k_c k_c w = 1 := syracIterDist_sum_eq_one k_c k_c
  have hl1_sum : ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum ≤ 1 := by
    calc ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum
        ≤ ∑ l₁ ∈ boundedLists k_c K_s, (1 / 2 : ℝ) ^ l₁.sum * 1 := by
          have hsub : L_c ⊆ boundedLists k_c K_s := Finset.filter_subset _ _
          have h1 : ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum ≤ ∑ l₁ ∈ boundedLists k_c K_s, (1 / 2 : ℝ) ^ l₁.sum :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          simpa using h1
      _ ≤ geomRealTupleExpect k_c (fun _ => 1) :=
          sum_boundedLists_le_geomRealTupleExpect k_c K_s _ (fun _ _ _ => by norm_num)
      _ = 1 := geomRealTupleExpect_const_one k_c
  rw [hw_sum, mul_one] at hbd_main
  have htt_nn : 0 ≤ (tt_log L : ℝ) := by positivity
  calc ∑ z ∈ Finset.Icc 0 B, K_coarse B z
      ≤ (∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum) * (44 * (tt_log L : ℝ)) := hbd_main
    _ ≤ 1 * (44 * (tt_log L : ℝ)) := mul_le_mul_of_nonneg_right hl1_sum (by positivity)
    _ = 44 * (tt_log L : ℝ) := one_mul _
    _ ≤ 50 * (tt_log L : ℝ) := by linarith

theorem sum_z_l1_zmid_error_le {B m' : ℕ} (hL : 2 ^ 32 ≤ Nat.log 2 B)
    (_hm_lo : 1 ≤ m') (hm_hi : m' ≤ tM_max (Nat.log 2 B))
    (errFun : ZMod (3 ^ m') → ℝ) (herr_nn : ∀ w, 0 ≤ errFun w) :
    let L := Nat.log 2 B
    letI := neZero_three_pow m'
    ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z,
      ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * errFun ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) ≤
        2 * (2 : ℝ) ^ tD_jump L * ∑ w : ZMod (3 ^ m'), errFun w := by
  classical
  dsimp only
  set L : ℕ := Nat.log 2 B
  let k_c : ℕ := tk_coarse L
  let K_s : ℕ := tK_sum L
  let Q : ℕ := 3 ^ (k_c + m')
  have : NeZero (3 ^ m') := neZero_three_pow m'
  have : NeZero (3 ^ (k_c + m')) := neZero_three_pow (k_c + m')
  have hk_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
  have hQ_le_halfB : Q ≤ B / 2 := by
    have h1 := three_pow_kc_add_Mmax_le_half_B hL
    have hexp : k_c + m' ≤ tk_coarse L + tM_max L := by
      dsimp [k_c]; exact Nat.add_le_add_left hm_hi _
    exact le_trans (Nat.pow_le_pow_right (by decide) hexp) h1
  have hB_pos : 1 ≤ B := by
    have : B ≠ 0 := by intro h0; subst h0; exact absurd hL (by decide)
    omega
  have hQ_pos : 1 ≤ Q := Nat.pow_pos (by decide)
  let L_c : Finset (List ℕ) := (boundedLists k_c K_s).filter (fun l₁ => CoarseTupleGood L l₁)
  have hcount_bd : ∀ l₁ ∈ L_c, ∀ w : ZMod (3 ^ m'),
      (((Finset.Icc 0 B).filter (fun z => CoarseValid B z l₁ ∧
          ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w)).card : ℝ) ≤
        2 * (B : ℝ) / (Q : ℝ) := by
    intro l₁ hl₁ w
    obtain ⟨r₀, hr₀⟩ := z_mod_three_pow_unique (k₁ := k_c) (k₂ := m') (S₁ := l₁.sum)
      (sc := syracIterScaledNat l₁.sum l₁) (w := w)
    have hsub : (Finset.Icc 0 B).filter (fun z => CoarseValid B z l₁ ∧
        ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w) ⊆
        (Finset.Ico 0 (B + 1)).filter (fun z => z % Q = r₀) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hz_icc, hcv, hw⟩
      have hzp := coarseValid_zMid_props hL hcv
      have heq_sc : 3 ^ k_c * zMidOf L z l₁ + syracIterScaledNat l₁.sum l₁ = 2 ^ l₁.sum * z := hzp.2.2.2.2.1
      have hdvd : 3 ^ k_c ∣ (2 ^ l₁.sum * z - syracIterScaledNat l₁.sum l₁) := by
        refine ⟨zMidOf L z l₁, ?_⟩
        rw [← heq_sc, Nat.add_sub_cancel, mul_comm]
      have hsc_le : syracIterScaledNat l₁.sum l₁ ≤ 2 ^ l₁.sum * z :=
        le_trans (Nat.le_add_left _ _) heq_sc.le
      have hz_ico : z ∈ Finset.Ico 0 (B + 1) :=
        Finset.mem_Ico.mpr ⟨Nat.zero_le z, Nat.lt_succ_of_le (Finset.mem_Icc.mp hz_icc).2⟩
      exact Finset.mem_filter.mpr ⟨hz_ico, hr₀ z ⟨hsc_le, hdvd, hw⟩⟩
    have hcard1 : (((Finset.Icc 0 B).filter (fun z => CoarseValid B z l₁ ∧
        ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w)).card : ℝ) ≤
        (((Finset.Ico 0 (B + 1)).filter (fun z => z % Q = r₀)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hcard2 := card_Ico_mod_eq_le 0 (B + 1) Q r₀ hQ_pos
    have hQr_mul : 2 * Q ≤ B := by
      have := hQ_le_halfB; omega
    have hQr : (Q : ℝ) ≤ (B : ℝ) / 2 := by
      have h' : 2 * (Q : ℝ) ≤ (B : ℝ) := by exact_mod_cast hQr_mul
      linarith
    have hQr_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
    have h1_le : (1 : ℝ) ≤ (B : ℝ) / (2 * (Q : ℝ)) := by
      rw [one_le_div (by positivity)]; linarith
    have hB1 : ((B + 1 : ℕ) : ℝ) / (Q : ℝ) + 1 ≤ 2 * (B : ℝ) / (Q : ℝ) := by
      have hsub2 : ((B + 1 : ℕ) : ℝ) / (Q : ℝ) = (B : ℝ) / (Q : ℝ) + 1 / (Q : ℝ) := by
        push_cast; rw [add_div]
      have hQ1 : 1 / (Q : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hQ_pos) (by positivity)
      have h2Q : (2 : ℝ) ≤ (B : ℝ) / (Q : ℝ) := by
        rw [le_div_iff₀ hQr_pos]; linarith
      have heq2 : 2 * (B : ℝ) / (Q : ℝ) = (B : ℝ) / (Q : ℝ) + (B : ℝ) / (Q : ℝ) := by ring
      linarith
    exact le_trans hcard1 (le_trans hcard2 hB1)
  have hpoint_bd : ∀ z ∈ Finset.Icc 0 B, ∀ l₁ ∈ GoodCoarseFinset B z,
      (3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ) ≤
        2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ)) := by
    intro z hz l₁ hl₁
    have hcv := (mem_goodCoarseFinset_iff.mp hl₁).2
    have hzp := coarseValid_zMid_props hL hcv
    dsimp only at hzp
    have hzmid_pos : (0 : ℝ) < (zMidOf L z l₁ : ℝ) := Nat.cast_pos.mpr hzp.1
    have h2zm : (2 : ℝ) ^ l₁.sum * (z : ℝ) ≤ 2 * (3 : ℝ) ^ k_c * (zMidOf L z l₁ : ℝ) := by
      exact_mod_cast hzp.2.2.2.2.2.2
    have h3B_le : 3 * (B : ℝ) ≤ (2 : ℝ) ^ tD_jump L * (z : ℝ) := by
      exact_mod_cast hcv.2.2.2.1.le
    have hB_r_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
    have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hcv.1
    have hQ_r : (Q : ℝ) = (3 : ℝ) ^ k_c * (3 : ℝ) ^ m' := by
      dsimp [Q]; rw [pow_add]; push_cast; ring
    have h1 : (3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ) ≤
        2 * (3 : ℝ) ^ k_c * (3 : ℝ) ^ m' * (1 / 2 : ℝ) ^ l₁.sum / (z : ℝ) := by
      rw [div_le_div_iff₀ hzmid_pos hz_pos]
      calc (3 : ℝ) ^ m' * (z : ℝ)
          = (3 : ℝ) ^ m' * ((1 / 2 : ℝ) ^ l₁.sum * ((2 : ℝ) ^ l₁.sum * (z : ℝ))) := by
            rw [one_div, inv_pow, inv_mul_cancel_left₀ (by positivity)]
        _ ≤ (3 : ℝ) ^ m' * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (3 : ℝ) ^ k_c * (zMidOf L z l₁ : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2zm (by positivity)) (by positivity)
        _ = 2 * (3 : ℝ) ^ k_c * (3 : ℝ) ^ m' * (1 / 2 : ℝ) ^ l₁.sum * (zMidOf L z l₁ : ℝ) := by ring
    have h2 : 2 * (3 : ℝ) ^ k_c * (3 : ℝ) ^ m' * (1 / 2 : ℝ) ^ l₁.sum / (z : ℝ) ≤
        2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ)) := by
      rw [mul_assoc (2 : ℝ) ((3 : ℝ) ^ k_c) ((3 : ℝ) ^ m'), ← hQ_r, div_le_div_iff₀ hz_pos (by positivity)]
      calc 2 * (Q : ℝ) * (1 / 2 : ℝ) ^ l₁.sum * (3 * (B : ℝ))
          ≤ 2 * (Q : ℝ) * (1 / 2 : ℝ) ^ l₁.sum * ((2 : ℝ) ^ tD_jump L * (z : ℝ)) :=
            mul_le_mul_of_nonneg_left h3B_le (by positivity)
        _ = 2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum * (z : ℝ) := by ring
    exact le_trans h1 h2
  have hmain_swap :
      ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z,
        ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * errFun ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) ≤
      ∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ m'),
        (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w *
          (((Finset.Icc 0 B).filter (fun z => CoarseValid B z l₁ ∧
            ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w)).card : ℝ) := by
    have h1 :
        ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z,
          ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * errFun ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) ≤
        ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ L_c,
          if CoarseValid B z l₁ then
            ∑ w : ZMod (3 ^ m'),
              if ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w then
                (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w
              else 0
          else 0 := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hsub_gl : GoodCoarseFinset B z ⊆ L_c := by
        intro l₁ hl₁; rcases mem_goodCoarseFinset_iff.mp hl₁ with ⟨hmem, hcv⟩
        exact Finset.mem_filter.mpr ⟨hmem, hcv.2.2.2.2.1⟩
      have ha : ∑ l₁ ∈ GoodCoarseFinset B z,
          ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * errFun ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) ≤
          ∑ l₁ ∈ GoodCoarseFinset B z,
            if CoarseValid B z l₁ then
              ∑ w : ZMod (3 ^ m'),
                if ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w then
                  (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w
                else 0
            else 0 := by
        refine Finset.sum_le_sum fun l₁ hl₁ => ?_
        have hcv := (mem_goodCoarseFinset_iff.mp hl₁).2
        simp only [hcv, ↓reduceIte, Finset.sum_ite_eq Finset.univ ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')),
          Finset.mem_univ]
        exact mul_le_mul_of_nonneg_right (hpoint_bd z hz l₁ hl₁) (herr_nn _)
      have hb : ∑ l₁ ∈ GoodCoarseFinset B z,
          (if CoarseValid B z l₁ then
            ∑ w : ZMod (3 ^ m'),
              if ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w then
                (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w
              else 0
          else 0) ≤
          ∑ l₁ ∈ L_c,
            if CoarseValid B z l₁ then
              ∑ w : ZMod (3 ^ m'),
                if ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w then
                  (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w
                else 0
            else 0 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub_gl fun l₁ _ _ => ?_
        split_ifs
        · exact Finset.sum_nonneg fun w _ => by
            split_ifs
            · exact mul_nonneg (by positivity) (herr_nn _)
            · exact le_rfl
        · exact le_rfl
      exact le_trans ha hb
    refine le_trans h1 (le_of_eq ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    calc ∑ z ∈ Finset.Icc 0 B,
          (if CoarseValid B z l₁ then
            ∑ w : ZMod (3 ^ m'),
              if ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w then
                (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w
              else 0
          else 0)
        = ∑ z ∈ Finset.Icc 0 B, ∑ w : ZMod (3 ^ m'),
            if CoarseValid B z l₁ ∧ ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w then
              (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w
            else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hcv : CoarseValid B z l₁
          · simp [hcv]
          · simp [hcv]
      _ = ∑ w : ZMod (3 ^ m'), ∑ z ∈ Finset.Icc 0 B,
            if CoarseValid B z l₁ ∧ ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w then
              (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w
            else 0 := Finset.sum_comm
      _ = ∑ w : ZMod (3 ^ m'),
            (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w *
              (((Finset.Icc 0 B).filter (fun z => CoarseValid B z l₁ ∧
                ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w)).card : ℝ) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hB_r_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  have hQr_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hl1_sum : ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum ≤ 1 := by
    calc ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum
        ≤ ∑ l₁ ∈ boundedLists k_c K_s, (1 / 2 : ℝ) ^ l₁.sum * 1 := by
          have h1 : ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum ≤ ∑ l₁ ∈ boundedLists k_c K_s, (1 / 2 : ℝ) ^ l₁.sum :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          simpa using h1
      _ ≤ geomRealTupleExpect k_c (fun _ => 1) :=
          sum_boundedLists_le_geomRealTupleExpect k_c K_s _ (fun _ _ _ => by norm_num)
      _ = 1 := geomRealTupleExpect_const_one k_c
  have herr_sum_nn : 0 ≤ ∑ w : ZMod (3 ^ m'), errFun w := Finset.sum_nonneg fun w _ => herr_nn w
  calc ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z,
        ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * errFun ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))
      ≤ ∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ m'),
          (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w *
            (2 * (B : ℝ) / (Q : ℝ)) := by
        refine le_trans hmain_swap (Finset.sum_le_sum fun l₁ hl₁ => Finset.sum_le_sum fun w _ => ?_)
        exact mul_le_mul_of_nonneg_left (hcount_bd l₁ hl₁ w) (mul_nonneg (by positivity) (herr_nn w))
    _ = (∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum) *
          ((4 / 3 : ℝ) * (2 : ℝ) ^ tD_jump L * ∑ w : ZMod (3 ^ m'), errFun w) := by
        have heq : ∀ l₁ : List ℕ, ∀ w : ZMod (3 ^ m'),
            (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w *
              (2 * (B : ℝ) / (Q : ℝ)) =
            (1 / 2 : ℝ) ^ l₁.sum * ((4 / 3 : ℝ) * (2 : ℝ) ^ tD_jump L * errFun w) := by
          intro l₁ w; field_simp [hB_r_pos.ne', hQr_pos.ne']; ring
        simp_rw [heq, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 1 * ((4 / 3 : ℝ) * (2 : ℝ) ^ tD_jump L * ∑ w : ZMod (3 ^ m'), errFun w) :=
        mul_le_mul_of_nonneg_right hl1_sum (by positivity)
    _ ≤ 2 * (2 : ℝ) ^ tD_jump L * ∑ w : ZMod (3 ^ m'), errFun w := by
        have h2nn : 0 ≤ (2 : ℝ) ^ tD_jump L * ∑ w : ZMod (3 ^ m'), errFun w :=
          mul_nonneg (by positivity) herr_sum_nn
        linarith

end
end CollatzSynthesis

/- APAF Bioinformatics | FirstPassageCoarseCoupling.lean | Approved | 2026-12-07 -/
