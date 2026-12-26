/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCFirstPassageNoneTailCore

/-!
# Odd-`c` First-Passage Coarse Coupling & `syracIterDist` (`1A-ii` Phase 3 / `#252`)

Ports `FirstPassageCoarseCoupling.lean` into `PostTaoBridge` for arbitrary odd `c ≥ 1, 3 ∤ c`,
including the `3` tiny self-contained `syracIterDist` lemmas (`nonneg`, `sum_eq_one`, `eq_of_le`)
wrapping `TwistedRealGeomChernoff.geomRealTupleExpect` directly with zero cross-repo imports.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCFirstPassageCoarseCouplingCore

open scoped BigOperators
open Filter
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCFirstPassageShellBadTailCore
open PostTaoBridge.OddCFirstPassageNoneTailCore

noncomputable section

/-! ## 1. Self-Contained `syracIterDist` API (Zero Cross-Repo Imports) -/

/-- `m`-step Syracuse offset distribution projected to `ZMod (3 ^ k)`. -/
def syracIterDist (m k : ℕ) (w : ZMod (3 ^ k)) : ℝ :=
  have := neZero_three_pow k
  geomRealTupleExpect m (fun l => if syracIterOffset (halfMod3Pow k) l = w then 1 else 0)

theorem syracIterDist_nonneg (m k : ℕ) (w : ZMod (3 ^ k)) : 0 ≤ syracIterDist m k w := by
  unfold syracIterDist
  exact geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num

theorem syracIterDist_sum_eq_one (m k : ℕ) :
    have := neZero_three_pow k
    ∑ w : ZMod (3 ^ k), syracIterDist m k w = 1 := by
  have : NeZero (3 ^ k) := neZero_three_pow k
  dsimp only
  unfold syracIterDist
  rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ m 1 (by norm_num)
    (fun w l => if syracIterOffset (halfMod3Pow k) l = w then (1 : ℝ) else 0)
    (fun _ _ _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
  have hfn : (fun l => ∑ w : ZMod (3 ^ k),
      if syracIterOffset (halfMod3Pow k) l = w then (1 : ℝ) else 0) = fun _ => 1 := by
    funext l; simp [Finset.sum_ite_eq]
  rw [hfn, geomRealTupleExpect_const_one]

/-- Projective stabilisation: `syracIterDist m k = syracIterDist k k` for every `k ≤ m`. -/
theorem syracIterDist_eq_of_le {m k : ℕ} (hkm : k ≤ m) (w : ZMod (3 ^ k)) :
    syracIterDist m k w = syracIterDist k k w := by
  have : NeZero (3 ^ k) := neZero_three_pow k
  unfold syracIterDist
  have hrew : ∀ (l₁ l₂ : List ℕ), l₁.length = k →
      syracIterOffset (halfMod3Pow k) (l₁ ++ l₂) = syracIterOffset (halfMod3Pow k) l₁ := by
    intro l₁ l₂ hlen
    rw [syracIterOffset_append, hlen,
      show (3 : ZMod (3 ^ k)) ^ k = 0 by exact_mod_cast ZMod.natCast_self (3 ^ k),
      zero_mul, zero_mul, add_zero]
  have hm_eq : m = k + (m - k) := by omega
  conv_lhs => rw [hm_eq]
  rw [geomRealTupleExpect_congr_len (k + (m - k)) _
      (fun l => if syracIterOffset (halfMod3Pow k) (l.take k ++ l.drop k) = w then 1 else 0)
      (fun l _ _ => by rw [List.take_append_drop]),
    geomRealTupleExpect_append_split k (m - k)
      (fun l₁ l₂ => if syracIterOffset (halfMod3Pow k) (l₁ ++ l₂) = w then 1 else 0)]
  refine geomRealTupleExpect_congr_len k _ _ fun l₁ hlen _ => ?_
  have hinner : (fun l₂ : List ℕ => if syracIterOffset (halfMod3Pow k) (l₁ ++ l₂) = w then (1 : ℝ) else 0) =
      fun _ => (if syracIterOffset (halfMod3Pow k) l₁ = w then (1 : ℝ) else 0) := by
    funext l₂; rw [hrew l₁ l₂ hlen]
  rw [hinner]
  rw [show (fun _ : List ℕ => if syracIterOffset (halfMod3Pow k) l₁ = w then (1 : ℝ) else 0) =
      fun _ => (if syracIterOffset (halfMod3Pow k) l₁ = w then (1 : ℝ) else 0) * 1 by funext _; ring,
    geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]

/-- Helper: `geomRealExpect` of a constant function. -/
theorem geomRealExpect_const (a : ℝ) : geomRealExpect (fun _ => a) = a := by
  rw [show (fun _ : ℕ => a) = fun _ => a * 1 by funext _; ring,
    geomRealExpect_mul_left, geomRealExpect_const_one, mul_one]

/-- Helper: tail probability `P(X ≥ k) = (1/2) ^ (k - 1)` for `X ~ Geom(1/2)`. -/
theorem geomRealExpect_tail_ge (k : ℕ) (hk : 1 ≤ k) :
    geomRealExpect (fun a => if k ≤ a then (1 : ℝ) else 0) = (1 / 2 : ℝ) ^ (k - 1) := by
  unfold geomRealExpect
  have hsplit : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * (if k ≤ j + 1 then (1 : ℝ) else 0)) =
      ∑' t : ℕ, (1 / 2 : ℝ) ^ (t + (k - 1) + 1) * (if k ≤ t + (k - 1) + 1 then (1 : ℝ) else 0) := by
    have hsum : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * (if k ≤ j + 1 then (1 : ℝ) else 0)) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun j => by
          have h1 : (if k ≤ j + 1 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
          calc (1 / 2 : ℝ) ^ (j + 1) * (if k ≤ j + 1 then (1 : ℝ) else 0)
              ≤ (1 / 2 : ℝ) ^ (j + 1) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by rw [mul_one, pow_succ'])
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ))
    rw [← hsum.sum_add_tsum_nat_add (k - 1)]
    have hzero : ∑ j ∈ Finset.range (k - 1),
        (1 / 2 : ℝ) ^ (j + 1) * (if k ≤ j + 1 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [ite_eq_right (by have := Finset.mem_range.mp hj; omega), mul_zero]
    rw [hzero, zero_add]
  rw [hsplit]
  have hrw : (fun t : ℕ => (1 / 2 : ℝ) ^ (t + (k - 1) + 1) * (if k ≤ t + (k - 1) + 1 then (1 : ℝ) else 0)) =
      fun t => (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ t := funext fun t => by
    rw [ite_eq_left (by omega), mul_one, show t + (k - 1) + 1 = k + t by omega, pow_add]
  rw [hrw, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    show (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) by
      rw [← pow_succ, Nat.sub_add_cancel hk]]; ring

/-! ## 2. Odd-`c` `GoodCoarseFinsetC` & `K_coarseC` -/

def GoodCoarseFinsetC (c B z : ℕ) (hc3 : c % 3 ≠ 0) : Finset (List ℕ) :=
  open Classical in
  let L := Nat.log 2 B
  (boundedLists (tk_coarse L) (tK_sum L)).filter (fun l₁ => CoarseValidC c B z hc3 l₁)

theorem mem_goodCoarseFinsetC_iff {c B z : ℕ} {hc3 : c % 3 ≠ 0} {l₁ : List ℕ} :
    l₁ ∈ GoodCoarseFinsetC c B z hc3 ↔
      l₁ ∈ boundedLists (tk_coarse (Nat.log 2 B)) (tK_sum (Nat.log 2 B)) ∧
        CoarseValidC c B z hc3 l₁ := by
  classical
  unfold GoodCoarseFinsetC
  simp

def K_coarseC (c B z : ℕ) (hc3 : c % 3 ≠ 0) : ℝ :=
  let L := Nat.log 2 B; let k_c := tk_coarse L
  letI := neZero_three_pow k_c
  ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3,
    syracIterDist k_c k_c
        ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c))) *
      ((3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ))

theorem K_coarseC_nonneg (c B z : ℕ) (hc3 : c % 3 ≠ 0) : 0 ≤ K_coarseC c B z hc3 :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (syracIterDist_nonneg _ _ _) (by positivity)

private theorem card_Ico_mod_eq_le (a b Q r : ℕ) (hQ : 1 ≤ Q) :
    (((Finset.Ico a b).filter (fun z => z % Q = r)).card : ℝ) ≤ (b : ℝ) / (Q : ℝ) + 1 := by
  have hinj : Set.InjOn (fun z => z / Q) (((Finset.Ico a b).filter (fun z => z % Q = r)) : Set ℕ) :=
    fun x hx y hy heq => by
      have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      dsimp only at heq
      rw [← Nat.div_add_mod x Q, ← Nat.div_add_mod y Q, heq, hx', hy']
  have himg : Set.MapsTo (fun z => z / Q) (((Finset.Ico a b).filter (fun z => z % Q = r)) : Set ℕ)
      ((Finset.range (b / Q + 1)) : Set ℕ) := fun z hz =>
    Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).1).2.le)))
  have hcard : (((Finset.Ico a b).filter (fun z => z % Q = r)).card : ℝ) ≤ ((b / Q : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by simpa [Finset.card_range] using Finset.card_le_card_of_injOn _ himg hinj :
      ((Finset.Ico a b).filter (fun z => z % Q = r)).card ≤ b / Q + 1)
  have hdiv_r : ((b / Q : ℕ) : ℝ) ≤ (b : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hQ)]
    exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le b Q : b / Q * Q ≤ b)
  linarith

private theorem z_mod_three_pow_unique {k₁ k₂ S₁ sc : ℕ} {w : ZMod (3 ^ k₂)} :
    ∃ r₀ : ℕ, ∀ z : ℕ,
      (let z_mid := (2 ^ S₁ * z - sc) / 3 ^ k₁
       sc ≤ 2 ^ S₁ * z ∧ 3 ^ k₁ ∣ (2 ^ S₁ * z - sc) ∧ (z_mid : ZMod (3 ^ k₂)) = w) →
      z % 3 ^ (k₁ + k₂) = r₀ := by
  have : NeZero (3 ^ (k₁ + k₂)) := neZero_three_pow (k₁ + k₂)
  have : NeZero (3 ^ k₂) := neZero_three_pow k₂
  let P (z : ℕ) : Prop :=
    let z_mid := (2 ^ S₁ * z - sc) / 3 ^ k₁
    sc ≤ 2 ^ S₁ * z ∧ 3 ^ k₁ ∣ (2 ^ S₁ * z - sc) ∧ (z_mid : ZMod (3 ^ k₂)) = w
  by_cases hex : ∃ z₀ : ℕ, P z₀
  · rcases hex with ⟨z₀, hz₀⟩
    refine ⟨z₀ % 3 ^ (k₁ + k₂), fun z hz => ?_⟩
    have hunit : IsUnit ((2 ^ S₁ : ℕ) : ZMod (3 ^ (k₁ + k₂))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr ((by decide : Nat.Coprime 2 3).pow S₁ (k₁ + k₂))
    have heq_rhs : ∀ u : ℕ, P u →
        ((2 ^ S₁ : ℕ) : ZMod (3 ^ (k₁ + k₂))) * (u : ZMod (3 ^ (k₁ + k₂))) =
          ((3 ^ k₁ * w.val + sc : ℕ) : ZMod (3 ^ (k₁ + k₂))) := fun u ⟨hle, hdvd, hw⟩ => by
      set z_mid := (2 ^ S₁ * u - sc) / 3 ^ k₁
      have hdiv_eq : 3 ^ k₁ * z_mid + sc = 2 ^ S₁ * u := by
        rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hle]
      have hmod_val : z_mid % 3 ^ k₂ = w.val := by
        have := congrArg ZMod.val (show (z_mid : ZMod (3 ^ k₂)) = (w.val : ZMod (3 ^ k₂)) by simpa using hw)
        simpa [ZMod.val_natCast, ZMod.val_lt] using this
      have hdiv_zmid : z_mid = w.val + 3 ^ k₂ * (z_mid / 3 ^ k₂) := by
        calc z_mid = 3 ^ k₂ * (z_mid / 3 ^ k₂) + z_mid % 3 ^ k₂ := (Nat.div_add_mod z_mid (3 ^ k₂)).symm
          _ = w.val + 3 ^ k₂ * (z_mid / 3 ^ k₂) := by rw [hmod_val, add_comm]
      have hnat_eq : 2 ^ S₁ * u = (3 ^ k₁ * w.val + sc) + 3 ^ (k₁ + k₂) * (z_mid / 3 ^ k₂) := by
        rw [← hdiv_eq]; conv_lhs => rw [hdiv_zmid]
        rw [pow_add]; ring
      have hcast := congrArg (Nat.cast : ℕ → ZMod (3 ^ (k₁ + k₂))) hnat_eq
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hcast
      exact hcast
    have hz_eq := hunit.mul_left_cancel ((heq_rhs z hz).trans (heq_rhs z₀ hz₀).symm)
    have hval := congrArg ZMod.val hz_eq
    simpa [ZMod.val_natCast] using hval
  · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ hex⟩

theorem sum_K_coarseC_le {c B : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hL : 2 ^ 32 ≤ Nat.log 2 B) (hc_L : 5000 * (Nat.log 2 c + 1) ≤ Nat.log 2 B) :
    ∑ z ∈ Finset.Icc 0 B, K_coarseC c B z hc3 ≤ 50 * (tt_log (Nat.log 2 B) : ℝ) := by
  classical
  set L := Nat.log 2 B; set k_c := tk_coarse L
  let K_s := tK_sum L; let Q := 3 ^ (2 * k_c)
  let a₀ := max 1 (3 * B / 2 ^ tD_jump L + 1)
  have : NeZero (3 ^ k_c) := neZero_three_pow k_c
  have hQ_eq : Q = 3 ^ (k_c + k_c) := by dsimp [Q]; ring_nf
  have ha₀_pos : 1 ≤ a₀ := le_max_left 1 _
  have hB_pos : B ≠ 0 := by intro h0; subst h0; exact absurd hL (by decide)
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 hB_pos
  have ha₀_le_B : a₀ ≤ B + 1 := by
    have h2D : 4 ≤ 2 ^ tD_jump L :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by dsimp [tD_jump, tt_log]; omega))
    have hB_ge1 : 1 ≤ B := Nat.pos_of_ne_zero hB_pos
    have hdiv : 3 * B / 2 ^ tD_jump L < B := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]; nlinarith
    omega
  have hlog_ba : Real.log (((B + 1 : ℕ) : ℝ) / (a₀ : ℝ)) ≤ (tD_jump L : ℝ) * Real.log 2 + 1 := by
    have ha₀_r_pos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr ha₀_pos
    have h3B_lt : (3 * B : ℝ) < (2 : ℝ) ^ tD_jump L * (a₀ : ℝ) := by
      have h1 : 3 * B < 2 ^ tD_jump L * (3 * B / 2 ^ tD_jump L + 1) := by
        have := Nat.lt_div_mul_add (by positivity : 0 < 2 ^ tD_jump L) (a := 3 * B)
        linarith [mul_comm (2 ^ tD_jump L) (3 * B / 2 ^ tD_jump L + 1)]
      exact_mod_cast lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (le_max_right _ _))
    have hB1_le : ((B + 1 : ℕ) : ℝ) / (a₀ : ℝ) ≤ 2 * (2 : ℝ) ^ tD_jump L := by
      rw [div_le_iff₀ ha₀_r_pos]; push_cast
      nlinarith [show (1 : ℝ) ≤ (B : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hB_pos,
        show (1 : ℝ) ≤ (a₀ : ℝ) by exact_mod_cast ha₀_pos,
        show (1 : ℝ) ≤ (2 : ℝ) ^ tD_jump L from one_le_pow₀ (by norm_num)]
    calc Real.log (((B + 1 : ℕ) : ℝ) / (a₀ : ℝ))
        ≤ Real.log (2 * (2 : ℝ) ^ tD_jump L) := Real.log_le_log (by positivity) hB1_le
      _ = Real.log 2 + (tD_jump L : ℝ) * Real.log 2 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ (tD_jump L : ℝ) * Real.log 2 + 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hQ_div_a₀ : 4 * (Q : ℝ) / (a₀ : ℝ) ≤ 1 := by
    have h1m := million_mul_tt_log_le hL
    have hk_le_L : 200 * k_c ≤ L := by dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
    have hQ_nat : Q ≤ 2 ^ (4 * k_c) := by
      dsimp [Q]; calc 3 ^ (2 * k_c) ≤ (2 ^ 2) ^ (2 * k_c) := Nat.pow_le_pow_left (by decide) _
        _ = 2 ^ (4 * k_c) := by rw [← pow_mul]; congr 1; ring
    have ha₀_ge : B ≤ 2 ^ tD_jump L * a₀ := by
      have h1 : 3 * B < 2 ^ tD_jump L * (3 * B / 2 ^ tD_jump L + 1) := by
        have := Nat.lt_div_mul_add (by positivity : 0 < 2 ^ tD_jump L) (a := 3 * B)
        linarith [mul_comm (2 ^ tD_jump L) (3 * B / 2 ^ tD_jump L + 1)]
      have : 3 * B ≤ 2 ^ tD_jump L * a₀ := le_of_lt (lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (le_max_right _ _)))
      omega
    have hnat_bd : 4 * Q ≤ a₀ := Nat.le_of_mul_le_mul_left (by
      rw [mul_comm (2 ^ tD_jump L) (4 * Q)]
      exact le_trans (by
        calc 4 * Q * 2 ^ tD_jump L ≤ 2 ^ 2 * 2 ^ (4 * k_c) * 2 ^ tD_jump L :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hQ_nat)
          _ = 2 ^ (4 * k_c + tD_jump L + 2) := by rw [pow_add, pow_add]; ring
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by dsimp [tD_jump]; omega)) (le_trans h2L ha₀_ge))
      (Nat.pow_pos (by decide))
    rw [div_le_one (Nat.cast_pos.mpr ha₀_pos)]; exact_mod_cast hnat_bd
  let L_c : Finset (List ℕ) := (boundedLists k_c K_s).filter (fun l₁ => CoarseTupleGood L l₁)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hz_bound : ∀ l₁ ∈ L_c, ∀ w : ZMod (3 ^ k_c),
      (∑ z ∈ Finset.Icc 0 B,
        if CoarseValidC c B z hc3 l₁ ∧
          (mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)) = w then
          (z : ℝ)⁻¹ else 0) ≤ 22 * (tt_log L : ℝ) / (Q : ℝ) := fun l₁ _ w => by
    obtain ⟨r₀, hr₀⟩ := z_mod_three_pow_unique (k₁ := k_c) (k₂ := k_c) (S₁ := l₁.sum)
      (sc := c * syracIterScaledNat l₁.sum l₁) (w := mulOddCEquiv (c : ℤ) k_c (by omega) w)
    have hsub_z : (Finset.Icc 0 B).filter
        (fun z => CoarseValidC c B z hc3 l₁ ∧
          (mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)) = w) ⊆
        (Finset.Ico a₀ (B + 1)).filter (fun z => z % Q = r₀ % Q) := fun z hz => by
      rcases Finset.mem_filter.mp hz with ⟨hz_icc, hcv, hw⟩
      have hzp := coarseValidC_zMid_props hc_odd hc3 hL hc_L hcv
      have heq_sc := hzp.2.2.2.2.1
      have hdiv : 3 * B / 2 ^ tD_jump L + 1 ≤ z :=
        Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
          (by rw [mul_comm z]; exact hcv.2.2.2.1))
      have hw' : ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)) = mulOddCEquiv (c : ℤ) k_c (by omega) w :=
        (Equiv.symm_apply_eq _).mp hw
      have hz_mod := hr₀ z ⟨le_trans (Nat.le_add_left _ _) heq_sc.le,
        ⟨zMidOfC c L z l₁, by rw [← heq_sc, Nat.add_sub_cancel, mul_comm]⟩, hw'⟩
      rw [← hQ_eq] at hz_mod
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨max_le hcv.1 hdiv, Nat.lt_succ_of_le (Finset.mem_Icc.mp hz_icc).2⟩,
          by rw [← hz_mod, Nat.mod_mod]⟩
    have ha₀_r_pos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr ha₀_pos
    have hsum_le : (∑ z ∈ Finset.Icc 0 B,
        if CoarseValidC c B z hc3 l₁ ∧
          (mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)) = w then
          (z : ℝ)⁻¹ else 0) ≤
        (1 / (Q : ℝ)) * Real.log (((B + 1 : ℕ) : ℝ) / (a₀ : ℝ)) + 2 / (a₀ : ℝ) := by
      rw [← Finset.sum_filter]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_z (fun _ _ _ => by positivity)) ?_
      exact (sum_mod_step_inv_le ha₀_pos ha₀_le_B (Nat.pow_pos (by decide)) r₀).trans_eq
        (by dsimp only [Q]; field_simp [hQpos.ne', ha₀_r_pos.ne'])
    have hlog_le : Real.log (((B + 1 : ℕ) : ℝ) / (a₀ : ℝ)) ≤ 20 * (tt_log L : ℝ) + 1 := by
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hdj : (tD_jump L : ℝ) = 20 * (tt_log L : ℝ) := by dsimp [tD_jump]; push_cast; ring
      nlinarith [show (0 : ℝ) ≤ (tD_jump L : ℝ) by positivity]
    have hterm2 : 2 / (a₀ : ℝ) ≤ (1 / 2) / (Q : ℝ) := by
      rw [div_le_div_iff₀ ha₀_r_pos hQpos]
      linarith [(div_le_one ha₀_r_pos).mp hQ_div_a₀]
    have htt_ge : (1 : ℝ) ≤ (tt_log L : ℝ) := by exact_mod_cast (by dsimp [tt_log]; omega : 1 ≤ tt_log L)
    have hterm1 : (1 / (Q : ℝ)) * Real.log (((B + 1 : ℕ) : ℝ) / (a₀ : ℝ)) ≤
        (20 * (tt_log L : ℝ) + 1) / (Q : ℝ) := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hlog_le hQpos.le
    calc _ ≤ (20 * (tt_log L : ℝ) + 1) / (Q : ℝ) + (1 / 2) / (Q : ℝ) :=
          le_trans hsum_le (add_le_add hterm1 hterm2)
      _ ≤ 22 * (tt_log L : ℝ) / (Q : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hQpos.le
  have hKc_le : ∑ z ∈ Finset.Icc 0 B, K_coarseC c B z hc3 ≤
      ∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ k_c),
        syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ))) *
          ∑ z ∈ Finset.Icc 0 B,
            if CoarseValidC c B z hc3 l₁ ∧
              (mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)) = w then
              (z : ℝ)⁻¹ else 0 := by
    have hstep1 : ∑ z ∈ Finset.Icc 0 B, K_coarseC c B z hc3 ≤
        ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ L_c,
          if CoarseValidC c B z hc3 l₁ then
            ∑ w : ZMod (3 ^ k_c),
              if (mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)) = w then
                syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ) * (z : ℝ)⁻¹))
              else 0
          else 0 := Finset.sum_le_sum fun z _ => by
      unfold K_coarseC
      have hsub_gl : GoodCoarseFinsetC c B z hc3 ⊆ L_c := fun l₁ hl₁ => by
        rcases mem_goodCoarseFinsetC_iff.mp hl₁ with ⟨hm, hcv⟩
        exact Finset.mem_filter.mpr ⟨hm, hcv.2.2.2.2.1⟩
      refine le_trans (Finset.sum_le_sum fun l₁ hl₁ => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_gl fun _ _ _ => by
          split_ifs
          · exact Finset.sum_nonneg fun _ _ => by
              split_ifs
              · exact mul_nonneg (syracIterDist_nonneg _ _ _) (by positivity)
              · exact le_rfl
          · exact le_rfl)
      have hcv := (mem_goodCoarseFinsetC_iff.mp hl₁).2
      have hp := coarseValidC_zMid_props hc_odd hc3 hL hc_L hcv
      have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hcv.1
      have hzm_pos : (0 : ℝ) < (zMidOfC c L z l₁ : ℝ) := Nat.cast_pos.mpr hp.1
      have hQ_r : (Q : ℝ) = (3 : ℝ) ^ k_c * (3 : ℝ) ^ k_c := by
        rw [hQ_eq, pow_add]; push_cast; ring
      have h2zm : (2 : ℝ) ^ l₁.sum * (z : ℝ) ≤ 2 * (3 : ℝ) ^ k_c * (zMidOfC c L z l₁ : ℝ) := by
        exact_mod_cast hp.2.2.2.2.2.2
      have hfrac : (3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ) ≤
          (1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ) * (z : ℝ)⁻¹) := by
        have hmul : (3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ) * ((2 : ℝ) ^ l₁.sum * (z : ℝ)) ≤
            2 * (3 : ℝ) ^ k_c * (3 : ℝ) ^ k_c :=
          (mul_le_mul_of_nonneg_left h2zm (by positivity)).trans_eq (by field_simp [hzm_pos.ne'])
        calc (3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ)
            = ((3 : ℝ) ^ k_c / (zMidOfC c L z l₁ : ℝ) * ((2 : ℝ) ^ l₁.sum * (z : ℝ))) *
                ((1 / 2 : ℝ) ^ l₁.sum * (z : ℝ)⁻¹) := by
              rw [one_div, inv_pow]; field_simp [hz_pos.ne']
          _ ≤ (2 * (3 : ℝ) ^ k_c * (3 : ℝ) ^ k_c) * ((1 / 2 : ℝ) ^ l₁.sum * (z : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_right hmul (by positivity)
          _ = _ := by rw [hQ_r]; ring
      rw [ite_eq_left hcv, Finset.sum_ite_eq Finset.univ
        ((mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c))),
        ite_eq_left (Finset.mem_univ _)]
      exact mul_le_mul_of_nonneg_left hfrac (syracIterDist_nonneg _ _ _)
    refine le_trans hstep1 (le_of_eq ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    trans ∑ z ∈ Finset.Icc 0 B, ∑ w : ZMod (3 ^ k_c),
        if CoarseValidC c B z hc3 l₁ ∧
          (mulOddCEquiv (c : ℤ) k_c (by omega)).symm ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ k_c)) = w then
          syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ))) * (z : ℝ)⁻¹ else 0
    · exact Finset.sum_congr rfl fun z _ => by
        by_cases hcv : CoarseValidC c B z hc3 l₁
        · simp only [hcv, true_and, ite_true]
          exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        · simp [hcv]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  have hbd := le_trans hKc_le (Finset.sum_le_sum fun l₁ hl₁ => Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (hz_bound l₁ hl₁ w) (mul_nonneg (syracIterDist_nonneg _ _ _) (by positivity)))
  have hfac : (∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ k_c),
      syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ))) * (22 * (tt_log L : ℝ) / (Q : ℝ))) =
      (∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum) * (∑ w : ZMod (3 ^ k_c), syracIterDist k_c k_c w) *
        (44 * (tt_log L : ℝ)) := by
    simp_rw [show ∀ l₁ : List ℕ, ∀ w : ZMod (3 ^ k_c),
        syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ))) * (22 * (tt_log L : ℝ) / (Q : ℝ)) =
        (1 / 2 : ℝ) ^ l₁.sum * (syracIterDist k_c k_c w * (44 * (tt_log L : ℝ))) from
      fun _ _ => by field_simp [hQpos.ne']; ring, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [hfac, syracIterDist_sum_eq_one k_c k_c, mul_one] at hbd
  have hl1_sum : ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum ≤ 1 := by
    calc ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum
        ≤ ∑ l₁ ∈ boundedLists k_c K_s, (1 / 2 : ℝ) ^ l₁.sum * 1 := by
          simpa using Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _ : L_c ⊆ _)
            (fun _ _ _ => by positivity)
      _ ≤ geomRealTupleExpect k_c (fun _ => 1) :=
          sum_boundedLists_le_geomRealTupleExpect k_c K_s _ (fun _ _ _ => by norm_num)
      _ = 1 := geomRealTupleExpect_const_one k_c
  linarith [mul_le_mul_of_nonneg_right hl1_sum (by positivity : (0 : ℝ) ≤ 44 * (tt_log L : ℝ))]

theorem sum_z_l1_zmid_error_le_odd_c {c B m' : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hL : 2 ^ 32 ≤ Nat.log 2 B) (hc_L : 5000 * (Nat.log 2 c + 1) ≤ Nat.log 2 B)
    (hm_hi : m' ≤ tM_max (Nat.log 2 B))
    (errFun : ZMod (3 ^ m') → ℝ) (herr_nn : ∀ w, 0 ≤ errFun w) :
    let L := Nat.log 2 B
    letI := neZero_three_pow m'
    ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3,
      ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * errFun ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) ≤
        2 * (2 : ℝ) ^ tD_jump L * ∑ w : ZMod (3 ^ m'), errFun w := by
  classical
  dsimp only
  set L := Nat.log 2 B; let k_c := tk_coarse L; let K_s := tK_sum L; let Q := 3 ^ (k_c + m')
  have : NeZero (3 ^ m') := neZero_three_pow m'
  have hQ_le_halfB : Q ≤ B / 2 := by
    have h1 := c_mul_three_pow_kc_add_Mmax_le_half_B hL hc_L
    exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hm_hi _))
      (le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < c)) h1)
  have hB_pos : 1 ≤ B := Nat.pos_of_ne_zero (by intro h0; subst h0; exact absurd hL (by decide))
  have hQ_pos : 1 ≤ Q := Nat.pow_pos (by decide)
  let L_c : Finset (List ℕ) := (boundedLists k_c K_s).filter (fun l₁ => CoarseTupleGood L l₁)
  have hcount_bd : ∀ l₁ ∈ L_c, ∀ w : ZMod (3 ^ m'),
      (((Finset.Icc 0 B).filter (fun z => CoarseValidC c B z hc3 l₁ ∧
          ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) = w)).card : ℝ) ≤ 2 * (B : ℝ) / (Q : ℝ) :=
    fun l₁ _ w => by
      obtain ⟨r₀, hr₀⟩ := z_mod_three_pow_unique (k₁ := k_c) (k₂ := m') (S₁ := l₁.sum)
        (sc := c * syracIterScaledNat l₁.sum l₁) (w := w)
      have hsub : (Finset.Icc 0 B).filter (fun z => CoarseValidC c B z hc3 l₁ ∧
          ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) = w) ⊆
          (Finset.Ico 0 (B + 1)).filter (fun z => z % Q = r₀) := fun z hz => by
        rcases Finset.mem_filter.mp hz with ⟨hz_icc, hcv, hw⟩
        have heq_sc := (coarseValidC_zMid_props hc_odd hc3 hL hc_L hcv).2.2.2.2.1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le z, Nat.lt_succ_of_le (Finset.mem_Icc.mp hz_icc).2⟩,
            hr₀ z ⟨le_trans (Nat.le_add_left _ _) heq_sc.le,
              ⟨zMidOfC c L z l₁, by rw [← heq_sc, Nat.add_sub_cancel, mul_comm]⟩, hw⟩⟩
      have h1 : (((Finset.Icc 0 B).filter _).card : ℝ) ≤ ((B + 1 : ℕ) : ℝ) / (Q : ℝ) + 1 :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub) (card_Ico_mod_eq_le 0 (B + 1) Q r₀ hQ_pos)
      have hQr_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
      have hQr : 2 * (Q : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 2 * Q ≤ B)
      have hB1 : ((B + 1 : ℕ) : ℝ) / (Q : ℝ) + 1 ≤ 2 * (B : ℝ) / (Q : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_div]
        have hQ1 : (1 : ℝ) / (Q : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hQ_pos) hQr_pos.le
        have h2Q : (2 : ℝ) ≤ (B : ℝ) / (Q : ℝ) := (le_div_iff₀ hQr_pos).mpr hQr
        linarith [show 2 * (B : ℝ) / (Q : ℝ) = (B : ℝ) / (Q : ℝ) + (B : ℝ) / (Q : ℝ) by ring]
      exact le_trans h1 hB1
  have hpoint_bd : ∀ z ∈ Finset.Icc 0 B, ∀ l₁ ∈ GoodCoarseFinsetC c B z hc3,
      (3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ) ≤
        2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ)) :=
    fun z _ l₁ hl₁ => by
      have hcv := (mem_goodCoarseFinsetC_iff.mp hl₁).2
      have hp := coarseValidC_zMid_props hc_odd hc3 hL hc_L hcv
      have hzm_pos : (0 : ℝ) < (zMidOfC c L z l₁ : ℝ) := Nat.cast_pos.mpr hp.1
      have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hcv.1
      have h2zm : (2 : ℝ) ^ l₁.sum * (z : ℝ) ≤ 2 * (3 : ℝ) ^ k_c * (zMidOfC c L z l₁ : ℝ) := by
        exact_mod_cast hp.2.2.2.2.2.2
      have hQ_r : (Q : ℝ) = (3 : ℝ) ^ k_c * (3 : ℝ) ^ m' := by dsimp [Q]; rw [pow_add]; push_cast; ring
      have h1 : (3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ) ≤
          2 * (Q : ℝ) * (1 / 2 : ℝ) ^ l₁.sum / (z : ℝ) := by
        rw [div_le_div_iff₀ hzm_pos hz_pos, hQ_r]
        calc (3 : ℝ) ^ m' * (z : ℝ)
            = (3 : ℝ) ^ m' * ((1 / 2 : ℝ) ^ l₁.sum * ((2 : ℝ) ^ l₁.sum * (z : ℝ))) := by
              rw [one_div, inv_pow, inv_mul_cancel_left₀ (by positivity)]
          _ ≤ (3 : ℝ) ^ m' * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (3 : ℝ) ^ k_c * (zMidOfC c L z l₁ : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2zm (by positivity)) (by positivity)
          _ = 2 * ((3 : ℝ) ^ k_c * (3 : ℝ) ^ m') * (1 / 2 : ℝ) ^ l₁.sum * (zMidOfC c L z l₁ : ℝ) := by ring
      have h2 : 2 * (Q : ℝ) * (1 / 2 : ℝ) ^ l₁.sum / (z : ℝ) ≤
          2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ)) := by
        rw [div_le_div_iff₀ hz_pos (by positivity)]
        calc 2 * (Q : ℝ) * (1 / 2 : ℝ) ^ l₁.sum * (3 * (B : ℝ))
            ≤ 2 * (Q : ℝ) * (1 / 2 : ℝ) ^ l₁.sum * ((2 : ℝ) ^ tD_jump L * (z : ℝ)) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hcv.2.2.2.1.le) (by positivity)
          _ = _ := by ring
      exact le_trans h1 h2
  have hswap : ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3,
      ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * errFun ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) ≤
      ∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ m'),
        (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w *
          (((Finset.Icc 0 B).filter (fun z => CoarseValidC c B z hc3 l₁ ∧
            ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) = w)).card : ℝ) := by
    have h1 : ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinsetC c B z hc3,
        ((3 : ℝ) ^ m' / (zMidOfC c L z l₁ : ℝ)) * errFun ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) ≤
        ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ L_c,
          if CoarseValidC c B z hc3 l₁ then
            ∑ w : ZMod (3 ^ m'), if ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) = w then
              (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w else 0
          else 0 := Finset.sum_le_sum fun z hz => by
      have hsub_gl : GoodCoarseFinsetC c B z hc3 ⊆ L_c := fun l₁ hl₁ => by
        rcases mem_goodCoarseFinsetC_iff.mp hl₁ with ⟨hm, hcv⟩
        exact Finset.mem_filter.mpr ⟨hm, hcv.2.2.2.2.1⟩
      refine le_trans (Finset.sum_le_sum fun l₁ hl₁ => by
        have hcv := (mem_goodCoarseFinsetC_iff.mp hl₁).2
        simp only [hcv, ite_true, Finset.sum_ite_eq Finset.univ ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')),
          Finset.mem_univ]
        exact mul_le_mul_of_nonneg_right (hpoint_bd z hz l₁ hl₁) (herr_nn _))
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_gl fun _ _ _ => by
          split_ifs
          · exact Finset.sum_nonneg fun _ _ => by
              split_ifs
              · exact mul_nonneg (by positivity) (herr_nn _)
              · exact le_rfl
          · exact le_rfl)
    refine le_trans h1 (le_of_eq ?_); rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    trans ∑ z ∈ Finset.Icc 0 B, ∑ w : ZMod (3 ^ m'),
        if CoarseValidC c B z hc3 l₁ ∧ ((zMidOfC c L z l₁ : ℕ) : ZMod (3 ^ m')) = w then
          (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w else 0
    · exact Finset.sum_congr rfl fun z _ => by by_cases hcv : CoarseValidC c B z hc3 l₁ <;> simp [hcv]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hB_r_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  have hQr_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hl1_sum : ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum ≤ 1 := by
    calc ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum
        ≤ ∑ l₁ ∈ boundedLists k_c K_s, (1 / 2 : ℝ) ^ l₁.sum * 1 := by
          simpa using Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _ : L_c ⊆ _)
            (fun _ _ _ => by positivity)
      _ ≤ geomRealTupleExpect k_c (fun _ => 1) :=
          sum_boundedLists_le_geomRealTupleExpect k_c K_s _ (fun _ _ _ => by norm_num)
      _ = 1 := geomRealTupleExpect_const_one k_c
  calc _ ≤ ∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ m'),
          (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w *
            (2 * (B : ℝ) / (Q : ℝ)) :=
        le_trans hswap (Finset.sum_le_sum fun l₁ hl₁ => Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hcount_bd l₁ hl₁ w) (mul_nonneg (by positivity) (herr_nn w)))
    _ = (∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum) *
          ((4 / 3 : ℝ) * (2 : ℝ) ^ tD_jump L * ∑ w : ZMod (3 ^ m'), errFun w) := by
        simp_rw [show ∀ l₁ : List ℕ, ∀ w : ZMod (3 ^ m'),
          (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w *
            (2 * (B : ℝ) / (Q : ℝ)) = (1 / 2 : ℝ) ^ l₁.sum * ((4 / 3 : ℝ) * (2 : ℝ) ^ tD_jump L * errFun w)
          from fun _ _ => by field_simp [hB_r_pos.ne', hQr_pos.ne']; ring, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 1 * ((4 / 3 : ℝ) * (2 : ℝ) ^ tD_jump L * ∑ w : ZMod (3 ^ m'), errFun w) :=
        mul_le_mul_of_nonneg_right hl1_sum (mul_nonneg (by positivity)
          (Finset.sum_nonneg (s := Finset.univ) fun w _ => herr_nn w))
    _ ≤ 2 * (2 : ℝ) ^ tD_jump L * ∑ w : ZMod (3 ^ m'), errFun w := by
        have hnn : 0 ≤ (2 : ℝ) ^ tD_jump L * ∑ w : ZMod (3 ^ m'), errFun w :=
          mul_nonneg (by positivity) (Finset.sum_nonneg (s := Finset.univ) fun w _ => herr_nn w)
        linarith

/-! ## 4. Auxiliary Power & `tDelta_S` Bounds -/

theorem nat_two_sq_pow_le (m : ℕ) : (2 ^ (2 * m)) ^ 2 ≤ (3 ^ m) ^ 2 * 2 ^ m :=
  calc (2 ^ (2 * m)) ^ 2 = (2 ^ 4) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm (2 * m) 2]; ring_nf
    _ ≤ (3 ^ 2 * 2) ^ m := Nat.pow_le_pow_left (by decide) m
    _ = (3 ^ m) ^ 2 * 2 ^ m := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 m]

theorem nat_three_pow_five_mul_le (m : ℕ) :
    (3 ^ m) ^ 5 * 2 ^ (2 * m) ≤ (2 ^ (2 * m)) ^ 5 :=
  calc (3 ^ m) ^ 5 * 2 ^ (2 * m) = (3 ^ 5 * 2 ^ 2) ^ m := by
        rw [mul_pow, ← pow_mul (3 : ℕ) m 5, ← pow_mul (3 : ℕ) 5 m, ← pow_mul (2 : ℕ) 2 m, mul_comm 5 m]
    _ ≤ (2 ^ 10) ^ m := Nat.pow_le_pow_left (by decide) m
    _ = (2 ^ (2 * m)) ^ 5 := by rw [← pow_mul, ← pow_mul]; congr 1; omega

theorem two_hundred_mul_tDelta_S_le {L : ℕ} (hL : 2 ^ 32 ≤ L) : 200 * tDelta_S L ≤ L := by
  have hlog := Nat.log_mono_right (b := 2) hL
  have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
  set r := Nat.log 2 L
  have hr_ge : 32 ≤ r := by omega
  have hr_pow : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
  have htt_le : tt_log L ≤ r + 3 := by
    dsimp [tt_log]
    have hL2 : L + 2 < 2 ^ (r + 2) := by
      have : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
      have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
      have : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2; omega
    have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2; omega
  have hlin : 1600 * tt_log L ≤ 2 ^ (r / 2) := by
    have hstep : ∀ k : ℕ, 1600 * (2 * (k + 16) + 4) ≤ 2 ^ (k + 16) := fun k => by
      induction k with | zero => decide | succ k ih => rw [pow_succ']; omega
    calc 1600 * tt_log L ≤ 1600 * (2 * ((r / 2 - 16) + 16) + 4) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 ^ ((r / 2 - 16) + 16) := hstep (r / 2 - 16)
      _ = 2 ^ (r / 2) := by congr 1; omega
  exact Nat.mul_self_le_mul_self_iff.mp (by
    dsimp [tDelta_S]
    calc (200 * (8 * tt_log L * tq_sqrt L)) * (200 * (8 * tt_log L * tq_sqrt L))
        = (1600 * tt_log L * (1600 * tt_log L)) * (tq_sqrt L * tq_sqrt L) := by ring
      _ ≤ (2 ^ (r / 2) * 2 ^ (r / 2)) * L := Nat.mul_le_mul (Nat.mul_le_mul hlin hlin) (Nat.sqrt_le L)
      _ ≤ L * L := Nat.mul_le_mul_right L (by
          rw [← pow_add]; exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hr_pow))

theorem passOptC_eq_some_of_first {c B n t z : ℕ}
    (ht : (syrOddStepC c)^[t] n = z) (hz : z ≤ B) (hmin : ∀ s < t, B < (syrOddStepC c)^[s] n) :
    passOptC c B n = some z := by
  classical
  have hex : ∃ u, (syrOddStepC c)^[u] n ≤ B := ⟨t, ht ▸ hz⟩
  have hfind : Nat.find hex = t := le_antisymm (Nat.find_min' hex (ht ▸ hz))
    (by by_contra hlt; exact absurd (Nat.find_spec hex) (not_le_of_gt (hmin _ (by omega))))
  unfold passOptC; simp only [hex, ↓reduceDIte, hfind, ht]

theorem syrHalvingTupleC_reverse_sub_take {c s u n : ℕ} :
    (syrHalvingTupleC c u ((syrOddStepC c)^[s] n)).reverse =
      ((syrHalvingTupleC c (s + u) n).reverse).take u := by
  rw [syrHalvingTupleC_add, List.reverse_append]
  have hlen : (syrHalvingTupleC c u ((syrOddStepC c)^[s] n)).reverse.length = u := by simp
  rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]

theorem prefixGood_take {D₀ u : ℕ} {l : List ℕ} (hpg : PrefixGood D₀ l) :
    PrefixGood D₀ (l.take u) := fun r hr => by
  rw [List.length_take] at hr; obtain ⟨hru, hrl⟩ := Nat.lt_min.mp hr
  rw [List.take_take, min_eq_left hru]; exact hpg r hrl

theorem pow_le_pow_two_of_prefixGood {D₀ : ℕ} {l : List ℕ} (hpg : PrefixGood D₀ l) (hl : l ≠ []) :
    3 ^ l.length ≤ 2 ^ D₀ * 2 ^ l.sum := by
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hl
  have hlast := hpg (l.length - 1) (by omega)
  rw [Nat.sub_add_cancel hpos, List.take_length] at hlast
  have hpow4 : (3 ^ l.length) ^ 4 ≤ (2 ^ (D₀ + l.sum)) ^ 4 :=
    calc (3 ^ l.length) ^ 4 = (3 ^ 4) ^ l.length := by rw [← pow_mul, ← pow_mul, mul_comm l.length 4]
      _ ≤ (2 ^ 7) ^ l.length := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (7 * l.length) := by rw [← pow_mul]
      _ ≤ 2 ^ (4 * (D₀ + l.sum)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ (D₀ + l.sum)) ^ 4 := by rw [← pow_mul, mul_comm]
  simpa [pow_add] using (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp hpow4

end
end PostTaoBridge.OddCFirstPassageCoarseCouplingCore

/- APAF Bioinformatics | OddCFirstPassageCoarseCouplingCore.lean | Approved | 2026-12-26 -/
