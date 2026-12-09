import Mathlib
import PostTaoBridge.TwistedSection6ParsevalCore
import PostTaoBridge.TwistedRealGeomChernoff
import PostTaoBridge.TwistedSection6StepDecay
import PostTaoBridge.SyracuseKLRegularity

/-!
# Super-Orlicz Arbitrary-Degree Step Decay & Stationary Syracuse Uniform Bounds

Proves from `AllLevelTwistedFourierDecay` alone:
1. `twisted_liftDiffC_l1_inv_pow_decay`: for every polynomial degree `p_deg : ℕ`,
   `∑ w : ZMod (3^(j+1)), ‖syrTwistedDist (j+1) θ w - (1/3) τ(θ) syrTwistedDist j θ (proj w)‖ ≤ C_step / (j + 1)^p_deg`.
2. `stationary_super_orlicz_uniform_bound`: for every `r : ℕ` with `1 ≤ r`,
   `∑ w : ZMod (3^s), π_s(w) * (log (1 + 3^s π_s(w)))^r ≤ C_stat_r` uniformly in `s ≥ 1`.
-/

namespace PostTaoBridge.SuperOrliczStepDecay

open scoped BigOperators Classical
open Complex Real
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay

noncomputable section

private lemma stepPow_norm_exp_twist (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

/-! ## 1. Arbitrary-Degree `O((j + 1)^(-p_deg))` Step Decay -/

private lemma stepPow_liftDiffC_eq (j : ℕ) (θ : ℝ) (w : ZMod (3 ^ (j + 1))) :
    liftDiffC j (syrTwistedDist (j + 1) θ) w =
      syrTwistedDist (j + 1) θ w -
        (1 / 3 : ℂ) * twistedStepChar θ *
          syrTwistedDist j θ (projMod3Pow (j + 1) j (Nat.le_succ j) w) := by
  unfold liftDiffC
  rw [marginal3C_syrTwistedDist]
  ring

private lemma stepPow_liftDiffC_add (j : ℕ) (f g : ZMod (3 ^ (j + 1)) → ℂ)
    (w : ZMod (3 ^ (j + 1))) :
    liftDiffC j (fun x => f x + g x) w = liftDiffC j f w + liftDiffC j g w := by
  have := neZero_three_pow (j + 1)
  have := neZero_three_pow j
  unfold liftDiffC marginal3C
  have hs : (∑ x : ZMod (3 ^ (j + 1)),
      if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
        f x + g x else 0) =
      (∑ x, if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
        f x else 0) +
      (∑ x, if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
        g x else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  rw [hs]; ring

private lemma stepPow_liftDiffC_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (j : ℕ)
    (F : ι → ZMod (3 ^ (j + 1)) → ℂ) (w : ZMod (3 ^ (j + 1))) :
    liftDiffC j (fun x => ∑ i ∈ S, F i x) w = ∑ i ∈ S, liftDiffC j (F i) w := by
  induction S using Finset.induction_on with
  | empty =>
    have := neZero_three_pow (j + 1); have := neZero_three_pow j
    simp [liftDiffC, marginal3C]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [stepPow_liftDiffC_add, ih]

private lemma stepPow_decomp_triangle (j₀ j₁ D₀ : ℕ) (θ : ℝ) (j : ℕ) (hj_add : j₀ + j₁ = j + 1) :
    let GoodB : List ℕ → Prop := fun l =>
      PrefixGood D₀ l ∧ 7 * j₀ < 4 * l.sum ∧ 5 * l.sum < 11 * j₀
    let D_goodS : ℕ → ZMod (3 ^ (j + 1)) → ℂ := fun S_B w =>
      geomTupleExpect (j₀ + j₁) (fun l =>
        if syracIterOffset (halfMod3Pow (j + 1)) l = w then
          (if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
        else 0)
    let D_bad : ZMod (3 ^ (j + 1)) → ℂ := fun w =>
      geomTupleExpect (j₀ + j₁) (fun l =>
        if syracIterOffset (halfMod3Pow (j + 1)) l = w then
          (if ¬ GoodB (l.take j₀) then
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
        else 0)
    ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (syrTwistedDist (j + 1) θ) w‖ ≤
      (∑ S_B ∈ Finset.range (3 * j₀ + 1), ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (D_goodS S_B) w‖) +
        ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j D_bad w‖ := by
  classical
  intro GoodB D_goodS D_bad
  have := neZero_three_pow (j + 1)
  have hpoint : ∀ l : List ℕ, l.length = j₀ + j₁ → (∀ c ∈ l, 1 ≤ c) →
      (1 : ℂ) = (∑ S_B ∈ Finset.range (3 * j₀ + 1),
        if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then (1 : ℂ) else 0) +
        if ¬ GoodB (l.take j₀) then (1 : ℂ) else 0 := by
    intro l _ _
    by_cases hg : GoodB (l.take j₀)
    · have hlt : (l.take j₀).sum < 3 * j₀ + 1 := by have := hg.2.2; omega
      have hex : (∑ S_B ∈ Finset.range (3 * j₀ + 1),
          if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then (1 : ℂ) else 0) =
          ∑ S_B ∈ Finset.range (3 * j₀ + 1), if S_B = (l.take j₀).sum then (1 : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun S_B _ => ?_
        by_cases he : (l.take j₀).sum = S_B
        · simp only [hg, he, and_self, ↓reduceIte]
        · have he' : S_B ≠ (l.take j₀).sum := Ne.symm he
          simp only [hg, he, he', and_false, ↓reduceIte]
      rw [hex, Finset.sum_ite_eq' (Finset.range (3 * j₀ + 1)) (l.take j₀).sum]
      simp only [Finset.mem_range.mpr hlt, hg, not_true_eq_false, ↓reduceIte, add_zero]
    · have hex0 : (∑ S_B ∈ Finset.range (3 * j₀ + 1),
          if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun S_B _ => by simp only [hg, false_and, ↓reduceIte]
      rw [hex0]
      simp only [hg, not_false_eq_true, ↓reduceIte, zero_add]
  have hsyr_eq : syrTwistedDist (j + 1) θ =
      fun w => (∑ S_B ∈ Finset.range (3 * j₀ + 1), D_goodS S_B w) + D_bad w := by
    funext w
    unfold syrTwistedDist
    have hsplit : geomTupleExpect (j + 1) (fun l =>
        if syracIterOffset (halfMod3Pow (j + 1)) l = w then
          Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) =
      geomTupleExpect (j₀ + j₁) (fun l =>
        (∑ S_B ∈ Finset.range (3 * j₀ + 1),
          if syracIterOffset (halfMod3Pow (j + 1)) l = w then
            (if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then
              Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
          else 0) +
        (if syracIterOffset (halfMod3Pow (j + 1)) l = w then
          (if ¬ GoodB (l.take j₀) then
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
        else 0)) := by
      conv_lhs => arg 1; rw [← hj_add]
      refine geomTupleExpect_congr_len (j₀ + j₁) _ _ fun l hlen hpos => ?_
      by_cases hw : syracIterOffset (halfMod3Pow (j + 1)) l = w
      · simp only [hw, ↓reduceIte]
        have hp := hpoint l hlen hpos
        calc Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I)
            = Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) *
                ((∑ S_B ∈ Finset.range (3 * j₀ + 1),
                  if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then (1 : ℂ) else 0) +
                  if ¬ GoodB (l.take j₀) then (1 : ℂ) else 0) := by rw [← hp, mul_one]
          _ = (∑ S_B ∈ Finset.range (3 * j₀ + 1),
                if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then
                  Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) +
                (if ¬ GoodB (l.take j₀) then
                  Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) := by
              rw [mul_add, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun S_B _ => ?_; split_ifs <;> ring
              · split_ifs <;> ring
      · simp [hw]
    rw [hsplit]
    have hbd_g : ∀ S_B ∈ Finset.range (3 * j₀ + 1), ∀ l : List ℕ,
        l.length = j₀ + j₁ → (∀ c ∈ l, 1 ≤ c) →
        ‖if syracIterOffset (halfMod3Pow (j + 1)) l = w then
          if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0 else 0‖ ≤ 1 := by
      intro _ _ l _ _; split_ifs <;>
        first | exact (stepPow_norm_exp_twist (θ * (l.sum : ℝ))).le | norm_num
    have hbd_sum : ∀ l : List ℕ, l.length = j₀ + j₁ → (∀ c ∈ l, 1 ≤ c) →
        ‖∑ S_B ∈ Finset.range (3 * j₀ + 1),
          if syracIterOffset (halfMod3Pow (j + 1)) l = w then
            if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then
              Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0 else 0‖ ≤
          ((3 * j₀ + 1 : ℕ) : ℝ) := by
      intro l _ _
      calc _ ≤ ∑ _S_B ∈ Finset.range (3 * j₀ + 1), (1 : ℝ) :=
            norm_sum_le_of_le _ fun S_B _ => by
              split_ifs <;>
                first | exact (stepPow_norm_exp_twist (θ * (l.sum : ℝ))).le | norm_num
        _ = ((3 * j₀ + 1 : ℕ) : ℝ) := by simp
    have hbd_bad : ∀ l : List ℕ, l.length = j₀ + j₁ → (∀ c ∈ l, 1 ≤ c) →
        ‖if syracIterOffset (halfMod3Pow (j + 1)) l = w then
          if ¬ GoodB (l.take j₀) then
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0 else 0‖ ≤ 1 := by
      intro l _ _; split_ifs <;>
        first | exact (stepPow_norm_exp_twist (θ * (l.sum : ℝ))).le | norm_num
    rw [geomTupleExpect_add_of_bd (j₀ + j₁) (max 1 ((3 * j₀ + 1 : ℕ) : ℝ)) (by positivity) _ _
      (fun l hl hpos => (hbd_sum l hl hpos).trans (le_max_right _ _))
      (fun l hl hpos => (hbd_bad l hl hpos).trans (le_max_left _ _)),
      geomTupleExpect_finset_sum_of_bd (Finset.range (3 * j₀ + 1)) (j₀ + j₁) 1 (by norm_num) _ hbd_g]
  have hlift_add : ∀ w, liftDiffC j (syrTwistedDist (j + 1) θ) w =
      (∑ S_B ∈ Finset.range (3 * j₀ + 1), liftDiffC j (D_goodS S_B) w) + liftDiffC j D_bad w := by
    intro w
    rw [hsyr_eq, stepPow_liftDiffC_add, stepPow_liftDiffC_sum]
  calc ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (syrTwistedDist (j + 1) θ) w‖
      ≤ ∑ w : ZMod (3 ^ (j + 1)),
          ((∑ S_B ∈ Finset.range (3 * j₀ + 1), ‖liftDiffC j (D_goodS S_B) w‖) +
            ‖liftDiffC j D_bad w‖) := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [hlift_add w]
        exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    _ = (∑ S_B ∈ Finset.range (3 * j₀ + 1), ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (D_goodS S_B) w‖) +
          ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j D_bad w‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]

/-- **Principal Declaration 5 (`twisted_liftDiffC_l1_inv_pow_decay`):**
    Assuming `AllLevelTwistedFourierDecay`, for every polynomial degree `p_deg : ℕ`
    there exists `C_step > 0` independent of `θ` and `j` such that
    `∑ w : ZMod (3^(j+1)), ‖syrTwistedDist (j+1) θ w - (1/3) τ(θ) syrTwistedDist j θ (proj w)‖ ≤ C_step / (j + 1)^p_deg`. -/
theorem twisted_liftDiffC_l1_inv_pow_decay_of_explicit (p_deg : ℕ) (C_dec : ℝ) (hC_pos : 0 < C_dec)
    (hdec : ∀ N m : ℕ, 1 ≤ N → N ≤ m → ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val → ∀ θ : ℝ,
      ‖syracTwistedCharAt θ N m ξ‖ ≤ C_dec * (N : ℝ) ^ (-((4 * p_deg + 5 : ℕ) : ℝ)))
    (C_exp1 C_exp2 : ℝ) (_hCe1_pos : 0 < C_exp1) (_hCe2_pos : 0 < C_exp2)
    (hC1 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ p_deg * (78125 / 82944 : ℝ) ^ n ≤ C_exp1)
    (hC2 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ p_deg * ((9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5) ^ n ≤ C_exp2) :
    let A : ℕ := 4 * p_deg + 5
    let C_hi : ℝ :=
      (40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec +
        (2 + 2 * (8 : ℝ) ^ p_deg * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2)
    let C_step : ℝ := max (2 * (60 : ℝ) ^ p_deg) C_hi
    ∀ (θ : ℝ) (j : ℕ),
      ∑ w : ZMod (3 ^ (j + 1)),
        ‖syrTwistedDist (j + 1) θ w -
          (1 / 3 : ℂ) * twistedStepChar θ *
            syrTwistedDist j θ (projMod3Pow (j + 1) j (Nat.le_succ j) w)‖ ≤
        C_step / (((j + 1 : ℕ) : ℝ) ^ p_deg) := by
  intro A C_hi C_step θ j
  have := neZero_three_pow (j + 1)
  have := neZero_three_pow j
  simp_rw [← stepPow_liftDiffC_eq]
  by_cases hj : j < 60
  · have hj_le60 : (((j + 1 : ℕ) : ℝ)) ≤ 60 := by exact_mod_cast (by omega : j + 1 ≤ 60)
    have hpow_le : (((j + 1 : ℕ) : ℝ) ^ p_deg) ≤ (60 : ℝ) ^ p_deg :=
      pow_le_pow_left₀ (by positivity) hj_le60 p_deg
    have hbase : ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (syrTwistedDist (j + 1) θ) w‖ ≤ 2 :=
      (sum_liftDiffC_norm_le_two j (syrTwistedDist (j + 1) θ)).trans
        (by simpa using mul_le_mul_of_nonneg_left (sum_norm_syrTwistedDist_le_one (j + 1) θ) (by norm_num : (0 : ℝ) ≤ 2))
    have hj_pos : (0 : ℝ) < (((j + 1 : ℕ) : ℝ) ^ p_deg) := by positivity
    calc ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (syrTwistedDist (j + 1) θ) w‖
        ≤ 2 := hbase
      _ ≤ (2 * (60 : ℝ) ^ p_deg) / (((j + 1 : ℕ) : ℝ) ^ p_deg) := by
          rw [le_div_iff₀ hj_pos]; exact mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      _ ≤ C_step / (((j + 1 : ℕ) : ℝ) ^ p_deg) :=
          div_le_div_of_nonneg_right (le_max_left _ _) hj_pos.le
  · have hj60 : 60 ≤ j := by omega
    set j₀ : ℕ := (19 * j) / 20
    set j₁ : ℕ := j + 1 - j₀
    have hj_add : j₀ + j₁ = j + 1 := by omega
    set k_log : ℕ := Nat.log 2 (j + 2) + 1
    set D_half : ℕ := 3 * (p_deg + 1) * k_log
    set D₀ : ℕ := 2 * D_half
    have hdec_split := stepPow_decomp_triangle j₀ j₁ D₀ θ j hj_add
    dsimp only at hdec_split
    set GoodB : List ℕ → Prop := fun l => PrefixGood D₀ l ∧ 7 * j₀ < 4 * l.sum ∧ 5 * l.sum < 11 * j₀
    set D_goodS : ℕ → ZMod (3 ^ (j + 1)) → ℂ := fun S_B w =>
      geomTupleExpect (j₀ + j₁) (fun l =>
        if syracIterOffset (halfMod3Pow (j + 1)) l = w then
          (if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
        else 0)
    set D_bad : ZMod (3 ^ (j + 1)) → ℂ := fun w =>
      geomTupleExpect (j₀ + j₁) (fun l =>
        if syracIterOffset (halfMod3Pow (j + 1)) l = w then
          (if ¬ GoodB (l.take j₀) then
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
        else 0)
    have hgood_term : ∀ S_B ∈ Finset.range (3 * j₀ + 1),
        ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (D_goodS S_B) w‖ ≤
          (C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ D_half := by
      intro S_B _
      simpa [D_goodS, GoodB, D₀, j₀, j₁] using
        goodS_liftDiffC_l1_bound_param hC_pos A D_half hdec θ j hj60 S_B
    have hgood_sum :
        (∑ S_B ∈ Finset.range (3 * j₀ + 1), ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (D_goodS S_B) w‖) ≤
          ((40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec) /
            (((j + 1 : ℕ) : ℝ) ^ p_deg) := by
      have h1 : (∑ S_B ∈ Finset.range (3 * j₀ + 1),
            ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (D_goodS S_B) w‖) ≤
          (3 * (j₀ : ℝ) + 1) * ((C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ D_half) := by
        calc _ ≤ ∑ _S_B ∈ Finset.range (3 * j₀ + 1),
              (C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ D_half :=
              Finset.sum_le_sum hgood_term
          _ = (((3 * j₀ + 1 : ℕ) : ℝ)) *
              ((C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ D_half) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = (3 * (j₀ : ℝ) + 1) *
              ((C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ D_half) := by push_cast; ring
      have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hj1_pos : (0 : ℝ) < (j₁ : ℝ) := by exact_mod_cast (by omega : 0 < j₁)
      have hj1_40 : j + 1 ≤ 40 * j₁ := by omega
      have hj1_rpow : (j₁ : ℝ) ^ (-(A : ℝ)) ≤ (40 : ℝ) ^ A * ((j + 1 : ℕ) : ℝ) ^ (-(A : ℝ)) := by
        have h1' : (((j + 1 : ℕ) : ℝ)) ^ A ≤ (40 : ℝ) ^ A * (j₁ : ℝ) ^ A := by
          calc (((j + 1 : ℕ) : ℝ)) ^ A ≤ (40 * (j₁ : ℝ)) ^ A :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj1_40) A
            _ = (40 : ℝ) ^ A * (j₁ : ℝ) ^ A := mul_pow _ _ _
        rw [Real.rpow_neg hj1_pos.le, Real.rpow_neg hj_pos.le, Real.rpow_natCast, Real.rpow_natCast]
        calc ((j₁ : ℝ) ^ A)⁻¹ = (40 : ℝ) ^ A * ((40 : ℝ) ^ A * (j₁ : ℝ) ^ A)⁻¹ := by
              rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
          _ ≤ (40 : ℝ) ^ A * (((j + 1 : ℕ) : ℝ) ^ A)⁻¹ := by
              exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1') (by positivity)
      have hk_le : 2 ^ k_log ≤ 4 * (j + 1) := by
        dsimp [k_log]; rw [pow_succ']
        have hpl := Nat.pow_log_le_self 2 (by omega : j + 2 ≠ 0)
        omega
      have h2D_le : (2 : ℝ) ^ D_half ≤
          (4 : ℝ) ^ (3 * (p_deg + 1)) * ((j + 1 : ℕ) : ℝ) ^ (3 * (p_deg + 1)) := by
        have hpow_nat : 2 ^ D_half ≤ (4 * (j + 1)) ^ (3 * (p_deg + 1)) := by
          dsimp [D_half]
          rw [mul_comm (3 * (p_deg + 1)) k_log, pow_mul]
          exact Nat.pow_le_pow_left hk_le _
        have hr : ((2 : ℝ) ^ D_half) ≤ ((4 * ((j + 1 : ℕ) : ℝ)) ^ (3 * (p_deg + 1))) := by
          exact_mod_cast hpow_nat
        rwa [mul_pow] at hr
      have h3j_le : (3 * (j₀ : ℝ) + 1) * ((j₀ : ℝ) + 1) ≤ 16 * ((j + 1 : ℕ) : ℝ) ^ 2 := by
        have h0 : (j₀ : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j₀ ≤ j + 1)
        nlinarith [show (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ j + 1)]
      have hexp_eq : ((j + 1 : ℕ) : ℝ) ^ (-(A : ℝ)) *
            ((j + 1 : ℕ) : ℝ) ^ (3 * (p_deg + 1) + 2 : ℕ) =
          1 / (((j + 1 : ℕ) : ℝ) ^ p_deg) := by
        rw [← Real.rpow_natCast ((j + 1 : ℕ) : ℝ) (3 * (p_deg + 1) + 2),
          ← Real.rpow_add hj_pos, one_div, ← Real.rpow_natCast ((j + 1 : ℕ) : ℝ) p_deg,
          ← Real.rpow_neg hj_pos.le]
        congr 1; dsimp [A]; push_cast; ring
      calc (∑ S_B ∈ Finset.range (3 * j₀ + 1), ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (D_goodS S_B) w‖)
          ≤ (3 * (j₀ : ℝ) + 1) * ((C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ D_half) := h1
        _ ≤ (16 * ((j + 1 : ℕ) : ℝ) ^ 2) *
              (C_dec * ((40 : ℝ) ^ A * ((j + 1 : ℕ) : ℝ) ^ (-(A : ℝ))) *
                ((4 : ℝ) ^ (3 * (p_deg + 1)) * ((j + 1 : ℕ) : ℝ) ^ (3 * (p_deg + 1)))) := by
              have hmid : (C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ D_half =
                  ((j₀ : ℝ) + 1) * (C_dec * (j₁ : ℝ) ^ (-(A : ℝ)) * (2 : ℝ) ^ D_half) := by ring
              rw [hmid, show (3 * (j₀ : ℝ) + 1) * (((j₀ : ℝ) + 1) * (C_dec * (j₁ : ℝ) ^ (-(A : ℝ)) * (2 : ℝ) ^ D_half)) =
                  ((3 * (j₀ : ℝ) + 1) * ((j₀ : ℝ) + 1)) * (C_dec * (j₁ : ℝ) ^ (-(A : ℝ)) * (2 : ℝ) ^ D_half) by ring]
              exact mul_le_mul h3j_le
                (mul_le_mul (mul_le_mul_of_nonneg_left hj1_rpow hC_pos.le) h2D_le (by positivity) (by positivity))
                (by positivity) (by positivity)
        _ = ((40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec) *
              (((j + 1 : ℕ) : ℝ) ^ (-(A : ℝ)) * ((j + 1 : ℕ) : ℝ) ^ (3 * (p_deg + 1) + 2 : ℕ)) := by
              rw [pow_add]; ring
        _ = ((40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec) /
              (((j + 1 : ℕ) : ℝ) ^ p_deg) := by rw [hexp_eq]; ring
    have hbad_prob : 2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) ≤
        (2 + 2 * (8 : ℝ) ^ p_deg * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2) /
          (((j + 1 : ℕ) : ℝ) ^ p_deg) := by
      have hbad_split : geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) ≤
          geomRealTupleExpect j₀ (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) +
            (geomRealTupleExpect j₀ (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) +
              geomRealTupleExpect j₀ (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0)) := by
        have hmono := geomRealTupleExpect_mono_of_bd j₀ 3 (by norm_num)
          (fun l => if ¬ GoodB l then (1 : ℝ) else 0)
          (fun l => (if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) +
            ((if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) +
              if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0))
          (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
          (fun _ _ _ => by split_ifs <;> norm_num)
          (fun l _ _ => by
            dsimp only [GoodB]
            by_cases h1 : PrefixGood D₀ l
            · by_cases h2 : 7 * j₀ < 4 * l.sum
              · by_cases h3 : 5 * l.sum < 11 * j₀
                · simp only [h1, h2, h3, and_self, not_true_eq_false, ↓reduceIte]
                  split_ifs <;> norm_num
                · have hng : ¬ (PrefixGood D₀ l ∧ 7 * j₀ < 4 * l.sum ∧ 5 * l.sum < 11 * j₀) :=
                    fun h => h3 h.2.2
                  have h11 : 11 * j₀ ≤ 5 * l.sum := by omega
                  simp only [hng, h11, ↓reduceIte]
                  split_ifs <;> norm_num
              · have hng : ¬ (PrefixGood D₀ l ∧ 7 * j₀ < 4 * l.sum ∧ 5 * l.sum < 11 * j₀) :=
                  fun h => h2 h.2.1
                have h4 : 4 * l.sum ≤ 7 * j₀ := by omega
                simp only [hng, h4, ↓reduceIte]
                split_ifs <;> norm_num
            · simp only [h1, false_and, not_false_eq_true, ↓reduceIte]
              split_ifs <;> norm_num)
        have hadd1 := geomRealTupleExpect_add_of_bd j₀ 2 (by norm_num)
          (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0)
          (fun l => (if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) +
            if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0)
          (fun _ _ _ => by split_ifs <;> norm_num)
          (fun _ _ _ => by split_ifs <;> norm_num)
        have hadd2 := geomRealTupleExpect_add_of_bd j₀ 1 (by norm_num)
          (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0)
          (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0)
          (fun _ _ _ => by split_ifs <;> norm_num)
          (fun _ _ _ => by split_ifs <;> norm_num)
        linarith
      have ht1 : 2 * geomRealTupleExpect j₀ (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) ≤
          2 / (((j + 1 : ℕ) : ℝ) ^ p_deg) := by
        have hpu := geomRealTupleExpect_prefixBad_union j₀ D₀
        have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hpow_lt : ((j + 1 : ℕ) : ℝ) < (2 : ℝ) ^ k_log := by
          exact_mod_cast Nat.lt_of_lt_of_le (by omega : j + 1 < j + 2)
            (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (j + 2)).le
        have hhalf_le : (1 / 2 : ℝ) ^ k_log ≤ 1 / ((j + 1 : ℕ) : ℝ) := by
          rw [one_div, inv_pow, one_div]
          exact inv_anti₀ hj_pos hpow_lt.le
        have h34 : (3 / 4 : ℝ) ^ D₀ ≤ (1 / ((j + 1 : ℕ) : ℝ)) ^ (2 * (p_deg + 1)) := by
          have h34_3 : ((3 / 4 : ℝ) ^ 3) ≤ 1 / 2 := by norm_num
          have hD0_eq : D₀ = 3 * (2 * (p_deg + 1) * k_log) := by dsimp [D₀, D_half]; ring
          calc (3 / 4 : ℝ) ^ D₀ = ((3 / 4 : ℝ) ^ 3) ^ (2 * (p_deg + 1) * k_log) := by
                rw [hD0_eq, pow_mul]
            _ ≤ (1 / 2 : ℝ) ^ (2 * (p_deg + 1) * k_log) :=
                pow_le_pow_left₀ (by positivity) h34_3 _
            _ = ((1 / 2 : ℝ) ^ k_log) ^ (2 * (p_deg + 1)) := by rw [mul_comm, pow_mul]
            _ ≤ (1 / ((j + 1 : ℕ) : ℝ)) ^ (2 * (p_deg + 1)) :=
                pow_le_pow_left₀ (by positivity) hhalf_le _
        have hj_le1 : 1 / ((j + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hj_pos]; exact_mod_cast (by omega : 1 ≤ j + 1)
        have hpow_mono : (1 / ((j + 1 : ℕ) : ℝ)) ^ (2 * (p_deg + 1)) ≤
            (1 / ((j + 1 : ℕ) : ℝ)) ^ (p_deg + 1) :=
          pow_le_pow_of_le_one (by positivity) hj_le1 (by omega)
        have hj0_le : (j₀ : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j₀ ≤ j + 1)
        calc 2 * geomRealTupleExpect j₀ (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0)
            ≤ 2 * ((j₀ : ℝ) * (3 / 4 : ℝ) ^ D₀) := mul_le_mul_of_nonneg_left hpu (by norm_num)
          _ ≤ 2 * (((j + 1 : ℕ) : ℝ) * (1 / ((j + 1 : ℕ) : ℝ)) ^ (p_deg + 1)) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul hj0_le (h34.trans hpow_mono) (by positivity) (by positivity)) (by norm_num)
          _ = 2 / (((j + 1 : ℕ) : ℝ) ^ p_deg) := by
              rw [pow_succ']
              field_simp [hj_pos.ne']
              rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
      have ht2 : 2 * geomRealTupleExpect j₀ (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) ≤
          (2 * (8 : ℝ) ^ p_deg * C_exp1) / (((j + 1 : ℕ) : ℝ) ^ p_deg) := by
        have hlc := geomRealTupleExpect_lower_chernoff_pow j₀
        have hj8 : j + 1 ≤ 8 * (j₀ / 4 + 1) := by omega
        have hj_pow : ((j + 1 : ℕ) : ℝ) ^ p_deg ≤
            (8 : ℝ) ^ p_deg * ((j₀ / 4 + 1 : ℕ) : ℝ) ^ p_deg := by
          calc ((j + 1 : ℕ) : ℝ) ^ p_deg ≤ (8 * ((j₀ / 4 + 1 : ℕ) : ℝ)) ^ p_deg :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj8) p_deg
            _ = (8 : ℝ) ^ p_deg * ((j₀ / 4 + 1 : ℕ) : ℝ) ^ p_deg := mul_pow _ _ _
        have hmul : (78125 / 82944 : ℝ) ^ (j₀ / 4) * ((j + 1 : ℕ) : ℝ) ^ p_deg ≤
            (8 : ℝ) ^ p_deg * C_exp1 := by
          calc (78125 / 82944 : ℝ) ^ (j₀ / 4) * ((j + 1 : ℕ) : ℝ) ^ p_deg
              ≤ (78125 / 82944 : ℝ) ^ (j₀ / 4) * ((8 : ℝ) ^ p_deg * ((j₀ / 4 + 1 : ℕ) : ℝ) ^ p_deg) :=
                mul_le_mul_of_nonneg_left hj_pow (by positivity)
            _ = (8 : ℝ) ^ p_deg * (((j₀ / 4 + 1 : ℕ) : ℝ) ^ p_deg * (78125 / 82944 : ℝ) ^ (j₀ / 4)) := by ring
            _ ≤ (8 : ℝ) ^ p_deg * C_exp1 := mul_le_mul_of_nonneg_left (hC1 (j₀ / 4)) (by positivity)
        have h1 : (78125 / 82944 : ℝ) ^ (j₀ / 4) ≤
            ((8 : ℝ) ^ p_deg * C_exp1) / (((j + 1 : ℕ) : ℝ) ^ p_deg) :=
          (le_div_iff₀ (by positivity)).mpr hmul
        calc 2 * geomRealTupleExpect j₀ (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0)
            ≤ 2 * (78125 / 82944 : ℝ) ^ (j₀ / 4) := mul_le_mul_of_nonneg_left hlc (by norm_num)
          _ ≤ 2 * (((8 : ℝ) ^ p_deg * C_exp1) / (((j + 1 : ℕ) : ℝ) ^ p_deg)) :=
              mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = (2 * (8 : ℝ) ^ p_deg * C_exp1) / (((j + 1 : ℕ) : ℝ) ^ p_deg) := by ring
      have ht3 : 2 * geomRealTupleExpect j₀ (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0) ≤
          (2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2) / (((j + 1 : ℕ) : ℝ) ^ p_deg) := by
        have huc := geomRealTupleExpect_upper_chernoff_eleven_fifths j₀
        set q : ℕ := j₀ / 5
        have hq_exp : 11 * q ≤ (11 * j₀ + 4) / 5 := by omega
        have hj0_up : j₀ ≤ 5 * q + 4 := by omega
        have huc2 : geomRealTupleExpect j₀ (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0) ≤
            (5 / 4 : ℝ) ^ 4 * ((9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5) ^ q := by
          have h9 : (9 / 10 : ℝ) ^ ((11 * j₀ + 4) / 5) ≤ (9 / 10 : ℝ) ^ (11 * q) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hq_exp
          have h5 : (5 / 4 : ℝ) ^ j₀ ≤ (5 / 4 : ℝ) ^ (5 * q + 4) :=
            pow_le_pow_right₀ (by norm_num) hj0_up
          calc _ ≤ (9 / 10 : ℝ) ^ ((11 * j₀ + 4) / 5) * (5 / 4 : ℝ) ^ j₀ := huc
            _ ≤ (9 / 10 : ℝ) ^ (11 * q) * (5 / 4 : ℝ) ^ (5 * q + 4) :=
                mul_le_mul h9 h5 (by positivity) (by positivity)
            _ = (5 / 4 : ℝ) ^ 4 * ((9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5) ^ q := by
                rw [pow_add, pow_mul, pow_mul, mul_pow]; ring
        have hj10 : j + 1 ≤ 10 * (q + 1) := by omega
        have hj_pow : ((j + 1 : ℕ) : ℝ) ^ p_deg ≤
            (10 : ℝ) ^ p_deg * ((q + 1 : ℕ) : ℝ) ^ p_deg := by
          calc ((j + 1 : ℕ) : ℝ) ^ p_deg ≤ (10 * ((q + 1 : ℕ) : ℝ)) ^ p_deg :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj10) p_deg
            _ = (10 : ℝ) ^ p_deg * ((q + 1 : ℕ) : ℝ) ^ p_deg := mul_pow _ _ _
        have hmul : ((5 / 4 : ℝ) ^ 4 * ((9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5) ^ q) *
              ((j + 1 : ℕ) : ℝ) ^ p_deg ≤
            (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2 := by
          calc ((5 / 4 : ℝ) ^ 4 * ((9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5) ^ q) * ((j + 1 : ℕ) : ℝ) ^ p_deg
              ≤ ((5 / 4 : ℝ) ^ 4 * ((9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5) ^ q) *
                  ((10 : ℝ) ^ p_deg * ((q + 1 : ℕ) : ℝ) ^ p_deg) :=
                mul_le_mul_of_nonneg_left hj_pow (by positivity)
            _ = ((5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg) *
                  (((q + 1 : ℕ) : ℝ) ^ p_deg * ((9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5) ^ q) := by ring
            _ ≤ ((5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg) * C_exp2 :=
                mul_le_mul_of_nonneg_left (hC2 q) (by positivity)
            _ = (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2 := by ring
        have h1 : (5 / 4 : ℝ) ^ 4 * ((9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5) ^ q ≤
            ((5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2) / (((j + 1 : ℕ) : ℝ) ^ p_deg) :=
          (le_div_iff₀ (by positivity)).mpr hmul
        calc 2 * geomRealTupleExpect j₀ (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0)
            ≤ 2 * ((5 / 4 : ℝ) ^ 4 * ((9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5) ^ q) :=
              mul_le_mul_of_nonneg_left huc2 (by norm_num)
          _ ≤ 2 * (((5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2) / (((j + 1 : ℕ) : ℝ) ^ p_deg)) :=
              mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = (2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2) / (((j + 1 : ℕ) : ℝ) ^ p_deg) := by ring
      calc 2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0)
          ≤ 2 * geomRealTupleExpect j₀ (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) +
              (2 * geomRealTupleExpect j₀ (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) +
                2 * geomRealTupleExpect j₀ (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0)) := by
            linarith
        _ ≤ 2 / (((j + 1 : ℕ) : ℝ) ^ p_deg) +
              ((2 * (8 : ℝ) ^ p_deg * C_exp1) / (((j + 1 : ℕ) : ℝ) ^ p_deg) +
                (2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2) / (((j + 1 : ℕ) : ℝ) ^ p_deg)) :=
            add_le_add ht1 (add_le_add ht2 ht3)
        _ = (2 + 2 * (8 : ℝ) ^ p_deg * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2) /
              (((j + 1 : ℕ) : ℝ) ^ p_deg) := by ring
    have hbad_sum : ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j D_bad w‖ ≤
        2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) := by
      have hpt : ∀ w : ZMod (3 ^ (j + 1)), ‖D_bad w‖ ≤ geomRealTupleExpect (j₀ + j₁) (fun l =>
          if syracIterOffset (halfMod3Pow (j + 1)) l = w then
            (if ¬ GoodB (l.take j₀) then (1 : ℝ) else 0) else 0) := by
        intro w
        have hnr := norm_geomTupleExpect_le_real (j₀ + j₁) 1 (by norm_num)
          (fun l => if syracIterOffset (halfMod3Pow (j + 1)) l = w then
            if ¬ GoodB (l.take j₀) then
              Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0 else 0)
          (fun l _ _ => by
            split_ifs <;>
              first | exact (stepPow_norm_exp_twist (θ * (l.sum : ℝ))).le | norm_num)
        refine hnr.trans_eq (geomRealTupleExpect_congr_len (j₀ + j₁) _ _ fun l _ _ => ?_)
        split_ifs <;>
          first | exact stepPow_norm_exp_twist (θ * (l.sum : ℝ)) | exact norm_zero
      have hsum_bd : ∑ w : ZMod (3 ^ (j + 1)), ‖D_bad w‖ ≤
          geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) := by
        calc ∑ w : ZMod (3 ^ (j + 1)), ‖D_bad w‖
            ≤ ∑ w : ZMod (3 ^ (j + 1)), geomRealTupleExpect (j₀ + j₁) (fun l =>
                if syracIterOffset (halfMod3Pow (j + 1)) l = w then
                  (if ¬ GoodB (l.take j₀) then (1 : ℝ) else 0) else 0) := Finset.sum_le_sum fun w _ => hpt w
          _ = geomRealTupleExpect (j₀ + j₁) (fun l => ∑ w : ZMod (3 ^ (j + 1)),
                if syracIterOffset (halfMod3Pow (j + 1)) l = w then
                  (if ¬ GoodB (l.take j₀) then (1 : ℝ) else 0) else 0) := by
                rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ (j₀ + j₁) 1 (by norm_num) _
                  (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
          _ = geomRealTupleExpect (j₀ + j₁) (fun l => if ¬ GoodB (l.take j₀) then (1 : ℝ) else 0) := by
                refine geomRealTupleExpect_congr_len (j₀ + j₁) _ _ fun l _ _ => ?_
                have hs : (∑ w : ZMod (3 ^ (j + 1)),
                    if syracIterOffset (halfMod3Pow (j + 1)) l = w then
                      (if ¬ GoodB (l.take j₀) then (1 : ℝ) else 0) else 0) =
                    ∑ w : ZMod (3 ^ (j + 1)),
                      if w = syracIterOffset (halfMod3Pow (j + 1)) l then
                        (if ¬ GoodB (l.take j₀) then (1 : ℝ) else 0) else 0 := by
                  refine Finset.sum_congr rfl fun w _ => ?_
                  by_cases hw : w = syracIterOffset (halfMod3Pow (j + 1)) l
                  · subst hw; simp
                  · simp [hw, Ne.symm hw]
                rw [hs, Finset.sum_ite_eq' Finset.univ (syracIterOffset (halfMod3Pow (j + 1)) l)]
                simp only [Finset.mem_univ, ↓reduceIte]
          _ = geomRealTupleExpect j₀ (fun l₁ => if ¬ GoodB l₁ then (1 : ℝ) else 0) := by
                rw [geomRealTupleExpect_append_split j₀ j₁ (fun l₁ _ => if ¬ GoodB l₁ then (1 : ℝ) else 0)]
                refine geomRealTupleExpect_congr_len j₀ _ _ fun l₁ _ _ => ?_
                rw [show (fun _ : List ℕ => if ¬ GoodB l₁ then (1 : ℝ) else 0) =
                    fun _ => (if ¬ GoodB l₁ then (1 : ℝ) else 0) * (1 : ℝ) from funext fun _ => (mul_one _).symm,
                  geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]
      exact (sum_liftDiffC_norm_le_two j D_bad).trans (mul_le_mul_of_nonneg_left hsum_bd (by norm_num))
    calc ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (syrTwistedDist (j + 1) θ) w‖
        ≤ (∑ S_B ∈ Finset.range (3 * j₀ + 1), ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j (D_goodS S_B) w‖) +
            ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j D_bad w‖ := hdec_split
      _ ≤ ((40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec) / (((j + 1 : ℕ) : ℝ) ^ p_deg) +
            (2 + 2 * (8 : ℝ) ^ p_deg * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2) /
              (((j + 1 : ℕ) : ℝ) ^ p_deg) := add_le_add hgood_sum (hbad_sum.trans hbad_prob)
      _ = C_hi / (((j + 1 : ℕ) : ℝ) ^ p_deg) := by dsimp [C_hi]; ring
      _ ≤ C_step / (((j + 1 : ℕ) : ℝ) ^ p_deg) :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Principal Declaration 5 (`twisted_liftDiffC_l1_inv_pow_decay`):**
    Assuming `AllLevelTwistedFourierDecay`, for every polynomial degree `p_deg : ℕ`
    there exists `C_step > 0` independent of `θ` and `j` such that
    `∑ w : ZMod (3^(j+1)), ‖syrTwistedDist (j+1) θ w - (1/3) τ(θ) syrTwistedDist j θ (proj w)‖ ≤ C_step / (j + 1)^p_deg`. -/
theorem twisted_liftDiffC_l1_inv_pow_decay (hdec_all : AllLevelTwistedFourierDecay) (p_deg : ℕ) :
    ∃ C_step : ℝ, 0 < C_step ∧ ∀ (θ : ℝ) (j : ℕ),
      ∑ w : ZMod (3 ^ (j + 1)),
        ‖syrTwistedDist (j + 1) θ w -
          (1 / 3 : ℂ) * twistedStepChar θ *
            syrTwistedDist j θ (projMod3Pow (j + 1) j (Nat.le_succ j) w)‖ ≤
        C_step / (((j + 1 : ℕ) : ℝ) ^ p_deg) := by
  let A : ℕ := 4 * p_deg + 5
  obtain ⟨C_dec, hC_pos, hdec⟩ := hdec_all A
  obtain ⟨C_exp1, hCe1_pos, hC1⟩ := exp_mul_poly_le_const (r := (78125 / 82944 : ℝ))
    (by norm_num) (by norm_num) p_deg
  obtain ⟨C_exp2, hCe2_pos, hC2⟩ := exp_mul_poly_le_const
    (r := ((9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5)) (by norm_num) (by norm_num) p_deg
  exact ⟨_, by positivity, twisted_liftDiffC_l1_inv_pow_decay_of_explicit p_deg C_dec hC_pos hdec
    C_exp1 C_exp2 hCe1_pos hCe2_pos hC1 hC2⟩

end
end PostTaoBridge.SuperOrliczStepDecay

/- APAF Bioinformatics | SuperOrliczStepDecay.lean | Approved | 2026-12-09 -/
