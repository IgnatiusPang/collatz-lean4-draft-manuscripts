/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.SyracuseGeomExpectation
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.TwistedProposition71
import CollatzAnalytic.Section6PrefixInjectivity
import CollatzSynthesis.TwistedZModFourierCore
import CollatzSynthesis.TwistedZModKLCore

/-!
# `CollatzSynthesis.TwistedSection6ParsevalCore`
-/

namespace CollatzSynthesis.Tier3BClosure

open scoped BigOperators Classical
open CollatzLean CollatzAnalytic CollatzSynthesis
noncomputable section

/-- Single-step geometric halving characteristic `((1 / 2) * exp(θ * I)) / (1 - (1 / 2) * exp(θ * I))`. -/
def twistedStepChar (θ : ℝ) : ℂ :=
  ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
    (1 - (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

theorem twistedStepChar_zero : twistedStepChar 0 = 1 := by
  unfold twistedStepChar; simp; norm_num

private lemma t22Pars_normSq_two_sub_exp (θ : ℝ) :
    Complex.normSq (2 - Complex.exp ((θ : ℂ) * Complex.I)) = 5 - 4 * Real.cos θ := by
  set e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hre : (2 - e).re = 2 - Real.cos θ := by simp [e, Complex.exp_ofReal_mul_I_re]
  have him : (2 - e).im = -Real.sin θ := by simp [e, Complex.exp_ofReal_mul_I_im]
  rw [Complex.normSq_apply, hre, him]
  nlinarith [Real.cos_sq_add_sin_sq θ]

private lemma t22Pars_eq_div_two_sub (θ : ℝ) :
    twistedStepChar θ =
      Complex.exp ((θ : ℂ) * Complex.I) / (2 - Complex.exp ((θ : ℂ) * Complex.I)) := by
  set e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hnsq : 0 < Complex.normSq (2 - e) := by
    rw [t22Pars_normSq_two_sub_exp]; linarith [Real.cos_le_one θ]
  have h2e_ne : 2 - e ≠ 0 := fun h0 => by rw [h0, map_zero] at hnsq; linarith
  have h1e_ne : 1 - (1 / 2 : ℂ) * e ≠ 0 := fun h0 => h2e_ne (by linear_combination 2 * h0)
  unfold twistedStepChar; dsimp only [e]
  rw [div_eq_div_iff h1e_ne h2e_ne]; ring

theorem twisted_geometric_characteristic_modulus_and_gaussian_decay :
    (∀ θ : ℝ,
      (∑' b : ℕ, ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (b + 1)) =
        twistedStepChar θ) ∧
    (∀ θ : ℝ, ‖twistedStepChar θ‖ ^ 2 = 1 / (5 - 4 * Real.cos θ)) ∧
    (∀ θ : ℝ, |θ| ≤ Real.pi →
      ‖twistedStepChar θ‖ ^ 2 ≤ 1 / (1 + (8 / Real.pi ^ 2) * θ ^ 2) ∧
        1 / (1 + (8 / Real.pi ^ 2) * θ ^ 2) ≤
          Real.exp (-((8 / (9 * Real.pi ^ 2)) * θ ^ 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ
    set z : ℂ := (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hz_norm : ‖z‖ < 1 := by
      dsimp [z]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; norm_num
    have hpow : (fun b : ℕ => z ^ (b + 1)) = fun b : ℕ => z * z ^ b := funext fun b => pow_succ' z b
    rw [hpow, tsum_mul_left, tsum_geometric_of_norm_lt_one hz_norm, ← div_eq_mul_inv]; rfl
  · intro θ
    rw [t22Pars_eq_div_two_sub θ, norm_div, div_pow, Complex.norm_exp_ofReal_mul_I, one_pow,
      ← Complex.normSq_eq_norm_sq, t22Pars_normSq_two_sub_exp]
  · intro θ hθ
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hmod : ‖twistedStepChar θ‖ ^ 2 = 1 / (5 - 4 * Real.cos θ) := by
      rw [t22Pars_eq_div_two_sub θ, norm_div, div_pow, Complex.norm_exp_ofReal_mul_I, one_pow,
        ← Complex.normSq_eq_norm_sq, t22Pars_normSq_two_sub_exp]
    set x : ℝ := |θ| / 2
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx_hi : x ≤ Real.pi / 2 := by dsimp [x]; linarith
    have hjord_sq : (2 / Real.pi * x) ^ 2 ≤ Real.sin x ^ 2 :=
      pow_le_pow_left₀ (by positivity) (Real.mul_le_sin hx0 hx_hi) 2
    have hlhs_sq : (2 / Real.pi * x) ^ 2 = θ ^ 2 / Real.pi ^ 2 := by
      dsimp [x]; field_simp [hpi_pos.ne']; linarith [sq_abs θ]
    have hcos_id : 1 - Real.cos θ = 2 * Real.sin x ^ 2 := by
      have hc1 : Real.cos θ = Real.cos |θ| := (Real.cos_abs θ).symm
      have hc2 : |θ| = 2 * x := by dsimp [x]; ring
      rw [hc1, hc2, Real.cos_two_mul, Real.cos_sq']; ring
    have h5_ge : 1 + (8 / Real.pi ^ 2) * θ ^ 2 ≤ 5 - 4 * Real.cos θ := by
      have h1 : 5 - 4 * Real.cos θ = 1 + 4 * (1 - Real.cos θ) := by ring
      have h2 : (8 / Real.pi ^ 2) * θ ^ 2 = 8 * (θ ^ 2 / Real.pi ^ 2) := by ring
      rw [h1, hcos_id, h2]; linarith [hjord_sq, hlhs_sq]
    set u : ℝ := (8 / Real.pi ^ 2) * θ ^ 2
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have h1u_pos : 0 < 1 + u := by linarith
    have hrat_le : ‖twistedStepChar θ‖ ^ 2 ≤ 1 / (1 + u) := by
      rw [hmod]; exact one_div_le_one_div_of_le h1u_pos h5_ge
    have hth_sq : θ ^ 2 ≤ Real.pi ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg θ) hθ 2
    have hu_le8 : u ≤ 8 := by
      dsimp [u]
      have hdiv_le : θ ^ 2 / Real.pi ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hth_sq
      linarith [show (8 / Real.pi ^ 2) * θ ^ 2 = 8 * (θ ^ 2 / Real.pi ^ 2) by ring]
    have hlog_ub : Real.log (1 / (1 + u)) ≤ -((8 / (9 * Real.pi ^ 2)) * θ ^ 2) := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (1 + u))
      have hsub : 1 / (1 + u) - 1 = -(u / (1 + u)) := by field_simp [h1u_pos.ne']; ring
      have h9 : u / 9 ≤ u / (1 + u) := div_le_div_of_nonneg_left hu_nn h1u_pos (by linarith)
      have hneg9 : -(u / (1 + u)) ≤ -(u / 9) := neg_le_neg h9
      have hu9_eq : -(u / 9) = -((8 / (9 * Real.pi ^ 2)) * θ ^ 2) := by dsimp [u]; ring
      linarith
    have hexp_le : 1 / (1 + u) ≤ Real.exp (-((8 / (9 * Real.pi ^ 2)) * θ ^ 2)) := by
      have he := Real.exp_le_exp.mpr hlog_ub
      rwa [Real.exp_log (by positivity)] at he
    exact ⟨hrat_le, hexp_le⟩

/-- Phase-twisted `j`-step Syracuse residue mass `𝔼[exp(i * θ * l.sum) * 1_{off_j(l) = w}]`. -/
def syrTwistedDist (j : ℕ) (θ : ℝ) (w : ZMod (3 ^ j)) : ℂ :=
  geomTupleExpect j (fun l =>
    if syracIterOffset (halfMod3Pow j) l = w then
      Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I)
    else 0)

theorem sum_norm_syrTwistedDist_le_one (j : ℕ) (θ : ℝ) :
    ∑ w : ZMod (3 ^ j), ‖syrTwistedDist j θ w‖ ≤ 1 := by
  have hpt : ∀ w : ZMod (3 ^ j),
      ‖syrTwistedDist j θ w‖ ≤
        geomRealTupleExpect j (fun l => if syracIterOffset (halfMod3Pow j) l = w then 1 else 0) := by
    intro w
    refine (norm_geomTupleExpect_le_real j 1 (by norm_num) _
      (fun _ _ _ => by split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])).trans_eq ?_
    exact geomRealTupleExpect_congr_len j _ _ fun _ _ _ => by
      split_ifs <;> simp only [norm_exp_twist, norm_zero]
  refine (Finset.sum_le_sum fun w _ => hpt w).trans_eq ?_
  rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ j 1 (by norm_num)
    (fun w l => if syracIterOffset (halfMod3Pow j) l = w then (1 : ℝ) else 0)
    (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
  have h1 : (fun l => ∑ w : ZMod (3 ^ j),
      if syracIterOffset (halfMod3Pow j) l = w then (1 : ℝ) else 0) = fun _ => 1 := funext fun l => by
    rw [Finset.sum_ite_eq Finset.univ (syracIterOffset (halfMod3Pow j) l)]; simp
  rw [h1, geomRealTupleExpect_const_one]

/-- Exact complex marginal identity `marginal3C (j+1) j _ (syrTwistedDist (j+1) θ) u = τ(θ) * syrTwistedDist j θ u`. -/
theorem marginal3C_syrTwistedDist (j : ℕ) (θ : ℝ) (u : ZMod (3 ^ j)) :
    marginal3C (j + 1) j (Nat.le_succ j) (syrTwistedDist (j + 1) θ) u =
      twistedStepChar θ * syrTwistedDist j θ u := by
  unfold marginal3C syrTwistedDist
  have hpull : ∀ x : ZMod (3 ^ (j + 1)),
      (if projMod3Pow (j + 1) j (Nat.le_succ j) x = u then
        geomTupleExpect (j + 1) (fun l =>
          if syracIterOffset (halfMod3Pow (j + 1)) l = x then
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
      else 0) =
      geomTupleExpect (j + 1) (fun l =>
        if projMod3Pow (j + 1) j (Nat.le_succ j) x = u ∧ syracIterOffset (halfMod3Pow (j + 1)) l = x then
          Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) := by
    intro x
    by_cases hx : projMod3Pow (j + 1) j (Nat.le_succ j) x = u
    · simp [hx]
    · simp only [hx, ↓reduceIte, false_and]
      rw [show (fun _ : List ℕ => (0 : ℂ)) = fun _ => (0 : ℂ) * 1 by funext _; ring,
        geomTupleExpect_mul_left, zero_mul]
  simp_rw [hpull]
  rw [← geomTupleExpect_finset_sum_of_bd Finset.univ (j + 1) 1 (by norm_num) _
    (fun _ _ _ _ _ => by split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])]
  have hcol :
      geomTupleExpect (j + 1) (fun l => ∑ x : ZMod (3 ^ (j + 1)),
        if projMod3Pow (j + 1) j (Nat.le_succ j) x = u ∧ syracIterOffset (halfMod3Pow (j + 1)) l = x then
          Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) =
      geomTupleExpect (j + 1) (fun l =>
        (if syracIterOffset (halfMod3Pow j) (l.take j) = u then
          Complex.exp (((θ * ((l.take j).sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) *
          Complex.exp (((θ * ((l.drop j).sum : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    refine geomTupleExpect_congr_len (j + 1) _ _ fun l hlen => ?_
    have heq : (∑ x : ZMod (3 ^ (j + 1)),
        if projMod3Pow (j + 1) j (Nat.le_succ j) x = u ∧ syracIterOffset (halfMod3Pow (j + 1)) l = x then
          Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) =
        ∑ x : ZMod (3 ^ (j + 1)),
          if x = syracIterOffset (halfMod3Pow (j + 1)) l then
            (if projMod3Pow (j + 1) j (Nat.le_succ j) (syracIterOffset (halfMod3Pow (j + 1)) l) = u then
              Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
          else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = syracIterOffset (halfMod3Pow (j + 1)) l
      · subst hx; simp
      · simp [hx, Ne.symm hx]
    rw [heq, Finset.sum_ite_eq' Finset.univ (syracIterOffset (halfMod3Pow (j + 1)) l)]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hproj : projMod3Pow (j + 1) j (Nat.le_succ j) (syracIterOffset (halfMod3Pow (j + 1)) l) =
        syracIterOffset (halfMod3Pow j) (l.take j) := by
      rw [map_syracIterOffset, projMod3Pow_halfMod3Pow]
      conv_lhs => rw [← List.take_append_drop j l]
      rw [syracIterOffset_append, List.length_take_of_le (by omega)]
      have h3j : ((3 : ZMod (3 ^ j)) ^ j) = 0 := by exact_mod_cast ZMod.natCast_self (3 ^ j)
      simp [h3j]
    have hsum : l.sum = (l.take j).sum + (l.drop j).sum := by
      conv_lhs => rw [← List.take_append_drop j l]; exact List.sum_append
    have hexp : Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((θ * ((l.take j).sum : ℝ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((θ * ((l.drop j).sum : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; rw [hsum]; push_cast; ring
    rw [hproj, hexp]; split_ifs <;> ring
  rw [hcol, geomTupleExpect_append_mul j 1
    (fun l₁ => if syracIterOffset (halfMod3Pow j) l₁ = u then
      Complex.exp (((θ * (l₁.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
    (fun _ l₂ => Complex.exp (((θ * (l₂.sum : ℝ) : ℝ) : ℂ) * Complex.I))]
  have hstep1 : geomTupleExpect 1
      (fun l₂ => Complex.exp (((θ * (l₂.sum : ℝ) : ℝ) : ℂ) * Complex.I)) = twistedStepChar θ := by
    simp only [geomTupleExpect, geomExpect, List.sum_cons, List.sum_nil, add_zero]
    rw [← twisted_geometric_characteristic_modulus_and_gaussian_decay.1 θ]
    congr 1; funext k
    rw [mul_pow]; congr 1
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hstep1, geomTupleExpect_mul_right, mul_comm]

private lemma t22Pars_rescaled_fiber_card_le {k j₀ S_B D₀ : ℕ} (_hj₀ : 1 ≤ j₀)
    [DecidablePred (PrefixGood D₀)] (u : ZMod (3 ^ k)) :
    (((boundedTuples S_B j₀).filter (fun l =>
      PrefixGood D₀ l ∧ l.sum = S_B ∧ syracIterOffset (halfMod3Pow k) l = u)).card : ℝ) ≤
      (j₀ : ℝ) * (2 : ℝ) ^ D₀ * (2 : ℝ) ^ S_B / (3 : ℝ) ^ k + 1 := by
  let S_fin := (boundedTuples S_B j₀).filter (fun l =>
    PrefixGood D₀ l ∧ l.sum = S_B ∧ syracIterOffset (halfMod3Pow k) l = u)
  let Q : ℕ := 3 ^ k
  let M : ℕ := j₀ * 2 ^ D₀ * 2 ^ S_B
  let target : ZMod Q := (2 : ZMod Q) ^ S_B * u
  let qmap : List ℕ → ℕ := fun l => (syracIterScaledNat S_B l) / Q
  have hmap : ∀ l ∈ S_fin, qmap l ∈ Finset.range (M / Q + 1) := by
    intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hbd, hpg, hsum, _⟩
    have hle : syracIterScaledNat S_B l ≤ M := by
      have hlen : l.length = j₀ := (mem_boundedTuples_iff.mp hbd).1
      rw [← hsum]
      calc syracIterScaledNat l.sum l ≤ l.length * 2 ^ D₀ * 2 ^ l.sum :=
            syracIterScaledNat_le_of_prefixGood hpg
        _ = M := by rw [hlen, hsum]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
  have hinj : Set.InjOn qmap S_fin := by
    intro l₁ hl₁ l₂ hl₂ heq
    rcases Finset.mem_filter.mp hl₁ with ⟨hbd1, _, hsum1, hoff1⟩
    rcases Finset.mem_filter.mp hl₂ with ⟨hbd2, _, hsum2, hoff2⟩
    have hlen1 := (mem_boundedTuples_iff.mp hbd1).1
    have hlen2 := (mem_boundedTuples_iff.mp hbd2).1
    have hpos1 : ∀ a ∈ l₁, 1 ≤ a := fun a ha => ((mem_boundedTuples_iff.mp hbd1).2 a ha).1
    have hpos2 : ∀ a ∈ l₂, 1 ≤ a := fun a ha => ((mem_boundedTuples_iff.mp hbd2).2 a ha).1
    have hz1 : ((syracIterScaledNat S_B l₁ : ℕ) : ZMod Q) = target := by
      have hs1 : syracIterScaledNat S_B l₁ = syracIterScaledNat l₁.sum l₁ := by rw [hsum1]
      rw [hs1, syracIterScaledNat_zmod_eq k l₁, hsum1, hoff1]
    have hz2 : ((syracIterScaledNat S_B l₂ : ℕ) : ZMod Q) = target := by
      have hs2 : syracIterScaledNat S_B l₂ = syracIterScaledNat l₂.sum l₂ := by rw [hsum2]
      rw [hs2, syracIterScaledNat_zmod_eq k l₂, hsum2, hoff2]
    have hmod1 : syracIterScaledNat S_B l₁ % Q = target.val := by
      rw [← ZMod.val_natCast, hz1]
    have hmod2 : syracIterScaledNat S_B l₂ % Q = target.val := by
      rw [← ZMod.val_natCast, hz2]
    have hnat_eq : syracIterScaledNat l₁.sum l₁ = syracIterScaledNat l₂.sum l₂ := by
      rw [hsum1, hsum2]
      calc syracIterScaledNat S_B l₁
          = Q * qmap l₁ + syracIterScaledNat S_B l₁ % Q := (Nat.div_add_mod _ Q).symm
        _ = Q * qmap l₂ + syracIterScaledNat S_B l₂ % Q := by rw [heq, hmod1, hmod2]
        _ = syracIterScaledNat S_B l₂ := Nat.div_add_mod _ Q
    exact syracIterScaledNat_injective (hlen1.trans hlen2.symm) (hsum1.trans hsum2.symm)
      hpos1 hpos2 hnat_eq
  have hcard : S_fin.card ≤ M / Q + 1 :=
    (Finset.card_le_card_of_injOn qmap hmap hinj).trans_eq (Finset.card_range _)
  have hcard_r : (S_fin.card : ℝ) ≤ ((M / Q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by dsimp [Q]; positivity
  have hdiv_r : ((M / Q : ℕ) : ℝ) ≤ (M : ℝ) / (Q : ℝ) :=
    (le_div_iff₀ hQ_pos).mpr (by exact_mod_cast Nat.div_mul_le_self M Q)
  calc (S_fin.card : ℝ) ≤ ((M / Q : ℕ) : ℝ) + 1 := hcard_r
    _ ≤ (M : ℝ) / (Q : ℝ) + 1 := by linarith
    _ = (j₀ : ℝ) * (2 : ℝ) ^ D₀ * (2 : ℝ) ^ S_B / (3 : ℝ) ^ k + 1 := by
        dsimp [M, Q]; push_cast; ring

private lemma t22Pars_pow_three_mul_lt_sum_cond {j S_B : ℕ} (hj : 60 ≤ j)
    (hSB : 7 * ((19 * j) / 20) < 4 * S_B) : 3 ^ (j + 1) ≤ 2 ^ S_B := by
  have h5pow : (3 ^ (j + 1)) ^ 5 ≤ (2 ^ S_B) ^ 5 := by
    calc (3 ^ (j + 1)) ^ 5 = (3 ^ 5) ^ (j + 1) := by rw [← pow_mul, mul_comm (j + 1) 5, pow_mul]
      _ ≤ (2 ^ 8) ^ (j + 1) := Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) (j + 1)
      _ = 2 ^ (8 * (j + 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ (5 * S_B) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ S_B) ^ 5 := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp h5pow

private lemma t22Pars_four_mul_rearrange (a b c d : ℂ) :
    (a * b) * (c * d) = (a * c) * (b * d) := by ring

private lemma t22Pars_goodS_twisted_zmodFTC_eq (θ : ℝ) (j j₀ j₁ : ℕ)
    (hj_add : j₀ + j₁ = j + 1) (hj₁1 : 1 ≤ j₁)
    (S_B : ℕ) (GoodB : List ℕ → Prop) [DecidablePred GoodB] (ξ : ZMod (3 ^ (j + 1)))
    (ξ₁ : ZMod (3 ^ j₁))
    (hξ₁ : ξ₁ = projMod3Pow (j + 1) j₁ (by omega) (ξ * (halfMod3Pow (j + 1)) ^ S_B)) :
    zmodFTC (3 ^ (j + 1))
      (fun w => geomTupleExpect (j₀ + j₁) (fun l =>
        if syracIterOffset (halfMod3Pow (j + 1)) l = w then
          (if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
        else 0)) ξ =
    zmodFTC (3 ^ (j + 1))
      (fun u => geomTupleExpect j₀ (fun l_B =>
        if GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u then
          Complex.exp (((θ * (S_B : ℝ) : ℝ) : ℂ) * Complex.I) else 0)) ξ *
      syracTwistedCharAt θ j₁ j₁ ξ₁ := by
  let Φg : List ℕ → ℂ := fun l =>
    if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then
      Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0
  let ΦB : List ℕ → ℂ := fun l_B =>
    if GoodB l_B ∧ l_B.sum = S_B then
      Complex.exp (((θ * (S_B : ℝ) : ℝ) : ℂ) * Complex.I) else 0
  change zmodFTC (3 ^ (j + 1))
      (fun w => geomTupleExpect (j₀ + j₁) (fun l => if syracIterOffset (halfMod3Pow (j + 1)) l = w then Φg l else 0)) ξ =
    zmodFTC (3 ^ (j + 1)) (fun u => geomTupleExpect j₀ (fun l_B =>
      if GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u then
        Complex.exp (((θ * (S_B : ℝ) : ℝ) : ℂ) * Complex.I) else 0)) ξ *
      syracTwistedCharAt θ j₁ j₁ ξ₁
  rw [zmodFTC_geomComplexPushforward (3 ^ (j + 1)) (j₀ + j₁) 1 (by norm_num) Φg
    (fun _ _ _ => by dsimp [Φg]; split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])]
  have hPB_rw :
      (fun u => geomTupleExpect j₀ (fun l_B =>
        if GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u then
          Complex.exp (((θ * (S_B : ℝ) : ℝ) : ℂ) * Complex.I) else 0)) =
      fun u => geomTupleExpect j₀ (fun l_B =>
        if syracIterOffset (halfMod3Pow (j + 1)) l_B = u then ΦB l_B else 0) := funext fun u =>
    geomTupleExpect_congr_len j₀ _ _ fun l_B _ => by
      dsimp [ΦB]
      by_cases ho : syracIterOffset (halfMod3Pow (j + 1)) l_B = u
      · by_cases hg : GoodB l_B ∧ l_B.sum = S_B <;> simp [ho, hg]
      · simp [ho]
  rw [hPB_rw, zmodFTC_geomComplexPushforward (3 ^ (j + 1)) j₀ 1 (by norm_num) ΦB
    (fun _ _ _ => by dsimp [ΦB]; split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])]
  have hcon_eq :
      geomTupleExpect (j₀ + j₁) (fun l => Φg l *
        stdChar (3 ^ (j + 1)) (ξ * syracIterOffset (halfMod3Pow (j + 1)) l)) =
      geomTupleExpect (j₀ + j₁) (fun l =>
        (ΦB (l.take j₀) * stdChar (3 ^ (j + 1)) (ξ * syracIterOffset (halfMod3Pow (j + 1)) (l.take j₀))) *
          (Complex.exp (((θ * ((l.drop j₀).sum : ℝ) : ℝ) : ℂ) * Complex.I) *
            stdChar (3 ^ j₁) (ξ₁ * syracIterOffset (halfMod3Pow j₁) (l.drop j₀)))) := by
    refine geomTupleExpect_congr_len (j₀ + j₁) _ _ fun l hl => ?_
    have hlen_t : (l.take j₀).length = j₀ := List.length_take_of_le (by omega)
    by_cases hc : GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B
    · have hfg : Φg l = Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) := by simp [Φg, hc]
      have hfB : ΦB (l.take j₀) = Complex.exp (((θ * (S_B : ℝ) : ℝ) : ℂ) * Complex.I) := by simp [ΦB, hc]
      rw [hfg, hfB]
      have hsum : l.sum = S_B + (l.drop j₀).sum := by
        conv_lhs => rw [← List.take_append_drop j₀ l]
        rw [List.sum_append, hc.2]
      have hexp : Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((θ * (S_B : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((θ * ((l.drop j₀).sum : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; apply congrArg Complex.exp; rw [hsum]; push_cast; ring
      have hch : stdChar (3 ^ (j + 1)) (ξ * syracIterOffset (halfMod3Pow (j + 1)) l) =
          stdChar (3 ^ (j + 1)) (ξ * syracIterOffset (halfMod3Pow (j + 1)) (l.take j₀)) *
            stdChar (3 ^ j₁) (ξ₁ * syracIterOffset (halfMod3Pow j₁) (l.drop j₀)) := by
        conv_lhs => rw [← List.take_append_drop j₀ l, syracIterOffset_append, hlen_t, mul_add,
          stdChar_add (3 ^ (j + 1))]
        apply congrArg (stdChar (3 ^ (j + 1)) (ξ * syracIterOffset (halfMod3Pow (j + 1)) (l.take j₀)) * ·)
        have hmul3 : ξ * ((3 : ZMod (3 ^ (j + 1))) ^ j₀ *
            (halfMod3Pow (j + 1)) ^ (l.take j₀).sum *
            syracIterOffset (halfMod3Pow (j + 1)) (l.drop j₀)) =
            (ξ * (halfMod3Pow (j + 1)) ^ S_B) * ((3 ^ j₀ : ℕ) : ZMod (3 ^ (j + 1))) *
              syracIterOffset (halfMod3Pow (j + 1)) (l.drop j₀) := by
          rw [hc.2, Nat.cast_pow]; ring
        rw [hmul3, stdChar_mul_three_pow_proj hj_add hj₁1, ← hξ₁]
        apply congrArg (stdChar (3 ^ j₁))
        apply congrArg (ξ₁ * ·)
        rw [map_syracIterOffset, projMod3Pow_halfMod3Pow]
      rw [hexp, hch]
      exact t22Pars_four_mul_rearrange _ _ _ _
    · simp [Φg, ΦB, hc]
  rw [hcon_eq, geomTupleExpect_append_mul j₀ j₁
    (fun l₁ => ΦB l₁ * stdChar (3 ^ (j + 1)) (ξ * syracIterOffset (halfMod3Pow (j + 1)) l₁))
    (fun _ l₂ => Complex.exp (((θ * (l₂.sum : ℝ) : ℝ) : ℂ) * Complex.I) *
      stdChar (3 ^ j₁) (ξ₁ * syracIterOffset (halfMod3Pow j₁) l₂))]
  exact geomTupleExpect_mul_right j₀ (syracTwistedCharAt θ j₁ j₁ ξ₁)
    (fun l₁ => ΦB l₁ * stdChar (3 ^ (j + 1)) (ξ * syracIterOffset (halfMod3Pow (j + 1)) l₁))

theorem goodS_liftDiffC_l1_bound_param {C_dec : ℝ} (_hC_pos : 0 < C_dec)
    (A D_half : ℕ)
    (hdec : ∀ N m : ℕ, 1 ≤ N → N ≤ m → ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val →
      ∀ θ : ℝ, ‖syracTwistedCharAt θ N m ξ‖ ≤ C_dec * (N : ℝ) ^ (-(A : ℝ)))
    (θ : ℝ) (j : ℕ) (hj : 60 ≤ j) (S_B : ℕ) :
    let j₀ : ℕ := (19 * j) / 20
    let j₁ : ℕ := j + 1 - j₀
    let D₀ : ℕ := 2 * D_half
    let GoodB : List ℕ → Prop := fun l =>
      PrefixGood D₀ l ∧ 7 * j₀ < 4 * l.sum ∧ 5 * l.sum < 11 * j₀
    let D_goodS : ZMod (3 ^ (j + 1)) → ℂ := fun w =>
      geomTupleExpect (j₀ + j₁) (fun l =>
        if syracIterOffset (halfMod3Pow (j + 1)) l = w then
          (if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
        else 0)
    ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j D_goodS w‖ ≤
      (C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ D_half := by
  intro j₀ j₁ D₀ GoodB D_goodS
  have hj_add : j₀ + j₁ = j + 1 := by dsimp [j₀, j₁]; omega
  have hj₀1 : 1 ≤ j₀ := by dsimp [j₀]; omega
  have hj₁1 : 1 ≤ j₁ := by dsimp [j₀, j₁]; omega
  by_cases hSB_cond : 7 * j₀ < 4 * S_B ∧ 5 * S_B < 11 * j₀
  · have h3_le_2 : 3 ^ (j + 1) ≤ 2 ^ S_B := t22Pars_pow_three_mul_lt_sum_cond hj hSB_cond.1
    let P_B : ZMod (3 ^ (j + 1)) → ℂ := fun u =>
      geomTupleExpect j₀ (fun l_B =>
        if GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u then
          Complex.exp (((θ * (S_B : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
    have hPB_sum_le : ∑ u : ZMod (3 ^ (j + 1)), ‖P_B u‖ ≤ 1 := by
      have hpt : ∀ u, ‖P_B u‖ ≤ geomRealTupleExpect j₀ (fun l_B =>
          if GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u
          then 1 else 0) := fun u => by
        refine (norm_geomTupleExpect_le_real j₀ 1 (by norm_num) _
          (fun _ _ _ => by split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])).trans_eq ?_
        exact geomRealTupleExpect_congr_len j₀ _ _ fun _ _ _ => by
          split_ifs <;> simp only [norm_exp_twist, norm_zero]
      refine (Finset.sum_le_sum fun u _ => hpt u).trans ?_
      rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ j₀ 1 (by norm_num) _
        (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
      refine geomRealTupleExpect_le_const j₀ 1 (by norm_num) _ fun l_B _ _ =>
        ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num, ?_⟩
      by_cases hc : GoodB l_B ∧ l_B.sum = S_B
      · have heq : (∑ u : ZMod (3 ^ (j + 1)), if GoodB l_B ∧ l_B.sum = S_B ∧
            syracIterOffset (halfMod3Pow (j + 1)) l_B = u then (1 : ℝ) else 0) =
            ∑ u : ZMod (3 ^ (j + 1)), if u = syracIterOffset (halfMod3Pow (j + 1)) l_B then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => by simp [hc, eq_comm]
        rw [heq, Finset.sum_ite_eq' Finset.univ]; simp
      · rw [Finset.sum_eq_zero fun u _ => by
          by_cases h : GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u
          · exact absurd ⟨h.1, h.2.1⟩ hc
          · simp [h]]; exact zero_le_one
    have hPB_point : ∀ u : ZMod (3 ^ (j + 1)),
        ‖P_B u‖ ≤ ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) / (3 : ℝ) ^ (j + 1) := by
      intro u
      have hfac : P_B u = Complex.exp (((θ * (S_B : ℝ) : ℝ) : ℂ) * Complex.I) *
          geomTupleExpect j₀ (fun l_B =>
            if l_B.sum = S_B ∧ (PrefixGood D₀ l_B ∧ l_B.sum = S_B ∧
              syracIterOffset (halfMod3Pow (j + 1)) l_B = u) then (1 : ℂ) else 0) := by
        dsimp [P_B]; rw [← geomTupleExpect_mul_left]
        refine geomTupleExpect_congr_len j₀ _ _ fun l_B _ => ?_
        by_cases h : l_B.sum = S_B
        · by_cases hg1 : PrefixGood D₀ l_B
          · by_cases ho : syracIterOffset (halfMod3Pow (j + 1)) l_B = u
            · simp [GoodB, h, hSB_cond.1, hSB_cond.2, hg1, ho]
            · simp [GoodB, h, ho]
          · simp [GoodB, h, hg1]
        · simp [h]
      rw [hfac, norm_mul, norm_exp_twist, one_mul,
        geomTupleExpect_eq_finset_sum_of_sum_eq j₀ S_B S_B le_rfl,
        norm_mul, Complex.norm_natCast, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have hflt_card :
          ((boundedTuples S_B j₀).filter (fun l => l.sum = S_B ∧
            (PrefixGood D₀ l ∧ l.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l = u))).card =
          ((boundedTuples S_B j₀).filter (fun l => PrefixGood D₀ l ∧ l.sum = S_B ∧
            syracIterOffset (halfMod3Pow (j + 1)) l = u)).card := by
        congr 1; exact Finset.filter_congr fun _ _ => by tauto
      rw [hflt_card]
      have hcard := t22Pars_rescaled_fiber_card_le hj₀1 (k := j + 1) (S_B := S_B) (D₀ := D₀) u
      have hQ3 : (3 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ S_B := by exact_mod_cast h3_le_2
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ S_B := by positivity
      rw [show (1 / 2 : ℝ) ^ S_B = ((2 : ℝ) ^ S_B)⁻¹ by simp [one_div]]
      have hinv_le : ((2 : ℝ) ^ S_B)⁻¹ ≤ ((3 : ℝ) ^ (j + 1))⁻¹ :=
        (inv_le_inv₀ hpos2 (by positivity)).mpr hQ3
      calc (((boundedTuples S_B j₀).filter _).card : ℝ) * ((2 : ℝ) ^ S_B)⁻¹
          ≤ ((j₀ : ℝ) * (2 : ℝ) ^ D₀ * (2 : ℝ) ^ S_B / (3 : ℝ) ^ (j + 1) + 1) * ((2 : ℝ) ^ S_B)⁻¹ :=
            mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hpos2.le)
        _ = ((j₀ : ℝ) * (2 : ℝ) ^ D₀) / (3 : ℝ) ^ (j + 1) + ((2 : ℝ) ^ S_B)⁻¹ := by
            field_simp [hpos2.ne']
        _ ≤ ((j₀ : ℝ) * (2 : ℝ) ^ D₀) / (3 : ℝ) ^ (j + 1) + ((3 : ℝ) ^ (j + 1))⁻¹ := by linarith
        _ = ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) / (3 : ℝ) ^ (j + 1) := by ring
    have hparseval_PB :
        ∑ ξ : ZMod (3 ^ (j + 1)), ‖zmodFTC (3 ^ (j + 1)) P_B ξ‖ ^ 2 ≤
          (j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1 := by
      rw [parseval_zmodFTC (3 ^ (j + 1)) (Nat.one_le_pow _ _ (by decide)) P_B]
      have hsq_le : ∑ u : ZMod (3 ^ (j + 1)), ‖P_B u‖ ^ 2 ≤
          (((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) / (3 : ℝ) ^ (j + 1)) *
            ∑ u : ZMod (3 ^ (j + 1)), ‖P_B u‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        rw [sq, mul_comm ‖P_B u‖ _]
        exact mul_le_mul_of_nonneg_right (hPB_point u) (norm_nonneg _)
      calc ((3 ^ (j + 1) : ℕ) : ℝ) * ∑ u : ZMod (3 ^ (j + 1)), ‖P_B u‖ ^ 2
          ≤ (3 : ℝ) ^ (j + 1) * ((((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) / (3 : ℝ) ^ (j + 1)) *
              ∑ u : ZMod (3 ^ (j + 1)), ‖P_B u‖) := by
            push_cast; exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) * ∑ u : ZMod (3 ^ (j + 1)), ‖P_B u‖ := by
            field_simp [show (3 : ℝ) ^ (j + 1) ≠ 0 by positivity]
        _ ≤ ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) * 1 :=
            mul_le_mul_of_nonneg_left hPB_sum_le (by positivity)
        _ = (j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1 := mul_one _
    have hFT_fac : ∀ ξ : ZMod (3 ^ (j + 1)), ¬ 3 ∣ ξ.val →
        ‖zmodFTC (3 ^ (j + 1)) D_goodS ξ‖ ≤
          ‖zmodFTC (3 ^ (j + 1)) P_B ξ‖ * (C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) := by
      intro ξ hndvd
      set ξ₁ : ZMod (3 ^ j₁) := projMod3Pow (j + 1) j₁ (by omega)
        (ξ * (halfMod3Pow (j + 1)) ^ S_B) with hξ₁_def
      have hndvd1 : ¬ 3 ∣ ξ₁.val := by
        have hnz := not_three_dvd_mul_halfMod3Pow (n := j + 1) (L₀ := S_B) (by omega) hndvd
        have hval_m : ξ₁.val = (ξ * (halfMod3Pow (j + 1)) ^ S_B).val % 3 ^ j₁ := by
          have hcast : ξ₁ = (((ξ * (halfMod3Pow (j + 1)) ^ S_B).val : ℕ) : ZMod (3 ^ j₁)) := by
            simpa [hξ₁_def, ZMod.natCast_zmod_val] using
              map_natCast (projMod3Pow (j + 1) j₁ (by omega))
                (ξ * (halfMod3Pow (j + 1)) ^ S_B).val
          rw [hcast, ZMod.val_natCast]
        rw [hval_m]; intro h3
        exact hnz (Nat.dvd_of_mod_eq_zero (by
          rw [← Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega : j₁ ≠ 0))]
          exact Nat.dvd_iff_mod_eq_zero.mp h3))
      have hFT_D : zmodFTC (3 ^ (j + 1)) D_goodS ξ =
          zmodFTC (3 ^ (j + 1)) P_B ξ * syracTwistedCharAt θ j₁ j₁ ξ₁ :=
        t22Pars_goodS_twisted_zmodFTC_eq θ j j₀ j₁ hj_add hj₁1 S_B GoodB ξ ξ₁ hξ₁_def
      rw [hFT_D, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa using hdec j₁ j₁ hj₁1 le_rfl ξ₁ hndvd1 θ) (norm_nonneg _)
    have hsq_all :
        (∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j D_goodS w‖) ^ 2 ≤
          ((C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ D_half) ^ 2 := by
      have hcs : (∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j D_goodS w‖) ^ 2 ≤
          ((3 ^ (j + 1) : ℕ) : ℝ) * ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j D_goodS w‖ ^ 2 := by
        simpa [Finset.card_univ, ZMod.card] using Finset.sum_mul_sq_le_sq_mul_sq
          (Finset.univ : Finset (ZMod (3 ^ (j + 1)))) (fun _ => (1 : ℝ))
          (fun w => ‖liftDiffC j D_goodS w‖)
      rw [← parseval_zmodFTC (3 ^ (j + 1)) (Nat.one_le_pow _ _ (by decide))] at hcs
      have hFT_sq :
          ∑ ξ : ZMod (3 ^ (j + 1)), ‖zmodFTC (3 ^ (j + 1)) (liftDiffC j D_goodS) ξ‖ ^ 2 ≤
            (C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) ^ 2 *
              ∑ ξ : ZMod (3 ^ (j + 1)), ‖zmodFTC (3 ^ (j + 1)) P_B ξ‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ξ _ => ?_
        rw [zmodFTC_liftDiffC j D_goodS ξ]
        split_ifs with h3
        · simp; positivity
        · calc ‖zmodFTC (3 ^ (j + 1)) D_goodS ξ‖ ^ 2
              ≤ (‖zmodFTC (3 ^ (j + 1)) P_B ξ‖ * (C_dec * (j₁ : ℝ) ^ (-(A : ℝ)))) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hFT_fac ξ h3) 2
            _ = (C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) ^ 2 * ‖zmodFTC (3 ^ (j + 1)) P_B ξ‖ ^ 2 := by ring
      have hPB_sq : (j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1 ≤ (((j₀ : ℝ) + 1) * (2 : ℝ) ^ D_half) ^ 2 := by
        have h2pow : ((2 : ℝ) ^ D_half) ^ 2 = (2 : ℝ) ^ D₀ := by
          rw [← pow_mul, mul_comm]
        have hj_ge1 : (1 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj₀1
        have hsq1 : (j₀ : ℝ) + 1 ≤ ((j₀ : ℝ) + 1) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_right (by linarith) (by linarith)
        rw [mul_pow, h2pow]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ D₀ := one_le_pow₀ (by norm_num)
        linarith [mul_le_mul_of_nonneg_right hsq1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) D₀)]
      calc (∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j D_goodS w‖) ^ 2
          ≤ ∑ ξ : ZMod (3 ^ (j + 1)), ‖zmodFTC (3 ^ (j + 1)) (liftDiffC j D_goodS) ξ‖ ^ 2 := hcs
        _ ≤ (C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) ^ 2 * ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) :=
            hFT_sq.trans (mul_le_mul_of_nonneg_left hparseval_PB (by positivity))
        _ ≤ (C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) ^ 2 * (((j₀ : ℝ) + 1) * (2 : ℝ) ^ D_half) ^ 2 :=
            mul_le_mul_of_nonneg_left hPB_sq (by positivity)
        _ = ((C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ D_half) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp hsq_all
  · have hzero_fn : D_goodS = 0 := funext fun w => by
      dsimp [D_goodS]
      refine (geomTupleExpect_congr_len _ _ (fun _ => 0) fun l _ => ?_).trans ?_
      · by_cases h1 : GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B
        · exact absurd ⟨by rw [← h1.2]; exact h1.1.2.1, by rw [← h1.2]; exact h1.1.2.2⟩ hSB_cond
        · simp [h1]
      · rw [show (fun _ : List ℕ => (0 : ℂ)) = fun _ => (0 : ℂ) * 1 by funext _; ring,
          geomTupleExpect_mul_left, zero_mul]
    have hzero_lift : liftDiffC j D_goodS = 0 := by
      funext w; unfold liftDiffC marginal3C; simp [hzero_fn]
    simp only [hzero_lift, Pi.zero_apply, norm_zero, Finset.sum_const_zero]; positivity

theorem goodS_liftDiffC_l1_bound {C_dec : ℝ} (_hC_pos : 0 < C_dec)
    (hdec : ∀ N m : ℕ, 1 ≤ N → N ≤ m → ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val →
      ∀ θ : ℝ, ‖syracTwistedCharAt θ N m ξ‖ ≤ C_dec * (N : ℝ) ^ (-((200 : ℕ) : ℝ)))
    (θ : ℝ) (j : ℕ) (hj : 60 ≤ j) (S_B : ℕ) :
    let j₀ : ℕ := (19 * j) / 20
    let j₁ : ℕ := j + 1 - j₀
    let D₀ : ℕ := 64 * (Nat.log 2 (j + 2) + 1)
    let GoodB : List ℕ → Prop := fun l =>
      PrefixGood D₀ l ∧ 7 * j₀ < 4 * l.sum ∧ 5 * l.sum < 11 * j₀
    let D_goodS : ZMod (3 ^ (j + 1)) → ℂ := fun w =>
      geomTupleExpect (j₀ + j₁) (fun l =>
        if syracIterOffset (halfMod3Pow (j + 1)) l = w then
          (if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
        else 0)
    ∑ w : ZMod (3 ^ (j + 1)), ‖liftDiffC j D_goodS w‖ ≤
      (C_dec * (j₁ : ℝ) ^ (-(200 : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2) := by
  intro j₀ j₁ D₀ GoodB D_goodS
  have hdec' : ∀ N m : ℕ, 1 ≤ N → N ≤ m → ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val →
      ∀ θ : ℝ, ‖syracTwistedCharAt θ N m ξ‖ ≤ C_dec * (N : ℝ) ^ (-((200 : ℕ) : ℝ)) := by
    simpa using hdec
  have h := goodS_liftDiffC_l1_bound_param _hC_pos 200 (32 * (Nat.log 2 (j + 2) + 1)) hdec' θ j hj S_B
  dsimp only at h
  have hD0 : 2 * (32 * (Nat.log 2 (j + 2) + 1)) = 64 * (Nat.log 2 (j + 2) + 1) := by ring
  have hDhalf : D₀ / 2 = 32 * (Nat.log 2 (j + 2) + 1) := by dsimp [D₀]; omega
  rw [hDhalf, show (-(200 : ℝ)) = -((200 : ℕ) : ℝ) by norm_num]
  dsimp only [D_goodS, GoodB, D₀, j₀, j₁]
  rwa [hD0] at h

end
end CollatzSynthesis.Tier3BClosure

/- APAF Bioinformatics | TwistedSection6ParsevalCore.lean | Approved | 2026-12-07 -/
