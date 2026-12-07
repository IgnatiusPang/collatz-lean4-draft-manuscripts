/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.Tao2022InterfaceBridge

/-!
# Campaign 15 Phase 2A: `3`-Adic Syracuse KL-Divergence Regularity (`D_KL(π_s ‖ U_s) ≤ log 3 + 6 C₂`)

Establishes uniform `L log L` / Kullback–Leibler regularity of the `3`-adic Syracuse measures
`π_s = stationarySyracuseMeasure s` (`= (syracuseRenewalOp s)^[s] δ₀`) directly from
`Tao2022InterfaceBridge.stationarySyracuseMeasure_projective_consistency` and fine-scale
`ℓ¹` oscillation decay (`tao_proposition_1_14` at `A = 2`, `1 ≤ k`):

1. **`three_point_kl_le_three_mul_l1`:**
   Proves the pointwise bound `(if p = 0 then 0 else p * log (3 * p)) ≤ 3 * p * (p - 1 / 3)`
   for all `0 ≤ p`, and on any `3`-point probability vector `p₀ + p₁ + p₂ = 1` (`0 ≤ p_j`),
   bounds `∑_{j<3} p_j log(3 p_j) ≤ 3 * ∑_{j<3} (p_j - 1/3)^2 ≤ 3 * ∑_{j<3} |p_j - 1/3|`.
2. **`syrUniformKL_eq_and_step_difference_le_l1`:**
   Defines `syrUniformKL N p = ∑ x, p(x) log(3^N p(x))`, proves `0 ≤ syrUniformKL N p = N * log 3 - finEntropy p ≤ N * log 3`,
   and proves via an explicit `ZMod (3^k) × Fin 3 ≃ ZMod (3^(k+1))` fibre decomposition that
   `syrUniformKL (k + 1) p - syrUniformKL k (marginal3 (k+1) k _ p) ≤ 3 * ∑ w, |p w - (1/3) * p₀ (φ w)|`.
3. **`syracuse_three_adic_kl_uniform_bound_of_tv_decay`:**
   Combines the base step `syrUniformKL 1 π₁ ≤ log 3` with `A = 2` `ℓ¹` decay across `1 ≤ k ≤ s - 1`
   (`∑_{k=1}^{s-1} 1 / k^2 ≤ 2`) to prove `∀ s ≥ 1, syrUniformKL s π_s ≤ log 3 + 6 * C₂` together
   with the high-density `L log L` tail bound `(∑_{3^s π_s(w) > M} π_s(w)) ≤ (log 3 + 6 * C₂ + 1 / exp 1) / log M`.
-/

namespace PostTaoBridge.SyracuseKLRegularity

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.Tao2022InterfaceBridge

/-! ## 1. `syrUniformKL` & Pointwise / `3`-Simplex KL-to-`ℓ¹` Inequalities -/

/-- Kullback–Leibler divergence `D_KL(p ‖ Unif(ZMod (3^N))) = ∑ x, p(x) log(3^N p(x))`. -/
noncomputable def syrUniformKL (N : ℕ) (p : ZMod (3 ^ N) → ℝ) : ℝ :=
  ∑ x : ZMod (3 ^ N), if p x = 0 then 0 else p x * Real.log ((3 : ℝ) ^ N * p x)

/-- Pointwise `u * log(3 * u)` with `0 * log 0 := 0`. -/
noncomputable def mulLogThree (u : ℝ) : ℝ :=
  if u = 0 then 0 else u * Real.log (3 * u)

private lemma mulLogThree_le_quad {u : ℝ} (hu : 0 ≤ u) :
    mulLogThree u ≤ 3 * u * (u - 1 / 3) := by
  unfold mulLogThree
  by_cases h0 : u = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm h0)
    have hlog : Real.log (3 * u) ≤ 3 * u - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hlog hu
    linarith

private lemma mul_log_ge_neg_inv_exp (u : ℝ) (hu : 0 ≤ u) :
    -(1 / Real.exp 1) ≤ if u = 0 then 0 else u * Real.log u := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  by_cases h0 : u = 0
  · subst h0
    simp only [↓reduceIte]
    have : 0 ≤ 1 / Real.exp 1 := by positivity
    linarith
  · simp only [h0, ↓reduceIte]
    have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm h0)
    have hlog_le : Real.log (1 / (u * Real.exp 1)) ≤ 1 / (u * Real.exp 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog_eq : Real.log (1 / (u * Real.exp 1)) = -Real.log u - 1 := by
      rw [one_div, Real.log_inv, Real.log_mul hu_pos.ne' hexp_pos.ne', Real.log_exp]
      ring
    rw [hlog_eq] at hlog_le
    have hneg : -(1 / (u * Real.exp 1)) ≤ Real.log u := by linarith
    have hmul := mul_le_mul_of_nonneg_left hneg hu
    have hlhs : u * -(1 / (u * Real.exp 1)) = -(1 / Real.exp 1) := by
      field_simp [hu_pos.ne', hexp_pos.ne']
    linarith

/-- **Principal Declaration 1 (`three_point_kl_le_three_mul_l1`):**
1. Pointwise: `mulLogThree p ≤ 3 * p * (p - 1 / 3)` for all `0 ≤ p`.
2. On the `3`-simplex (`0 ≤ p₀, p₁, p₂`, `p₀ + p₁ + p₂ = 1`):
   `mulLogThree p₀ + mulLogThree p₁ + mulLogThree p₂ ≤ 3 * ((p₀ - 1/3)^2 + (p₁ - 1/3)^2 + (p₂ - 1/3)^2)`
   and `3 * ∑ (p_j - 1/3)^2 ≤ 3 * (|p₀ - 1/3| + |p₁ - 1/3| + |p₂ - 1/3|)`. -/
theorem three_point_kl_le_three_mul_l1 :
    (∀ p : ℝ, 0 ≤ p → mulLogThree p ≤ 3 * p * (p - 1 / 3)) ∧
    (∀ p₀ p₁ p₂ : ℝ, 0 ≤ p₀ → 0 ≤ p₁ → 0 ≤ p₂ → p₀ + p₁ + p₂ = 1 →
      mulLogThree p₀ + mulLogThree p₁ + mulLogThree p₂ ≤
        3 * ((p₀ - 1 / 3) ^ 2 + (p₁ - 1 / 3) ^ 2 + (p₂ - 1 / 3) ^ 2) ∧
      3 * ((p₀ - 1 / 3) ^ 2 + (p₁ - 1 / 3) ^ 2 + (p₂ - 1 / 3) ^ 2) ≤
        3 * (|p₀ - 1 / 3| + |p₁ - 1 / 3| + |p₂ - 1 / 3|)) := by
  refine ⟨fun p hp => mulLogThree_le_quad hp, ?_⟩
  intro p₀ p₁ p₂ hp₀ hp₁ hp₂ hsum
  have h0 := mulLogThree_le_quad hp₀
  have h1 := mulLogThree_le_quad hp₁
  have h2 := mulLogThree_le_quad hp₂
  have hid : 3 * p₀ * (p₀ - 1 / 3) + 3 * p₁ * (p₁ - 1 / 3) + 3 * p₂ * (p₂ - 1 / 3) =
      3 * ((p₀ - 1 / 3) ^ 2 + (p₁ - 1 / 3) ^ 2 + (p₂ - 1 / 3) ^ 2) + (p₀ + p₁ + p₂ - 1) := by
    ring
  have hkl_l2 : mulLogThree p₀ + mulLogThree p₁ + mulLogThree p₂ ≤
      3 * ((p₀ - 1 / 3) ^ 2 + (p₁ - 1 / 3) ^ 2 + (p₂ - 1 / 3) ^ 2) := by
    linarith
  have habs_le1 : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → (q - 1 / 3) ^ 2 ≤ |q - 1 / 3| := by
    intro q hq0 hq1
    have habs1 : |q - 1 / 3| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    calc (q - 1 / 3) ^ 2 = |q - 1 / 3| * |q - 1 / 3| := by rw [← sq_abs]; ring
      _ ≤ |q - 1 / 3| * 1 := mul_le_mul_of_nonneg_left habs1 (abs_nonneg _)
      _ = |q - 1 / 3| := mul_one _
  have hs0 := habs_le1 p₀ hp₀ (by linarith)
  have hs1 := habs_le1 p₁ hp₁ (by linarith)
  have hs2 := habs_le1 p₂ hp₂ (by linarith)
  exact ⟨hkl_l2, by linarith⟩

/-! ## 2. Fibre Bijection `ZMod (3^k) × Fin 3 ≃ ZMod (3^(k+1))` & Step KL Bound -/

private def fibLift3 (k : ℕ) (u : ZMod (3 ^ k)) (j : Fin 3) : ZMod (3 ^ (k + 1)) :=
  ((u.val + j.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))

private lemma fibLift3_val (k : ℕ) (u : ZMod (3 ^ k)) (j : Fin 3) :
    (fibLift3 k u j).val = u.val + j.val * 3 ^ k := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by decide)⟩
  unfold fibLift3
  apply ZMod.val_natCast_of_lt
  have hu : u.val < 3 ^ k := ZMod.val_lt u
  have hj : j.val < 3 := j.isLt
  rw [pow_succ']
  nlinarith

private lemma cast_fibLift3 (k : ℕ) (u : ZMod (3 ^ k)) (j : Fin 3) :
    ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) (fibLift3 k u j) = u := by
  unfold fibLift3
  rw [map_natCast]
  push_cast
  have h3k : (3 : ZMod (3 ^ k)) ^ k = 0 := by exact_mod_cast ZMod.natCast_self (3 ^ k)
  rw [h3k, mul_zero, add_zero, ZMod.natCast_zmod_val]

private lemma sum_zmod_succ_eq_sum_fibLift3 (k : ℕ) (g : ZMod (3 ^ (k + 1)) → ℝ) :
    ∑ w : ZMod (3 ^ (k + 1)), g w =
      ∑ u : ZMod (3 ^ k), (g (fibLift3 k u 0) + g (fibLift3 k u 1) + g (fibLift3 k u 2)) := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by decide)⟩
  let φ : ZMod (3 ^ (k + 1)) →+* ZMod (3 ^ k) :=
    ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k))
  have hprod : ∑ w : ZMod (3 ^ (k + 1)), g w =
      ∑ p : ZMod (3 ^ k) × Fin 3, g (fibLift3 k p.1 p.2) := by
    symm
    refine Finset.sum_nbij' (fun p => fibLift3 k p.1 p.2)
      (fun w => (φ w, ⟨w.val / 3 ^ k, Nat.div_lt_of_lt_mul (by
        rw [mul_comm, ← pow_succ']; exact ZMod.val_lt w)⟩))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_ (fun _ _ => rfl)
    · intro ⟨u, j⟩ _
      have hv := fibLift3_val k u j
      have hdiv : (u.val + j.val * 3 ^ k) / 3 ^ k = j.val := by
        rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt (ZMod.val_lt u), zero_add]
      ext
      · exact cast_fibLift3 k u j
      · dsimp only
        rw [hv, hdiv]
    · intro w _
      have hphi_eq : φ w = ((w.val % 3 ^ k : ℕ) : ZMod (3 ^ k)) := by
        have hw_nat : w = (w.val : ZMod (3 ^ (k + 1))) := (ZMod.natCast_zmod_val w).symm
        conv_lhs => rw [hw_nat, map_natCast]
        exact (ZMod.natCast_mod w.val (3 ^ k)).symm
      have hphi_val : (φ w).val = w.val % 3 ^ k := by
        rw [hphi_eq]
        exact ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      apply ZMod.val_injective
      dsimp only
      rw [fibLift3_val, hphi_val, mul_comm (w.val / 3 ^ k), Nat.mod_add_div]
  rw [hprod, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fin.sum_univ_three]

private lemma marginal3_succ_eq_three_sum (k : ℕ) (p : ZMod (3 ^ (k + 1)) → ℝ)
    (u : ZMod (3 ^ k)) :
    marginal3 (k + 1) k (Nat.le_succ k) p u =
      p (fibLift3 k u 0) + p (fibLift3 k u 1) + p (fibLift3 k u 2) := by
  unfold marginal3
  rw [sum_zmod_succ_eq_sum_fibLift3 k]
  simp_rw [cast_fibLift3]
  have hterm : ∀ v : ZMod (3 ^ k),
      ((if v = u then p (fibLift3 k v 0) else 0) +
       (if v = u then p (fibLift3 k v 1) else 0) +
       (if v = u then p (fibLift3 k v 2) else 0)) =
      if v = u then p (fibLift3 k v 0) + p (fibLift3 k v 1) + p (fibLift3 k v 2) else 0 := by
    intro v
    by_cases hv : v = u <;> simp [hv]
  simp_rw [hterm]
  simp

/-- **Principal Declaration 2 (`syrUniformKL_eq_and_step_difference_le_l1`):**
1. For any probability distribution `p` on `ZMod (3^N)`, `0 ≤ syrUniformKL N p`,
   `syrUniformKL N p = N * log 3 - finEntropy p`, and `syrUniformKL N p ≤ N * log 3`.
2. For any `k : ℕ` and probability distribution `p` on `ZMod (3^(k+1))` with marginal
   `p₀ = marginal3 (k+1) k _ p`,
   `syrUniformKL (k + 1) p - syrUniformKL k p₀ ≤ 3 * ∑ w, |p w - (1 / 3) * p₀ (φ w)|`. -/
theorem syrUniformKL_eq_and_step_difference_le_l1 :
    (∀ (N : ℕ) (p : ZMod (3 ^ N) → ℝ),
      (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      0 ≤ syrUniformKL N p ∧
        syrUniformKL N p = (N : ℝ) * Real.log 3 - finEntropy p ∧
        syrUniformKL N p ≤ (N : ℝ) * Real.log 3) ∧
    (∀ (k : ℕ) (p : ZMod (3 ^ (k + 1)) → ℝ),
      (∀ w, 0 ≤ p w) → ∑ w, p w = 1 →
      let p₀ := marginal3 (k + 1) k (Nat.le_succ k) p
      let φ := ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k))
      syrUniformKL (k + 1) p - syrUniformKL k p₀ ≤
        3 * ∑ w : ZMod (3 ^ (k + 1)), |p w - (1 / 3 : ℝ) * p₀ (φ w)|) := by
  have hpart1 : ∀ (N : ℕ) (p : ZMod (3 ^ N) → ℝ),
      (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      0 ≤ syrUniformKL N p ∧
        syrUniformKL N p = (N : ℝ) * Real.log 3 - finEntropy p ∧
        syrUniformKL N p ≤ (N : ℝ) * Real.log 3 := by
    intro N p hp hsum
    have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
    have heq : syrUniformKL N p = (N : ℝ) * Real.log 3 - finEntropy p := by
      unfold syrUniformKL finEntropy
      have hsplit : ∀ x : ZMod (3 ^ N),
          (if p x = 0 then (0 : ℝ) else p x * Real.log ((3 : ℝ) ^ N * p x)) =
            p x * ((N : ℝ) * Real.log 3) + (if p x = 0 then 0 else p x * Real.log (p x)) := by
        intro x
        by_cases hx0 : p x = 0
        · simp [hx0]
        · have hx_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hx0)
          simp only [hx0, ↓reduceIte]
          rw [Real.log_mul (by positivity) hx_pos.ne', Real.log_pow]
          ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
      ring
    have hent_nn : 0 ≤ finEntropy p := by
      unfold finEntropy
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nonneg fun x _ => ?_
      by_cases hx0 : p x = 0
      · simp [hx0]
      · simp only [hx0, ↓reduceIte]
        have hx_le1 : p x ≤ 1 := by
          rw [← hsum]
          exact Finset.single_le_sum (fun y _ => hp y) (Finset.mem_univ x)
        have hlog_np : Real.log (p x) ≤ 0 :=
          Real.log_nonpos (hp x) hx_le1
        have := mul_nonpos_of_nonneg_of_nonpos (hp x) hlog_np
        linarith
    have hkl_nn : 0 ≤ syrUniformKL N p := by
      -- Gibbs inequality against uniform 1 / 3^N: u * log(3^N u) ≥ u - 1 / 3^N
      have hterm : ∀ x : ZMod (3 ^ N),
          p x - (1 : ℝ) / (3 : ℝ) ^ N ≤
            if p x = 0 then 0 else p x * Real.log ((3 : ℝ) ^ N * p x) := by
        intro x
        by_cases hx0 : p x = 0
        · simp only [hx0, ↓reduceIte, zero_sub]
          have : (0 : ℝ) ≤ (1 : ℝ) / (3 : ℝ) ^ N := by positivity
          linarith
        · simp only [hx0, ↓reduceIte]
          have hx_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hx0)
          have hlog : Real.log (1 / ((3 : ℝ) ^ N * p x)) ≤ 1 / ((3 : ℝ) ^ N * p x) - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          rw [one_div, Real.log_inv] at hlog
          have hge : 1 - ((3 : ℝ) ^ N * p x)⁻¹ ≤ Real.log ((3 : ℝ) ^ N * p x) := by linarith
          have hmul := mul_le_mul_of_nonneg_left hge (hp x)
          have hlhs : p x * (1 - ((3 : ℝ) ^ N * p x)⁻¹) = p x - 1 / (3 : ℝ) ^ N := by
            have h3N : (3 : ℝ) ^ N ≠ 0 := by positivity
            field_simp [hx_pos.ne', h3N]
          linarith
      have hsum_lb := Finset.sum_le_sum (s := Finset.univ) fun x _ => hterm x
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul] at hsum_lb
      have hcard_cancel : ((3 ^ N : ℕ) : ℝ) * ((1 : ℝ) / (3 : ℝ) ^ N) = 1 := by
        push_cast; field_simp
      rw [hcard_cancel, sub_self] at hsum_lb
      exact hsum_lb
    exact ⟨hkl_nn, heq, by linarith⟩
  refine ⟨hpart1, ?_⟩
  intro k p hp _hsum p₀ φ
  unfold syrUniformKL
  rw [sum_zmod_succ_eq_sum_fibLift3 k, ← Finset.sum_sub_distrib]
  rw [sum_zmod_succ_eq_sum_fibLift3 k (fun w => |p w - (1 / 3 : ℝ) * p₀ (φ w)|), Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have hp0_eq : p₀ u = p (fibLift3 k u 0) + p (fibLift3 k u 1) + p (fibLift3 k u 2) :=
    marginal3_succ_eq_three_sum k p u
  have hcast0 : φ (fibLift3 k u 0) = u := cast_fibLift3 k u 0
  have hcast1 : φ (fibLift3 k u 1) = u := cast_fibLift3 k u 1
  have hcast2 : φ (fibLift3 k u 2) = u := cast_fibLift3 k u 2
  rw [hcast0, hcast1, hcast2]
  set a₀ := p (fibLift3 k u 0)
  set a₁ := p (fibLift3 k u 1)
  set a₂ := p (fibLift3 k u 2)
  have ha₀ : 0 ≤ a₀ := hp _
  have ha₁ : 0 ≤ a₁ := hp _
  have ha₂ : 0 ≤ a₂ := hp _
  by_cases hu0 : p₀ u = 0
  · have hz0 : a₀ = 0 := by linarith
    have hz1 : a₁ = 0 := by linarith
    have hz2 : a₂ = 0 := by linarith
    simp [hu0, hz0, hz1, hz2]
  · have hu_pos : 0 < p₀ u := lt_of_le_of_ne (by linarith) (Ne.symm hu0)
    set q₀ := a₀ / p₀ u
    set q₁ := a₁ / p₀ u
    set q₂ := a₂ / p₀ u
    have hq_sum : q₀ + q₁ + q₂ = 1 := by
      dsimp [q₀, q₁, q₂]; rw [← add_div, ← add_div, ← hp0_eq, div_self hu_pos.ne']
    have h3simp := (three_point_kl_le_three_mul_l1).2 q₀ q₁ q₂
      (div_nonneg ha₀ hu_pos.le) (div_nonneg ha₁ hu_pos.le) (div_nonneg ha₂ hu_pos.le) hq_sum
    have hkl_le := h3simp.1.trans h3simp.2
    have hmul_u := mul_le_mul_of_nonneg_left hkl_le hu_pos.le
    have hterm_id : ∀ (a : ℝ), 0 ≤ a →
        (if a = 0 then 0 else a * Real.log ((3 : ℝ) ^ (k + 1) * a)) =
          p₀ u * mulLogThree (a / p₀ u) + a * Real.log ((3 : ℝ) ^ k * p₀ u) := by
      intro a ha
      unfold mulLogThree
      by_cases ha0 : a = 0
      · subst ha0; simp
      · have hquot_ne : a / p₀ u ≠ 0 := div_ne_zero ha0 hu_pos.ne'
        have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        simp only [ha0, hquot_ne, ↓reduceIte]
        have heq_mul : p₀ u * (a / p₀ u * Real.log (3 * (a / p₀ u))) =
            a * Real.log (3 * (a / p₀ u)) := by field_simp [hu_pos.ne']
        rw [heq_mul, ← mul_add, ← Real.log_mul (by positivity) (by positivity)]
        congr 2
        rw [pow_succ']
        field_simp [hu_pos.ne']
    rw [hterm_id a₀ ha₀, hterm_id a₁ ha₁, hterm_id a₂ ha₂]
    simp only [hu0, ↓reduceIte]
    have hcancel_base :
        (p₀ u * mulLogThree q₀ + a₀ * Real.log ((3 : ℝ) ^ k * p₀ u)) +
        (p₀ u * mulLogThree q₁ + a₁ * Real.log ((3 : ℝ) ^ k * p₀ u)) +
        (p₀ u * mulLogThree q₂ + a₂ * Real.log ((3 : ℝ) ^ k * p₀ u)) -
          p₀ u * Real.log ((3 : ℝ) ^ k * p₀ u) =
        p₀ u * (mulLogThree q₀ + mulLogThree q₁ + mulLogThree q₂) := by
      rw [hp0_eq]; ring
    rw [hcancel_base]
    have habs_scale : ∀ (a : ℝ), p₀ u * |a / p₀ u - 1 / 3| = |a - (1 / 3 : ℝ) * p₀ u| := by
      intro a
      calc p₀ u * |a / p₀ u - 1 / 3| = |p₀ u| * |a / p₀ u - 1 / 3| := by rw [abs_of_pos hu_pos]
        _ = |p₀ u * (a / p₀ u - 1 / 3)| := (abs_mul _ _).symm
        _ = |a - (1 / 3 : ℝ) * p₀ u| := by
            congr 1
            field_simp [hu_pos.ne']
    have hrhs_eq : p₀ u * (3 * (|q₀ - 1 / 3| + |q₁ - 1 / 3| + |q₂ - 1 / 3|)) =
        3 * (|a₀ - (1 / 3 : ℝ) * p₀ u| + |a₁ - (1 / 3 : ℝ) * p₀ u| + |a₂ - (1 / 3 : ℝ) * p₀ u|) := by
      calc p₀ u * (3 * (|q₀ - 1 / 3| + |q₁ - 1 / 3| + |q₂ - 1 / 3|))
          = 3 * (p₀ u * |q₀ - 1 / 3| + p₀ u * |q₁ - 1 / 3| + p₀ u * |q₂ - 1 / 3|) := by ring
        _ = 3 * (|a₀ - (1 / 3 : ℝ) * p₀ u| + |a₁ - (1 / 3 : ℝ) * p₀ u| + |a₂ - (1 / 3 : ℝ) * p₀ u|) := by
            rw [habs_scale a₀, habs_scale a₁, habs_scale a₂]
    linarith

/-! ## 3. Uniform `D_KL(π_s ‖ U_s) ≤ log 3 + 6 * C₂` & `L log L` Tail Bound -/

private lemma sum_inv_sq_Ico_le_two (s : ℕ) :
    ∑ k ∈ Finset.Ico 1 s, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      -- Prove the sharper inductive invariant `∑ k ∈ Ico 1 m, 1/k^2 ≤ 2 - 1/m` for `m ≥ 1`
      suffices hsharp : ∀ m : ℕ, 1 ≤ m →
          ∑ k ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) by
        have hm := hsharp s hs1
        have : 0 ≤ 1 / (s : ℝ) := by positivity
        linarith
      intro m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
      clear ih hs0 hs1 hm s
      induction d with
      | zero => simp; norm_num
      | succ d ihd =>
        have hsplit : Finset.Ico 1 (d + 1 + 1 + 1) =
            insert (d + 2) (Finset.Ico 1 (d + 2)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : d + 2 ∉ Finset.Ico 1 (d + 2) := by simp
        rw [show d + 1 + 1 = d + 2 by omega] at hsplit ⊢
        rw [hsplit, Finset.sum_insert hnot]
        have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
        have hd2_pos : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / (((d + 2 : ℕ) : ℝ) ^ 2) ≤
            1 / ((d + 1 : ℕ) : ℝ) - 1 / ((d + 2 : ℕ) : ℝ) := by
          rw [div_sub_div _ _ hd1_pos.ne' hd2_pos.ne', one_mul, mul_one]
          have hsub : ((d + 2 : ℕ) : ℝ) - ((d + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
          rw [hsub, div_le_div_iff₀ (sq_pos_of_pos hd2_pos) (mul_pos hd1_pos hd2_pos)]
          push_cast
          nlinarith
        linarith [ihd, hstep]

/-- **Principal Declaration 3 (`syracuse_three_adic_kl_uniform_bound_of_tv_decay`):**
Given `Tao2022`'s `A = 2` fine-scale `ℓ¹` decay on `stationarySyracuseMeasure`:
1. For all `s ≥ 1`, `0 ≤ syrUniformKL s (stationarySyracuseMeasure s) ≤ log 3 + 6 * C₂`;
2. For all `s ≥ 1` and `M > 1`, the high-density `L log L` mass tail satisfies
   `∑_{w : M < 3^s π_s(w)} π_s(w) ≤ (log 3 + 6 * C₂ + 1 / exp 1) / log M`. -/
theorem syracuse_three_adic_kl_uniform_bound_of_tv_decay (C₂ : ℝ) (hC₂ : 0 ≤ C₂)
    (htv : ∀ k : ℕ, 1 ≤ k →
      ∑ w : ZMod (3 ^ (k + 1)),
        |stationarySyracuseMeasure (k + 1) w -
          (1 / 3 : ℝ) * stationarySyracuseMeasure k
            (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) w)| ≤
        C₂ / ((k : ℝ) ^ 2)) :
    (∀ s : ℕ, 1 ≤ s →
      0 ≤ syrUniformKL s (stationarySyracuseMeasure s) ∧
        syrUniformKL s (stationarySyracuseMeasure s) ≤ Real.log 3 + 6 * C₂) ∧
    (∀ (s : ℕ) (M : ℝ), 1 ≤ s → 1 < M →
      ∑ w ∈ Finset.univ.filter (fun w : ZMod (3 ^ s) =>
          M < (3 : ℝ) ^ s * stationarySyracuseMeasure s w),
        stationarySyracuseMeasure s w ≤
        (Real.log 3 + 6 * C₂ + 1 / Real.exp 1) / Real.log M) := by
  have hkl_step : ∀ k : ℕ, 1 ≤ k →
      syrUniformKL (k + 1) (stationarySyracuseMeasure (k + 1)) -
        syrUniformKL k (stationarySyracuseMeasure k) ≤ 3 * (C₂ / ((k : ℝ) ^ 2)) := by
    intro k hk
    have hp := stationarySyracuseMeasure_prob (k + 1)
    have hproj := (stationarySyracuseMeasure_projective_consistency).1 k hk
    have hdiff := (syrUniformKL_eq_and_step_difference_le_l1).2 k
      (stationarySyracuseMeasure (k + 1)) hp.1 hp.2
    dsimp only at hdiff
    rw [hproj] at hdiff
    exact hdiff.trans (mul_le_mul_of_nonneg_left (htv k hk) (by norm_num))
  have htel : ∀ s : ℕ, 1 ≤ s →
      syrUniformKL s (stationarySyracuseMeasure s) ≤
        Real.log 3 + 3 * C₂ * ∑ k ∈ Finset.Ico 1 s, (1 : ℝ) / ((k : ℝ) ^ 2) := by
    intro s hs
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hs
    clear hs
    induction d with
    | zero =>
      simp only [zero_add, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
      have hp1 := stationarySyracuseMeasure_prob 1
      have h1 := ((syrUniformKL_eq_and_step_difference_le_l1).1 1
        (stationarySyracuseMeasure 1) hp1.1 hp1.2).2.2
      simpa using h1
    | succ d ih =>
      have hk1 : 1 ≤ d + 1 := by omega
      have hst := hkl_step (d + 1) hk1
      have hsplit : Finset.Ico 1 (d + 1 + 1) = insert (d + 1) (Finset.Ico 1 (d + 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : d + 1 ∉ Finset.Ico 1 (d + 1) := by simp
      rw [hsplit, Finset.sum_insert hnot, mul_add]
      have heq_term : 3 * (C₂ / (((d + 1 : ℕ) : ℝ) ^ 2)) =
          3 * C₂ * ((1 : ℝ) / (((d + 1 : ℕ) : ℝ) ^ 2)) := by ring
      linarith
  have hbound : ∀ s : ℕ, 1 ≤ s →
      0 ≤ syrUniformKL s (stationarySyracuseMeasure s) ∧
        syrUniformKL s (stationarySyracuseMeasure s) ≤ Real.log 3 + 6 * C₂ := by
    intro s hs
    have hp := stationarySyracuseMeasure_prob s
    have hnn := ((syrUniformKL_eq_and_step_difference_le_l1).1 s
      (stationarySyracuseMeasure s) hp.1 hp.2).1
    have hup := htel s hs
    have hsq := sum_inv_sq_Ico_le_two s
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 3 * C₂)
    exact ⟨hnn, by linarith⟩
  refine ⟨hbound, ?_⟩
  intro s M hs hM
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  set pi_s := stationarySyracuseMeasure s
  have hp := stationarySyracuseMeasure_prob s
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM
  set S_hi := Finset.univ.filter (fun w : ZMod (3 ^ s) => M < (3 : ℝ) ^ s * pi_s w)
  set S_lo := Finset.univ.filter (fun w : ZMod (3 ^ s) => ¬ (M < (3 : ℝ) ^ s * pi_s w))
  have hpart : (Finset.univ : Finset (ZMod (3 ^ s))) = S_hi ∪ S_lo := by
    ext w; simp only [S_hi, S_lo, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
    exact ⟨fun _ => em _, fun _ => trivial⟩
  have hdisj : Disjoint S_hi S_lo := by
    rw [Finset.disjoint_left]; intro w h1 h2; rw [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  have hhi_lb : Real.log M * ∑ w ∈ S_hi, pi_s w ≤
      ∑ w ∈ S_hi, (if pi_s w = 0 then 0 else pi_s w * Real.log ((3 : ℝ) ^ s * pi_s w)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    rw [Finset.mem_filter] at hw
    have h3pi_gt1 : (1 : ℝ) < (3 : ℝ) ^ s * pi_s w := lt_trans hM hw.2
    have hpi_ne : pi_s w ≠ 0 := by
      intro hz; rw [hz, mul_zero] at h3pi_gt1; linarith
    have hpi_pos : 0 < pi_s w := lt_of_le_of_ne (hp.1 w) (Ne.symm hpi_ne)
    simp only [hpi_ne, ↓reduceIte]
    have hlog_le : Real.log M ≤ Real.log ((3 : ℝ) ^ s * pi_s w) :=
      Real.log_le_log (by linarith) hw.2.le
    calc Real.log M * pi_s w = pi_s w * Real.log M := mul_comm _ _
      _ ≤ pi_s w * Real.log ((3 : ℝ) ^ s * pi_s w) := mul_le_mul_of_nonneg_left hlog_le hpi_pos.le
  have hlo_lb : -(1 / Real.exp 1) ≤
      ∑ w ∈ S_lo, (if pi_s w = 0 then 0 else pi_s w * Real.log ((3 : ℝ) ^ s * pi_s w)) := by
    have hpt : ∀ w ∈ S_lo,
        -((1 : ℝ) / ((3 : ℝ) ^ s * Real.exp 1)) ≤
          if pi_s w = 0 then 0 else pi_s w * Real.log ((3 : ℝ) ^ s * pi_s w) := by
      intro w _
      set u := (3 : ℝ) ^ s * pi_s w
      have hu_nn : 0 ≤ u := mul_nonneg (by positivity) (hp.1 w)
      have hge := mul_log_ge_neg_inv_exp u hu_nn
      have hscale : (1 / (3 : ℝ) ^ s) * (if u = 0 then 0 else u * Real.log u) =
          if pi_s w = 0 then 0 else pi_s w * Real.log ((3 : ℝ) ^ s * pi_s w) := by
        by_cases h0 : pi_s w = 0
        · have hu0 : u = 0 := by dsimp [u]; rw [h0, mul_zero]
          simp [h0, hu0]
        · have hu_ne : u ≠ 0 := mul_ne_zero (by positivity) h0
          simp only [h0, hu_ne, ↓reduceIte, u]
          have h3s_ne : (3 : ℝ) ^ s ≠ 0 := by positivity
          field_simp [h3s_ne]
      have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 1 / (3 : ℝ) ^ s)
      rw [hscale] at hmul
      have hlhs : (1 / (3 : ℝ) ^ s) * -(1 / Real.exp 1) =
          -((1 : ℝ) / ((3 : ℝ) ^ s * Real.exp 1)) := by ring
      linarith
    have hsum_lo := Finset.sum_le_sum hpt
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_lo
    have hcard_le : (S_lo.card : ℝ) ≤ (3 : ℝ) ^ s := by
      have h1 : S_lo.card ≤ (Finset.univ : Finset (ZMod (3 ^ s))).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_univ, ZMod.card] at h1
      exact_mod_cast h1
    have hlo_card : -((1 : ℝ) / Real.exp 1) ≤
        (S_lo.card : ℝ) * -((1 : ℝ) / ((3 : ℝ) ^ s * Real.exp 1)) := by
      have hpos : (0 : ℝ) < (3 : ℝ) ^ s * Real.exp 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hcard_le
        (div_nonneg zero_le_one hpos.le)
      have hrhs : (3 : ℝ) ^ s * (1 / ((3 : ℝ) ^ s * Real.exp 1)) = 1 / Real.exp 1 := by
        have h3s : (3 : ℝ) ^ s ≠ 0 := by positivity
        field_simp [h3s]
      linarith
    linarith
  have hkl_split : syrUniformKL s pi_s =
      (∑ w ∈ S_hi, (if pi_s w = 0 then 0 else pi_s w * Real.log ((3 : ℝ) ^ s * pi_s w))) +
      (∑ w ∈ S_lo, (if pi_s w = 0 then 0 else pi_s w * Real.log ((3 : ℝ) ^ s * pi_s w))) := by
    unfold syrUniformKL
    conv_lhs => rw [hpart]
    exact Finset.sum_union hdisj
  have hkl_ub := (hbound s hs).2
  have hprod_le : Real.log M * ∑ w ∈ S_hi, pi_s w ≤ Real.log 3 + 6 * C₂ + 1 / Real.exp 1 := by
    linarith [hhi_lb, hlo_lb, hkl_split, hkl_ub]
  exact (le_div_iff₀ hlogM_pos).mpr (by rw [mul_comm]; exact hprod_le)

end PostTaoBridge.SyracuseKLRegularity

/- APAF Bioinformatics | SyracuseKLRegularity.lean | Approved | 2026-12-07 -/
