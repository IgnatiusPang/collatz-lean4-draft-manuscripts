/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ModSixHarmonicLogSteinerAndRisingExcursionCore

/-!
# Rising-Run `2`-Adic Valley Divisibility & `r`-Valley Geometric-Series Steiner (`Track 38C`)

Formalises Track 38C on top of `ModSixHarmonicLogSteinerAndRisingExcursionCore`:

1. **`rising_run_two_adic_valley_divisibility`:**
   Along any consecutive rising run `a_{(t₀ + j) % m} = 1` (`j < k`), the `c`-shifted orbit satisfies
   `2^k * (x_{(t₀ + k) % m} + c) = 3^k * (x_{t₀} + c)` and hence the exact `2`-adic valley
   divisibility law `2^k ∣ x_{t₀} + c`.
2. **`cycleValleys` & `primitive_scale_matched_r_valley_geometric_steiner_and_one_circuit`:**
   For every primitive scale-matched affine cycle (`c < x_t`), let
   `V := cycleValleys hm a` (`r := V.card`, `1 ≤ r ≤ m`). Resummation of each rising excursion
   away from its nearest preceding valley via `(2 / 3)^d` collapses the factor `3` in Steiner's
   `log(1 + c / (3 * x_t))` sum, yielding strict:
   * `δ < ∑ v ∈ V, c / x_v`
   * **Constant-in-`m` `1`-circuit (`r = 1`) ceiling:** `δ < c / x_min` and
     `1 ≤ C₉ * P^9 * (c / x_min)` via `TwoLogWuPadeKappa9`.
   * **Mod-`6` `r`-valley ceiling:** `δ < c / x_min + (c / 3) * log ((x_min + 3 * r - 4) / (x_min - 1))`
     and `1 ≤ C₉ * P^9 * (c / x_min + (c / 3) * log ((x_min + 3 * r - 4) / (x_min - 1)))`.
-/

namespace CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.ModSixHarmonicLogSteinerAndRisingExcursionCore

/-! ## 1. Rising-Run `2`-Adic Valley Divisibility (`2^k ∣ x_{t₀} + c`) -/

private lemma vgst_rising_run_shift_add_c {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c)
    (t₀ : Fin m) :
    ∀ k : ℕ, (∀ j < k, a ⟨(t₀.1 + j) % m, Nat.mod_lt _ (by omega)⟩ = 1) →
      2 ^ k * (x ⟨(t₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩ + c) = 3 ^ k * (x t₀ + c)
  | 0, _ => by simp [Nat.mod_eq_of_lt t₀.2]
  | k + 1, hones => by
      have ih := vgst_rising_run_shift_add_c hm x a hstep t₀ k (fun j hj => hones j (by omega))
      let u : Fin m := ⟨(t₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩
      have hu_next : (⟨(u.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨(t₀.1 + (k + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; simp [u, Nat.mod_add_mod, add_assoc]
      have hst := hstep u
      rw [hones k (by omega), pow_one, hu_next] at hst
      calc 2 ^ (k + 1) * (x ⟨(t₀.1 + (k + 1)) % m, Nat.mod_lt _ (by omega)⟩ + c)
          = 2 ^ k * (2 * x ⟨(t₀.1 + (k + 1)) % m, Nat.mod_lt _ (by omega)⟩ + 2 * c) := by
              rw [pow_succ]; ring
        _ = 2 ^ k * ((3 * x u + c) + 2 * c) := by rw [hst]
        _ = 3 * (2 ^ k * (x u + c)) := by ring
        _ = 3 * (3 ^ k * (x t₀ + c)) := by rw [ih]
        _ = 3 ^ (k + 1) * (x t₀ + c) := by rw [← mul_assoc, ← pow_succ']

/-- **Rising-Run `2`-Adic Valley Divisibility (`Track 38C`):**
Every consecutive run of `k` steps with `a = 1` starting at `t₀` satisfies
`2^k * (x_{(t₀ + k) % m} + c) = 3^k * (x_{t₀} + c)` and forces `2^k ∣ x_{t₀} + c`. -/
theorem rising_run_two_adic_valley_divisibility {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c)
    (t₀ : Fin m) (k : ℕ)
    (hones : ∀ j < k, a ⟨(t₀.1 + j) % m, Nat.mod_lt _ (by omega)⟩ = 1) :
    2 ^ k * (x ⟨(t₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩ + c) = 3 ^ k * (x t₀ + c) ∧
    2 ^ k ∣ x t₀ + c := by
  have heq := vgst_rising_run_shift_add_c hm x a hstep t₀ k hones
  have hdvd_mul : 2 ^ k ∣ 3 ^ k * (x t₀ + c) :=
    ⟨x ⟨(t₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩ + c, by linarith⟩
  have hcop : Nat.Coprime (2 ^ k) (3 ^ k) := (by decide : Nat.Coprime 2 3).pow k k
  exact ⟨heq, hcop.dvd_of_dvd_mul_left hdvd_mul⟩

/-! ## 2. `r`-Valley Geometric-Series Steiner Resummation & `1`-Circuit Bound -/

/-- Set of local valleys (`a_{prev(t)} ≥ 2`) along an `m`-step Syracuse cycle. -/
def cycleValleys {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun t : Fin m => 2 ≤ a ⟨(t.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩)

private def vgstNext {m : ℕ} (hm : 1 ≤ m) (t : Fin m) : Fin m :=
  ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

private def vgstPrev {m : ℕ} (hm : 1 ≤ m) (t : Fin m) : Fin m :=
  ⟨(t.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩

private lemma vgst_next_prev {m : ℕ} (hm : 1 ≤ m) (t : Fin m) :
    vgstNext hm (vgstPrev hm t) = t := by
  apply Fin.ext
  have ht : t.1 < m := t.2
  change ((t.1 + m - 1) % m + 1) % m = t.1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show t.1 + m - 1 + 1 = t.1 + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt ht]

private lemma vgst_prev_next {m : ℕ} (hm : 1 ≤ m) (t : Fin m) :
    vgstPrev hm (vgstNext hm t) = t := by
  apply Fin.ext
  have ht : t.1 < m := t.2
  change ((t.1 + 1) % m + m - 1) % m = t.1
  have hlt : 1 ≤ (t.1 + 1) % m + m := by omega
  rw [show (t.1 + 1) % m + m - 1 = (t.1 + 1) % m + (m - 1) by omega,
    Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show t.1 + 1 + (m - 1) = t.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

private lemma vgst_next_iter_prev_iter {m : ℕ} (hm : 1 ≤ m) :
    ∀ d : ℕ, ∀ t : Fin m, (vgstNext hm)^[d] ((vgstPrev hm)^[d] t) = t
  | 0, t => rfl
  | d + 1, t => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', vgst_next_prev]
      exact vgst_next_iter_prev_iter hm d t

private lemma vgst_prev_iter_next_iter {m : ℕ} (hm : 1 ≤ m) :
    ∀ d : ℕ, ∀ t : Fin m, (vgstPrev hm)^[d] ((vgstNext hm)^[d] t) = t
  | 0, t => rfl
  | d + 1, t => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', vgst_prev_next]
      exact vgst_prev_iter_next_iter hm d t

private lemma vgst_next_iter_val {m : ℕ} (hm : 1 ≤ m) :
    ∀ d : ℕ, ∀ v : Fin m, ((vgstNext hm)^[d] v).1 = (v.1 + d) % m
  | 0, v => by simp [Nat.mod_eq_of_lt v.2]
  | d + 1, v => by
      rw [Function.iterate_succ_apply']
      change (((vgstNext hm)^[d] v).1 + 1) % m = (v.1 + (d + 1)) % m
      rw [vgst_next_iter_val hm d v, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma vgst_geom_two_thirds_sum_lt_three (m : ℕ) :
    ∑ d : Fin m, (2 / 3 : ℝ) ^ d.1 < 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun d => (2 / 3 : ℝ) ^ d) m]
  have hgeom := geom_sum_mul (2 / 3 : ℝ) m
  have hpow_pos : (0 : ℝ) < (2 / 3 : ℝ) ^ m := by positivity
  linarith

private lemma vgst_three_div_le_log_sub_log {y : ℝ} (hy : 3 < y) :
    3 / y ≤ Real.log y - Real.log (y - 3) := by
  have hy_pos : 0 < y := by linarith
  have hy3_pos : 0 < y - 3 := by linarith
  have hlog_le := Real.log_le_sub_one_of_pos (div_pos hy3_pos hy_pos)
  rw [Real.log_div hy3_pos.ne' hy_pos.ne'] at hlog_le
  have hid : (y - 3) / y - 1 = -(3 / y) := by field_simp [hy_pos.ne']; ring
  linarith

private lemma vgst_sum_le_valleys_sum {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ)
    (hc : 1 ≤ c) (hxa : ∀ t : Fin m, 1 ≤ x t ∧ 1 ≤ a t)
    (hstep : ∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c)
    (hne : (cycleValleys hm a).Nonempty) :
    ∑ t : Fin m, (c : ℝ) / (3 * (x t : ℝ)) <
      ∑ v ∈ cycleValleys hm a, (c : ℝ) / (x v : ℝ) := by
  classical
  let V := cycleValleys hm a
  have hex : ∀ t : Fin m, ∃ d : ℕ, d < m ∧ (vgstPrev hm)^[d] t ∈ V := fun t => by
    rcases hne with ⟨v₀, hv₀⟩
    let d := (t.1 + m - v₀.1) % m
    have hd_lt : d < m := Nat.mod_lt _ (by omega)
    have ht_eq : (vgstNext hm)^[d] v₀ = t := by
      apply Fin.ext
      rw [vgst_next_iter_val hm d v₀, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hv0_lt : v₀.1 < m := v₀.2
      rw [show v₀.1 + (t.1 + m - v₀.1) = t.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
    refine ⟨d, hd_lt, ?_⟩
    rw [← ht_eq, vgst_prev_iter_next_iter hm d v₀]
    exact hv₀
  let dMin : Fin m → ℕ := fun t => Nat.find (by rcases hex t with ⟨d, _, h⟩; exact ⟨d, h⟩ : ∃ d : ℕ, (vgstPrev hm)^[d] t ∈ V)
  let vMin : Fin m → Fin m := fun t => (vgstPrev hm)^[dMin t] t
  have hd_lt : ∀ t : Fin m, dMin t < m := fun t => by
    rcases hex t with ⟨d, hd, hmem⟩
    exact lt_of_le_of_lt (Nat.find_min' (by rcases hex t with ⟨d', _, h'⟩; exact ⟨d', h'⟩ : ∃ d : ℕ, (vgstPrev hm)^[d] t ∈ V) hmem) hd
  have hv_mem : ∀ t : Fin m, vMin t ∈ V := fun t =>
    Nat.find_spec (p := fun d => (vgstPrev hm)^[d] t ∈ V) (by rcases hex t with ⟨d, _, h⟩; exact ⟨d, h⟩)
  have hdecay : ∀ t : Fin m, ∀ k ≤ dMin t,
      (c : ℝ) / (x t : ℝ) ≤ (2 / 3 : ℝ) ^ k * ((c : ℝ) / (x ((vgstPrev hm)^[k] t) : ℝ)) := fun t k => by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have hnotV : (vgstPrev hm)^[k] t ∉ V :=
          Nat.find_min (by rcases hex t with ⟨d, _, h⟩; exact ⟨d, h⟩) (Nat.lt_of_succ_le hk)
        let prevNode := (vgstPrev hm)^[k + 1] t
        let currNode := (vgstPrev hm)^[k] t
        have hprev_eq : prevNode = vgstPrev hm currNode := Function.iterate_succ_apply' (vgstPrev hm) k t
        have ha_lt2 : a prevNode < 2 := by
          by_contra hge2
          exact hnotV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change 2 ≤ a (vgstPrev hm currNode); rw [← hprev_eq]; omega⟩)
        have ha1 : a prevNode = 1 := by have := (hxa prevNode).2; omega
        have hst := hstep prevNode
        have hnext_eq : (⟨(prevNode.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = currNode := by
          change vgstNext hm prevNode = currNode; rw [hprev_eq, vgst_next_prev]
        rw [ha1, pow_one, hnext_eq] at hst
        have hcurr_pos : (0 : ℝ) < (x currNode : ℝ) := by exact_mod_cast (hxa currNode).1
        have hprev_pos : (0 : ℝ) < (x prevNode : ℝ) := by exact_mod_cast (hxa prevNode).1
        have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
        have h3_lt_2 : 3 * (x prevNode : ℝ) < 2 * (x currNode : ℝ) := by exact_mod_cast (by omega : 3 * x prevNode < 2 * x currNode)
        have hstep_div : (c : ℝ) / (x currNode : ℝ) ≤ (2 / 3 : ℝ) * ((c : ℝ) / (x prevNode : ℝ)) := by
          rw [show (2 / 3 : ℝ) * ((c : ℝ) / (x prevNode : ℝ)) = (2 * (c : ℝ)) / (3 * (x prevNode : ℝ)) by ring,
            div_le_div_iff₀ hcurr_pos (by positivity)]
          nlinarith
        calc (c : ℝ) / (x t : ℝ) ≤ (2 / 3 : ℝ) ^ k * ((c : ℝ) / (x currNode : ℝ)) := hih
          _ ≤ (2 / 3 : ℝ) ^ k * ((2 / 3 : ℝ) * ((c : ℝ) / (x prevNode : ℝ))) :=
              mul_le_mul_of_nonneg_left hstep_div (by positivity)
          _ = (2 / 3 : ℝ) ^ (k + 1) * ((c : ℝ) / (x prevNode : ℝ)) := by rw [pow_succ']; ring
  let phi : Fin m → Fin m × Fin m := fun t => (vMin t, ⟨dMin t, hd_lt t⟩)
  have hphi_inj : Function.Injective phi := fun t₁ t₂ h => by
    have hv : vMin t₁ = vMin t₂ := congrArg Prod.fst h
    have hd : dMin t₁ = dMin t₂ := congrArg Fin.val (congrArg Prod.snd h)
    calc t₁ = (vgstNext hm)^[dMin t₁] (vMin t₁) := (vgst_next_iter_prev_iter hm (dMin t₁) t₁).symm
      _ = (vgstNext hm)^[dMin t₂] (vMin t₂) := by rw [hv, hd]
      _ = t₂ := vgst_next_iter_prev_iter hm (dMin t₂) t₂
  let weight : Fin m × Fin m → ℝ := fun p => (2 / 3 : ℝ) ^ p.2.1 * ((c : ℝ) / (x p.1 : ℝ))
  have hsum_t_le : ∑ t : Fin m, (c : ℝ) / (x t : ℝ) ≤ ∑ p ∈ V ×ˢ (Finset.univ : Finset (Fin m)), weight p := calc
    ∑ t : Fin m, (c : ℝ) / (x t : ℝ)
        ≤ ∑ t : Fin m, weight (phi t) := Finset.sum_le_sum fun t _ => hdecay t (dMin t) le_rfl
    _ = ∑ p ∈ Finset.univ.image phi, weight p := by
        rw [Finset.sum_image (fun t₁ _ t₂ _ heq => hphi_inj heq)]
    _ ≤ ∑ p ∈ V ×ˢ (Finset.univ : Finset (Fin m)), weight p :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr fun t _ => Finset.mem_product.mpr ⟨hv_mem t, Finset.mem_univ _⟩)
          (fun p _ _ => by dsimp [weight]; positivity)
  have hprod_eq : ∑ p ∈ V ×ˢ (Finset.univ : Finset (Fin m)), weight p =
      (∑ d : Fin m, (2 / 3 : ℝ) ^ d.1) * ∑ v ∈ V, (c : ℝ) / (x v : ℝ) := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul, Finset.sum_congr rfl fun d _ => mul_comm _ _]
  have hVsum_pos : 0 < ∑ v ∈ V, (c : ℝ) / (x v : ℝ) :=
    Finset.sum_pos (fun v _ => div_pos (by exact_mod_cast hc) (by exact_mod_cast (hxa v).1)) hne
  have hlt3 : (∑ d : Fin m, (2 / 3 : ℝ) ^ d.1) * ∑ v ∈ V, (c : ℝ) / (x v : ℝ) <
      3 * ∑ v ∈ V, (c : ℝ) / (x v : ℝ) :=
    mul_lt_mul_of_pos_right (vgst_geom_two_thirds_sum_lt_three m) hVsum_pos
  have h3t : ∑ t : Fin m, (c : ℝ) / (3 * (x t : ℝ)) = (1 / 3 : ℝ) * ∑ t : Fin m, (c : ℝ) / (x t : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  linarith

/-- **Geometric-Series `r`-Valley Steiner, Constant-in-`m` `1`-Circuit Bound, & Mod-`6` Valley Harmonic Ceiling (`Track 38C`):**
On every primitive scale-matched `3x + c` cycle (`c < x_t`), let `V := cycleValleys hm a` and `r := V.card`. Then:
1. `1 ≤ r ≤ m` and `5 ≤ x_min`, with strict resummation `δ < ∑ v ∈ V, c / x_v`.
2. **Constant-in-`m` `1`-circuit (`r = 1`) bound:** `δ < c / x_min` and `1 ≤ C₉ * P^9 * (c / x_min)`.
3. **General mod-`6` `r`-valley harmonic ceiling:**
   `δ < c / x_min + (c / 3) * log ((x_min + 3 * r - 4) / (x_min - 1))` and
   `1 ≤ C₉ * P^9 * (c / x_min + (c / 3) * log ((x_min + 3 * r - 4) / (x_min - 1)))`. -/
theorem primitive_scale_matched_r_valley_geometric_steiner_and_one_circuit :
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ {c m : ℕ} (x a : Fin m → ℕ) (x_min : ℕ),
        (hp : IsPrimitiveAffineSyracuseCycle c m x a) → (∀ t : Fin m, c < x t) →
        (∃ t₀ : Fin m, x t₀ = x_min) → (∀ t : Fin m, x_min ≤ x t) →
        let hm1 := hp.2.2.2.1
        let V := cycleValleys hm1 a
        let r := V.card
        let P := ∑ t : Fin m, a t
        let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
        1 ≤ r ∧ r ≤ m ∧ 5 ≤ x_min ∧
        δ < ∑ v ∈ V, (c : ℝ) / (x v : ℝ) ∧
        (r = 1 → δ < (c : ℝ) / (x_min : ℝ) ∧ 1 ≤ C₉ * (P : ℝ) ^ 9 * ((c : ℝ) / (x_min : ℝ))) ∧
        δ < (c : ℝ) / (x_min : ℝ) + ((c : ℝ) / 3) * Real.log (((x_min : ℝ) + 3 * (r : ℝ) - 4) / ((x_min : ℝ) - 1)) ∧
        1 ≤ C₉ * (P : ℝ) ^ 9 *
          ((c : ℝ) / (x_min : ℝ) + ((c : ℝ) / 3) * Real.log (((x_min : ℝ) + 3 * (r : ℝ) - 4) / ((x_min : ℝ) - 1))) := by
  obtain ⟨C₉, _, hC9_pos, hmeasure⟩ := linear_form_two_log_kappa9_unconditional
  refine ⟨C₉, hC9_pos, fun {c m} x a x_min hp hgt ht0 hmin => ?_⟩
  dsimp only
  let V := cycleValleys hp.2.2.2.1 a
  let r := V.card
  let P := ∑ t : Fin m, a t
  let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
  rcases hp with ⟨hc, _, _, hm1', hInj, hprops, hstep⟩
  have hxa : ∀ t : Fin m, 1 ≤ x t ∧ 1 ≤ a t := fun t => ⟨by have := hgt t; omega, (hprops t).1⟩
  have hdich := affine_syracuse_trapping_basin_and_product_drift_dichotomy.2 hm1' x a hc hxa hstep
  have hm_lt_P : m < P := (hdich.2.1 hgt).2.2.1
  have hP1 : 1 ≤ P := by omega
  have hmP : m ≤ P := hm_lt_P.le
  have hneV : V.Nonempty := by
    by_contra hEmpty
    have hle1 : ∀ t : Fin m, a t ≤ 1 := fun t => by
      by_contra hgt1
      exact hEmpty ⟨vgstNext hm1' t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change 2 ≤ a (vgstPrev hm1' (vgstNext hm1' t)); rw [vgst_prev_next]; omega⟩⟩
    have hP_le_m : P ≤ m := by
      calc P = ∑ t : Fin m, a t := rfl
        _ ≤ ∑ _t : Fin m, 1 := Finset.sum_le_sum fun t _ => hle1 t
        _ = m := by simp
    omega
  have hr1 : 1 ≤ r := Finset.Nonempty.card_pos hneV
  have hrm : r ≤ m := by
    calc r = V.card := rfl
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ V
      _ = m := Finset.card_fin m
  rcases ht0 with ⟨t₀, _⟩
  have hxmin5 : 5 ≤ x_min := by
    have h0 := hgt t₀; have hod := hprops t₀; have hmn := hmin t₀; omega
  have hid := steiner_log_sum_identity hm1' x a hc hgt hstep
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hlog_strict : δ < ∑ t : Fin m, (c : ℝ) / (3 * (x t : ℝ)) := by
    rw [show δ = ∑ t : Fin m, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) from hid]
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm1'⟩, Finset.mem_univ _⟩ fun t _ => ?_
    have hxt_pos : (0 : ℝ) < (x t : ℝ) := by exact_mod_cast (hxa t).1
    have hu_pos : 0 < (c : ℝ) / (3 * (x t : ℝ)) := by positivity
    have hexp : 1 + (c : ℝ) / (3 * (x t : ℝ)) < Real.exp ((c : ℝ) / (3 * (x t : ℝ))) := by
      linarith [Real.add_one_lt_exp hu_pos.ne']
    exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp
  have hδ_V : δ < ∑ v ∈ V, (c : ℝ) / (x v : ℝ) :=
    hlog_strict.trans (vgst_sum_le_valleys_sum hm1' x a hc hxa hstep hneV)
  have hδ_pos : 0 < δ := by
    rw [show δ = ∑ t : Fin m, Real.log (1 + (c : ℝ) / (3 * (x t : ℝ))) from hid]
    refine Finset.sum_pos (fun t _ => ?_) ⟨⟨0, hm1'⟩, Finset.mem_univ _⟩
    have hxt_pos : (0 : ℝ) < (x t : ℝ) := by exact_mod_cast (hxa t).1
    exact Real.log_pos (by linarith [div_pos hc_pos (by linarith : 0 < 3 * (x t : ℝ))])
  have hm9 := hmeasure P m hP1 hmP
  have hpow9 : ((P : ℝ) ^ (9 : ℝ)) = (P : ℝ) ^ 9 := Real.rpow_natCast (P : ℝ) 9
  rw [hpow9, abs_of_pos hδ_pos] at hm9
  have h1c : r = 1 → δ < (c : ℝ) / (x_min : ℝ) ∧ 1 ≤ C₉ * (P : ℝ) ^ 9 * ((c : ℝ) / (x_min : ℝ)) := fun hr_eq => by
    rcases Finset.card_eq_one.mp hr_eq with ⟨v₀, hv₀⟩
    have hsum_v0 : ∑ v ∈ V, (c : ℝ) / (x v : ℝ) = (c : ℝ) / (x v₀ : ℝ) := by
      rw [hv₀, Finset.sum_singleton]
    have hv_le : (c : ℝ) / (x v₀ : ℝ) ≤ (c : ℝ) / (x_min : ℝ) :=
      div_le_div_of_nonneg_left hc_pos.le (by exact_mod_cast (by omega : 1 ≤ x_min)) (by exact_mod_cast hmin v₀)
    have hlt : δ < (c : ℝ) / (x_min : ℝ) := lt_of_lt_of_le (hδ_V.trans_eq hsum_v0) hv_le
    refine ⟨hlt, ?_⟩
    have hnn : 0 ≤ C₉ * (P : ℝ) ^ 9 := by positivity
    calc (1 : ℝ) ≤ δ * (C₉ * (P : ℝ) ^ 9) := hm9
      _ = (C₉ * (P : ℝ) ^ 9) * δ := by ring
      _ ≤ (C₉ * (P : ℝ) ^ 9) * ((c : ℝ) / (x_min : ℝ)) := mul_le_mul_of_nonneg_left hlt.le hnn
  have hV_harm : ∑ v ∈ V, (c : ℝ) / (x v : ℝ) ≤
      (c : ℝ) / (x_min : ℝ) + ((c : ℝ) / 3) * Real.log (((x_min : ℝ) + 3 * (r : ℝ) - 4) / ((x_min : ℝ) - 1)) := by
    have hcard_img : (V.image x).card = r := Finset.card_image_of_injective V hInj
    let e := (V.image x).orderIsoOfFin hcard_img
    let y : Fin r → ℕ := fun k => (e k).1
    have hy_strict : StrictMono y := fun i j hij => e.strictMono hij
    have hy_mem : ∀ k : Fin r, y k ∈ V.image x := fun k => (e k).2
    have hy_odd3 : ∀ k : Fin r, y k % 2 = 1 ∧ y k % 3 ≠ 0 := fun k => by
      rcases Finset.mem_image.mp (hy_mem k) with ⟨v, _, hv⟩
      rw [← hv]; exact ⟨(hprops v).2.1, (hprops v).2.2.1⟩
    have hmin_y0 : x_min ≤ y ⟨0, hr1⟩ := by
      rcases Finset.mem_image.mp (hy_mem ⟨0, hr1⟩) with ⟨v, _, hv⟩
      rw [← hv]; exact hmin v
    have hspacing := strictMono_odd_coprime3_mod6_spacing y hy_strict hy_odd3
    have hsum_V_y : ∑ v ∈ V, (c : ℝ) / (x v : ℝ) = ∑ k : Fin r, (c : ℝ) / (y k : ℝ) := by
      have h1 : ∑ v ∈ V, (c : ℝ) / (x v : ℝ) = ∑ z ∈ V.image x, (c : ℝ) / (z : ℝ) := by
        rw [Finset.sum_image (fun u _ w _ heq => hInj heq)]
      have himg_y : Finset.univ.image y = V.image x := by
        ext z; rw [Finset.mem_image]
        exact ⟨fun ⟨k, _, hk⟩ => hk ▸ hy_mem k, fun hz => ⟨e.symm ⟨z, hz⟩, Finset.mem_univ _, by dsimp [y]; simp⟩⟩
      have h2 : ∑ k : Fin r, (c : ℝ) / (y k : ℝ) = ∑ z ∈ V.image x, (c : ℝ) / (z : ℝ) := by
        rw [← himg_y, Finset.sum_image (fun i _ j _ heq => hy_strict.injective heq)]
      exact h1.trans h2.symm
    let yf : ℕ → ℕ := fun k => if hk : k < r then y ⟨k, hk⟩ else x_min
    let z : ℕ → ℝ := fun j => (x_min : ℝ) - 1 + 3 * (j : ℝ)
    have hsum_split : ∑ k : Fin r, (c : ℝ) / (y k : ℝ) =
        (c : ℝ) / (yf 0 : ℝ) + ∑ j ∈ Finset.range (r - 1), (c : ℝ) / (yf (j + 1) : ℝ) := by
      have h1 : ∑ k : Fin r, (c : ℝ) / (y k : ℝ) = ∑ k ∈ Finset.range r, (c : ℝ) / (yf k : ℝ) :=
        (Finset.sum_congr rfl fun k _ => by dsimp [yf]; simp [k.2]).trans
          (Fin.sum_univ_eq_sum_range (fun k : ℕ => (c : ℝ) / (yf k : ℝ)) r)
      rw [h1]
      have hr_succ : 1 + (r - 1) = r := by omega
      conv_lhs => rw [← hr_succ, Finset.sum_range_add]
      simp only [Finset.sum_range_one, add_comm 1 _]
    have hy0_div : (c : ℝ) / (yf 0 : ℝ) ≤ (c : ℝ) / (x_min : ℝ) := by
      have hr0 : 0 < r := hr1
      have hy0_ge : x_min ≤ yf 0 := by dsimp [yf]; simp only [hr0, ↓reduceDIte]; exact hmin_y0
      exact div_le_div_of_nonneg_left hc_pos.le (by exact_mod_cast (by omega : 1 ≤ x_min)) (by exact_mod_cast hy0_ge)
    have htail_le : ∑ j ∈ Finset.range (r - 1), (c : ℝ) / (yf (j + 1) : ℝ) ≤
        ((c : ℝ) / 3) * ∑ j ∈ Finset.range (r - 1), (Real.log (z (j + 1)) - Real.log (z j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj => ?_
      have hjr : j + 1 < r := by have := Finset.mem_range.mp hj; omega
      have hsp := hspacing.2 ⟨j + 1, hjr⟩ (Nat.succ_pos j)
      have hz_nat : z (j + 1) ≤ (yf (j + 1) : ℝ) := by
        dsimp [yf]; simp only [hjr, ↓reduceDIte]
        have hcast : ((x_min + 3 * (j + 1) - 1 : ℕ) : ℝ) = z (j + 1) := by
          dsimp [z]; rw [Nat.cast_sub (by omega : 1 ≤ x_min + 3 * (j + 1))]; push_cast; ring
        rw [← hcast]
        exact_mod_cast le_trans (Nat.sub_le_sub_right (Nat.add_le_add_right hmin_y0 _) 1) (by simpa using hsp)
      have hz_gt3 : 3 < z (j + 1) := by
        dsimp [z]; have : (5 : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast hxmin5
        have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
        linarith
      have hz_sub3 : z (j + 1) - 3 = z j := by dsimp [z]; push_cast; ring
      have hinv : (c : ℝ) / (yf (j + 1) : ℝ) ≤ ((c : ℝ) / 3) * (3 / z (j + 1)) := by
        have h1 := div_le_div_of_nonneg_left hc_pos.le (by linarith : 0 < z (j + 1)) hz_nat
        have h2 : (c : ℝ) / z (j + 1) = ((c : ℝ) / 3) * (3 / z (j + 1)) := by
          have hz_pos : 0 < z (j + 1) := by linarith
          field_simp [hz_pos.ne']
        exact h1.trans_eq h2
      have hlog := vgst_three_div_le_log_sub_log hz_gt3
      rw [hz_sub3] at hlog
      exact hinv.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    have htel : ∑ j ∈ Finset.range (r - 1), (Real.log (z (j + 1)) - Real.log (z j)) =
        Real.log (((x_min : ℝ) + 3 * (r : ℝ) - 4) / ((x_min : ℝ) - 1)) := by
      rw [Finset.sum_range_sub (fun j => Real.log (z j)) (r - 1)]
      have hz0 : z 0 = (x_min : ℝ) - 1 := by dsimp [z]; simp
      have hzr : z (r - 1) = (x_min : ℝ) + 3 * (r : ℝ) - 4 := by
        dsimp [z]; rw [Nat.cast_sub hr1, Nat.cast_one]; ring
      have hx5 : (5 : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast hxmin5
      have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      rw [← Real.log_div (by rw [hzr]; linarith) (by rw [hz0]; linarith), hzr, hz0]
    rw [hsum_V_y, hsum_split]; rw [htel] at htail_le
    linarith [hy0_div, htail_le]
  have hlt_log := lt_of_lt_of_le hδ_V hV_harm
  have hκ9_log : 1 ≤ C₉ * (P : ℝ) ^ 9 *
      ((c : ℝ) / (x_min : ℝ) + ((c : ℝ) / 3) * Real.log (((x_min : ℝ) + 3 * (r : ℝ) - 4) / ((x_min : ℝ) - 1))) := by
    have h1 : 1 ≤ (C₉ * (P : ℝ) ^ 9) * δ := by rw [mul_comm]; exact hm9
    exact h1.trans (mul_le_mul_of_nonneg_left hlt_log.le (by positivity))
  exact ⟨hr1, hrm, hxmin5, hδ_V, h1c, hlt_log, hκ9_log⟩

end CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore

-- APAF Bioinformatics | ValleyGeometricSteinerAndTwoAdicDivCore.lean | Approved | 2026-12-13