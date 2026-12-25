/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.CycleAscRunWuFloorAndSuperBlockSchlickeweiCore
import CollatzAnalytic.TwoLogWuPadeKappa9

/-!
# All-`d` `00`-Free Positive Cycle Finiteness & Super-Logarithmic Super-Block Upgrade (`#639`)

Extends `#637` (`CycleAscRunWuFloorAndSuperBlockSchlickeweiCore`) across every `d ≥ 1`
(zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides;
`collatz_conjecture_closed = false`):

1. **Pillar 1 (`0` Axioms): General Positive Odd-`c` `00`-Free `OrderedUnitTerm` Lift &
   Wu `κ = 9` `d`-Pair Cycle Height Bound:**
   * Scales `#637`'s `K = 0`-slack `OrderedUnitTerm` system to every positive odd `c ≥ 1`
     (contrasted with `3x - 1@5` and `3x + 5@23`).
   * Proves `x 0 + 1 ≤ C_wu * (d : ℝ) * ((S + 1 : ℕ) : ℝ) ^ 9` on every closed positive
     `d`-pair `00`-free `3x + 1` cycle via `TwoLogWuPadeKappa9.linear_form_two_log_kappa9_unconditional`.
2. **Pillar 2 (Conditional `#598` `SchlickeweiSAdicSubspaceProp`, `∀ d ≥ 1`):**
   * `zeroZeroFree_d_pair_cycle_finiteness_of_schlickewei`: Effective-in-`S` finiteness
     `∃ S_star X_star, pairExpS L M d ≤ S_star ∧ x 0 ≤ X_star` for every `d ≥ 1`.
-/

namespace CollatzAnalytic.ZeroZeroFreeAllPairCycleAndSuperlogCore

noncomputable section

open scoped BigOperators Classical
open Filter Real
open CollatzAnalytic.TwoAdicValuationPeelingBase
open CollatzAnalytic.SchlickeweiOrderedSlackBase
open CollatzAnalytic.CycleAscRunWuFloorAndSuperBlockSchlickeweiCore
open CollatzAnalytic.TwoLogWuPadeKappa9

/-! ## 1. Pillar 1 (`0` Axioms): General Positive Odd-`c` Lift -/

/-- Scaled alternating coefficient list `[-2*c, 2*c, ...]` of length `2 * d`. -/
def altTwoCoeffsC (c : ℤ) (d : ℕ) : List ℤ :=
  (altTwoCoeffs d).map (c * ·)

/-- Explicit `2 * d`-term `OrderedUnitTerm` list for a `d`-pair `00`-free `3x + c` chain. -/
def zeroZeroFreeTermsC (c : ℤ) (L M : ℕ → ℕ) (d : ℕ) : List OrderedUnitTerm :=
  (zeroZeroFreeTerms L M d).map (fun t => ⟨c * t.coeff, t.e, t.E⟩)

private lemma pairExpN_succ_loc (L M : ℕ → ℕ) (j : ℕ) :
    pairExpN L M (j + 1) = pairExpN L M j + L j + M j := by
  unfold pairExpN; rw [Finset.sum_range_succ]; omega

private lemma pairExpS_succ_loc (L M : ℕ → ℕ) (j : ℕ) :
    pairExpS L M (j + 1) = pairExpS L M j + L j + 2 * M j := by
  unfold pairExpS; rw [Finset.sum_range_succ]; omega

private lemma pairExpS_ge_L0_loc (L M : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j) :
    L 0 ≤ pairExpS L M j :=
  (by simp [pairExpS] : L 0 ≤ pairExpS L M 1).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono hj))

private lemma zeroZeroFreeTerms_unitSum_scaled (L M : ℕ → ℕ) (d : ℕ) (_hd : 1 ≤ d) :
    (2 : ℤ) ^ L 0 * unitSum (zeroZeroFreeTerms L M d) =
      ∑ j ∈ Finset.range d,
        2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
          (2 : ℤ) ^ (pairExpS L M j + L j) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) := by
  let pairFn : ℕ → List OrderedUnitTerm := fun j =>
    [⟨-2, pairExpN L M d - pairExpN L M j - L j, pairExpS L M j + L j - L 0⟩,
     ⟨2, pairExpN L M d - pairExpN L M (j + 1), pairExpS L M (j + 1) - L 0⟩]
  let valFn : ℕ → ℤ := fun j =>
    2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
      (2 : ℤ) ^ (pairExpS L M j + L j) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)
  have hgen : ∀ l : List ℕ, (∀ j ∈ l, j < d) →
      (2 : ℤ) ^ L 0 * unitSum (l.flatMap pairFn) = (l.map valFn).sum := by
    intro l; induction l with
    | nil => intro _; simp
    | cons j rest ih =>
        intro hl
        have hj : j < d := hl j (by simp)
        have hL0j : L 0 ≤ pairExpS L M j + L j := by
          cases j with
          | zero => simp [pairExpS]
          | succ j' => have := pairExpS_ge_L0_loc L M (by omega : 1 ≤ j' + 1); omega
        have hNl : pairExpN L M (j + 1) ≤ pairExpN L M d :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hj)
        have hNsp : pairExpN L M d - pairExpN L M j - L j =
            (pairExpN L M d - pairExpN L M (j + 1)) + M j := by
          rw [pairExpN_succ_loc] at hNl ⊢; omega
        have hSsp : pairExpS L M (j + 1) - L 0 = (pairExpS L M j + L j - L 0) + 2 * M j := by
          rw [pairExpS_succ_loc]; omega
        have h2e : (2 : ℤ) ^ L 0 * (2 : ℤ) ^ (pairExpS L M j + L j - L 0) =
            (2 : ℤ) ^ (pairExpS L M j + L j) := by
          rw [← pow_add, show L 0 + (pairExpS L M j + L j - L 0) = pairExpS L M j + L j by omega]
        simp only [List.flatMap_cons, List.map_cons, List.sum_cons, unitSum_append, mul_add]
        rw [ih (fun i hi => hl i (by simp [hi]))]; congr 1
        dsimp only [pairFn, valFn, unitSum, OrderedUnitTerm.eval]
        simp only [add_zero]
        rw [hNsp, hSsp, pow_add, pow_add, show (2 : ℤ) ^ (2 * M j) = (4 : ℤ) ^ M j by
          rw [pow_mul]; norm_num]
        calc (2 : ℤ) ^ L 0 *
              (-2 * ((3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) * (3 : ℤ) ^ M j) *
                  (2 : ℤ) ^ (pairExpS L M j + L j - L 0) +
                2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
                  ((2 : ℤ) ^ (pairExpS L M j + L j - L 0) * (4 : ℤ) ^ M j))
            = 2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
                ((2 : ℤ) ^ L 0 * (2 : ℤ) ^ (pairExpS L M j + L j - L 0)) *
                  ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) := by ring
          _ = 2 * (3 : ℤ) ^ (pairExpN L M d - pairExpN L M (j + 1)) *
                (2 : ℤ) ^ (pairExpS L M j + L j) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) := by rw [h2e]
  have hdef : zeroZeroFreeTerms L M d = (List.range d).flatMap pairFn := rfl
  rw [hdef, hgen (List.range d) (fun _ h => List.mem_range.mp h)]
  have hsr : ∀ n : ℕ, ((List.range n).map valFn).sum = ∑ j ∈ Finset.range n, valFn j := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  exact hsr d

/-- **General Positive Odd-`c` `d`-Pair `00`-Free Chain Elimination (`0` Axioms).** -/
theorem zeroZeroFree_chain_ordered_unit_system_c
    {c : ℤ} (hc : 1 ≤ c) {d : ℕ} (hd : 1 ≤ d) {L M : ℕ → ℕ} {x : ℕ → ℤ} {q₀ : ℤ}
    (hL : ∀ j < d, 1 ≤ L j) (hM : ∀ j < d, 1 ≤ M j)
    (hx_odd_end : (x d + c) % 2 = 0) (hx_pos_end : 1 ≤ x d)
    (hq0_eq : x 0 + c = (2 : ℤ) ^ L 0 * q₀) (hq0_pos : 1 ≤ q₀)
    (hpair : ∀ j < d,
      (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + c) =
        (3 : ℤ) ^ (L j + M j) * (x j + c) +
          2 * c * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) :
    let T : ℕ := pairExpS L M d - L 0 + 1
    let X₀ : ℤ := (3 : ℤ) ^ pairExpN L M d * q₀
    let q_d : ℤ := (x d + c) / 2
    let ts : List OrderedUnitTerm := zeroZeroFreeTermsC c L M d
    1 ≤ T ∧ 1 ≤ |q_d| ∧
    ts.map (·.coeff) = altTwoCoeffsC c d ∧
    IsOrderedSlack 0 T ts ∧
    (∀ h : 0 < ts.length, (ts[0]'h).E = 0) ∧
    X₀ + unitSum ts = (2 : ℤ) ^ T * q_d := by
  intro T X₀ q_d ts
  have hL0_le_Sd : L 0 ≤ pairExpS L M d := pairExpS_ge_L0_loc L M hd
  have hT_ge1 : 1 ≤ T := by dsimp only [T]; omega
  have hqd_eq : 2 * q_d = x d + c := by dsimp only [q_d]; omega
  have hqd_abs : 1 ≤ |q_d| := by rw [abs_of_nonneg (by omega : 0 ≤ q_d)]; omega
  have hscale_sum : ∀ l : List OrderedUnitTerm,
      unitSum (l.map fun t => ⟨c * t.coeff, t.e, t.E⟩) = c * unitSum l := fun l => by
    induction l with
    | nil => simp
    | cons t rest ih =>
        simp only [List.map_cons, unitSum_cons, ih]
        dsimp only [OrderedUnitTerm.eval]; ring
  have hscale_slack : ∀ (l : List OrderedUnitTerm),
      IsOrderedSlack 0 T l → IsOrderedSlack 0 T (l.map fun t => ⟨c * t.coeff, t.e, t.E⟩) := by
    intro l; induction l with
    | nil => intro h; exact h
    | cons t rest ih =>
        cases rest with
        | nil => intro h; exact ⟨mul_ne_zero (by omega) h.1, h.2.1, h.2.2⟩
        | cons t₂ r₂ =>
            intro h
            exact ⟨mul_ne_zero (by omega) h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2⟩
  have hcmap : (zeroZeroFreeTerms L M d).map (·.coeff) = altTwoCoeffs d := by
    have hcons : ∀ m : ℕ, altTwoCoeffs m ++ [-2, 2] = altTwoCoeffs (m + 1) := fun m => by
      induction m with
      | zero => rfl
      | succ m ihn => simp [altTwoCoeffs] at ihn ⊢; exact ihn
    have hgen : ∀ n : ℕ,
        ((List.range n).flatMap fun j =>
          ([⟨-2, pairExpN L M d - pairExpN L M j - L j, pairExpS L M j + L j - L 0⟩,
            ⟨2, pairExpN L M d - pairExpN L M (j + 1), pairExpS L M (j + 1) - L 0⟩] :
              List OrderedUnitTerm)).map (·.coeff) = altTwoCoeffs n := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [List.range_succ, List.flatMap_append, List.map_append, ih]
          simp only [List.flatMap_singleton, List.map_cons, List.map_nil]
          exact hcons n
    exact hgen d
  have hslack_base : IsOrderedSlack 0 T (zeroZeroFreeTerms L M d) := by
    have hsuf : ∀ (r k : ℕ), 1 ≤ r → k + r = d →
        IsOrderedSlack 0 T (((List.range r).map (k + ·)).flatMap fun j =>
          ([⟨-2, pairExpN L M d - pairExpN L M j - L j, pairExpS L M j + L j - L 0⟩,
            ⟨2, pairExpN L M d - pairExpN L M (j + 1), pairExpS L M (j + 1) - L 0⟩] :
              List OrderedUnitTerm)) := by
      intro r; induction r with
      | zero => intro _ h; omega
      | succ r ih =>
          intro k _ hkr
          have hk : k < d := by omega
          have hL0k : L 0 ≤ pairExpS L M k + L k := by
            cases k with
            | zero => simp [pairExpS]
            | succ k' => have := pairExpS_ge_L0_loc L M (by omega : 1 ≤ k' + 1); omega
          have hLk : 1 ≤ L k := hL k hk
          have hMk : 1 ≤ M k := hM k hk
          have hNk1_le : pairExpN L M (k + 1) ≤ pairExpN L M d :=
            Finset.sum_le_sum_of_subset (Finset.range_mono hk)
          have hN_succ := pairExpN_succ_loc L M k
          have hS_succ := pairExpS_succ_loc L M k
          have hrw_r : (List.range (r + 1)).map (k + ·) =
              k :: (List.range r).map ((k + 1) + ·) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            simp only [add_zero]; congr 1
            exact List.map_congr_left fun i _ => by dsimp only [Function.comp]; omega
          rw [hrw_r, List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append]
          cases r with
          | zero =>
              have hkd : k + 1 = d := by omega
              simp only [List.range_zero, List.map_nil, List.flatMap_nil]
              refine ⟨by norm_num, ?_, ?_, ?_, by norm_num, ?_, ?_⟩
              · change pairExpS L M k + L k - L 0 < pairExpS L M (k + 1) - L 0; omega
              · change pairExpN L M d - pairExpN L M (k + 1) ≤ pairExpN L M d - pairExpN L M k - L k; omega
              · change pairExpN L M d - pairExpN L M k - L k - (pairExpN L M d - pairExpN L M (k + 1)) ≤
                    pairExpS L M (k + 1) - L 0 - (pairExpS L M k + L k - L 0) + 0; omega
              · change pairExpS L M (k + 1) - L 0 < T; dsimp only [T]; rw [hkd]; omega
              · change pairExpN L M d - pairExpN L M (k + 1) ≤ T - (pairExpS L M (k + 1) - L 0) + 0
                rw [hkd, Nat.sub_self]; omega
          | succ r' =>
              have hk1_lt : k + 1 < d := by omega
              have htail := ih (k + 1) (by omega) (by omega)
              have hrw_tail : (List.range (r' + 1)).map ((k + 1) + ·) =
                  (k + 1) :: (List.range r').map ((k + 2) + ·) := by
                rw [List.range_succ_eq_map, List.map_cons, List.map_map]
                simp only [add_zero]; congr 1
                exact List.map_congr_left fun i _ => by dsimp only [Function.comp]; omega
              rw [hrw_tail, List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append] at htail ⊢
              have hL0k1 : L 0 ≤ pairExpS L M (k + 1) := pairExpS_ge_L0_loc L M (by omega)
              have hLk1 : 1 ≤ L (k + 1) := hL (k + 1) hk1_lt
              have hNk2 : pairExpN L M (k + 1) + L (k + 1) ≤ pairExpN L M d := by
                have h1 : pairExpN L M (k + 1 + 1) ≤ pairExpN L M d :=
                  Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : k + 1 + 1 ≤ d))
                have h2 := pairExpN_succ_loc L M (k + 1)
                omega
              refine ⟨by norm_num, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_, htail⟩
              · change pairExpS L M k + L k - L 0 < pairExpS L M (k + 1) - L 0; omega
              · change pairExpN L M d - pairExpN L M (k + 1) ≤ pairExpN L M d - pairExpN L M k - L k; omega
              · change pairExpN L M d - pairExpN L M k - L k - (pairExpN L M d - pairExpN L M (k + 1)) ≤
                    pairExpS L M (k + 1) - L 0 - (pairExpS L M k + L k - L 0) + 0; omega
              · change pairExpS L M (k + 1) - L 0 < pairExpS L M (k + 1) + L (k + 1) - L 0; omega
              · change pairExpN L M d - pairExpN L M (k + 1) - L (k + 1) ≤
                    pairExpN L M d - pairExpN L M (k + 1); omega
              · change pairExpN L M d - pairExpN L M (k + 1) -
                    (pairExpN L M d - pairExpN L M (k + 1) - L (k + 1)) ≤
                    pairExpS L M (k + 1) + L (k + 1) - L 0 - (pairExpS L M (k + 1) - L 0) + 0; omega
    simpa [zeroZeroFreeTerms] using hsuf d 0 hd (by omega)
  have hE0_base : ∀ h : 0 < (zeroZeroFreeTerms L M d).length,
      ((zeroZeroFreeTerms L M d)[0]'h).E = 0 := by
    intro _
    have hdef : List.range d = 0 :: (List.range (d - 1)).map (· + 1) := by
      rw [show d = (d - 1) + 1 by omega, List.range_succ_eq_map]; rfl
    simp [zeroZeroFreeTerms, hdef, pairExpS]
  have htel : ∀ m : ℕ, m ≤ d →
      (2 : ℤ) ^ pairExpS L M m * (x m + c) =
        (3 : ℤ) ^ pairExpN L M m * (x 0 + c) +
          c * ∑ j ∈ Finset.range m,
            2 * (3 : ℤ) ^ (pairExpN L M m - pairExpN L M (j + 1)) *
              (2 : ℤ) ^ (pairExpS L M j + L j) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) := by
    intro m; induction m with
    | zero => intro _; simp [pairExpS, pairExpN]
    | succ m ih =>
        intro hm
        have hS1 : pairExpS L M (m + 1) = pairExpS L M m + (L m + 2 * M m) := by
          rw [pairExpS_succ_loc]; omega
        have hN1 : pairExpN L M (m + 1) = pairExpN L M m + (L m + M m) := by
          rw [pairExpN_succ_loc]; omega
        have hseq : (3 : ℤ) ^ (L m + M m) * ∑ j ∈ Finset.range m,
            2 * (3 : ℤ) ^ (pairExpN L M m - pairExpN L M (j + 1)) *
              (2 : ℤ) ^ (pairExpS L M j + L j) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) =
            ∑ j ∈ Finset.range m,
              2 * (3 : ℤ) ^ (pairExpN L M (m + 1) - pairExpN L M (j + 1)) *
                (2 : ℤ) ^ (pairExpS L M j + L j) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hNm : pairExpN L M (j + 1) ≤ pairExpN L M m :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Finset.mem_range.mp hj))
          have hsp : (L m + M m) + (pairExpN L M m - pairExpN L M (j + 1)) =
              pairExpN L M (m + 1) - pairExpN L M (j + 1) := by rw [hN1]; omega
          rw [← hsp, pow_add]; ring
        rw [hS1, pow_add, mul_assoc, hpair m (by omega), mul_add,
          show (2 : ℤ) ^ pairExpS L M m * ((3 : ℤ) ^ (L m + M m) * (x m + c)) =
            (3 : ℤ) ^ (L m + M m) * ((2 : ℤ) ^ pairExpS L M m * (x m + c)) by ring,
          ih (by omega), mul_add, ← mul_assoc, ← pow_add, add_comm (L m + M m), ← hN1,
          mul_left_comm ((3 : ℤ) ^ (L m + M m)) c,
          hseq, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_add, add_assoc]
        congr 1; rw [pow_add]; ring
  refine ⟨hT_ge1, hqd_abs, ?_, hscale_slack _ hslack_base, ?_, ?_⟩
  · dsimp only [ts, zeroZeroFreeTermsC, altTwoCoeffsC]
    rw [List.map_map, ← hcmap, List.map_map]; rfl
  · intro h; dsimp only [ts, zeroZeroFreeTermsC] at h ⊢
    rw [List.getElem_map]; exact hE0_base (by simpa using h)
  · dsimp only [ts, zeroZeroFreeTermsC]; rw [hscale_sum]
    have hmul_eq : (2 : ℤ) ^ L 0 * (X₀ + c * unitSum (zeroZeroFreeTerms L M d)) =
        (2 : ℤ) ^ L 0 * ((2 : ℤ) ^ T * q_d) := by
      have h2X : (2 : ℤ) ^ L 0 * X₀ = (3 : ℤ) ^ pairExpN L M d * (x 0 + c) := by
        dsimp only [X₀]; rw [hq0_eq]; ring
      have h2R : (2 : ℤ) ^ L 0 * ((2 : ℤ) ^ T * q_d) = (2 : ℤ) ^ pairExpS L M d * (x d + c) := by
        dsimp only [T]
        rw [← hqd_eq, show (2 : ℤ) ^ L 0 * ((2 : ℤ) ^ (pairExpS L M d - L 0 + 1) * q_d) =
          (2 : ℤ) ^ (L 0 + (pairExpS L M d - L 0)) * (2 * q_d) by rw [pow_add, pow_succ]; ring,
          show L 0 + (pairExpS L M d - L 0) = pairExpS L M d by omega]
      rw [mul_add, h2X, h2R, htel d le_rfl,
        show (2 : ℤ) ^ L 0 * (c * unitSum (zeroZeroFreeTerms L M d)) =
          c * ((2 : ℤ) ^ L 0 * unitSum (zeroZeroFreeTerms L M d)) by ring,
        zeroZeroFreeTerms_unitSum_scaled L M d hd]
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)) hmul_eq

/-! ## 2. Pillar 1 (`0` Axioms): Wu `κ = 9` `00`-Free `d`-Pair Cycle Height Bound -/

private lemma wu_kappa9_two_pow_sub_three_pow {S N : ℕ} {C₉ : ℝ}
    (hC9_pos : 0 < C₉)
    (hmeas : ∀ (s a : ℕ), 1 ≤ s → a ≤ s →
      1 ≤ |(s : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3| * (C₉ * (s : ℝ) ^ (9 : ℝ)))
    (hS : 1 ≤ S) (hNS : N ≤ S) (hlt : (3 : ℤ) ^ N < (2 : ℤ) ^ S) :
    (2 : ℝ) ^ S / (max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ)) ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ N := by
  have hS9_ge1 : (1 : ℝ) ≤ (S : ℝ) ^ (9 : ℕ) := one_le_pow₀ (by exact_mod_cast hS)
  by_cases hbig : 2 * (3 : ℝ) ^ N ≤ (2 : ℝ) ^ S
  · have hm : (2 : ℝ) ^ S / (max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ)) ≤ (2 : ℝ) ^ S / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by nlinarith [le_max_left (2 : ℝ) (2 * C₉)])
    linarith
  · push Not at hbig
    have hgap_pos : 0 < (S : ℝ) * Real.log 2 - (N : ℝ) * Real.log 3 := by
      have hl := Real.log_lt_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ N)
        (by exact_mod_cast hlt : (3 : ℝ) ^ N < (2 : ℝ) ^ S)
      rwa [Real.log_pow, Real.log_pow] at hl |> fun h => by linarith
    have hlb_log : 1 / (C₉ * (S : ℝ) ^ (9 : ℕ)) ≤ (S : ℝ) * Real.log 2 - (N : ℝ) * Real.log 3 := by
      have h := hmeas S N hS hNS
      rw [abs_of_pos hgap_pos, show (S : ℝ) ^ (9 : ℝ) = (S : ℝ) ^ (9 : ℕ) from by
        simp] at h
      exact (div_le_iff₀ (by positivity)).mpr h
    have hexp_eq : (2 : ℝ) ^ S = (3 : ℝ) ^ N * Real.exp ((S : ℝ) * Real.log 2 - (N : ℝ) * Real.log 3) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      field_simp [(by positivity : (3 : ℝ) ^ N ≠ 0)]
    have hsub_lb : (3 : ℝ) ^ N * ((S : ℝ) * Real.log 2 - (N : ℝ) * Real.log 3) ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ N := by
      have he := Real.add_one_le_exp ((S : ℝ) * Real.log 2 - (N : ℝ) * Real.log 3)
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) N, hexp_eq]
    calc (2 : ℝ) ^ S / (max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ))
        ≤ (2 : ℝ) ^ S / (2 * C₉ * (S : ℝ) ^ (9 : ℕ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      _ = ((2 : ℝ) ^ S / 2) * (1 / (C₉ * (S : ℝ) ^ (9 : ℕ))) := by ring
      _ ≤ (3 : ℝ) ^ N * ((S : ℝ) * Real.log 2 - (N : ℝ) * Real.log 3) :=
          mul_le_mul (by linarith) hlb_log (by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ N := hsub_lb

/-- **Unconditional `0`-Axiom Wu `κ = 9` Height Bound for Closed `d`-Pair `00`-Free Cycles.** -/
theorem zeroZeroFree_d_pair_cycle_wu_height_bound :
    ∃ C_wu : ℝ, 0 < C_wu ∧
      ∀ (d : ℕ) (L M : ℕ → ℕ) (x : ℕ → ℤ),
        1 ≤ d → (∀ j < d, 1 ≤ L j) → (∀ j < d, 1 ≤ M j) →
        x d = x 0 → (∀ j < d, x 0 ≤ x j) → 1 ≤ x 0 →
        (∀ j < d,
          (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + 1) =
            (3 : ℤ) ^ (L j + M j) * (x j + 1) +
              2 * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) →
        (x 0 + 1 : ℝ) ≤ C_wu * (d : ℝ) * ((pairExpS L M d + 1 : ℕ) : ℝ) ^ (9 : ℕ) := by
  obtain ⟨C₉, _, hC9_pos, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  refine ⟨2 * max 2 (2 * C₉), by positivity, fun d L M x hd hL hM hcyc hmin hx0 hpair => ?_⟩
  set S := pairExpS L M d
  set N := pairExpN L M d
  have htel_suf : ∀ (k : ℕ), k ≤ d →
      (2 : ℤ) ^ (S - pairExpS L M k) * (x d + 1) =
        (3 : ℤ) ^ (N - pairExpN L M k) * (x k + 1) +
          ∑ j ∈ Finset.Ico k d,
            2 * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) *
              (2 : ℤ) ^ (pairExpS L M j - pairExpS L M k + L j) *
                ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) := by
    have hdown : ∀ r : ℕ, r ≤ d →
        (2 : ℤ) ^ (S - pairExpS L M (d - r)) * (x d + 1) =
          (3 : ℤ) ^ (N - pairExpN L M (d - r)) * (x (d - r) + 1) +
            ∑ j ∈ Finset.Ico (d - r) d,
              2 * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) *
                (2 : ℤ) ^ (pairExpS L M j - pairExpS L M (d - r) + L j) *
                  ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) := by
      intro r; induction r with
      | zero => intro _; simp [S, N]
      | succ r ih =>
          intro hr
          set k := d - (r + 1)
          have hk1 : k + 1 = d - r := by dsimp [k]; omega
          have hlt : k < d := by dsimp [k]; omega
          have hs1 : pairExpS L M (k + 1) = pairExpS L M k + (L k + 2 * M k) := by
            rw [pairExpS_succ_loc]; omega
          have hn1 : pairExpN L M (k + 1) = pairExpN L M k + (L k + M k) := by
            rw [pairExpN_succ_loc]; omega
          have hs2 : pairExpS L M (k + 1) ≤ S :=
            Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
          have hn2 : pairExpN L M (k + 1) ≤ N :=
            Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
          have hS_sp : S - pairExpS L M k = (L k + 2 * M k) + (S - pairExpS L M (k + 1)) := by omega
          have hN_sp : N - pairExpN L M k = (L k + M k) + (N - pairExpN L M (k + 1)) := by omega
          have hih := ih (by omega); rw [← hk1] at hih
          have hmul := congrArg ((2 : ℤ) ^ (L k + 2 * M k) * ·) hih
          rw [← mul_assoc, ← pow_add, ← hS_sp] at hmul
          rw [show (2 : ℤ) ^ (L k + 2 * M k) *
                ((3 : ℤ) ^ (N - pairExpN L M (k + 1)) * (x (k + 1) + 1) +
                  ∑ j ∈ Finset.Ico (k + 1) d,
                    2 * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) *
                      (2 : ℤ) ^ (pairExpS L M j - pairExpS L M (k + 1) + L j) *
                        ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) =
              (3 : ℤ) ^ (N - pairExpN L M (k + 1)) *
                ((2 : ℤ) ^ (L k + 2 * M k) * (x (k + 1) + 1)) +
              ∑ j ∈ Finset.Ico (k + 1) d,
                (2 : ℤ) ^ (L k + 2 * M k) *
                  (2 * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) *
                    (2 : ℤ) ^ (pairExpS L M j - pairExpS L M (k + 1) + L j) *
                      ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) by rw [mul_add, Finset.mul_sum]; ring,
            hpair k hlt] at hmul
          rw [show (3 : ℤ) ^ (N - pairExpN L M (k + 1)) *
                ((3 : ℤ) ^ (L k + M k) * (x k + 1) + 2 * (2 : ℤ) ^ L k * ((4 : ℤ) ^ M k - (3 : ℤ) ^ M k)) =
              (3 : ℤ) ^ (N - pairExpN L M k) * (x k + 1) +
                (3 : ℤ) ^ (N - pairExpN L M (k + 1)) *
                  (2 * (2 : ℤ) ^ L k * ((4 : ℤ) ^ M k - (3 : ℤ) ^ M k)) by
            rw [mul_add, ← mul_assoc, ← pow_add, add_comm (N - pairExpN L M (k + 1)), ← hN_sp]] at hmul
          rw [Finset.sum_eq_sum_Ico_succ_bot hlt, Nat.sub_self, zero_add, hmul, add_assoc]
          congr 1
          rw [show (3 : ℤ) ^ (N - pairExpN L M (k + 1)) *
              (2 * (2 : ℤ) ^ L k * ((4 : ℤ) ^ M k - (3 : ℤ) ^ M k)) =
              2 * (3 : ℤ) ^ (N - pairExpN L M (k + 1)) * (2 : ℤ) ^ L k *
                ((4 : ℤ) ^ M k - (3 : ℤ) ^ M k) by ring]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hle_j : pairExpS L M (k + 1) ≤ pairExpS L M j :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Finset.mem_Ico.mp hj).1)
          have hsp_j : (L k + 2 * M k) + (pairExpS L M j - pairExpS L M (k + 1) + L j) =
              pairExpS L M j - pairExpS L M k + L j := by omega
          calc (2 : ℤ) ^ (L k + 2 * M k) * (2 * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) *
                (2 : ℤ) ^ (pairExpS L M j - pairExpS L M (k + 1) + L j) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j))
              = 2 * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) *
                  ((2 : ℤ) ^ (L k + 2 * M k) * (2 : ℤ) ^ (pairExpS L M j - pairExpS L M (k + 1) + L j)) *
                    ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) := by ring
            _ = _ := by rw [← pow_add, hsp_j]
    intro k hk; simpa [show d - (d - k) = k by omega] using hdown (d - k) (by omega)
  have h3_le_2 : ∀ k ≤ d, (3 : ℤ) ^ (N - pairExpN L M k) ≤ (2 : ℤ) ^ (S - pairExpS L M k) := by
    intro k hk
    by_cases hkd : k = d
    · subst hkd; simp [S, N]
    · have hk_lt : k < d := by omega
      have htel := htel_suf k hk; rw [hcyc] at htel
      have hsum_pos : 0 < ∑ j ∈ Finset.Ico k d,
          2 * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) *
            (2 : ℤ) ^ (pairExpS L M j - pairExpS L M k + L j) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) :=
        Finset.sum_pos (fun j hj => by
          have h43 : (3 : ℤ) ^ M j < (4 : ℤ) ^ M j :=
            pow_lt_pow_left₀ (by norm_num) (by norm_num) (by have := hM j (Finset.mem_Ico.mp hj).2; omega)
          exact mul_pos (mul_pos (mul_pos (by norm_num) (by positivity)) (by positivity)) (by linarith))
          ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, hk_lt⟩⟩
      have hxk : x 0 + 1 ≤ x k + 1 := by linarith [hmin k hk_lt]
      have hle : (3 : ℤ) ^ (N - pairExpN L M k) * (x 0 + 1) < (2 : ℤ) ^ (S - pairExpS L M k) * (x 0 + 1) := by
        nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) (N - pairExpN L M k)]
      exact (lt_of_mul_lt_mul_right hle (by omega : 0 ≤ x 0 + 1)).le
  have hfull := htel_suf 0 (Nat.zero_le d)
  have hS0 : pairExpS L M 0 = 0 := by simp [pairExpS]
  have hN0 : pairExpN L M 0 = 0 := by simp [pairExpN]
  simp only [hS0, hN0, Nat.sub_zero, show Finset.Ico 0 d = Finset.range d by ext; simp] at hfull
  rw [hcyc] at hfull
  have hsum_le : (∑ j ∈ Finset.range d,
      2 * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) * (2 : ℤ) ^ (pairExpS L M j + L j) *
        ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) ≤ 2 * (d : ℤ) * (2 : ℤ) ^ S := by
    calc _ ≤ ∑ _j ∈ Finset.range d, (2 : ℤ) ^ (S + 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjd : j < d := Finset.mem_range.mp hj
            have h32 := h3_le_2 (j + 1) (by omega)
            have h43 : (4 : ℤ) ^ M j - (3 : ℤ) ^ M j ≤ (4 : ℤ) ^ M j := by
              linarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 3) (M j)]
            have hSsp : S - pairExpS L M (j + 1) + (pairExpS L M j + L j + 2 * M j) = S := by
              have hs1 : pairExpS L M (j + 1) = pairExpS L M j + L j + 2 * M j := pairExpS_succ_loc L M j
              have hs2 : pairExpS L M (j + 1) ≤ S :=
                Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
              omega
            calc 2 * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) * (2 : ℤ) ^ (pairExpS L M j + L j) *
                  ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)
                ≤ 2 * (2 : ℤ) ^ (S - pairExpS L M (j + 1)) * (2 : ℤ) ^ (pairExpS L M j + L j) *
                    (4 : ℤ) ^ M j :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h32 (by norm_num))
                    (by positivity)) h43 (by
                      have h43p : (3 : ℤ) ^ M j ≤ (4 : ℤ) ^ M j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
                      linarith) (by positivity)
              _ = 2 * (2 : ℤ) ^ (S - pairExpS L M (j + 1) + (pairExpS L M j + L j + 2 * M j)) := by
                    rw [show (4 : ℤ) ^ M j = (2 : ℤ) ^ (2 * M j) by rw [pow_mul]; norm_num,
                      pow_add, pow_add]; ring
              _ = (2 : ℤ) ^ (S + 1) := by rw [hSsp, pow_succ']
      _ = 2 * (d : ℤ) * (2 : ℤ) ^ S := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ']; ring
  have hlt_SN : (3 : ℤ) ^ N < (2 : ℤ) ^ S := by
    have hpos_s : 0 < ∑ j ∈ Finset.range d, 2 * (3 : ℤ) ^ (N - pairExpN L M (j + 1)) *
        (2 : ℤ) ^ (pairExpS L M j + L j) * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j) :=
      Finset.sum_pos (fun j hj => by
        have h43 : (3 : ℤ) ^ M j < (4 : ℤ) ^ M j :=
          pow_lt_pow_left₀ (by norm_num) (by norm_num) (by have := hM j (Finset.mem_range.mp hj); omega)
        exact mul_pos (mul_pos (mul_pos (by norm_num) (by positivity)) (by positivity)) (by linarith))
        ⟨0, Finset.mem_range.mpr hd⟩
    exact lt_of_mul_lt_mul_right (by linarith : (3 : ℤ) ^ N * (x 0 + 1) < (2 : ℤ) ^ S * (x 0 + 1))
      (by omega : 0 ≤ x 0 + 1)
  have hS_ge1 : 1 ≤ S := by
    have h0 := pairExpS_ge_L0_loc L M hd; have := hL 0 hd; omega
  have hN_le_S : N ≤ S := Finset.sum_le_sum fun j _ => by omega
  have hgap := wu_kappa9_two_pow_sub_three_pow hC9_pos hmeas hS_ge1 hN_le_S hlt_SN
  have hub_R : ((2 : ℝ) ^ S - (3 : ℝ) ^ N) * (x 0 + 1 : ℝ) ≤ 2 * (d : ℝ) * (2 : ℝ) ^ S := by
    exact_mod_cast (by linarith : ((2 : ℤ) ^ S - (3 : ℤ) ^ N) * (x 0 + 1) ≤ 2 * (d : ℤ) * (2 : ℤ) ^ S)
  have h1 := (mul_le_mul_of_nonneg_right hgap (by exact_mod_cast (by omega : 0 ≤ x 0 + 1))).trans hub_R
  have hden_pos : 0 < max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hden_pos.le
  rw [show max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ) *
      ((2 : ℝ) ^ S / (max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ)) * (x 0 + 1 : ℝ)) =
      (2 : ℝ) ^ S * (x 0 + 1 : ℝ) by field_simp [hden_pos.ne']] at h2
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hsimp : (x 0 + 1 : ℝ) ≤ 2 * max 2 (2 * C₉) * (d : ℝ) * (S : ℝ) ^ (9 : ℕ) := by nlinarith
  exact hsimp.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg S) (by exact_mod_cast Nat.le_succ S) 9) (by positivity))

/-! ## 3. Pillar 2 (Conditional `#598`): All-`d` `00`-Free Cycle Finiteness -/

private lemma pair_small_step_bound {Lj Mj : ℕ} {xj xj1 : ℤ} {b : ℕ}
    (hb : 1 ≤ b) (hL : 1 ≤ Lj) (_hM : 1 ≤ Mj) (hxj_pos : 1 ≤ xj)
    (hxj_le : xj + 1 ≤ (b : ℤ)) (hdvd : (2 : ℤ) ^ Lj ∣ (xj + 1))
    (hpair : (2 : ℤ) ^ (Lj + 2 * Mj) * (xj1 + 1) =
      (3 : ℤ) ^ (Lj + Mj) * (xj + 1) + 2 * (2 : ℤ) ^ Lj * ((4 : ℤ) ^ Mj - (3 : ℤ) ^ Mj)) :
    Lj + 2 * Mj ≤ 3 * b ^ 2 ∧ xj1 + 1 ≤ ((b ^ 2 : ℕ) : ℤ) := by
  have h2L_le : (2 : ℤ) ^ Lj ≤ xj + 1 := Int.le_of_dvd (by omega) hdvd
  have hL_le : Lj ≤ b := by
    have hlt : (Lj : ℤ) < (2 : ℤ) ^ Lj := by exact_mod_cast (Nat.lt_two_pow_self (n := Lj))
    have : (Lj : ℤ) ≤ (b : ℤ) := by linarith
    exact_mod_cast this
  rcases hdvd with ⟨qj, hqj⟩
  have hqj_pos : 1 ≤ qj := by nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) Lj]
  have hdiv4 : (4 : ℤ) ^ Mj * (xj1 - 1) = (3 : ℤ) ^ Mj * ((3 : ℤ) ^ Lj * qj - 2) := by
    have h2m : (2 : ℤ) ^ (Lj + 2 * Mj) = (2 : ℤ) ^ Lj * (4 : ℤ) ^ Mj := by
      rw [pow_add, pow_mul]; norm_num
    have h3m : (3 : ℤ) ^ (Lj + Mj) = (3 : ℤ) ^ Lj * (3 : ℤ) ^ Mj := by rw [pow_add]
    have heq : (2 : ℤ) ^ Lj * ((4 : ℤ) ^ Mj * (xj1 - 1)) =
        (2 : ℤ) ^ Lj * ((3 : ℤ) ^ Mj * ((3 : ℤ) ^ Lj * qj - 2)) := by
      rw [hqj, h2m, h3m] at hpair; linarith
    exact mul_left_cancel₀ (pow_pos (by norm_num : (0 : ℤ) < 2) Lj).ne' heq
  have hxp_gt2 : 2 < (3 : ℤ) ^ Lj * qj := by
    have h3 : (3 : ℤ) ≤ (3 : ℤ) ^ Lj := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hL
    nlinarith
  have hxp_le : (3 : ℤ) ^ Lj * qj ≤ (b : ℤ) ^ 2 := by
    have h32 : (3 : ℤ) ^ Lj ≤ (2 : ℤ) ^ Lj * (2 : ℤ) ^ Lj := by
      have h : (3 : ℤ) ^ Lj ≤ (4 : ℤ) ^ Lj := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      rwa [show (4 : ℤ) ^ Lj = (2 : ℤ) ^ Lj * (2 : ℤ) ^ Lj by rw [← mul_pow]; norm_num] at h
    have h1 : (3 : ℤ) ^ Lj * qj ≤ (2 : ℤ) ^ Lj * (xj + 1) := by nlinarith [hqj]
    nlinarith
  have h3M_le : (3 : ℤ) ^ Mj ≤ (3 : ℤ) ^ Lj * qj - 2 := by
    have hcop : IsCoprime ((3 : ℤ) ^ Mj) ((4 : ℤ) ^ Mj) := (by decide : IsCoprime (3 : ℤ) 4).pow
    have h4 : (4 : ℤ) ^ Mj ∣ ((3 : ℤ) ^ Lj * qj - 2) :=
      hcop.symm.dvd_of_dvd_mul_left ⟨xj1 - 1, by linarith⟩
    have h34 : (3 : ℤ) ^ Mj ≤ (4 : ℤ) ^ Mj := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    exact h34.trans (Int.le_of_dvd (by omega) h4)
  have hM_le : Mj ≤ b ^ 2 := by
    have hlt : (Mj : ℤ) < (3 : ℤ) ^ Mj := by
      have h1 : Mj < 2 ^ Mj := Nat.lt_two_pow_self
      have h2 : 2 ^ Mj ≤ 3 ^ Mj := Nat.pow_le_pow_left (by decide) _
      exact_mod_cast (by omega : Mj < 3 ^ Mj)
    have hM_Z : (Mj : ℤ) ≤ (b : ℤ) ^ 2 := by linarith
    exact_mod_cast hM_Z
  have hx1_le : xj1 - 1 ≤ (3 : ℤ) ^ Lj * qj - 2 := by
    have h34 : (3 : ℤ) ^ Mj ≤ (4 : ℤ) ^ Mj := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h4pos : (0 : ℤ) < (4 : ℤ) ^ Mj := by positivity
    have hpos_r : 0 < (3 : ℤ) ^ Lj * qj - 2 := by omega
    nlinarith
  refine ⟨by nlinarith, ?_⟩
  push_cast; linarith

private lemma poly_18_div_two_pow_tendsto_zero (K : ℝ) :
    Tendsto (fun S : ℕ =>
      K * ((S + 1 : ℕ) : ℝ) ^ (18 : ℕ) / (2 : ℝ) ^ ((3 / 4 : ℝ) * (S : ℝ)))
      atTop (nhds 0) := by
  set c : ℝ := (3 / 4 : ℝ) * Real.log 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) ^ (18 : ℕ) * Real.exp (-(c * (n : ℝ)))) atTop (nhds 0) := by
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 18).comp
      (tendsto_id.const_mul_atTop hc)).comp tendsto_natCast_atTop_atTop
    have h2 := h1.const_mul (c ^ (18 : ℕ))⁻¹
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, id_eq]
    rw [mul_pow c (n : ℝ), ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 18 hc.ne'), one_mul]
  have hshift := (hbase.comp (tendsto_add_atTop_nat 1)).const_mul (K * Real.exp c)
  rw [mul_zero] at hshift
  refine hshift.congr fun S => ?_
  simp only [Function.comp_apply]
  have hpw : (2 : ℝ) ^ ((3 / 4 : ℝ) * (S : ℝ)) = Real.exp (c * (S : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; dsimp [c]; congr 1; ring
  rw [hpw, div_eq_mul_inv, ← Real.exp_neg,
    show -(c * ((S + 1 : ℕ) : ℝ)) = -c + -(c * (S : ℝ)) by push_cast; ring, Real.exp_add]
  rw [show K * Real.exp c * (((S + 1 : ℕ) : ℝ) ^ (18 : ℕ) * (Real.exp (-c) * Real.exp (-(c * (S : ℝ))))) =
    K * ((S + 1 : ℕ) : ℝ) ^ (18 : ℕ) * Real.exp (-(c * (S : ℝ))) * (Real.exp c * Real.exp (-c)) by ring,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **All-`d` `00`-Free Positive `3x + 1` Cycle Finiteness (Conditional on `#598` Schlickewei).** -/
theorem zeroZeroFree_d_pair_cycle_finiteness_of_schlickewei
    (hsch : SchlickeweiSAdicSubspaceProp) (d : ℕ) (hd : 1 ≤ d) :
    ∃ (S_star X_star : ℕ),
      ∀ (L M : ℕ → ℕ) (x : ℕ → ℤ) (q₀ : ℤ),
        (∀ j < d, 1 ≤ L j) → (∀ j < d, 1 ≤ M j) →
        (∀ j < d, (2 : ℤ) ^ L j ∣ (x j + 1)) →
        x d = x 0 → (∀ j < d, x 0 ≤ x j) →
        x 0 % 2 = 1 → 3 ≤ x 0 →
        x 0 + 1 = (2 : ℤ) ^ L 0 * q₀ → q₀ % 2 = 1 → 1 ≤ q₀ →
        (∀ j < d,
          (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + 1) =
            (3 : ℤ) ^ (L j + M j) * (x j + 1) +
              2 * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) →
        pairExpS L M d ≤ S_star ∧ x 0 ≤ (X_star : ℤ) := by
  obtain ⟨C_wu, hCwu_pos, hwu⟩ := zeroZeroFree_d_pair_cycle_wu_height_bound
  obtain ⟨C_s, hCs_pos, hsch_bd⟩ :=
    zeroZeroFree_superblock_schlickewei_contraction hsch d hd (1 / 4) (by norm_num)
  set K_poly : ℝ := (C_s + 1) * (C_wu * (d : ℝ) + 1) ^ (2 : ℕ)
  have htend := poly_18_div_two_pow_tendsto_zero K_poly
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨S_lim, hS_lim⟩ := htend 1 one_pos
  set B₀ : ℕ := Nat.ceil C_s + 2
  let stepCap : ℕ → ℕ := fun k => Nat.iterate (fun b => b ^ 2) k B₀
  have hstepCap_pos : ∀ k : ℕ, 1 ≤ stepCap k := fun k => by
    induction k with
    | zero => dsimp [stepCap, B₀]; omega
    | succ k ihk =>
        change 1 ≤ (Nat.iterate (fun b => b ^ 2) (k + 1) B₀)
        rw [Function.iterate_succ_apply']; change 1 ≤ (stepCap k) ^ 2; nlinarith
  set S_small : ℕ := ∑ j ∈ Finset.range d, 3 * (stepCap j) ^ 2
  set S_star : ℕ := max S_lim S_small
  set X_star : ℕ := Nat.ceil (C_wu * (d : ℝ) * ((S_star + 1 : ℕ) : ℝ) ^ (9 : ℕ)) + Nat.ceil C_s + 1
  refine ⟨S_star, X_star, fun L M x q₀ hL hM hdvd_L hcyc hmin hx0_odd hx0_ge3 hq0_eq hq0_odd hq0_pos hpair => ?_⟩
  set S := pairExpS L M d
  have hx0_pos : 1 ≤ x 0 := by omega
  have hx_wu : (x 0 + 1 : ℝ) ≤ C_wu * (d : ℝ) * ((S + 1 : ℕ) : ℝ) ^ (9 : ℕ) :=
    hwu d L M x hd hL hM hcyc hmin hx0_pos hpair
  have hS_le : S ≤ S_star := by
    by_contra hgt; push Not at hgt
    have hS_big : S_lim ≤ S := le_trans (le_max_left _ _) hgt.le
    have hS_not_sm : S_small < S := lt_of_le_of_lt (le_max_right _ _) hgt
    have hdec := hsch_bd L M x q₀ hL hM (hcyc ▸ hx0_odd) (hcyc ▸ hx0_pos) hq0_eq hq0_odd hq0_pos hpair
    rw [hcyc] at hdec
    rcases hdec with hsmall | hgr
    · exfalso
      have hx0_cap : x 0 + 1 ≤ (stepCap 0 : ℤ) := by
        have hc := Nat.le_ceil C_s
        exact_mod_cast (by dsimp [stepCap, B₀]; push_cast; linarith : (x 0 + 1 : ℝ) ≤ (stepCap 0 : ℝ))
      have hx_cap : ∀ j < d, x j + 1 ≤ (stepCap j : ℤ) := by
        intro j; induction j with
        | zero => intro _; exact hx0_cap
        | succ j ih =>
            intro hj1
            have hstep := pair_small_step_bound (hstepCap_pos j) (hL j (by omega)) (hM j (by omega))
              (by linarith [hmin j (by omega)]) (ih (by omega)) (hdvd_L j (by omega)) (hpair j (by omega))
            have hsc : stepCap (j + 1) = (stepCap j) ^ 2 :=
              Function.iterate_succ_apply' (fun b => b ^ 2) j B₀
            rw [hsc]; exact hstep.2
      have hS_le_sm : S ≤ S_small := Finset.sum_le_sum fun j hj => by
        have hjd := Finset.mem_range.mp hj
        exact (pair_small_step_bound (hstepCap_pos j) (hL j hjd) (hM j hjd)
          (by linarith [hmin j hjd]) (hx_cap j hjd) (hdvd_L j hjd) (hpair j hjd)).1
      omega
    · have hL0_le : L 0 ≤ S := pairExpS_ge_L0_loc L M hd
      have hx_posR : (0 : ℝ) < (x 0 + 1 : ℝ) := by exact_mod_cast (by omega : 0 < x 0 + 1)
      have hq0_le : (q₀ : ℝ) ≤ (x 0 + 1 : ℝ) := by
        exact_mod_cast (by nlinarith [hq0_eq, pow_pos (by norm_num : (0 : ℤ) < 2) (L 0)] : q₀ ≤ x 0 + 1)
      have hqd_le : (((x 0 + 1) / 2 : ℤ) : ℝ) ≤ (x 0 + 1 : ℝ) :=
        by exact_mod_cast (by omega : (x 0 + 1) / 2 ≤ x 0 + 1)
      have h2L0_le : (2 : ℝ) ^ L 0 ≤ (x 0 + 1 : ℝ) :=
        by exact_mod_cast (by nlinarith [hq0_eq] : (2 : ℤ) ^ L 0 ≤ x 0 + 1)
      set T := S - L 0 + 1
      have h2S_le : (2 : ℝ) ^ S ≤ (x 0 + 1 : ℝ) * (2 : ℝ) ^ T :=
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : S ≤ L 0 + T)).trans
          (by rw [pow_add]; exact mul_le_mul_of_nonneg_right h2L0_le (by positivity))
      have hgr' : (2 : ℝ) ^ ((3 / 4 : ℝ) * (T : ℝ)) ≤
          C_s * (q₀ : ℝ) * (((x 0 + 1) / 2 : ℤ) : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : (2 : ℝ) ^ (T : ℝ) = (2 : ℝ) ^ T := Real.rpow_natCast 2 T
        rw [← h1, Real.mul_rpow (by positivity) (by exact_mod_cast (by omega : 0 ≤ (x 0 + 1) / 2))] at hgr
        have hsplit : (2 : ℝ) ^ (T : ℝ) = (2 : ℝ) ^ ((3 / 4 : ℝ) * (T : ℝ)) * (2 : ℝ) ^ ((1 / 4 : ℝ) * (T : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        have hq_pow : ((2 : ℝ) ^ (T : ℝ)) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ ((1 / 4 : ℝ) * (T : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
        rw [hq_pow, hsplit] at hgr
        have hpos4 : 0 < (2 : ℝ) ^ ((1 / 4 : ℝ) * (T : ℝ)) := by positivity
        nlinarith
      have hS_pow : (2 : ℝ) ^ ((3 / 4 : ℝ) * (S : ℝ)) ≤
          (x 0 + 1 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ ((3 / 4 : ℝ) * (T : ℝ)) := by
        have hp := Real.rpow_le_rpow (by positivity) h2S_le (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rwa [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast 2 S, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast 2 T, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm (S : ℝ), mul_comm (T : ℝ)] at hp
      have hqd14 : (((x 0 + 1) / 2 : ℤ) : ℝ) ^ (1 / 4 : ℝ) ≤ (x 0 + 1 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by exact_mod_cast (by omega : 0 ≤ (x 0 + 1) / 2)) hqd_le (by norm_num)
      have hcomb : (x 0 + 1 : ℝ) ^ (3 / 4 : ℝ) * (x 0 + 1 : ℝ) ^ (1 / 4 : ℝ) = (x 0 + 1 : ℝ) := by
        rw [← Real.rpow_add hx_posR]; norm_num
      have hpow_tot : (2 : ℝ) ^ ((3 / 4 : ℝ) * (S : ℝ)) ≤ C_s * (x 0 + 1 : ℝ) ^ (2 : ℕ) :=
        calc (2 : ℝ) ^ ((3 / 4 : ℝ) * (S : ℝ))
            ≤ (x 0 + 1 : ℝ) ^ (3 / 4 : ℝ) * (C_s * (x 0 + 1 : ℝ) * (x 0 + 1 : ℝ) ^ (1 / 4 : ℝ)) :=
              (hS_pow.trans (mul_le_mul_of_nonneg_left hgr' (by positivity))).trans
                (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hq0_le hCs_pos.le)
                  hqd14 (by positivity) (by positivity)) (by positivity))
          _ = C_s * (x 0 + 1 : ℝ) * ((x 0 + 1 : ℝ) ^ (3 / 4 : ℝ) * (x 0 + 1 : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = C_s * (x 0 + 1 : ℝ) ^ (2 : ℕ) := by rw [hcomb]; ring
      have hsq_wu : (x 0 + 1 : ℝ) ^ (2 : ℕ) ≤
          (C_wu * (d : ℝ)) ^ (2 : ℕ) * ((S + 1 : ℕ) : ℝ) ^ (18 : ℕ) := by
        have := pow_le_pow_left₀ hx_posR.le hx_wu 2; rwa [mul_pow, ← pow_mul] at this
      have hK_ge : C_s * (C_wu * (d : ℝ)) ^ (2 : ℕ) ≤ K_poly := by
        have hcwd : 0 ≤ C_wu * (d : ℝ) := by positivity
        dsimp only [K_poly]; nlinarith [sq_nonneg (C_wu * (d : ℝ)), hCs_pos]
      have hgrow_S : (2 : ℝ) ^ ((3 / 4 : ℝ) * (S : ℝ)) ≤ K_poly * ((S + 1 : ℕ) : ℝ) ^ (18 : ℕ) :=
        calc (2 : ℝ) ^ ((3 / 4 : ℝ) * (S : ℝ))
            ≤ C_s * ((C_wu * (d : ℝ)) ^ (2 : ℕ) * ((S + 1 : ℕ) : ℝ) ^ (18 : ℕ)) :=
              hpow_tot.trans (mul_le_mul_of_nonneg_left hsq_wu hCs_pos.le)
          _ = (C_s * (C_wu * (d : ℝ)) ^ (2 : ℕ)) * ((S + 1 : ℕ) : ℝ) ^ (18 : ℕ) := by ring
          _ ≤ K_poly * ((S + 1 : ℕ) : ℝ) ^ (18 : ℕ) :=
              mul_le_mul_of_nonneg_right hK_ge (by positivity)
      have hlt1 := hS_lim S hS_big
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt1
      linarith [(div_lt_one (by positivity)).mp hlt1]
  refine ⟨hS_le, ?_⟩
  have hx_bd : (x 0 + 1 : ℝ) ≤ C_wu * (d : ℝ) * ((S_star + 1 : ℕ) : ℝ) ^ (9 : ℕ) :=
    hx_wu.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : S + 1 ≤ S_star + 1)) 9)
      (by positivity))
  have hc_bd : C_wu * (d : ℝ) * ((S_star + 1 : ℕ) : ℝ) ^ (9 : ℕ) ≤ (X_star : ℝ) := by
    dsimp [X_star]
    have hce := Nat.le_ceil (C_wu * (d : ℝ) * ((S_star + 1 : ℕ) : ℝ) ^ (9 : ℕ))
    push_cast at hce ⊢; linarith
  exact_mod_cast (by linarith : (x 0 : ℝ) ≤ (X_star : ℝ))

/-- **Principal `#639` Bundle (`0`-Axiom Pillar 1 + Conditional `#598` Pillar 2, Honest Scope).** -/
theorem zero_zero_free_all_pair_cycle_finiteness_and_superlog_core :
    (∃ C_wu : ℝ, 0 < C_wu ∧
      ∀ (d : ℕ) (L M : ℕ → ℕ) (x : ℕ → ℤ),
        1 ≤ d → (∀ j < d, 1 ≤ L j) → (∀ j < d, 1 ≤ M j) →
        x d = x 0 → (∀ j < d, x 0 ≤ x j) → 1 ≤ x 0 →
        (∀ j < d,
          (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + 1) =
            (3 : ℤ) ^ (L j + M j) * (x j + 1) +
              2 * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) →
        (x 0 + 1 : ℝ) ≤ C_wu * (d : ℝ) * ((pairExpS L M d + 1 : ℕ) : ℝ) ^ (9 : ℕ)) ∧
    (SchlickeweiSAdicSubspaceProp → ∀ (d : ℕ), 1 ≤ d →
      ∃ (S_star X_star : ℕ),
        ∀ (L M : ℕ → ℕ) (x : ℕ → ℤ) (q₀ : ℤ),
          (∀ j < d, 1 ≤ L j) → (∀ j < d, 1 ≤ M j) →
          (∀ j < d, (2 : ℤ) ^ L j ∣ (x j + 1)) →
          x d = x 0 → (∀ j < d, x 0 ≤ x j) →
          x 0 % 2 = 1 → 3 ≤ x 0 →
          x 0 + 1 = (2 : ℤ) ^ L 0 * q₀ → q₀ % 2 = 1 → 1 ≤ q₀ →
          (∀ j < d,
            (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + 1) =
              (3 : ℤ) ^ (L j + M j) * (x j + 1) +
                2 * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) →
          pairExpS L M d ≤ S_star ∧ x 0 ≤ (X_star : ℤ)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨zeroZeroFree_d_pair_cycle_wu_height_bound,
   fun hsch d hd => zeroZeroFree_d_pair_cycle_finiteness_of_schlickewei hsch d hd,
   ⟨false, rfl⟩⟩

end

end CollatzAnalytic.ZeroZeroFreeAllPairCycleAndSuperlogCore

/- APAF Bioinformatics | ZeroZeroFreeAllPairCycleAndSuperlogCore.lean | Approved | 2026-12-24 -/
