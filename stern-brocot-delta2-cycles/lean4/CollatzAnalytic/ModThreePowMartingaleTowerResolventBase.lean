/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoPowOrderModThreePowLTEBase
import CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase

/-!
# Universal `mod 3^k` Geometric Doubling Resolvent & Martingale Consistency (`Track 57A` Part 2)

Constructs the entire Perron right-eigenvector tower `v^(k) = towerEigVec k` (`∀ k ≥ 1`) via a
closed-form geometric doubling resolvent on `(ℤ / 3^k ℤ)^×`, without `Matrix.inv` or `decide`:

1. **`towerEigVec` & `towerEigVec_doubling_eq`:** Defines `v^(1) = (0, 7, 14) mod 3` and
   `v^(k+1)` inductively over `Finset.range (2 * 3^k)`, proving exact `mod 3^k` periodicity,
   vanishing on `3 ℤ`, and the defining resolvent equation
   `v^(k+1)(r) - (1 / 2) * v^(k+1)(2 * r) = towerRHS v^(k) k r`.
2. **`towerEigVec_step_bounds`, `towerEigVec_pos`, & `towerEigVec_sup_bound`:**
   6-block geometric contraction proving `0 < v^(k)(r)` on `3 ∤ r` and universal growth bounds
   `(5 / 21) * lo ≤ v^(k+1) ≤ (40 / 21) * hi` plus geometric sup growth `v^(k)(3^k - 1) > (3/2) v^(k-1)(3^(k-1)-1)`.
3. **`towerEigVec_martingale_fibre_avg` & `critOneTransferMat_towerEigVec_stationary`:**
   Algebraic `3`-adic martingale consistency across every top-trit fibre (`∀ k ≥ 1`) and exact
   all-`k` `s = 1` column-stochastic operator stationarity `M_{s=1}^{(k)} v^(k) = v^(k)` (`∀ k ≥ 2`).
-/

namespace CollatzAnalytic.ModThreePowMartingaleTowerResolventBase

open scoped BigOperators
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase

/-! ## 1. Closed-Form Geometric Doubling Resolvent Definition & Doubling Identity -/

/-- Base `k = 1` vector `v^(1)` on `mod 3`: `(0, 7, 14)`. -/
def towerBaseV1 (r : ℕ) : ℝ :=
  modThreeFibreAvg r

/-- Source term `RHS_k(v)(r) = (3 / 2) * v((2r - 1)/3 mod 3^k)` when `r % 9 ∈ {2, 8}`. -/
noncomputable def towerRHS (v : ℕ → ℝ) (k r : ℕ) : ℝ :=
  let rm := r % 3 ^ (k + 1)
  if rm % 3 = 2 ∧ ((2 * rm - 1) / 3) % 3 ≠ 0 then
    (3 / 2 : ℝ) * v (((2 * rm - 1) / 3) % 3 ^ k)
  else 0

/-- Closed-form Perron right-eigenvector tower `v^(k)` on `(ℤ / 3^k ℤ)^×` (`∀ k ≥ 1`). -/
noncomputable def towerEigVec : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, r => towerBaseV1 r
  | k + 2, r =>
      let P := 2 * 3 ^ (k + 1)
      ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) *
        ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t *
          towerRHS (towerEigVec (k + 1)) (k + 1) ((2 ^ t * r) % 3 ^ (k + 2))

/-- Maximum of `towerEigVec k` over `coprimeClasses k` (`k ≥ 1`). -/
noncomputable def towerSupMax (k : ℕ) : ℝ :=
  if h : 1 ≤ k then (coprimeClasses k).sup' (coprimeClasses_nonempty h) (towerEigVec k) else 0

lemma towerEigVec_succ_eq {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    towerEigVec (k + 1) r =
      let P := 2 * 3 ^ k
      ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) *
        ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t *
          towerRHS (towerEigVec k) k ((2 ^ t * r) % 3 ^ (k + 1)) := by
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  subst hm
  rfl

lemma towerRHS_mod_eq (v : ℕ → ℝ) (k r : ℕ) :
    towerRHS v k (r % 3 ^ (k + 1)) = towerRHS v k r := by
  simp only [towerRHS, Nat.mod_mod]

/-- Periodicity of `towerEigVec k` modulo `3^k` for every `k ≥ 1`. -/
theorem towerEigVec_mod_eq {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    towerEigVec k (r % 3 ^ k) = towerEigVec k r := by
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  subst hm
  clear hk
  cases m with
  | zero => simp [towerEigVec, towerBaseV1, modThreeFibreAvg]
  | succ n =>
      rw [towerEigVec_succ_eq (by omega : 1 ≤ n + 1), towerEigVec_succ_eq (by omega : 1 ≤ n + 1)]
      dsimp only
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Nat.mul_mod_mod]

/-- Vanishing on multiples of `3` for every level `k ≥ 1`. -/
theorem towerEigVec_zero_of_dvd_three {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : r % 3 = 0) :
    towerEigVec k r = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  subst hm
  clear hk
  cases m with
  | zero => simp [towerEigVec, towerBaseV1, modThreeFibreAvg, hr]
  | succ n =>
      rw [towerEigVec_succ_eq (by omega : 1 ≤ n + 1)]
      dsimp only
      have hzero : ∀ t ∈ Finset.range (2 * 3 ^ (n + 1)),
          (1 / 2 : ℝ) ^ t * towerRHS (towerEigVec (n + 1)) (n + 1) ((2 ^ t * r) % 3 ^ (n + 1 + 1)) = 0 := by
        intro t _
        have hrm3 : ((2 ^ t * r) % 3 ^ (n + 1 + 1)) % 3 = 0 := by
          rw [mod_three_of_mod_three_pow _ (n + 1 + 1) (by omega), Nat.mul_mod, hr, mul_zero, Nat.zero_mod]
        have hrhs : towerRHS (towerEigVec (n + 1)) (n + 1) ((2 ^ t * r) % 3 ^ (n + 1 + 1)) = 0 := by
          simp only [towerRHS, Nat.mod_mod, hrm3]
          simp
        rw [hrhs, mul_zero]
      rw [Finset.sum_eq_zero hzero, mul_zero]

/-- Clean mod-`9` / `(2r - 1)/3` simplification of `towerRHS` for any mod-`3^k`-periodic `v`. -/
lemma towerRHS_eq_of_mod_three {v : ℕ → ℝ} {k r : ℕ} (hk : 1 ≤ k)
    (hv_mod : ∀ x, v (x % 3 ^ k) = v x) :
    towerRHS v k r =
      if r % 9 = 2 ∨ r % 9 = 8 then (3 / 2 : ℝ) * v ((2 * r - 1) / 3) else 0 := by
  have h9_dvd : 9 ∣ 3 ^ (k + 1) := ⟨3 ^ (k - 1), by
    calc 3 ^ (k + 1) = 3 ^ (2 + (k - 1)) := by congr 1; omega
      _ = 9 * 3 ^ (k - 1) := by rw [pow_add]; norm_num⟩
  let rm := r % 3 ^ (k + 1)
  have hrm9 : rm % 9 = r % 9 := Nat.mod_mod_of_dvd r h9_dvd
  have hrm3 : rm % 3 = r % 3 := mod_three_of_mod_three_pow r (k + 1) (by omega)
  have hiff : (rm % 3 = 2 ∧ ((2 * rm - 1) / 3) % 3 ≠ 0) ↔ (r % 9 = 2 ∨ r % 9 = 8) := by
    have hr9_lt : rm % 9 < 9 := Nat.mod_lt rm (by decide)
    omega
  unfold towerRHS
  dsimp only
  change (if rm % 3 = 2 ∧ ((2 * rm - 1) / 3) % 3 ≠ 0 then
      (3 / 2 : ℝ) * v (((2 * rm - 1) / 3) % 3 ^ k) else 0) =
    if r % 9 = 2 ∨ r % 9 = 8 then (3 / 2 : ℝ) * v ((2 * r - 1) / 3) else 0
  by_cases hcond : r % 9 = 2 ∨ r % 9 = 8
  · have hleft : rm % 3 = 2 ∧ ((2 * rm - 1) / 3) % 3 ≠ 0 := hiff.mpr hcond
    rw [ite_eq_left_iff.mpr (fun h => absurd hleft h), ite_eq_left_iff.mpr (fun h => absurd hcond h)]
    have hm9 : rm % 9 = 2 ∨ rm % 9 = 8 := by rwa [hrm9]
    have hrm_ge2 : 2 ≤ rm := by omega
    obtain ⟨m, hm_eq⟩ : ∃ m, r = m * 3 ^ (k + 1) + rm := ⟨r / 3 ^ (k + 1), by
      dsimp [rm]; rw [mul_comm]; exact (Nat.div_add_mod r (3 ^ (k + 1))).symm⟩
    have h3_split : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
    have hsub : 2 * r - 1 = (2 * rm - 1) + 3 * (2 * m * 3 ^ k) := by
      have hprod : m * 3 ^ (k + 1) = m * (3 * 3 ^ k) := by rw [h3_split]
      have hmul : 2 * (m * (3 * 3 ^ k)) = 3 * (2 * m * 3 ^ k) := by ring
      omega
    have hdiv_r : (2 * r - 1) / 3 = (2 * rm - 1) / 3 + 2 * m * 3 ^ k := by
      rw [hsub, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
    have hmod_arg : ((2 * rm - 1) / 3) % 3 ^ k = ((2 * r - 1) / 3) % 3 ^ k := by
      rw [hdiv_r, Nat.add_mul_mod_self_right]
    rw [hmod_arg, hv_mod]
  · have hnleft : ¬ (rm % 3 = 2 ∧ ((2 * rm - 1) / 3) % 3 ≠ 0) := fun hc => hcond (hiff.mp hc)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnleft), ite_eq_right_iff.mpr (fun h => absurd h hcond)]

/-- **Exact One-Step Doubling Resolvent Identity (`Track 57A`):**
For every `k ≥ 1` and `r : ℕ`, `v^(k+1)(r) - (1 / 2) * v^(k+1)(2 * r) = towerRHS (v^(k)) k r`. -/
theorem towerEigVec_doubling_eq {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    towerEigVec (k + 1) r - (1 / 2 : ℝ) * towerEigVec (k + 1) (2 * r) =
      towerRHS (towerEigVec k) k r := by
  let P := 2 * 3 ^ k
  have hP_pos : 1 ≤ P := Nat.mul_pos (by decide) (pow_pos (by decide) k)
  let g : ℕ → ℝ := fun x => towerRHS (towerEigVec k) k (x % 3 ^ (k + 1))
  have hg_r : g r = towerRHS (towerEigVec k) k r := towerRHS_mod_eq _ k r
  have hg_period : g (2 ^ P * r) = g r := by
    dsimp [g]
    have hpow := two_pow_period_mod_three_pow (by omega : 1 ≤ k + 1)
    rw [Nat.add_sub_cancel] at hpow
    rw [Nat.mul_mod, show 2 ^ (2 * 3 ^ k) % 3 ^ (k + 1) = 1 from hpow, one_mul, Nat.mod_mod]
  have hsum_diff : (∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * g (2 ^ t * r)) -
      (1 / 2 : ℝ) * (∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * g (2 ^ t * (2 * r))) =
      (1 - (1 / 2 : ℝ) ^ P) * g r := by
    have hmul_eq : (1 / 2 : ℝ) * ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * g (2 ^ t * (2 * r)) =
        ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ (t + 1) * g (2 ^ (t + 1) * r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show 2 ^ t * (2 * r) = 2 ^ (t + 1) * r by rw [pow_succ']; ring, pow_succ']; ring
    rw [hmul_eq]
    have hPm : (P - 1) + 1 = P := Nat.sub_add_cancel hP_pos
    rw [← hPm, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [pow_zero, one_mul]
    rw [hPm, hg_period]
    ring
  have h2P_gt : (1 : ℝ) < (2 : ℝ) ^ P := by
    have h2 : (2 : ℕ) ≤ 2 ^ P := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hP_pos)
    exact_mod_cast (by omega : 1 < 2 ^ P)
  have h2P_ne : (2 : ℝ) ^ P ≠ 0 := by positivity
  have hden_ne : (2 : ℝ) ^ P - 1 ≠ 0 := by linarith only [h2P_gt]
  have hscale : ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) * (1 - (1 / 2 : ℝ) ^ P) = 1 := by
    rw [one_div_pow]; field_simp [h2P_ne, hden_ne]
  have hsub_eq : ∀ u v : ℝ, ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) * u -
      (1 / 2 : ℝ) * (((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) * v) =
      ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) * (u - (1 / 2 : ℝ) * v) := fun _ _ => by ring
  have hlhs : towerEigVec (k + 1) r = ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) *
      ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * g (2 ^ t * r) :=
    towerEigVec_succ_eq hk r
  have hrhs : towerEigVec (k + 1) (2 * r) = ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) *
      ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * g (2 ^ t * (2 * r)) :=
    towerEigVec_succ_eq hk (2 * r)
  rw [hlhs, hrhs, hsub_eq, hsum_diff, ← mul_assoc, hscale, one_mul]
  exact hg_r

/-- Uniqueness of solutions to `d(r) = (1 / 2) * d(2 * r)` on `(ℤ / 3^k ℤ)^×`. -/
theorem doubling_fixed_eq_zero {k : ℕ} (hk : 1 ≤ k) {d : ℕ → ℝ}
    (hmod : ∀ r, d (r % 3 ^ k) = d r) (hd : ∀ r, r % 3 ≠ 0 → d r = (1 / 2 : ℝ) * d (2 * r)) :
    ∀ r, r % 3 ≠ 0 → d r = 0 := by
  let P := 2 * 3 ^ (k - 1)
  have hP_pos : 1 ≤ P := Nat.mul_pos (by decide) (pow_pos (by decide) (k - 1))
  have hstep : ∀ t r : ℕ, r % 3 ≠ 0 → d r = (1 / 2 : ℝ) ^ t * d (2 ^ t * r) := by
    intro t
    induction t with
    | zero => intro r _; simp
    | succ s ih =>
        intro r hr
        rw [ih r hr, hd (2 ^ s * r) (by
          have hc : Nat.Coprime (2 ^ s) 3 := (by decide : Nat.Coprime 2 3).pow_left s
          have hnd : ¬ (3 ∣ 2 ^ s) := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp hc.symm
          rw [Nat.dvd_iff_mod_eq_zero] at hnd
          have h2s : (2 ^ s) % 3 = 1 ∨ (2 ^ s) % 3 = 2 := by
            have := Nat.mod_lt (2 ^ s) (by decide : 0 < 3); omega
          rw [Nat.mul_mod]; rcases h2s with h2 | h2 <;> simp [h2] <;> omega)]
        rw [show 2 * (2 ^ s * r) = 2 ^ (s + 1) * r by rw [pow_succ']; ring, pow_succ']; ring
  intro r hr
  have hP_eq := hstep P r hr
  have hmodP : (2 ^ P * r) % 3 ^ k = r % 3 ^ k := by
    rw [Nat.mul_mod, two_pow_period_mod_three_pow hk, one_mul, Nat.mod_mod]
  have hd_eq : d (2 ^ P * r) = d r := by rw [← hmod (2 ^ P * r), hmodP, hmod]
  rw [hd_eq] at hP_eq
  have hpow_lt : (1 / 2 : ℝ) ^ P < 1 :=
    pow_lt_one₀ (by positivity) (by norm_num : (1 : ℝ) / 2 < 1) (by omega)
  have hzero_mul : (1 - (1 / 2 : ℝ) ^ P) * d r = 0 := by linarith only [hP_eq]
  exact eq_zero_of_ne_zero_of_mul_left_eq_zero (by linarith only [hpow_lt]) hzero_mul

/-! ## 2. Exact `6`-Block Geometric Contraction, Positivity, & Sup Growth Bounds -/

private lemma block6_weight_bounds (r : ℕ) (hr3 : r % 3 ≠ 0) :
    (5 / 32 : ℝ) ≤ ∑ t ∈ Finset.range 6, (1 / 2 : ℝ) ^ t *
      (if (2 ^ t * r) % 9 = 2 ∨ (2 ^ t * r) % 9 = 8 then (1 : ℝ) else 0) ∧
    ∑ t ∈ Finset.range 6, (1 / 2 : ℝ) ^ t *
      (if (2 ^ t * r) % 9 = 2 ∨ (2 ^ t * r) % 9 = 8 then (1 : ℝ) else 0) ≤ (5 / 4 : ℝ) := by
  have hr6 : (Finset.range 6 : Finset ℕ) = {0, 1, 2, 3, 4, 5} := by decide
  rw [hr6]
  have hmod9 : ∀ t : ℕ, (2 ^ t * r) % 9 = (2 ^ t * (r % 9)) % 9 := fun t =>
    (Nat.mul_mod_mod (2 ^ t) r 9).symm
  simp only [hmod9]
  have hr9_cases : r % 9 = 1 ∨ r % 9 = 2 ∨ r % 9 = 4 ∨ r % 9 = 5 ∨ r % 9 = 7 ∨ r % 9 = 8 := by omega
  rcases hr9_cases with h | h | h | h | h | h <;>
    simp [h] <;> norm_num

private lemma sixBlock_geom_weight_bounds {k r : ℕ} (hk : 1 ≤ k) (hr3 : r % 3 ≠ 0) :
    let P := 2 * 3 ^ k
    (5 / 21 : ℝ) ≤ (3 / 2 : ℝ) * ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) *
      ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t *
        (if (2 ^ t * r) % 9 = 2 ∨ (2 ^ t * r) % 9 = 8 then (1 : ℝ) else 0) ∧
    (3 / 2 : ℝ) * ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) *
      ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t *
        (if (2 ^ t * r) % 9 = 2 ∨ (2 ^ t * r) % 9 = 8 then (1 : ℝ) else 0) ≤ (40 / 21 : ℝ) := by
  intro P
  let m := 3 ^ (k - 1)
  have hP_eq : P = 6 * m := by
    dsimp [P, m]
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk_eq, pow_succ']
    ring
  let ind : ℕ → ℝ := fun x => if x % 9 = 2 ∨ x % 9 = 8 then (1 : ℝ) else 0
  have hind_period : ∀ b u : ℕ, ind (2 ^ (6 * b + u) * r) = ind (2 ^ u * r) := by
    intro b u
    have h64 : (2 ^ 6) % 9 = 1 := by decide
    have hpow_mod : ((2 ^ 6) ^ b) % 9 = 1 := by rw [Nat.pow_mod, h64, one_pow]; decide
    have hmod_6b : (2 ^ (6 * b + u) * r) % 9 = (2 ^ u * r) % 9 := by
      rw [pow_add, pow_mul, mul_assoc]
      calc ((2 ^ 6) ^ b * (2 ^ u * r)) % 9
          = (((2 ^ 6) ^ b % 9) * (2 ^ u * r)) % 9 := (Nat.mod_mul_mod _ _ _).symm
        _ = (2 ^ u * r) % 9 := by rw [hpow_mod, one_mul]
    simp only [ind, hmod_6b]
  have hsum_factor : ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * ind (2 ^ t * r) =
      (∑ b ∈ Finset.range m, (1 / 64 : ℝ) ^ b) *
        (∑ u ∈ Finset.range 6, (1 / 2 : ℝ) ^ u * ind (2 ^ u * r)) := by
    have hsplit : ∑ p ∈ Finset.range m ×ˢ Finset.range 6,
        (1 / 2 : ℝ) ^ (6 * p.1 + p.2) * ind (2 ^ (6 * p.1 + p.2) * r) =
        ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * ind (2 ^ t * r) := by
      refine Finset.sum_bij (fun p _ => 6 * p.1 + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨b, u⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hb, hu⟩
        rw [Finset.mem_range] at hb hu ⊢; rw [hP_eq]; omega
      · rintro ⟨b₁, u₁⟩ hp₁ ⟨b₂, u₂⟩ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨_, hu₁⟩; rcases Finset.mem_product.mp hp₂ with ⟨_, hu₂⟩
        rw [Finset.mem_range] at hu₁ hu₂; exact Prod.ext (by omega) (by omega)
      · intro t ht
        rw [Finset.mem_range, hP_eq] at ht
        refine ⟨(t / 6, t % 6), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (Nat.mod_lt t (by decide))⟩, Nat.div_add_mod t 6⟩
    rw [← hsplit, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hind_period b u, pow_add, pow_mul]
    have h64 : (1 / 2 : ℝ) ^ 6 = 1 / 64 := by norm_num
    rw [h64]; ring
  have h2P_gt : (1 : ℝ) < (2 : ℝ) ^ P := by
    have hm1 : 1 ≤ P := Nat.mul_pos (by decide) (pow_pos (by decide) k)
    have h2 : (2 : ℕ) ≤ 2 ^ P := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hm1)
    exact_mod_cast (by omega : 1 < 2 ^ P)
  have h2P_ne : (2 : ℝ) ^ P ≠ 0 := by positivity
  have hden_ne : (2 : ℝ) ^ P - 1 ≠ 0 := by linarith only [h2P_gt]
  have hgeom := geom_sum_mul (1 / 64 : ℝ) m
  have h64_m : (1 / 64 : ℝ) ^ m = 1 / (2 : ℝ) ^ P := by
    rw [hP_eq, pow_mul, one_div_pow, show ((2 : ℝ) ^ 6) = 64 by norm_num]
  have hgeom_val : ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) * (∑ b ∈ Finset.range m, (1 / 64 : ℝ) ^ b) =
      (64 / 63 : ℝ) := by
    have hs : (∑ b ∈ Finset.range m, (1 / 64 : ℝ) ^ b) = (1 - 1 / (2 : ℝ) ^ P) * (64 / 63) := by
      rw [← h64_m]; linarith only [hgeom]
    rw [hs]
    field_simp [h2P_ne, hden_ne]
  have hscale : (3 / 2 : ℝ) * ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) *
      ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * ind (2 ^ t * r) =
      (32 / 21 : ℝ) * ∑ u ∈ Finset.range 6, (1 / 2 : ℝ) ^ u * ind (2 ^ u * r) := by
    rw [hsum_factor]
    calc (3 / 2 : ℝ) * ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) *
          ((∑ b ∈ Finset.range m, (1 / 64 : ℝ) ^ b) *
            (∑ u ∈ Finset.range 6, (1 / 2 : ℝ) ^ u * ind (2 ^ u * r)))
        = (3 / 2 : ℝ) * (((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) * (∑ b ∈ Finset.range m, (1 / 64 : ℝ) ^ b)) *
            (∑ u ∈ Finset.range 6, (1 / 2 : ℝ) ^ u * ind (2 ^ u * r)) := by ring
      _ = (3 / 2 : ℝ) * (64 / 63 : ℝ) * (∑ u ∈ Finset.range 6, (1 / 2 : ℝ) ^ u * ind (2 ^ u * r)) := by
            rw [hgeom_val]
      _ = (32 / 21 : ℝ) * ∑ u ∈ Finset.range 6, (1 / 2 : ℝ) ^ u * ind (2 ^ u * r) := by norm_num
  have hblk := block6_weight_bounds r hr3
  change (5 / 21 : ℝ) ≤ (3 / 2 : ℝ) * ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) *
      ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * ind (2 ^ t * r) ∧
    (3 / 2 : ℝ) * ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) *
      ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * ind (2 ^ t * r) ≤ (40 / 21 : ℝ)
  rw [hscale]
  constructor <;> linarith only [hblk.1, hblk.2]

/-- Two-sided level-to-level step envelope: `(5 / 21) * lo ≤ v^(k+1)(r) ≤ (40 / 21) * hi`. -/
theorem towerEigVec_step_bounds {k : ℕ} (hk : 1 ≤ k) {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hb : ∀ x : ℕ, x % 3 ≠ 0 → lo ≤ towerEigVec k x ∧ towerEigVec k x ≤ hi) :
    ∀ r : ℕ, r % 3 ≠ 0 → (5 / 21 : ℝ) * lo ≤ towerEigVec (k + 1) r ∧ towerEigVec (k + 1) r ≤ (40 / 21 : ℝ) * hi := by
  intro r hr3
  let P := 2 * 3 ^ k
  have h2P_gt : (1 : ℝ) < (2 : ℝ) ^ P := by
    have hm1 : 1 ≤ P := Nat.mul_pos (by decide) (pow_pos (by decide) k)
    exact_mod_cast (by have := Nat.pow_le_pow_right (by decide : 0 < 2) hm1; omega : 1 < 2 ^ P)
  have hc_nn : 0 ≤ (3 / 2 : ℝ) * ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) := by
    have : 0 < (2 : ℝ) ^ P - 1 := by linarith only [h2P_gt]
    positivity
  let ind : ℕ → ℝ := fun x => if x % 9 = 2 ∨ x % 9 = 8 then (1 : ℝ) else 0
  have hrhs_bounds : ∀ t : ℕ,
      (3 / 2 : ℝ) * lo * ind (2 ^ t * r) ≤ towerRHS (towerEigVec k) k ((2 ^ t * r) % 3 ^ (k + 1)) ∧
      towerRHS (towerEigVec k) k ((2 ^ t * r) % 3 ^ (k + 1)) ≤ (3 / 2 : ℝ) * hi * ind (2 ^ t * r) := by
    intro t
    rw [towerRHS_mod_eq, towerRHS_eq_of_mod_three hk (towerEigVec_mod_eq hk)]
    dsimp [ind]
    split_ifs with h28
    · have hc3 : ((2 * (2 ^ t * r) - 1) / 3) % 3 ≠ 0 := by
        have hpos_x : 2 ≤ 2 ^ t * r := by
          have : (2 ^ t * r) % 9 < 9 := Nat.mod_lt _ (by decide)
          omega
        omega
      have hbc := hb ((2 * (2 ^ t * r) - 1) / 3) hc3
      constructor <;> nlinarith only [hbc.1, hbc.2]
    · simp
  have hsum_lo : lo * ((3 / 2 : ℝ) * ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) *
      ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * ind (2 ^ t * r)) ≤ towerEigVec (k + 1) r := by
    rw [towerEigVec_succ_eq hk r]
    dsimp only
    have hs : ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * ((3 / 2 : ℝ) * lo * ind (2 ^ t * r)) ≤
        ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * towerRHS (towerEigVec k) k ((2 ^ t * r) % 3 ^ (k + 1)) :=
      Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (hrhs_bounds t).1 (by positivity : 0 ≤ (1 / 2 : ℝ) ^ t)
    have hmul := mul_le_mul_of_nonneg_left hs (by
      have : 0 < (2 : ℝ) ^ P - 1 := by linarith only [h2P_gt]
      positivity : 0 ≤ (2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1))
    have hfactor : lo * ((3 / 2 : ℝ) * ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) *
        ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * ind (2 ^ t * r)) =
        ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) *
          ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * ((3 / 2 : ℝ) * lo * ind (2 ^ t * r)) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_; ring
    linarith only [hmul, hfactor]
  have hsum_hi : towerEigVec (k + 1) r ≤ hi * ((3 / 2 : ℝ) * ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) *
      ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * ind (2 ^ t * r)) := by
    rw [towerEigVec_succ_eq hk r]
    dsimp only
    have hs : ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * towerRHS (towerEigVec k) k ((2 ^ t * r) % 3 ^ (k + 1)) ≤
        ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * ((3 / 2 : ℝ) * hi * ind (2 ^ t * r)) :=
      Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (hrhs_bounds t).2 (by positivity : 0 ≤ (1 / 2 : ℝ) ^ t)
    have hmul := mul_le_mul_of_nonneg_left hs (by
      have : 0 < (2 : ℝ) ^ P - 1 := by linarith only [h2P_gt]
      positivity : 0 ≤ (2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1))
    have hfactor : hi * ((3 / 2 : ℝ) * ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) *
        ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * ind (2 ^ t * r)) =
        ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) *
          ∑ t ∈ Finset.range P, (1 / 2 : ℝ) ^ t * ((3 / 2 : ℝ) * hi * ind (2 ^ t * r)) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_; ring
    linarith only [hmul, hfactor]
  have hw := sixBlock_geom_weight_bounds hk hr3
  dsimp only at hw
  have hhi_nn : 0 ≤ hi := le_trans hlo ((hb 1 (by decide)).1.trans (hb 1 (by decide)).2)
  exact ⟨calc (5 / 21 : ℝ) * lo = lo * (5 / 21 : ℝ) := mul_comm _ _
      _ ≤ towerEigVec (k + 1) r := (mul_le_mul_of_nonneg_left hw.1 hlo).trans hsum_lo,
    calc towerEigVec (k + 1) r
      _ ≤ hi * (40 / 21 : ℝ) := hsum_hi.trans (mul_le_mul_of_nonneg_left hw.2 hhi_nn)
      _ = (40 / 21 : ℝ) * hi := mul_comm _ _⟩

/-- Explicit global two-sided bounds `7 * (5 / 21)^(k - 1) ≤ v^(k)(r) ≤ 14 * (40 / 21)^(k - 1)`. -/
theorem towerEigVec_pos {k : ℕ} (hk : 1 ≤ k) :
    ∀ {r : ℕ}, r % 3 ≠ 0 →
      7 * (5 / 21 : ℝ) ^ (k - 1) ≤ towerEigVec k r ∧
      towerEigVec k r ≤ 14 * (40 / 21 : ℝ) ^ (k - 1) ∧
      0 < towerEigVec k r := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m with
  | zero =>
      intro r hr3
      have h12 : r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases h12 with h | h <;> simp only [towerEigVec, towerBaseV1, modThreeFibreAvg, h, Nat.add_sub_cancel, pow_zero, mul_one] <;> norm_num
  | succ n ih =>
      intro r hr3
      have hstep := towerEigVec_step_bounds (by omega : 1 ≤ n + 1) (by positivity : (0 : ℝ) ≤ 7 * (5 / 21 : ℝ) ^ n)
        (fun x hx => ⟨by simpa using (ih hx).1, by simpa using (ih hx).2.1⟩) r hr3
      have hlo : 7 * (5 / 21 : ℝ) ^ (n + 1) ≤ towerEigVec (n + 2) r := by
        rw [pow_succ']; linarith only [hstep.1]
      have hhi : towerEigVec (n + 2) r ≤ 14 * (40 / 21 : ℝ) ^ (n + 1) := by
        rw [pow_succ']; linarith only [hstep.2]
      have hpos : 0 < towerEigVec (n + 2) r := lt_of_lt_of_le (by positivity) hlo
      exact ⟨hlo, hhi, hpos⟩

lemma towerEigVec_le_supMax {k r : ℕ} (hk : 1 ≤ k) :
    towerEigVec k r ≤ towerSupMax k := by
  unfold towerSupMax
  simp only [hk, ↓reduceDIte]
  by_cases hr3 : r % 3 = 0
  · rw [towerEigVec_zero_of_dvd_three hk hr3]
    have hmem : (1 : ℕ) ∈ coprimeClasses k := by
      rw [mem_coprimeClasses_iff]; exact ⟨Nat.one_lt_pow (by omega) (by decide), by decide⟩
    exact le_trans (le_of_lt (towerEigVec_pos hk (by decide : 1 % 3 ≠ 0)).2.2)
      (Finset.le_sup' (towerEigVec k) hmem)
  · rw [← towerEigVec_mod_eq hk r]
    refine Finset.le_sup' (towerEigVec k) ?_
    rw [mem_coprimeClasses_iff]
    exact ⟨Nat.mod_lt r (pow_pos (by decide) k), by rwa [mod_three_of_mod_three_pow r k hk]⟩

theorem towerSupMax_pos {k : ℕ} (hk : 1 ≤ k) : 0 < towerSupMax k :=
  lt_of_lt_of_le (towerEigVec_pos hk (by decide : 1 % 3 ≠ 0)).2.2 (towerEigVec_le_supMax hk)

/-- Universal sup contraction bound `v_max^(k + 1) ≤ (40 / 21) * v_max^(k)` (`∀ k ≥ 1`). -/
theorem towerEigVec_sup_bound {k : ℕ} (hk : 1 ≤ k) :
    towerSupMax (k + 1) ≤ (40 / 21 : ℝ) * towerSupMax k := by
  have hstep := towerEigVec_step_bounds hk (le_refl (0 : ℝ))
    (fun x hx => ⟨le_of_lt (towerEigVec_pos hk hx).2.2, towerEigVec_le_supMax hk⟩)
  unfold towerSupMax
  simp only [show 1 ≤ k + 1 by omega, hk, ↓reduceDIte]
  refine Finset.sup'_le _ _ fun r hr => ?_
  have hr_bd := (hstep r (mem_coprimeClasses_iff.mp hr).2).2
  simpa [towerSupMax, hk] using hr_bd

/-- Geometric growth along the `3^k - 1 ≡ 8 (mod 9)` corner (`DE-0136` exponential sup growth). -/
theorem towerEigVec_geom_lower_at_minus_one {k : ℕ} (hk : 2 ≤ k) :
    (3 / 2 : ℝ) * towerEigVec (k - 1) (3 ^ (k - 1) - 1) < towerEigVec k (3 ^ k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega]
  have hd := towerEigVec_doubling_eq (by omega : 1 ≤ m + 1) (3 ^ (m + 2) - 1)
  have h9_dvd : 9 ∣ 3 ^ (m + 2) := ⟨3 ^ m, by rw [show m + 2 = 2 + m by omega, pow_add]; norm_num⟩
  have hr_ge9 : 9 ≤ 3 ^ (m + 2) := Nat.le_of_dvd (pow_pos (by decide : 0 < 3) (m + 2)) h9_dvd
  have hr_mod9 : (3 ^ (m + 2) - 1) % 9 = 8 := by obtain ⟨t, ht⟩ := h9_dvd; rw [ht]; omega
  rw [towerRHS_eq_of_mod_three (by omega : 1 ≤ m + 1) (towerEigVec_mod_eq (by omega : 1 ≤ m + 1))] at hd
  have hif : ((3 ^ (m + 2) - 1) % 9 = 2 ∨ (3 ^ (m + 2) - 1) % 9 = 8) := Or.inr hr_mod9
  simp only [hif, ↓reduceIte] at hd
  have hm1_ge1 : 1 ≤ 3 ^ (m + 1) := pow_pos (by decide : 0 < 3) (m + 1)
  have hchild_eq : (2 * (3 ^ (m + 2) - 1) - 1) / 3 = 3 ^ (m + 1) + (3 ^ (m + 1) - 1) := by
    have hmul3 : 2 * (3 ^ (m + 2) - 1) - 1 = 3 * (3 ^ (m + 1) + (3 ^ (m + 1) - 1)) := by
      rw [pow_succ']; omega
    rw [hmul3, Nat.mul_div_right _ (by decide)]
  have hv_child : towerEigVec (m + 1) ((2 * (3 ^ (m + 2) - 1) - 1) / 3) = towerEigVec (m + 1) (3 ^ (m + 1) - 1) := by
    rw [← towerEigVec_mod_eq (by omega : 1 ≤ m + 1), hchild_eq, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : 3 ^ (m + 1) - 1 < 3 ^ (m + 1))]
  have h2r_pos : 0 < (1 / 2 : ℝ) * towerEigVec (m + 2) (2 * (3 ^ (m + 2) - 1)) :=
    mul_pos (by norm_num) (towerEigVec_pos (by omega : 1 ≤ m + 2) (by omega)).2.2
  rw [hv_child] at hd
  linarith only [hd, h2r_pos]

/-! ## 3. Algebraic `3`-Adic Martingale Consistency & All-`k` Operator Stationarity -/

private lemma fibre3_shift_sum {k : ℕ} (_hk : 1 ≤ k) (f : ℕ → ℝ)
    (hf : ∀ x, f (x % 3 ^ (k + 1)) = f x) (r₀ : ℕ) :
    f r₀ + f (r₀ + 3 ^ k) + f (r₀ + 2 * 3 ^ k) =
      f (r₀ % 3 ^ k) + f (r₀ % 3 ^ k + 3 ^ k) + f (r₀ % 3 ^ k + 2 * 3 ^ k) := by
  have hpow_pos : 0 < 3 ^ k := pow_pos (by decide) k
  have hpow_succ : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
  let q := r₀ / 3 ^ k
  let r' := r₀ % 3 ^ k
  have hr_eq : r₀ = r' + q * 3 ^ k := by
    dsimp [r', q]; rw [add_comm, mul_comm]; exact (Nat.div_add_mod r₀ (3 ^ k)).symm
  have hj_mod : ∀ j : ℕ, (r₀ + j * 3 ^ k) % 3 ^ (k + 1) = r' + ((q + j) % 3) * 3 ^ k := by
    intro j
    have hdiv_mod := Nat.div_add_mod (q + j) 3
    have hex : r' + q * 3 ^ k + j * 3 ^ k =
        r' + ((q + j) % 3) * 3 ^ k + ((q + j) / 3) * 3 ^ (k + 1) := by
      calc r' + q * 3 ^ k + j * 3 ^ k
          = r' + (3 * ((q + j) / 3) + (q + j) % 3) * 3 ^ k := by rw [hdiv_mod]; ring
        _ = r' + ((q + j) % 3) * 3 ^ k + ((q + j) / 3) * 3 ^ (k + 1) := by rw [hpow_succ]; ring
    have hlt_rhs : r' + ((q + j) % 3) * 3 ^ k < 3 ^ (k + 1) := by
      rw [hpow_succ]
      have hr'_lt : r' < 3 ^ k := Nat.mod_lt r₀ hpow_pos
      have hm_lt : (q + j) % 3 < 3 := Nat.mod_lt _ (by decide)
      nlinarith only [hr'_lt, hm_lt]
    rw [hr_eq, hex, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_rhs]
  have h0 := hj_mod 0; simp only [zero_mul, add_zero] at h0
  have h1 := hj_mod 1; simp only [one_mul] at h1
  rw [← hf r₀, ← hf (r₀ + 3 ^ k), ← hf (r₀ + 2 * 3 ^ k), h0, h1, hj_mod 2]
  have hq3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hq3 with h | h | h <;> simp [Nat.add_mod, h] <;> ring

private lemma fibre3_double_sum {k : ℕ} (_hk : 1 ≤ k) (f : ℕ → ℝ)
    (hf : ∀ x, f (x % 3 ^ (k + 1)) = f x) (r₀ : ℕ) :
    f (2 * r₀) + f (2 * (r₀ + 3 ^ k)) + f (2 * (r₀ + 2 * 3 ^ k)) =
      f (2 * r₀) + f (2 * r₀ + 3 ^ k) + f (2 * r₀ + 2 * 3 ^ k) := by
  have hpow_succ : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
  have h2_mod : (2 * (r₀ + 3 ^ k)) % 3 ^ (k + 1) = (2 * r₀ + 2 * 3 ^ k) % 3 ^ (k + 1) := by
    rw [show 2 * (r₀ + 3 ^ k) = 2 * r₀ + 2 * 3 ^ k by ring]
  have h4_mod : (2 * (r₀ + 2 * 3 ^ k)) % 3 ^ (k + 1) = (2 * r₀ + 3 ^ k) % 3 ^ (k + 1) := by
    rw [show 2 * (r₀ + 2 * 3 ^ k) = (2 * r₀ + 3 ^ k) + 1 * 3 ^ (k + 1) by rw [hpow_succ]; ring,
      Nat.add_mul_mod_self_right]
  rw [← hf (2 * (r₀ + 3 ^ k)), ← hf (2 * (r₀ + 2 * 3 ^ k)), h2_mod, h4_mod, hf, hf]
  ring

/-- **All-`k` Algebraic `3`-Adic Martingale Consistency (`Track 57A`):**
For every `k ≥ 1` and every `r₀` with `3 ∤ r₀`, the top-trit fibre average of `v^(k + 1)` equals
`v^(k)(r₀)`: `(1 / 3) * (v^(k+1)(r₀) + v^(k+1)(r₀ + 3^k) + v^(k+1)(r₀ + 2 * 3^k)) = v^(k)(r₀)`. -/
theorem towerEigVec_martingale_fibre_avg :
    ∀ k : ℕ, 1 ≤ k → ∀ r₀ : ℕ, r₀ % 3 ≠ 0 →
      (1 / 3 : ℝ) * (towerEigVec (k + 1) r₀ + towerEigVec (k + 1) (r₀ + 3 ^ k) +
        towerEigVec (k + 1) (r₀ + 2 * 3 ^ k)) = towerEigVec k r₀ := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m with
  | zero =>
      intro r₀ hr0
      let d : ℕ → ℝ := fun r =>
        (1 / 3 : ℝ) * (towerEigVec 2 r + towerEigVec 2 (r + 3 ^ 1) + towerEigVec 2 (r + 2 * 3 ^ 1)) -
          towerEigVec 1 r
      have hd_mod : ∀ r, d (r % 3 ^ 1) = d r := fun r => by
        have hf := fibre3_shift_sum (by decide : 1 ≤ 1) (towerEigVec 2) (towerEigVec_mod_eq (by decide : 1 ≤ 2)) r
        simp only [pow_one, show (2 * 3 : ℕ) = 6 by decide] at hf
        dsimp [d]
        rw [show r % 3 = r % 3 ^ 1 by simp, towerEigVec_mod_eq (by decide : 1 ≤ 1),
          show r % 3 ^ 1 = r % 3 by simp, hf]
      have hd_eq : ∀ r, r % 3 ≠ 0 → d r = (1 / 2 : ℝ) * d (2 * r) := by
        intro r hr
        have hf0 := towerEigVec_doubling_eq (by decide : 1 ≤ 1) r
        have hf1 := towerEigVec_doubling_eq (by decide : 1 ≤ 1) (r + 3 ^ 1)
        have hf2 := towerEigVec_doubling_eq (by decide : 1 ≤ 1) (r + 2 * 3 ^ 1)
        have hdbl := fibre3_double_sum (by decide : 1 ≤ 1) (towerEigVec 2) (towerEigVec_mod_eq (by decide : 1 ≤ 2)) r
        simp only [pow_one, show (2 * 3 : ℕ) = 6 by decide] at hf1 hf2 hdbl
        have hsum_dbl : d r - (1 / 2 : ℝ) * d (2 * r) =
            (1 / 3 : ℝ) * (towerRHS (towerEigVec 1) 1 r + towerRHS (towerEigVec 1) 1 (r + 3) +
              towerRHS (towerEigVec 1) 1 (r + 6)) -
              (towerEigVec 1 r - (1 / 2 : ℝ) * towerEigVec 1 (2 * r)) := by
          dsimp [d]
          linarith only [hf0, hf1, hf2, hdbl]
        have hr_diff : d r - (1 / 2 : ℝ) * d (2 * r) = 0 := by
          rw [hsum_dbl]
          rw [towerRHS_eq_of_mod_three (by decide : 1 ≤ 1) (towerEigVec_mod_eq (by decide : 1 ≤ 1)),
            towerRHS_eq_of_mod_three (by decide : 1 ≤ 1) (towerEigVec_mod_eq (by decide : 1 ≤ 1)),
            towerRHS_eq_of_mod_three (by decide : 1 ≤ 1) (towerEigVec_mod_eq (by decide : 1 ≤ 1))]
          have hr9 : r % 9 = 1 ∨ r % 9 = 2 ∨ r % 9 = 4 ∨ r % 9 = 5 ∨ r % 9 = 7 ∨ r % 9 = 8 := by omega
          rcases hr9 with h | h | h | h | h | h
          · simp [towerEigVec, towerBaseV1, modThreeFibreAvg, h, show (r + 3) % 9 = 4 by omega,
              show (r + 6) % 9 = 7 by omega, show r % 3 = 1 by omega, show (2 * r) % 3 = 2 by omega]; norm_num
          · simp [towerEigVec, towerBaseV1, modThreeFibreAvg, h, show ((2 * r - 1) / 3) % 3 = 1 by omega,
              show ((2 * (r + 6) - 1) / 3) % 3 = 2 by omega, show (r + 3) % 9 = 5 by omega,
              show (r + 6) % 9 = 8 by omega, show r % 3 = 2 by omega, show (2 * r) % 3 = 1 by omega]; norm_num
          · simp [towerEigVec, towerBaseV1, modThreeFibreAvg, h, show (r + 3) % 9 = 7 by omega,
              show (r + 6) % 9 = 1 by omega, show r % 3 = 1 by omega, show (2 * r) % 3 = 2 by omega]; norm_num
          · simp [towerEigVec, towerBaseV1, modThreeFibreAvg, h, show ((2 * (r + 3) - 1) / 3) % 3 = 2 by omega,
              show ((2 * (r + 6) - 1) / 3) % 3 = 1 by omega, show (r + 3) % 9 = 8 by omega,
              show (r + 6) % 9 = 2 by omega, show r % 3 = 2 by omega, show (2 * r) % 3 = 1 by omega]; norm_num
          · simp [towerEigVec, towerBaseV1, modThreeFibreAvg, h, show (r + 3) % 9 = 1 by omega,
              show (r + 6) % 9 = 4 by omega, show r % 3 = 1 by omega, show (2 * r) % 3 = 2 by omega]; norm_num
          · simp [towerEigVec, towerBaseV1, modThreeFibreAvg, h, show ((2 * r - 1) / 3) % 3 = 2 by omega,
              show ((2 * (r + 3) - 1) / 3) % 3 = 1 by omega, show (r + 3) % 9 = 2 by omega,
              show (r + 6) % 9 = 5 by omega, show r % 3 = 2 by omega, show (2 * r) % 3 = 1 by omega]; norm_num
        linarith only [hr_diff]
      have hd0 := doubling_fixed_eq_zero (by decide : 1 ≤ 1) hd_mod hd_eq r₀ hr0
      dsimp [d] at hd0
      linarith only [hd0]
  | succ n ih =>
      intro r₀ hr0
      let k := n + 2
      let d : ℕ → ℝ := fun r =>
        (1 / 3 : ℝ) * (towerEigVec (k + 1) r + towerEigVec (k + 1) (r + 3 ^ k) +
          towerEigVec (k + 1) (r + 2 * 3 ^ k)) - towerEigVec k r
      have hd_mod : ∀ r, d (r % 3 ^ k) = d r := fun r => by
        have hf := fibre3_shift_sum (by omega : 1 ≤ k) (towerEigVec (k + 1)) (towerEigVec_mod_eq (by omega : 1 ≤ k + 1)) r
        dsimp [d]
        rw [towerEigVec_mod_eq (by omega : 1 ≤ k), hf]
      have hd_eq : ∀ r, r % 3 ≠ 0 → d r = (1 / 2 : ℝ) * d (2 * r) := by
        intro r hr
        have hf0 := towerEigVec_doubling_eq (by omega : 1 ≤ k) r
        have hf1 := towerEigVec_doubling_eq (by omega : 1 ≤ k) (r + 3 ^ k)
        have hf2 := towerEigVec_doubling_eq (by omega : 1 ≤ k) (r + 2 * 3 ^ k)
        have hvk := towerEigVec_doubling_eq (by omega : 1 ≤ n + 1) r
        have hdbl := fibre3_double_sum (by omega : 1 ≤ k) (towerEigVec (k + 1)) (towerEigVec_mod_eq (by omega : 1 ≤ k + 1)) r
        have hsum_dbl : d r - (1 / 2 : ℝ) * d (2 * r) =
            (1 / 3 : ℝ) * (towerRHS (towerEigVec k) k r + towerRHS (towerEigVec k) k (r + 3 ^ k) +
              towerRHS (towerEigVec k) k (r + 2 * 3 ^ k)) - towerRHS (towerEigVec (n + 1)) (n + 1) r := by
          dsimp [d]
          rw [← hdbl]
          linarith only [hf0, hf1, hf2, hvk]
        have hr_diff : d r - (1 / 2 : ℝ) * d (2 * r) = 0 := by
          rw [hsum_dbl]
          rw [towerRHS_eq_of_mod_three (by omega : 1 ≤ k) (towerEigVec_mod_eq (by omega : 1 ≤ k)),
            towerRHS_eq_of_mod_three (by omega : 1 ≤ k) (towerEigVec_mod_eq (by omega : 1 ≤ k)),
            towerRHS_eq_of_mod_three (by omega : 1 ≤ k) (towerEigVec_mod_eq (by omega : 1 ≤ k)),
            towerRHS_eq_of_mod_three (by omega : 1 ≤ n + 1) (towerEigVec_mod_eq (by omega : 1 ≤ n + 1))]
          have h9_dvd : 9 ∣ 3 ^ k := ⟨3 ^ n, by rw [show k = 2 + n by omega, pow_add]; norm_num⟩
          have hm1 : (r + 3 ^ k) % 9 = r % 9 := by
            obtain ⟨t, ht⟩ := h9_dvd; rw [ht]; omega
          have hm2 : (r + 2 * 3 ^ k) % 9 = r % 9 := by
            obtain ⟨t, ht⟩ := h9_dvd; rw [ht]; omega
          by_cases h28 : r % 9 = 2 ∨ r % 9 = 8
          · have h28_1 : (r + 3 ^ k) % 9 = 2 ∨ (r + 3 ^ k) % 9 = 8 := by rwa [hm1]
            have h28_2 : (r + 2 * 3 ^ k) % 9 = 2 ∨ (r + 2 * 3 ^ k) % 9 = 8 := by rwa [hm2]
            simp only [h28, h28_1, h28_2, ↓reduceIte]
            have h3_split : 3 ^ k = 3 * 3 ^ (n + 1) := by rw [show k = (n + 1) + 1 by omega, pow_succ']
            let c₀ := (2 * r - 1) / 3
            have hc0_3 : c₀ % 3 ≠ 0 := by dsimp [c₀]; rcases h28 with h | h <;> omega
            have hc1_eq : (2 * (r + 3 ^ k) - 1) / 3 = c₀ + 2 * 3 ^ (n + 1) := by
              dsimp [c₀]
              have hr2 : r % 3 = 2 := by omega
              have hdiv : 2 * (r + 3 ^ k) - 1 = 3 * (c₀ + 2 * 3 ^ (n + 1)) := by
                rw [h3_split]; omega
              rw [hdiv, Nat.mul_div_right _ (by decide)]
            have hc2_eq : (2 * (r + 2 * 3 ^ k) - 1) / 3 = c₀ + 4 * 3 ^ (n + 1) := by
              dsimp [c₀]
              have hr2 : r % 3 = 2 := by omega
              have hdiv : 2 * (r + 2 * 3 ^ k) - 1 = 3 * (c₀ + 4 * 3 ^ (n + 1)) := by
                rw [h3_split]; omega
              rw [hdiv, Nat.mul_div_right _ (by decide)]
            have hc2_mod : (c₀ + 4 * 3 ^ (n + 1)) % 3 ^ k = (c₀ + 3 ^ (n + 1)) % 3 ^ k := by
              rw [show c₀ + 4 * 3 ^ (n + 1) = (c₀ + 3 ^ (n + 1)) + 1 * 3 ^ k by rw [h3_split]; ring,
                Nat.add_mul_mod_self_right]
            have hv2 : towerEigVec k (c₀ + 4 * 3 ^ (n + 1)) = towerEigVec k (c₀ + 3 ^ (n + 1)) := by
              rw [← towerEigVec_mod_eq (by omega : 1 ≤ k) (c₀ + 4 * 3 ^ (n + 1)), hc2_mod,
                towerEigVec_mod_eq (by omega : 1 ≤ k)]
            rw [hc1_eq, hc2_eq, hv2]
            have hih := ih c₀ hc0_3
            have hsh := fibre3_shift_sum (by omega : 1 ≤ n + 1) (towerEigVec k) (towerEigVec_mod_eq (by omega : 1 ≤ k)) c₀
            have hr_c0 : towerEigVec (n + 1) ((2 * r - 1) / 3) = towerEigVec (n + 1) c₀ := rfl
            linarith only [hih, hsh, hr_c0]
          · have h28_1 : ¬ ((r + 3 ^ k) % 9 = 2 ∨ (r + 3 ^ k) % 9 = 8) := by rwa [hm1]
            have h28_2 : ¬ ((r + 2 * 3 ^ k) % 9 = 2 ∨ (r + 2 * 3 ^ k) % 9 = 8) := by rwa [hm2]
            simp [h28, h28_1, h28_2]
        linarith only [hr_diff]
      have hd0 := doubling_fixed_eq_zero (by omega : 1 ≤ k) hd_mod hd_eq r₀ hr0
      dsimp [d] at hd0
      linarith only [hd0]

private lemma critOne_even_row_sum {k r : ℕ} (hk : 2 ≤ k) (hr : r ∈ coprimeClasses k) (f : ℕ → ℝ) :
    ∑ c ∈ coprimeClasses k, critOneEvenTerm k r c * f c = (1 / 2 : ℝ) * f ((2 * r) % 3 ^ k) := by
  have hmem : (2 * r) % 3 ^ k ∈ coprimeClasses k := by
    have hm := mul2Mod_mem_coprimeClasses (by omega : 1 ≤ k) hr
    simpa [mul2Mod] using hm
  rw [Finset.sum_eq_single ((2 * r) % 3 ^ k)]
  · simp [critOneEvenTerm]
  · intro c _ hne; simp [critOneEvenTerm, hne.symm]
  · intro habs; exact False.elim (habs hmem)

private lemma critOne_odd_row_sum {k r : ℕ} (hk : 2 ≤ k) (hr : r ∈ coprimeClasses k) :
    ∑ c ∈ coprimeClasses k, critOneOddTerm k r c * towerEigVec k c =
      towerRHS (towerEigVec (k - 1)) (k - 1) r := by
  have hr_mem := mem_coprimeClasses_iff.mp hr
  have hr_lt : r < 3 ^ k := hr_mem.1
  have h3_split : 3 ^ k = 3 * 3 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have h9_dvd : 9 ∣ 3 ^ k := ⟨3 ^ (k - 2), by rw [show k = 2 + (k - 2) by omega, pow_add]; norm_num⟩
  by_cases hcond : r % 3 = 2 ∧ ((2 * r - 1) / 3) % 3 ≠ 0
  · have hmod_rhs : towerRHS (towerEigVec (k - 1)) (k - 1) r =
        (3 / 2 : ℝ) * towerEigVec (k - 1) ((2 * r - 1) / 3) := by
      rw [towerRHS_eq_of_mod_three (by omega : 1 ≤ k - 1) (towerEigVec_mod_eq (by omega : 1 ≤ k - 1))]
      simp [show r % 9 = 2 ∨ r % 9 = 8 by omega]
    rw [hmod_rhs]
    let c₀ := ((2 * r - 1) / 3) % 3 ^ (k - 1)
    have hc0_mem : c₀ ∈ coprimeClasses (k - 1) := mem_coprimeClasses_iff.mpr
      ⟨Nat.mod_lt _ (pow_pos (by decide) (k - 1)), by rw [mod_three_of_mod_three_pow _ (k - 1) (by omega)]; exact hcond.2⟩
    have hc0_lt : c₀ < 3 ^ (k - 1) := (mem_coprimeClasses_iff.mp hc0_mem).1
    have hc0_3 : c₀ % 3 ≠ 0 := (mem_coprimeClasses_iff.mp hc0_mem).2
    have hpow_pos : 0 < 3 ^ (k - 1) := pow_pos (by decide) (k - 1)
    have h3d : 3 ∣ 3 ^ (k - 1) := ⟨3 ^ (k - 2), by rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']⟩
    have hfilt : (coprimeClasses k).filter (fun c => c % 3 ^ (k - 1) = c₀) =
        {c₀, c₀ + 3 ^ (k - 1), c₀ + 2 * 3 ^ (k - 1)} := by
      ext c
      simp only [mem_coprimeClasses_iff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hc_lt, _⟩, hc_mod⟩
        let j := c / 3 ^ (k - 1)
        have hc_eq : c = c₀ + j * 3 ^ (k - 1) := by
          have hdm := Nat.div_add_mod c (3 ^ (k - 1)); dsimp [j]; rw [hc_mod] at hdm; linarith only [hdm]
        have hj_lt : j < 3 := by dsimp [j]; rw [Nat.div_lt_iff_lt_mul hpow_pos, ← h3_split]; exact hc_lt
        have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by
          match j, hj_lt with | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr (Or.inl rfl) | 2, _ => exact Or.inr (Or.inr rfl)
        rcases hj_cases with hj0 | hj0 | hj0
        · left; rw [hc_eq, hj0, zero_mul, add_zero]
        · right; left; rw [hc_eq, hj0, one_mul]
        · right; right; rw [hc_eq, hj0]
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨by rw [h3_split]; omega, hc0_3⟩, Nat.mod_eq_of_lt hc0_lt⟩
        · have hm3 : (c₀ + 3 ^ (k - 1)) % 3 = c₀ % 3 := by
            rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp h3d, add_zero, Nat.mod_mod]
          exact ⟨⟨by rw [h3_split]; omega, by rw [hm3]; exact hc0_3⟩, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hc0_lt]⟩
        · have hm3 : (c₀ + 2 * 3 ^ (k - 1)) % 3 = c₀ % 3 := by
            rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right h3d 2), add_zero, Nat.mod_mod]
          exact ⟨⟨by rw [h3_split]; omega, by rw [hm3]; exact hc0_3⟩, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc0_lt]⟩
    have hsplit : ∑ c ∈ coprimeClasses k, critOneOddTerm k r c * towerEigVec k c =
        ∑ c ∈ (coprimeClasses k).filter (fun c => c % 3 ^ (k - 1) = c₀), critOneOddTerm k r c * towerEigVec k c := by
      rw [← Finset.sum_filter_add_sum_filter_not (coprimeClasses k) (fun c => c % 3 ^ (k - 1) = c₀)]
      have hz : ∑ c ∈ (coprimeClasses k).filter (fun c => ¬ (c % 3 ^ (k - 1) = c₀)),
          critOneOddTerm k r c * towerEigVec k c = 0 := Finset.sum_eq_zero fun c hc => by
        have hfalse : critOneOddTerm k r c = 0 := by
          unfold critOneOddTerm
          exact ite_eq_right_iff.mpr fun h => absurd h.2.2.2 (Finset.mem_filter.mp hc).2
        rw [hfalse, zero_mul]
      rw [hz, add_zero]
    rw [hsplit, hfilt]
    have hmem1 : c₀ ∉ ({c₀ + 3 ^ (k - 1), c₀ + 2 * 3 ^ (k - 1)} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hmem2 : c₀ + 3 ^ (k - 1) ∉ ({c₀ + 2 * 3 ^ (k - 1)} : Finset ℕ) := by
      simp only [Finset.mem_singleton]; omega
    rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton]
    have hc_ok : ∀ j : ℕ, j < 3 → critOneOddTerm k r (c₀ + j * 3 ^ (k - 1)) = (1 / 2 : ℝ) := fun j hj => by
      have hcond' : r % 3 = 2 ∧ ((2 * r - 1) / 3) % 3 ≠ 0 ∧ c₀ + j * 3 ^ (k - 1) < 3 ^ k ∧
          (c₀ + j * 3 ^ (k - 1)) % 3 ^ (k - 1) = ((2 * r - 1) / 3) % 3 ^ (k - 1) :=
        ⟨hcond.1, hcond.2, by rw [h3_split]; nlinarith only [hc0_lt, hj], by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc0_lt]⟩
      unfold critOneOddTerm; exact ite_eq_left_iff.mpr fun h => absurd hcond' h
    have hc0_ok : critOneOddTerm k r c₀ = 1 / 2 := by simpa using hc_ok 0 (by decide)
    have hc1_ok : critOneOddTerm k r (c₀ + 3 ^ (k - 1)) = 1 / 2 := by simpa using hc_ok 1 (by decide)
    rw [hc0_ok, hc1_ok, hc_ok 2 (by decide)]
    have hmart := towerEigVec_martingale_fibre_avg (k - 1) (by omega) c₀ hc0_3
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hmart
    rw [← towerEigVec_mod_eq (by omega : 1 ≤ k - 1) ((2 * r - 1) / 3)]
    change (1 / 2 : ℝ) * towerEigVec k c₀ + ((1 / 2 : ℝ) * towerEigVec k (c₀ + 3 ^ (k - 1)) +
        (1 / 2 : ℝ) * towerEigVec k (c₀ + 2 * 3 ^ (k - 1))) = (3 / 2 : ℝ) * towerEigVec (k - 1) c₀
    linarith only [hmart]
  · have hmod_rhs : towerRHS (towerEigVec (k - 1)) (k - 1) r = 0 := by
      rw [towerRHS_eq_of_mod_three (by omega : 1 ≤ k - 1) (towerEigVec_mod_eq (by omega : 1 ≤ k - 1))]
      have h9 : ¬ (r % 9 = 2 ∨ r % 9 = 8) := by omega
      simp [h9]
    rw [hmod_rhs]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hfalse : critOneOddTerm k r c = 0 := by
      unfold critOneOddTerm
      have hn : ¬ (r % 3 = 2 ∧ ((2 * r - 1) / 3) % 3 ≠ 0 ∧ c < 3 ^ k ∧
          c % 3 ^ (k - 1) = ((2 * r - 1) / 3) % 3 ^ (k - 1)) := fun h => hcond ⟨h.1, h.2.1⟩
      simp only [hn, ↓reduceIte]
    rw [hfalse, zero_mul]

/-- **All-`k` Right-Eigenvector Stationarity (`M_{s=1}^{(k)} v^(k) = v^(k)`, `Track 57A`):**
For every `k ≥ 2` and every `r ∈ coprimeClasses k` (`(ℤ / 3^k ℤ)^×`),
`∑_{c ∈ coprimeClasses k} M_{s=1}^{(k)}(r, c) * v^(k)(c) = v^(k)(r)`. -/
theorem critOneTransferMat_towerEigVec_stationary (k : ℕ) (hk : 2 ≤ k)
    (r : ℕ) (hr : r ∈ coprimeClasses k) :
    ∑ c ∈ coprimeClasses k, critOneTransferMat k r c * towerEigVec k c = towerEigVec k r := by
  have hadd : ∀ c : ℕ, critOneTransferMat k r c * towerEigVec k c =
      critOneEvenTerm k r c * towerEigVec k c + critOneOddTerm k r c * towerEigVec k c := fun c => by
    unfold critOneTransferMat; ring
  simp_rw [hadd, Finset.sum_add_distrib]
  rw [critOne_even_row_sum hk hr (towerEigVec k), critOne_odd_row_sum hk hr,
    towerEigVec_mod_eq (by omega : 1 ≤ k) (2 * r)]
  have hd := towerEigVec_doubling_eq (by omega : 1 ≤ k - 1) r
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hd
  linarith only [hd]

end CollatzAnalytic.ModThreePowMartingaleTowerResolventBase

-- APAF Bioinformatics | ModThreePowMartingaleTowerResolventBase.lean | Approved | 2026-12-15

