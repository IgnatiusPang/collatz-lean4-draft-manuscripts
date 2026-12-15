/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
import CollatzLean.SyracuseCore

/-!
# Syracuse Generation-`d` Martingale Duality, Bounded-Horizon Optional Stopping, & Top-Shell Folding (`Track 58B` & `58D`, `#417`)

Establishes the exact positive Markov-duality bridge between the `mod 3^k` Perron resolvent
tower `towerEigVec` and finite/bounded Syracuse backward-tree generations (`0` minus signs):

1. **`towerEigVec_ray_prefix_identity` & `towerEigVec_eq_tsum_stepRayTerm`:**
   Proves exact finite-prefix ray telescoping and infinite series convergence
   `v^(k+1)(p) = ∑'_{a ≥ 1, valid} (3 / 2^a) v^(k)(c(p, a))` for every `k ≥ 1` and `p : ℕ`.
2. **`syracuse_generation_d_martingale_duality` (`#417`):**
   Unconditionally proves arbitrary-depth generation duality
   `v^(k + d)(w) = ∑'_{path : |path| = d} pathTerm k w path` (`∀ k ≥ 1, d, w : ℕ`),
   specialising at `k = 1` to `v^(d + 1)(w) = ∑'_{path} genWeight path * v^(1)(genNode w path)`.
3. **Exact Top-Shell Tail Folding (`topShell_tail_fold_identity`) & 100% Odd-Part Injectivity (`topShellTarget_injective_on_odds`):**
   Folds every exit ray `a ≥ a_0(p)` exactly into `2^(-(a_0(p) - 1)) v^(k + 1)(q_p)` with
   `q_p ∈ ((3X + 1)/2, 3X + 1]` injective over all odd `p ∈ [1, X]` via `CollatzLean.oddPart_two_pow_mul_odd_62`.
4. **Sign-Free Bounded-Horizon Optional Stopping (`syracuse_bounded_horizon_optional_stopping`):**
   Proves `v^(D + 1)(w) = optStopTerm1 w X D + optStopTerm2 w X D` (`Term₁, Term₂ ≥ 0`) across
   `interiorPaths w X D`.
-/

namespace CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore

open scoped BigOperators Classical
open Filter CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase

/-! ## 1. Ray Expansion, Prefix Telescoping, & Generation-`d` Duality -/

/-- Sign-free one-step ray summand `(3 / 2^a) * v^(k)(syrPreimageChild p a)` at valid `a ≥ 1`. -/
noncomputable def stepRayTerm (k p a : ℕ) : ℝ :=
  if isValidSyrPreimageExp p a then
    ((3 : ℝ) / (2 : ℝ) ^ a) * towerEigVec k (syrPreimageChild p a)
  else 0

lemma towerEigVec_nonneg {k : ℕ} (hk : 1 ≤ k) (r : ℕ) : 0 ≤ towerEigVec k r := by
  by_cases hr3 : r % 3 = 0
  · rw [towerEigVec_zero_of_dvd_three hk hr3]
  · exact (towerEigVec_pos hk hr3).2.2.le

lemma stepRayTerm_nonneg {k : ℕ} (hk : 1 ≤ k) (p a : ℕ) : 0 ≤ stepRayTerm k p a := by
  unfold stepRayTerm
  split_ifs
  · exact mul_nonneg (by positivity) (towerEigVec_nonneg hk _)
  · exact le_rfl

lemma stepRayTerm_zero (k p : ℕ) : stepRayTerm k p 0 = 0 := by
  unfold stepRayTerm isValidSyrPreimageExp
  simp

private lemma half_pow_mul_towerRHS_eq_stepRayTerm {k : ℕ} (hk : 1 ≤ k) (p t : ℕ) :
    (1 / 2 : ℝ) ^ t * towerRHS (towerEigVec k) k (2 ^ t * p) = stepRayTerm k p (t + 1) := by
  rw [towerRHS_eq_of_mod_three hk (towerEigVec_mod_eq hk)]
  have h2pow : 2 * (2 ^ t * p) = 2 ^ (t + 1) * p := by rw [pow_succ']; ring
  have hiff : ((2 ^ t * p) % 9 = 2 ∨ (2 ^ t * p) % 9 = 8) ↔
      isValidSyrPreimageExp p (t + 1) := by
    unfold isValidSyrPreimageExp
    rw [← h2pow]
    have h1 : 1 ≤ t + 1 := by omega
    constructor
    · intro h
      refine ⟨h1, ?_, ?_⟩ <;> rcases h with h | h <;> omega
    · rintro ⟨_, hm3, hc3⟩
      have hm9 : (2 ^ t * p) % 9 < 9 := Nat.mod_lt _ (by decide)
      omega
  unfold stepRayTerm
  by_cases hcond : (2 ^ t * p) % 9 = 2 ∨ (2 ^ t * p) % 9 = 8
  · have hval : isValidSyrPreimageExp p (t + 1) := hiff.mp hcond
    rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
      ite_eq_left_iff.mpr (fun h => absurd hval h)]
    have hchild : (2 * (2 ^ t * p) - 1) / 3 = syrPreimageChild p (t + 1) := by
      unfold syrPreimageChild; rw [h2pow]
    rw [hchild, pow_succ, one_div_pow]
    ring
  · have hnval : ¬ isValidSyrPreimageExp p (t + 1) := fun h => hcond (hiff.mpr h)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hcond),
      ite_eq_right_iff.mpr (fun h => absurd h hnval), mul_zero]

/-- **Exact Finite-Prefix Ray Telescoping (`Track 58B`):**
For every `k ≥ 1` and `p, A : ℕ`,
`v^(k+1)(p) - (1 / 2)^A * v^(k+1)(2^A * p) = ∑_{a=1}^A stepRayTerm k p a`. -/
theorem towerEigVec_ray_prefix_identity {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    ∀ A : ℕ,
      towerEigVec (k + 1) p - (1 / 2 : ℝ) ^ A * towerEigVec (k + 1) (2 ^ A * p) =
        ∑ a ∈ Finset.Icc 1 A, stepRayTerm k p a
  | 0 => by simp
  | A + 1 => by
      have ih := towerEigVec_ray_prefix_identity hk p A
      have hd := towerEigVec_doubling_eq hk (2 ^ A * p)
      have h2eq : 2 * (2 ^ A * p) = 2 ^ (A + 1) * p := by rw [pow_succ']; ring
      rw [h2eq] at hd
      have hterm := half_pow_mul_towerRHS_eq_stepRayTerm hk p A
      have hstep : (1 / 2 : ℝ) ^ A * towerEigVec (k + 1) (2 ^ A * p) -
          (1 / 2 : ℝ) ^ (A + 1) * towerEigVec (k + 1) (2 ^ (A + 1) * p) =
          stepRayTerm k p (A + 1) := by
        calc (1 / 2 : ℝ) ^ A * towerEigVec (k + 1) (2 ^ A * p) -
              (1 / 2 : ℝ) ^ (A + 1) * towerEigVec (k + 1) (2 ^ (A + 1) * p)
            = (1 / 2 : ℝ) ^ A * (towerEigVec (k + 1) (2 ^ A * p) -
                (1 / 2 : ℝ) * towerEigVec (k + 1) (2 ^ (A + 1) * p)) := by
              rw [pow_succ]; ring
          _ = (1 / 2 : ℝ) ^ A * towerRHS (towerEigVec k) k (2 ^ A * p) := by rw [hd]
          _ = stepRayTerm k p (A + 1) := hterm
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ A + 1)]
      linarith only [ih, hstep]

/-- **Infinite Step-Ray Convergence (`v^(k+1)(p) = ∑' a, stepRayTerm k p a`):** -/
theorem towerEigVec_eq_tsum_stepRayTerm {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    Summable (stepRayTerm k p) ∧
    HasSum (stepRayTerm k p) (towerEigVec (k + 1) p) ∧
    towerEigVec (k + 1) p = ∑' a : ℕ, stepRayTerm k p a := by
  have hsup_nn : 0 ≤ towerSupMax k := (towerSupMax_pos hk).le
  have hle_geom : ∀ a : ℕ, ‖stepRayTerm k p a‖ ≤ (3 * towerSupMax k) * (1 / 2 : ℝ) ^ a := by
    intro a
    rw [Real.norm_of_nonneg (stepRayTerm_nonneg hk p a)]
    unfold stepRayTerm
    split_ifs
    · have hle := towerEigVec_le_supMax hk (r := syrPreimageChild p a)
      rw [one_div_pow]
      calc ((3 : ℝ) / (2 : ℝ) ^ a) * towerEigVec k (syrPreimageChild p a)
          ≤ ((3 : ℝ) / (2 : ℝ) ^ a) * towerSupMax k :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (3 * towerSupMax k) * (1 / (2 : ℝ) ^ a) := by ring
    · exact mul_nonneg (by positivity) (by positivity)
  have hgeom : Summable (fun a : ℕ => (3 * towerSupMax k) * (1 / 2 : ℝ) ^ a) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs_norm : Summable (fun a : ℕ => ‖stepRayTerm k p a‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_geom hgeom
  have hs : Summable (stepRayTerm k p) := hs_norm.of_norm
  have hpartial : ∀ N : ℕ, 1 ≤ N →
      ∑ a ∈ Finset.range N, stepRayTerm k p a =
        towerEigVec (k + 1) p - (1 / 2 : ℝ) ^ (N - 1) * towerEigVec (k + 1) (2 ^ (N - 1) * p) := by
    intro N hN
    have hsplit : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), stepRayTerm_zero, zero_add]
    exact (towerEigVec_ray_prefix_identity hk p (N - 1)).symm
  have htail : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N - 1) * towerEigVec (k + 1) (2 ^ (N - 1) * p))
      atTop (nhds 0) := by
    have hinv : Tendsto (fun N : ℕ => towerSupMax (k + 1) * (1 / 2 : ℝ) ^ (N - 1)) atTop (nhds 0) := by
      have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_sub_atTop_nat 1)
      simpa using hg.const_mul (towerSupMax (k + 1))
    refine squeeze_zero_norm' (Eventually.of_forall fun N => ?_) hinv
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ (N - 1) * towerEigVec (k + 1) (2 ^ (N - 1) * p) :=
      mul_nonneg (by positivity) (towerEigVec_nonneg (by omega) _)
    rw [Real.norm_of_nonneg hnn, mul_comm]
    exact mul_le_mul_of_nonneg_right (towerEigVec_le_supMax (by omega)) (by positivity)
  have htend : Tendsto (fun N : ℕ => ∑ a ∈ Finset.range N, stepRayTerm k p a) atTop
      (nhds (towerEigVec (k + 1) p)) := by
    have hlim : Tendsto (fun N : ℕ =>
        towerEigVec (k + 1) p - (1 / 2 : ℝ) ^ (N - 1) * towerEigVec (k + 1) (2 ^ (N - 1) * p))
        atTop (nhds (towerEigVec (k + 1) p)) := by
      simpa using tendsto_const_nhds.sub htail
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun N hN => (hpartial N hN).symm⟩)
  have hhas : HasSum (stepRayTerm k p) (towerEigVec (k + 1) p) :=
    (hasSum_iff_tendsto_nat_of_summable_norm hs_norm).mpr htend
  exact ⟨hs, hhas, hhas.tsum_eq.symm⟩

/-! ## 2. Arbitrary-Generation Positive Markov Duality -/

/-- Weighted eigenvector term along a backward-tree path `l`. -/
noncomputable def pathTerm (k w : ℕ) (l : List ℕ) : ℝ :=
  if validGenPath w l then genWeight l * towerEigVec k (genNode w l) else 0

private noncomputable def genWeightUb : List ℕ → ℝ
  | [] => 1
  | a :: rest => (if 1 ≤ a then (3 : ℝ) / (2 : ℝ) ^ a else 0) * genWeightUb rest

private lemma genWeightUb_nonneg (l : List ℕ) : 0 ≤ genWeightUb l := by
  induction l with
  | nil => norm_num [genWeightUb]
  | cons a rest ih =>
      rw [genWeightUb]
      split_ifs <;> positivity

private lemma pathTerm_nonneg {k : ℕ} (hk : 1 ≤ k) (w : ℕ) (l : List ℕ) :
    0 ≤ pathTerm k w l := by
  unfold pathTerm
  split_ifs
  · exact mul_nonneg (genWeight_pos l).le (towerEigVec_nonneg hk _)
  · exact le_rfl

private lemma pathTerm_le_ub {k : ℕ} (hk : 1 ≤ k) (w : ℕ) (l : List ℕ) :
    pathTerm k w l ≤ towerSupMax k * genWeightUb l := by
  have hsup_nn : 0 ≤ towerSupMax k := (towerSupMax_pos hk).le
  have hw_le : ∀ path : List ℕ, validGenPath w path → genWeight path ≤ genWeightUb path := by
    intro path hval
    induction path with
    | nil => simp [genWeight, genWeightUb]
    | cons a rest ih =>
        rcases hval with ⟨hrest, ha⟩
        rw [genWeight, genWeightUb, ite_eq_left_iff.mpr (fun h => absurd ha.1 h)]
        exact mul_le_mul_of_nonneg_left (ih hrest) (by positivity)
  unfold pathTerm
  split_ifs with hv
  · calc genWeight l * towerEigVec k (genNode w l)
        ≤ genWeight l * towerSupMax k :=
          mul_le_mul_of_nonneg_left (towerEigVec_le_supMax hk) (genWeight_pos l).le
      _ = towerSupMax k * genWeight l := mul_comm _ _
      _ ≤ towerSupMax k * genWeightUb l := mul_le_mul_of_nonneg_left (hw_le l hv) hsup_nn
  · exact mul_nonneg hsup_nn (genWeightUb_nonneg l)

private lemma summable_genWeightUb :
    ∀ d : ℕ, Summable (fun l : {l : List ℕ // l.length = d} => genWeightUb l.1)
  | 0 => by
      let e0 : {l : List ℕ // l.length = 0} ≃ Unit :=
        ⟨fun _ => (), fun _ => ⟨[], rfl⟩,
          fun ⟨l, hl⟩ => by cases l <;> simp at hl ⊢, fun _ => rfl⟩
      exact (e0.summable_iff (f := fun _ : Unit => (1 : ℝ))).mpr
        (hasSum_fintype (fun _ : Unit => (1 : ℝ))).summable |>.congr fun ⟨l, hl⟩ => by
        cases l <;> simp at hl ⊢; simp [genWeightUb]
  | d + 1 => by
      have hs_a : Summable (fun a : ℕ => if 1 ≤ a then (3 : ℝ) / (2 : ℝ) ^ a else 0) := by
        refine Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun a => ?_)
          ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 3)
        split_ifs
        · rw [one_div_pow]; ring_nf; exact le_rfl
        · positivity
      have hs_r := summable_genWeightUb d
      have hs_prod : Summable (fun p : ℕ × {r : List ℕ // r.length = d} =>
          (if 1 ≤ p.1 then (3 : ℝ) / (2 : ℝ) ^ p.1 else 0) * genWeightUb p.2.1) :=
        hs_a.mul_of_nonneg hs_r (fun a => by dsimp; split_ifs <;> positivity)
          (fun r => genWeightUb_nonneg r.1)
      let e : ℕ × {r : List ℕ // r.length = d} ≃ {l : List ℕ // l.length = d + 1} :=
        { toFun := fun p => ⟨p.1 :: p.2.1, by simp [p.2.2]⟩
          invFun := fun l =>
            match h : l.1 with
            | [] => False.elim (by have := l.2; simp [h] at this)
            | a :: r => ⟨a, ⟨r, by have := l.2; simp [h] at this; exact this⟩⟩
          left_inv := fun ⟨a, ⟨r, hr⟩⟩ => rfl
          right_inv := fun ⟨l, hl⟩ => by
            cases l with
            | nil => simp at hl
            | cons a r => rfl }
      rw [← e.summable_iff]
      refine hs_prod.congr fun ⟨a, ⟨r, hr⟩⟩ => ?_
      simp [e, genWeightUb]

private lemma tsum_cons_pathTerm {k : ℕ} (hk : 1 ≤ k) (w : ℕ) (r : List ℕ) :
    (∑' a : ℕ, pathTerm k w (a :: r)) = pathTerm (k + 1) w r := by
  by_cases hr : validGenPath w r
  · have hfun : (fun a : ℕ => pathTerm k w (a :: r)) =
        (fun a : ℕ => genWeight r * stepRayTerm k (genNode w r) a) := by
      funext a
      by_cases ha : isValidSyrPreimageExp (genNode w r) a
      · have hval : validGenPath w (a :: r) := ⟨hr, ha⟩
        simp only [pathTerm, stepRayTerm, genNode, genWeight, hval, ha, ↓reduceIte]
        ring
      · have hnval : ¬ validGenPath w (a :: r) := fun h => ha h.2
        simp only [pathTerm, stepRayTerm, hnval, ha, ↓reduceIte, mul_zero]
    rw [hfun, tsum_mul_left, ← (towerEigVec_eq_tsum_stepRayTerm hk (genNode w r)).2.2]
    simp [pathTerm, hr]
  · have hfun : (fun a : ℕ => pathTerm k w (a :: r)) = fun _ => 0 := by
      funext a; unfold pathTerm validGenPath; simp [hr]
    rw [hfun, tsum_zero]
    simp [pathTerm, hr]

/-- **Unconditional Generation-`d` Martingale Duality (`Track 58B`, `#417`):**
For every `k ≥ 1`, `d, w : ℕ`, `v^(k + d)(w) = ∑'_{path : |path| = d} pathTerm k w path`.
At `k = 1`, `v^(d + 1)(w) = ∑'_{path : |path| = d} genWeight path * v^(1)(genNode w path)`. -/
theorem syracuse_generation_d_martingale_duality :
    ∀ {k : ℕ}, 1 ≤ k → ∀ (d w : ℕ),
      Summable (fun l : {l : List ℕ // l.length = d} => pathTerm k w l.1) ∧
      towerEigVec (k + d) w = ∑' l : {l : List ℕ // l.length = d}, pathTerm k w l.1 := by
  have hsum_all : ∀ {k : ℕ}, 1 ≤ k → ∀ (d w : ℕ),
      Summable (fun l : {l : List ℕ // l.length = d} => pathTerm k w l.1) := fun {k} hk d w => by
    have hsup_nn : 0 ≤ towerSupMax k := (towerSupMax_pos hk).le
    exact Summable.of_nonneg_of_le (fun l => pathTerm_nonneg hk w l.1)
      (fun l => pathTerm_le_ub hk w l.1) ((summable_genWeightUb d).mul_left (towerSupMax k))
  intro k hk d w
  refine ⟨hsum_all hk d w, ?_⟩
  induction d generalizing k with
  | zero =>
      let e0 : {l : List ℕ // l.length = 0} ≃ Unit :=
        ⟨fun _ => (), fun _ => ⟨[], rfl⟩,
          fun ⟨l, hl⟩ => by cases l <;> simp at hl ⊢, fun _ => rfl⟩
      rw [← e0.symm.tsum_eq]
      simp [e0, pathTerm, validGenPath, genWeight, genNode]
  | succ d ih =>
      let e : ℕ × {r : List ℕ // r.length = d} ≃ {l : List ℕ // l.length = d + 1} :=
        { toFun := fun p => ⟨p.1 :: p.2.1, by simp [p.2.2]⟩
          invFun := fun l =>
            match h : l.1 with
            | [] => False.elim (by have := l.2; simp [h] at this)
            | a :: r => ⟨a, ⟨r, by have := l.2; simp [h] at this; exact this⟩⟩
          left_inv := fun ⟨a, ⟨r, hr⟩⟩ => rfl
          right_inv := fun ⟨l, hl⟩ => by
            cases l with
            | nil => simp at hl
            | cons a r => rfl }
      have hprod_sum : Summable (fun p : ℕ × {r : List ℕ // r.length = d} =>
          pathTerm k w (e p).1) := (e.summable_iff).mpr (hsum_all hk (d + 1) w)
      calc towerEigVec (k + (d + 1)) w
          = towerEigVec ((k + 1) + d) w := by congr 1; omega
        _ = ∑' r : {r : List ℕ // r.length = d}, pathTerm (k + 1) w r.1 := ih (by omega)
        _ = ∑' r : {r : List ℕ // r.length = d}, ∑' a : ℕ, pathTerm k w (a :: r.1) :=
              tsum_congr fun r => (tsum_cons_pathTerm hk w r.1).symm
        _ = ∑' p : {r : List ℕ // r.length = d} × ℕ, pathTerm k w (p.2 :: p.1.1) := by
              have hswap : Summable (fun p : {r : List ℕ // r.length = d} × ℕ => pathTerm k w (p.2 :: p.1.1)) :=
                (Equiv.prodComm _ _).summable_iff.mp hprod_sum
              exact (hswap.tsum_prod).symm
        _ = ∑' p : ℕ × {r : List ℕ // r.length = d}, pathTerm k w (e p).1 :=
              (Equiv.prodComm {r : List ℕ // r.length = d} ℕ).tsum_eq
                (fun p : ℕ × {r : List ℕ // r.length = d} => pathTerm k w (e p).1)
        _ = ∑' l : {l : List ℕ // l.length = d + 1}, pathTerm k w l.1 :=
              e.tsum_eq (fun l => pathTerm k w l.1)

/-! ## 3. Exact Top-Shell Tail Folding & `100%` Odd-Part Injectivity -/

/-- Minimum 2-adic step exponent exiting `(0, X]` from `p`: `Nat.log 2 ((3X + 1) / p) + 1`. -/
def minExitExp (X p : ℕ) : ℕ :=
  Nat.log 2 ((3 * X + 1) / p) + 1

/-- Top-shell folding target `q_p = 2^(minExitExp X p - 1) * p ∈ ((3X + 1) / 2, 3X + 1]`. -/
def topShellTarget (X p : ℕ) : ℕ :=
  2 ^ (minExitExp X p - 1) * p

lemma topShellTarget_bounds {X p : ℕ} (hp1 : 1 ≤ p) (hpX : p ≤ X) :
    1 ≤ minExitExp X p ∧
    topShellTarget X p ≤ 3 * X + 1 ∧
    3 * X + 1 < 2 * topShellTarget X p ∧
    (3 * X + 1) / 2 < topShellTarget X p ∧
    (∀ a : ℕ, 1 ≤ a → a ≤ minExitExp X p - 1 → syrPreimageChild p a ≤ X) ∧
    (∀ a : ℕ, minExitExp X p ≤ a → isValidSyrPreimageExp p a → X < syrPreimageChild p a) := by
  have hge3 : 3 ≤ (3 * X + 1) / p :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith only [hpX])
  have hlog_le := Nat.pow_log_le_self 2 (by omega : (3 * X + 1) / p ≠ 0)
  have hlog_lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((3 * X + 1) / p)
  have hmin1 : 1 ≤ minExitExp X p := by unfold minExitExp; omega
  have hsub_eq : minExitExp X p - 1 = Nat.log 2 ((3 * X + 1) / p) := by unfold minExitExp; omega
  have hq_le : topShellTarget X p ≤ 3 * X + 1 := by
    unfold topShellTarget
    rw [hsub_eq]
    calc 2 ^ Nat.log 2 ((3 * X + 1) / p) * p ≤ ((3 * X + 1) / p) * p := Nat.mul_le_mul_right p hlog_le
      _ ≤ 3 * X + 1 := Nat.div_mul_le_self (3 * X + 1) p
  have hq_gt : 3 * X + 1 < 2 * topShellTarget X p := by
    unfold topShellTarget
    rw [hsub_eq]
    have hdiv_lt : (3 * X + 1) / p + 1 ≤ 2 ^ (Nat.log 2 ((3 * X + 1) / p) + 1) := hlog_lt
    have h1 : 3 * X + 1 < ((3 * X + 1) / p + 1) * p := by
      have hdm := Nat.div_add_mod (3 * X + 1) p
      have hm := Nat.mod_lt (3 * X + 1) (by omega : 0 < p)
      nlinarith only [hdm, hm]
    calc 3 * X + 1 < ((3 * X + 1) / p + 1) * p := h1
      _ ≤ 2 ^ (Nat.log 2 ((3 * X + 1) / p) + 1) * p := Nat.mul_le_mul_right p hdiv_lt
      _ = 2 * (2 ^ Nat.log 2 ((3 * X + 1) / p) * p) := by rw [pow_succ']; ring
  refine ⟨hmin1, hq_le, hq_gt, by omega, ?_, ?_⟩
  · intro a _ ha_le
    have hpow : 2 ^ a * p ≤ topShellTarget X p := by
      unfold topShellTarget
      exact Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by decide) ha_le)
    unfold syrPreimageChild
    omega
  · intro a ha_ge ⟨_, hmod3, _⟩
    have hpow : 2 * topShellTarget X p ≤ 2 ^ a * p := by
      unfold topShellTarget
      have hpow_le : 2 ^ (minExitExp X p) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha_ge
      have hmul2 : 2 * 2 ^ (minExitExp X p - 1) = 2 ^ minExitExp X p := by
        rw [← pow_succ', Nat.sub_add_cancel hmin1]
      calc 2 * (2 ^ (minExitExp X p - 1) * p) = 2 ^ (minExitExp X p) * p := by rw [← mul_assoc, hmul2]
        _ ≤ 2 ^ a * p := Nat.mul_le_mul_right p hpow_le
    unfold syrPreimageChild
    omega

/-- **Exact Top-Shell Tail Folding (`Track 58D`):**
`∑'_{a ≥ a_0(p)} stepRayTerm k p a = (1 / 2^(a_0(p) - 1)) * v^(k + 1)(q_p)`. -/
theorem topShell_tail_fold_identity {k : ℕ} (hk : 1 ≤ k) (X p : ℕ) :
    ∑' a : {a : ℕ // minExitExp X p ≤ a}, stepRayTerm k p a.1 =
      (1 / (2 : ℝ) ^ (minExitExp X p - 1)) * towerEigVec (k + 1) (topShellTarget X p) := by
  have hs := (towerEigVec_eq_tsum_stepRayTerm hk p).1
  have htsum_eq := (towerEigVec_eq_tsum_stepRayTerm hk p).2.2
  have hcomp : ((Finset.range (minExitExp X p) : Set ℕ)ᶜ) = {a : ℕ | minExitExp X p ≤ a} := by
    ext a; simp
  have hsplit := Summable.sum_add_tsum_compl (s := Finset.range (minExitExp X p)) hs
  have ha0 : 1 ≤ minExitExp X p := by unfold minExitExp; omega
  have hrange_eq : ∑ a ∈ Finset.range (minExitExp X p), stepRayTerm k p a =
      ∑ a ∈ Finset.Icc 1 (minExitExp X p - 1), stepRayTerm k p a := by
    have hset : Finset.range (minExitExp X p) = insert 0 (Finset.Icc 1 (minExitExp X p - 1)) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp), stepRayTerm_zero, zero_add]
  have hpref := towerEigVec_ray_prefix_identity hk p (minExitExp X p - 1)
  have hcomp_tsum : ∑' a : ↑((Finset.range (minExitExp X p) : Set ℕ)ᶜ), stepRayTerm k p a.1 =
      ∑' a : {a : ℕ // minExitExp X p ≤ a}, stepRayTerm k p a.1 := by
    let e : ↑((Finset.range (minExitExp X p) : Set ℕ)ᶜ) ≃ {a : ℕ // minExitExp X p ≤ a} :=
      { toFun := fun a => ⟨a.1, by have h := a.2; simp only [Set.mem_compl_iff, Finset.mem_coe,
          Finset.mem_range, not_lt] at h; exact h⟩
        invFun := fun a => ⟨a.1, by have h := a.2; simp only [Set.mem_compl_iff, Finset.mem_coe,
          Finset.mem_range, not_lt]; exact h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.tsum_eq (fun a => stepRayTerm k p a.1)
  rw [← hcomp_tsum]
  unfold topShellTarget
  rw [one_div_pow] at hpref
  linarith only [hsplit, htsum_eq, hrange_eq, hpref]

/-- **100% Odd-Part Top-Shell Injectivity:**
Distinct odd `p` produce distinct top-shell images `topShellTarget X p`. -/
theorem topShellTarget_injective_on_odds (X : ℕ) :
    Set.InjOn (topShellTarget X) {p : ℕ | p % 2 = 1} := by
  intro p₁ hp₁ p₂ hp₂ heq
  have hp1_odd : p₁ % 2 = 1 := hp₁
  have hp2_odd : p₂ % 2 = 1 := hp₂
  have h := congrArg oddPart heq
  simpa [topShellTarget, oddPart_two_pow_mul_odd_62 _ p₁ hp1_odd,
    oddPart_two_pow_mul_odd_62 _ p₂ hp2_odd] using h

/-! ## 4. Sign-Free Bounded-Horizon Optional Stopping (`#417`) -/

/-- Exact finitary set of depth-`d` interior paths staying inside `[1, X]` at every step. -/
def interiorPaths (w X : ℕ) : ℕ → Finset (List ℕ)
  | 0 => if w ≤ X then {[]} else ∅
  | d + 1 =>
      (interiorPaths w X d).biUnion fun path =>
        ((Finset.Icc 1 (minExitExp X (genNode w path) - 1)).filter
          (isValidSyrPreimageExp (genNode w path))).image (fun a => a :: path)

lemma mem_interiorPaths_spec {w X d : ℕ} (hw1 : 1 ≤ w) {path : List ℕ}
    (hmem : path ∈ interiorPaths w X d) :
    validGenPath w path ∧ path.length = d ∧ 1 ≤ genNode w path ∧ genNode w path ≤ X := by
  induction d generalizing path with
  | zero =>
      unfold interiorPaths at hmem
      split_ifs at hmem with hwX
      · simp only [Finset.mem_singleton] at hmem
        subst hmem
        exact ⟨trivial, rfl, hw1, hwX⟩
      · simp at hmem
  | succ d ih =>
      unfold interiorPaths at hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨rest, hrest, hcons⟩
      rcases Finset.mem_image.mp hcons with ⟨a, ha_filt, rfl⟩
      rcases Finset.mem_filter.mp ha_filt with ⟨ha_Icc, ha_val⟩
      rcases ih hrest with ⟨hv_r, hlen_r, hp1, hpX⟩
      have hb := (topShellTarget_bounds hp1 hpX).2.2.2.2.1 a
        (Finset.mem_Icc.mp ha_Icc).1 (Finset.mem_Icc.mp ha_Icc).2
      have hc1 : 1 ≤ syrPreimageChild (genNode w rest) a := by
        unfold syrPreimageChild
        have h2a1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
        have h31 : (2 ^ a * genNode w rest) % 3 = 1 := ha_val.2.1
        have hge2 : 2 ≤ 2 ^ a := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (Finset.mem_Icc.mp ha_Icc).1; omega
        have hmul2 : 2 ≤ 2 ^ a * genNode w rest := by nlinarith only [hge2, hp1]
        have hmul : 4 ≤ 2 ^ a * genNode w rest := by omega
        omega
      exact ⟨⟨hv_r, ha_val⟩, by simp [hlen_r], hc1, hb⟩

/-- Optional-stopping Term 1: total positive harmonic weight reaching depth `D` inside `[1, X]`. -/
noncomputable def optStopTerm1 (w X D : ℕ) : ℝ :=
  ∑ path ∈ interiorPaths w X D, genWeight path * towerEigVec 1 (genNode w path)

/-- Optional-stopping Term 2: folded top-shell exit mass accumulated over stopping depths `j < D`. -/
noncomputable def optStopTerm2 (w X D : ℕ) : ℝ :=
  ∑ j ∈ Finset.range D, ∑ path ∈ interiorPaths w X j,
    (genWeight path / (2 : ℝ) ^ (minExitExp X (genNode w path) - 1)) *
      towerEigVec (D - j + 1) (topShellTarget X (genNode w path))

private noncomputable def optInteriorPotential (w X D j : ℕ) : ℝ :=
  ∑ path ∈ interiorPaths w X j, genWeight path * towerEigVec (D - j + 1) (genNode w path)

private noncomputable def optExitSlice (w X D j : ℕ) : ℝ :=
  ∑ path ∈ interiorPaths w X j,
    (genWeight path / (2 : ℝ) ^ (minExitExp X (genNode w path) - 1)) *
      towerEigVec (D - j + 1) (topShellTarget X (genNode w path))

private lemma interiorPaths_step_split {w X D j : ℕ} (hj : j < D) :
    optInteriorPotential w X D j =
      optInteriorPotential w X D (j + 1) + optExitSlice w X D j := by
  have hnext_disj : ∀ p₁ ∈ interiorPaths w X j, ∀ p₂ ∈ interiorPaths w X j, p₁ ≠ p₂ →
      Disjoint
        (((Finset.Icc 1 (minExitExp X (genNode w p₁) - 1)).filter
          (isValidSyrPreimageExp (genNode w p₁))).image (fun a => a :: p₁))
        (((Finset.Icc 1 (minExitExp X (genNode w p₂) - 1)).filter
          (isValidSyrPreimageExp (genNode w p₂))).image (fun a => a :: p₂)) := by
    intro p₁ _ p₂ _ hne
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    rcases Finset.mem_image.mp hl1 with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp hl2 with ⟨a₂, _, heq⟩
    exact hne (List.cons.inj heq).2.symm
  have hsum_next : optInteriorPotential w X D (j + 1) =
      ∑ path ∈ interiorPaths w X j,
        ∑ a ∈ (Finset.Icc 1 (minExitExp X (genNode w path) - 1)).filter
          (isValidSyrPreimageExp (genNode w path)),
          genWeight (a :: path) * towerEigVec (D - (j + 1) + 1) (genNode w (a :: path)) := by
    rw [optInteriorPotential, interiorPaths, Finset.sum_biUnion hnext_disj]
    refine Finset.sum_congr rfl fun path _ => ?_
    rw [Finset.sum_image]
    intro a₁ _ a₂ _ heq
    exact (List.cons.inj heq).1
  rw [hsum_next, optExitSlice, optInteriorPotential, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun path _ => ?_
  set p := genNode w path
  have hk_eq : D - j = (D - (j + 1)) + 1 := by omega
  have hpref := towerEigVec_ray_prefix_identity (k := D - (j + 1) + 1) (by omega) p
    (minExitExp X p - 1)
  have hleft_eq : (D - (j + 1) + 1) + 1 = D - j + 1 := by omega
  rw [hleft_eq] at hpref
  have hIcc_filter : ∑ a ∈ (Finset.Icc 1 (minExitExp X p - 1)).filter (isValidSyrPreimageExp p),
      genWeight (a :: path) * towerEigVec (D - (j + 1) + 1) (genNode w (a :: path)) =
      genWeight path * ∑ a ∈ Finset.Icc 1 (minExitExp X p - 1),
        stepRayTerm (D - (j + 1) + 1) p a := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [stepRayTerm, genWeight, genNode]
    change (if isValidSyrPreimageExp p a then
        ((3 : ℝ) / (2 : ℝ) ^ a * genWeight path) * towerEigVec (D - (j + 1) + 1) (syrPreimageChild p a)
      else 0) =
      genWeight path *
        (if isValidSyrPreimageExp p a then ((3 : ℝ) / (2 : ℝ) ^ a) * towerEigVec (D - (j + 1) + 1) (syrPreimageChild p a) else 0)
    split_ifs <;> ring
  have hmul_pref := congrArg (fun x => genWeight path * x) hpref
  rw [mul_sub, hIcc_filter.symm] at hmul_pref
  have hdiv : genWeight path * ((1 / 2 : ℝ) ^ (minExitExp X p - 1) *
        towerEigVec (D - j + 1) (2 ^ (minExitExp X p - 1) * p)) =
      genWeight path / (2 : ℝ) ^ (minExitExp X p - 1) *
        towerEigVec (D - j + 1) (2 ^ (minExitExp X p - 1) * p) := by
    rw [one_div_pow, div_eq_mul_inv]; ring
  unfold topShellTarget
  linarith only [hmul_pref, hdiv]

/-- **Sign-Free Bounded-Horizon Optional Stopping Identity (`Track 58B`, `#417`):**
For every `w ≤ X` (`1 ≤ w`) and stopping horizon `D : ℕ`,
`v^(D + 1)(w) = optStopTerm1 w X D + optStopTerm2 w X D` (`0 ≤ optStopTerm1`, `0 ≤ optStopTerm2`),
where `optStopTerm2` matches the exact infinite exit-ray sum over all depths `j < D`. -/
theorem syracuse_bounded_horizon_optional_stopping {w X D : ℕ} (hwX : w ≤ X) :
    0 ≤ optStopTerm1 w X D ∧
    0 ≤ optStopTerm2 w X D ∧
    towerEigVec (D + 1) w = optStopTerm1 w X D + optStopTerm2 w X D ∧
    optStopTerm2 w X D = ∑ j ∈ Finset.range D, ∑ path ∈ interiorPaths w X j,
      genWeight path * ∑' a : {a : ℕ // minExitExp X (genNode w path) ≤ a},
        stepRayTerm (D - j) (genNode w path) a.1 := by
  have hnn1 : 0 ≤ optStopTerm1 w X D :=
    Finset.sum_nonneg fun path _ => mul_nonneg (genWeight_pos path).le (towerEigVec_nonneg (by decide) _)
  have hnn2 : 0 ≤ optStopTerm2 w X D :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun path _ =>
      mul_nonneg (div_nonneg (genWeight_pos path).le (by positivity))
        (towerEigVec_nonneg (by omega) _)
  have htel : ∀ d : ℕ, d ≤ D →
      optInteriorPotential w X D 0 =
        optInteriorPotential w X D d + ∑ j ∈ Finset.range d, optExitSlice w X D j := by
    intro d hd
    induction d with
    | zero => simp
    | succ m ih =>
        have hm_lt : m < D := by omega
        have h1 := ih hm_lt.le
        have hstep := interiorPaths_step_split (w := w) (X := X) hm_lt
        rw [Finset.sum_range_succ]
        linarith only [h1, hstep]
  have hid : towerEigVec (D + 1) w = optStopTerm1 w X D + optStopTerm2 w X D := by
    have h0 := htel D le_rfl
    have hpot0 : optInteriorPotential w X D 0 = towerEigVec (D + 1) w := by
      simp [optInteriorPotential, interiorPaths, hwX, genWeight, genNode]
    have hpotD : optInteriorPotential w X D D = optStopTerm1 w X D := by
      simp [optInteriorPotential, optStopTerm1]
    rw [hpot0, hpotD] at h0
    exact h0
  have hray_eq : optStopTerm2 w X D = ∑ j ∈ Finset.range D, ∑ path ∈ interiorPaths w X j,
      genWeight path * ∑' a : {a : ℕ // minExitExp X (genNode w path) ≤ a},
        stepRayTerm (D - j) (genNode w path) a.1 := by
    unfold optStopTerm2
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun path _ => ?_
    have hj_lt : j < D := Finset.mem_range.mp hj
    have hfold := topShell_tail_fold_identity (k := D - j) (by omega) X (genNode w path)
    rw [hfold]
    ring
  exact ⟨hnn1, hnn2, hid, hray_eq⟩

/-- **Principal Declaration `#417` (`Track 58B`: Sign-Free Syracuse Tree-Generation Martingale
Duality, Bounded-Horizon Optional Stopping, & Exact Top-Shell Tail Folding):** -/
theorem syracuse_tree_generation_martingale_duality_and_optional_stopping :
    (∀ {k : ℕ}, 1 ≤ k → ∀ (d w : ℕ),
      Summable (fun l : {l : List ℕ // l.length = d} => pathTerm k w l.1) ∧
      towerEigVec (k + d) w = ∑' l : {l : List ℕ // l.length = d}, pathTerm k w l.1) ∧
    (∀ {w : ℕ}, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
      (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) →
      ∀ {p₁ p₂ : List ℕ}, validGenPath w p₁ → validGenPath w p₂ →
        genNode w p₁ = genNode w p₂ → p₁ = p₂) ∧
    (∀ {w : ℕ}, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 → ∀ path : List ℕ, validGenPath w path →
      genWeight path / (w : ℝ) ≤ 1 / (genNode w path : ℝ)) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ (X p : ℕ),
      ∑' a : {a : ℕ // minExitExp X p ≤ a}, stepRayTerm k p a.1 =
        (1 / (2 : ℝ) ^ (minExitExp X p - 1)) * towerEigVec (k + 1) (topShellTarget X p)) ∧
    (∀ X : ℕ, Set.InjOn (topShellTarget X) {p : ℕ | p % 2 = 1}) ∧
    (∀ {w X D : ℕ}, w ≤ X →
      0 ≤ optStopTerm1 w X D ∧ 0 ≤ optStopTerm2 w X D ∧
      towerEigVec (D + 1) w = optStopTerm1 w X D + optStopTerm2 w X D) :=
  ⟨fun {_} hk d w => syracuse_generation_d_martingale_duality hk d w,
   fun {_} hw5 hwo hw3 hnp {_ _} hv1 hv2 heq => genNode_injective_all_depths hw5 hwo hw3 hnp hv1 hv2 heq,
   fun {_} hw5 hwo hw3 path hval => (genWeight_div_root_le_inv_node hw5 hwo hw3 path hval).1,
   fun {_} hk X p => topShell_tail_fold_identity hk X p,
   fun X => topShellTarget_injective_on_odds X,
   fun {_ _ _} hwX => ⟨(syracuse_bounded_horizon_optional_stopping hwX).1,
     (syracuse_bounded_horizon_optional_stopping hwX).2.1,
     (syracuse_bounded_horizon_optional_stopping hwX).2.2.1⟩⟩

end CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore

-- APAF Bioinformatics | TreeMartingaleExactDualityAndOptionalStoppingCore.lean | Approved | 2026-12-15