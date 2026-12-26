/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.BellmanHellmannFeynmanGreenKubo

/-!
# Krasikov-Lagarias Martingale Simultaneous Sublevel-Set Intersection (`SB #675`)
Unconditional Side-A formalisation (`collatz_conjecture_closed = false`) of `R20-A`:
(1) `1`- and `r`-step sublevel inclusion `S_{M+r}(c_min^r t) ⊆ ⋂_ω φ_ω⁻¹(S_M(t))`, `d^r` branch-sum
martingale invariance, `c_min`-slack covering/emptiness/negative-moment bounds;
(2) exact `statMart p α` (`c = 1`, `lamNorm p α = kirchhoffLam p α / p`), mean `1`, `(p-1)`-branch
cover & `p(p-1)`-to-`1` fibre for `orderOf (2 : ZMod (p^2)) = p(p-1)` and `α > 0`;
(3) certified `p = 3` (`3/64`, `9/4096`) and `p = 5` (`5/1048576`) instances + non-vacuity.
Scope (`DE-0458`): asserts **no** `β_r ≥ 1 + ε` phase separation and does **not** prove `Q1`.
Zero `#613`/`#614`/`#689`, `sorryAx`, `Lean.ofReduceBool`, or `maxHeartbeats`.
-/

namespace CollatzAnalytic.KrasikovMartingaleSublevelIntersection
noncomputable section
open scoped BigOperators Classical
open CollatzAnalytic.BellmanHellmannFeynmanGreenKubo

/-! ## 1. Abstract `r`-Step Simultaneous Sublevel-Set Intersection & Martingale Invariance -/
/-- Strict sublevel set `S(f, t) = {x ∈ s | f x < t}`. -/
def sublevelSet (s : Finset ℕ) (f : ℕ → ℝ) (t : ℝ) : Finset ℕ := s.filter (fun x => f x < t)
/-- Normalised uniform finite-set sublevel probability `μ(S(f, t)) = |S(f, t)| / |s|`. -/
def sublevelProb (s : Finset ℕ) (f : ℕ → ℝ) (t : ℝ) : ℝ := ((sublevelSet s f t).card : ℝ) / (s.card : ℝ)
/-- `r`-step composition of branch pullback maps `φ M i : Ω (M + 1) → Ω M` along `ω : Fin r → Fin d`. -/
def branchPath {d : ℕ} (φ : ℕ → Fin d → ℕ → ℕ) (M : ℕ) : ∀ r : ℕ, (Fin r → Fin d) → ℕ → ℕ
  | 0, _, x => x
  | r + 1, ω, x => branchPath φ M r (fun i => ω i.castSucc) (φ (M + r) (ω (Fin.last r)) x)
/-- Simultaneous `r`-step preimage intersection `⋂_{ω : Fin r → Fin d} φ_ω⁻¹(S_M(t))`. -/
def rStepIntersection {d : ℕ} (Ω : ℕ → Finset ℕ) (φ : ℕ → Fin d → ℕ → ℕ) (M r : ℕ) (f : ℕ → ℝ) (t : ℝ) : Finset ℕ :=
  (Ω (M + r)).filter (fun x => ∀ ω : Fin r → Fin d, f (branchPath φ M r ω x) < t)
private lemma branchPath_mem {d : ℕ} {Ω : ℕ → Finset ℕ} {φ : ℕ → Fin d → ℕ → ℕ}
    (hmaps : ∀ M i, ∀ x ∈ Ω (M + 1), φ M i x ∈ Ω M) (M : ℕ) :
    ∀ r ω, ∀ x ∈ Ω (M + r), branchPath φ M r ω x ∈ Ω M
  | 0, _, _, hx => hx
  | r + 1, ω, x, hx => branchPath_mem hmaps M r (fun i => ω i.castSucc) (φ (M + r) (ω (Fin.last r)) x) (hmaps (M + r) (ω (Fin.last r)) x (by simpa [Nat.add_assoc] using hx))
private lemma sum_pi_fin_succ {d r : ℕ} (g : (Fin (r + 1) → Fin d) → ℝ) :
    ∑ ω : Fin (r + 1) → Fin d, g ω = ∑ j : Fin d, ∑ ω' : Fin r → Fin d, g (Fin.snoc ω' j) := by
  let e : (Fin d × (Fin r → Fin d)) ≃ (Fin (r + 1) → Fin d) :=
    { toFun := fun p => Fin.snoc p.2 p.1, invFun := fun ω => (ω (Fin.last r), fun i => ω i.castSucc)
      left_inv := fun ⟨_, _⟩ => by ext <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      right_inv := fun _ => by funext i; cases i using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc] }
  rw [← Fintype.sum_prod_type']; exact (Equiv.sum_comp e g).symm
/-- Exact `r`-step branch-sum lower bound `c_min^r ∑_ω H_M(φ_ω(x)) ≤ H_{M+r}(x)`. -/
theorem rStep_branch_sum_le {d : ℕ} {Ω : ℕ → Finset ℕ} {φ : ℕ → Fin d → ℕ → ℕ} {H : ℕ → ℕ → ℝ} {c_min : ℝ}
    (hc_nn : 0 ≤ c_min) (hmaps : ∀ M i, ∀ x ∈ Ω (M + 1), φ M i x ∈ Ω M)
    (hstep : ∀ M, ∀ x ∈ Ω (M + 1), c_min * ∑ i : Fin d, H M (φ M i x) ≤ H (M + 1) x) (M : ℕ) :
    ∀ r : ℕ, ∀ x ∈ Ω (M + r), c_min ^ r * ∑ ω : Fin r → Fin d, H M (branchPath φ M r ω x) ≤ H (M + r) x
  | 0, _, _ => by simp [branchPath]
  | r + 1, x, hx => by
      have hx' : x ∈ Ω (M + r + 1) := by simpa [Nat.add_assoc] using hx
      rw [sum_pi_fin_succ]
      simp_rw [show ∀ (j : Fin d) (ω' : Fin r → Fin d), branchPath φ M (r + 1) (Fin.snoc ω' j) x = branchPath φ M r ω' (φ (M + r) j x) from fun _ _ => by simp [branchPath, Fin.snoc_last, Fin.snoc_castSucc]]
      calc c_min ^ (r + 1) * ∑ j : Fin d, ∑ ω' : Fin r → Fin d, H M (branchPath φ M r ω' (φ (M + r) j x))
          = c_min * ∑ j : Fin d, c_min ^ r * ∑ ω' : Fin r → Fin d, H M (branchPath φ M r ω' (φ (M + r) j x)) := by rw [pow_succ', mul_assoc, Finset.mul_sum]
        _ ≤ c_min * ∑ j : Fin d, H (M + r) (φ (M + r) j x) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => rStep_branch_sum_le hc_nn hmaps hstep M r _ (hmaps (M + r) j x hx')) hc_nn
        _ ≤ H (M + r + 1) x := hstep (M + r) x hx'
/-- Exact `1`-step simultaneous sublevel-set inclusion `S_{M+1}(c_min t) ⊆ ⋂_i φ_i⁻¹(S_M(t))`. -/
theorem oneStep_sublevel_subset_iInter {d : ℕ} {Ω : ℕ → Finset ℕ} {φ : ℕ → Fin d → ℕ → ℕ} {H : ℕ → ℕ → ℝ} {c_min : ℝ}
    (hc_pos : 0 < c_min) (hmaps : ∀ M i, ∀ x ∈ Ω (M + 1), φ M i x ∈ Ω M) (hnn : ∀ M, ∀ x ∈ Ω M, 0 ≤ H M x)
    (hstep : ∀ M, ∀ x ∈ Ω (M + 1), c_min * ∑ i : Fin d, H M (φ M i x) ≤ H (M + 1) x) (M : ℕ) (t : ℝ) :
    sublevelSet (Ω (M + 1)) (H (M + 1)) (c_min * t) ⊆ (Ω (M + 1)).filter (fun x => ∀ i : Fin d, H M (φ M i x) < t) := fun x hx => by
  rcases Finset.mem_filter.mp hx with ⟨hxΩ, hlt⟩; refine Finset.mem_filter.mpr ⟨hxΩ, fun i => lt_of_mul_lt_mul_left ?_ hc_pos.le⟩
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hnn M _ (hmaps M j x hxΩ)) (Finset.mem_univ i)) hc_pos.le).trans (hstep M x hxΩ)) hlt
/-- Exact `r`-step simultaneous sublevel-set inclusion `S_{M+r}(c_min^r t) ⊆ ⋂_ω φ_ω⁻¹(S_M(t))`. -/
theorem rStep_sublevel_subset_iInter {d : ℕ} {Ω : ℕ → Finset ℕ} {φ : ℕ → Fin d → ℕ → ℕ} {H : ℕ → ℕ → ℝ} {c_min : ℝ}
    (hc_pos : 0 < c_min) (hmaps : ∀ M i, ∀ x ∈ Ω (M + 1), φ M i x ∈ Ω M) (hnn : ∀ M, ∀ x ∈ Ω M, 0 ≤ H M x)
    (hstep : ∀ M, ∀ x ∈ Ω (M + 1), c_min * ∑ i : Fin d, H M (φ M i x) ≤ H (M + 1) x) (M r : ℕ) (t : ℝ) :
    sublevelSet (Ω (M + r)) (H (M + r)) (c_min ^ r * t) ⊆ rStepIntersection Ω φ M r (H M) t := fun x hx => by
  rcases Finset.mem_filter.mp hx with ⟨hxΩ, hlt⟩; refine Finset.mem_filter.mpr ⟨hxΩ, fun ω => lt_of_mul_lt_mul_left ?_ (pow_pos hc_pos r).le⟩
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun ω' _ => hnn M _ (branchPath_mem hmaps M r ω' x hxΩ)) (Finset.mem_univ ω)) (pow_pos hc_pos r).le).trans (rStep_branch_sum_le hc_pos.le hmaps hstep M r x hxΩ)) hlt
/-- Exact `c_min`-empty threshold: if `m₀ ≤ H_M` on `Ω M` and `t ≤ d^r * m₀`, then `S_{M+r}(c_min^r t) = ∅`. -/
theorem rStep_sublevel_empty_of_le_min {d : ℕ} {Ω : ℕ → Finset ℕ} {φ : ℕ → Fin d → ℕ → ℕ} {H : ℕ → ℕ → ℝ}
    {c_min m₀ t : ℝ} (hc_pos : 0 < c_min) (hmaps : ∀ M i, ∀ x ∈ Ω (M + 1), φ M i x ∈ Ω M)
    (hstep : ∀ M, ∀ x ∈ Ω (M + 1), c_min * ∑ i : Fin d, H M (φ M i x) ≤ H (M + 1) x)
    (M r : ℕ) (hmin : ∀ y ∈ Ω M, m₀ ≤ H M y) (ht : t ≤ (d : ℝ) ^ r * m₀) :
    sublevelSet (Ω (M + r)) (H (M + r)) (c_min ^ r * t) = ∅ := by
  ext x; simp only [sublevelSet, Finset.mem_filter, Finset.notMem_empty, iff_false]; rintro ⟨hxΩ, hlt⟩
  have hsum : (d : ℝ) ^ r * m₀ ≤ ∑ ω : Fin r → Fin d, H M (branchPath φ M r ω x) := by
    simpa [Fintype.card_pi, Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hmin _ (branchPath_mem hmaps M r ω x hxΩ)
  linarith [(mul_le_mul_of_nonneg_left (ht.trans hsum) (pow_pos hc_pos r).le).trans (rStep_branch_sum_le hc_pos.le hmaps hstep M r x hxΩ)]

/-- Exact `d^r` branch-sum martingale invariance for any balanced `K`-to-`1` branch family. -/
theorem rStep_branch_sum_martingale_invariance {d K : ℕ} {Ω : ℕ → Finset ℕ} {φ : ℕ → Fin d → ℕ → ℕ}
    (hmaps : ∀ M i, ∀ x ∈ Ω (M + 1), φ M i x ∈ Ω M)
    (hbal : ∀ M, ∀ y ∈ Ω M, ∑ i : Fin d, ((Ω (M + 1)).filter (fun x => φ M i x = y)).card = K)
    (M : ℕ) (f : ℕ → ℝ) :
    ∀ r : ℕ, ∑ x ∈ Ω (M + r), ∑ ω : Fin r → Fin d, f (branchPath φ M r ω x) = (K : ℝ) ^ r * ∑ y ∈ Ω M, f y
  | 0 => by simp [branchPath]
  | r + 1 => by
      have hfib : ∀ g : ℕ → ℝ, ∑ x ∈ Ω (M + r + 1), ∑ j : Fin d, g (φ (M + r) j x) = (K : ℝ) * ∑ y ∈ Ω (M + r), g y := fun g => by
        rw [Finset.sum_comm]
        have hp : ∀ j : Fin d, ∑ x ∈ Ω (M + r + 1), g (φ (M + r) j x) =
            ∑ y ∈ Ω (M + r), (((Ω (M + r + 1)).filter (fun x => φ (M + r) j x = y)).card : ℝ) * g y := fun j => by
          rw [← Finset.sum_fiberwise_of_maps_to (hmaps (M + r) j)]
          exact Finset.sum_congr rfl fun y _ => by
            rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, nsmul_eq_mul]
        simp_rw [hp]; rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y hy => by rw [← Finset.sum_mul]; congr 1; exact_mod_cast hbal (M + r) y hy
      rw [show M + (r + 1) = M + r + 1 by omega]
      have hstep_sum : ∑ x ∈ Ω (M + r + 1), ∑ ω : Fin (r + 1) → Fin d, f (branchPath φ M (r + 1) ω x) =
          ∑ x ∈ Ω (M + r + 1), ∑ j : Fin d, ∑ ω' : Fin r → Fin d, f (branchPath φ M r ω' (φ (M + r) j x)) :=
        Finset.sum_congr rfl fun x _ => by
          rw [sum_pi_fin_succ]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω' _ => by simp [branchPath, Fin.snoc_last, Fin.snoc_castSucc]
      rw [hstep_sum, hfib (fun y => ∑ ω' : Fin r → Fin d, f (branchPath φ M r ω' y)), rStep_branch_sum_martingale_invariance hmaps hbal M f r, pow_succ', mul_assoc]

/-- Exact `c_min`-slack covering bound, mean inequality, and negative-moment slack bound. -/
theorem rStep_cmin_slack_covering_bounds {d K : ℕ} {Ω : ℕ → Finset ℕ} {φ : ℕ → Fin d → ℕ → ℕ}
    {H : ℕ → ℕ → ℝ} {c_min : ℝ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hc_pos : 0 < c_min)
    (hmaps : ∀ M i, ∀ x ∈ Ω (M + 1), φ M i x ∈ Ω M)
    (hbal : ∀ M, ∀ y ∈ Ω M, ∑ i : Fin d, ((Ω (M + 1)).filter (fun x => φ M i x = y)).card = K)
    (hcard : ∀ M, ((Ω (M + 1)).card : ℝ) * (d : ℝ) = (K : ℝ) * ((Ω M).card : ℝ))
    (hnn : ∀ M, ∀ x ∈ Ω M, 0 ≤ H M x)
    (hstep : ∀ M, ∀ x ∈ Ω (M + 1), c_min * ∑ i : Fin d, H M (φ M i x) ≤ H (M + 1) x)
    (M r : ℕ) (hΩ_ne : (Ω M).Nonempty) (t : ℝ) :
    sublevelProb (Ω (M + r)) (H (M + r)) (c_min ^ r * t) ≤ ((rStepIntersection Ω φ M r (H M) t).card : ℝ) / ((Ω (M + r)).card : ℝ) ∧
    ((rStepIntersection Ω φ M r (H M) t).card : ℝ) / ((Ω (M + r)).card : ℝ) ≤ sublevelProb (Ω M) (H M) t ∧
    (c_min * (d : ℝ)) ^ r * (∑ y ∈ Ω M, H M y) / ((Ω M).card : ℝ) ≤ (∑ x ∈ Ω (M + r), H (M + r) x) / ((Ω (M + r)).card : ℝ) ∧
    (∀ q : ℝ, 0 < q → (∀ y ∈ Ω M, 0 < H M y) →
      (∑ x ∈ Ω (M + r), (H (M + r) x) ^ (-q)) / ((Ω (M + r)).card : ℝ) ≤ c_min ^ (-(r : ℝ) * q) * (∑ y ∈ Ω M, (H M y) ^ (-q)) / ((Ω M).card : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_eq : ∀ n : ℕ, ((Ω (M + n)).card : ℝ) * (d : ℝ) ^ n = (K : ℝ) ^ n * ((Ω M).card : ℝ) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [show M + (n + 1) = M + n + 1 by omega, pow_succ (d : ℝ) n]; linear_combination (d : ℝ) ^ n * hcard (M + n) + (K : ℝ) * ih
  have hcard_pos : ∀ n : ℕ, 0 < ((Ω (M + n)).card : ℝ) := fun n =>
    pos_of_mul_pos_left (hK_eq n ▸ mul_pos (pow_pos (Nat.cast_pos.mpr (by omega)) n) (Nat.cast_pos.mpr hΩ_ne.card_pos)) (pow_pos hd_pos n).le
  have hinc : sublevelProb (Ω (M + r)) (H (M + r)) (c_min ^ r * t) ≤ ((rStepIntersection Ω φ M r (H M) t).card : ℝ) / ((Ω (M + r)).card : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (rStep_sublevel_subset_iInter hc_pos hmaps hnn hstep M r t)) (hcard_pos r).le
  have hI_le : ((rStepIntersection Ω φ M r (H M) t).card : ℝ) / ((Ω (M + r)).card : ℝ) ≤ sublevelProb (Ω M) (H M) t := by
    let ind : ℕ → ℝ := fun y => if H M y < t then 1 else 0
    have hsum_le : (d : ℝ) ^ r * ((rStepIntersection Ω φ M r (H M) t).card : ℝ) ≤ (K : ℝ) ^ r * ((sublevelSet (Ω M) (H M) t).card : ℝ) := calc
      (d : ℝ) ^ r * ((rStepIntersection Ω φ M r (H M) t).card : ℝ) = ∑ _x ∈ rStepIntersection Ω φ M r (H M) t, (d : ℝ) ^ r := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ rStepIntersection Ω φ M r (H M) t, ∑ ω : Fin r → Fin d, ind (branchPath φ M r ω x) := Finset.sum_le_sum fun x hx => by simp [ind, (Finset.mem_filter.mp hx).2, Fintype.card_pi]
      _ ≤ ∑ x ∈ Ω (M + r), ∑ ω : Fin r → Fin d, ind (branchPath φ M r ω x) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Finset.sum_nonneg fun _ _ => by dsimp [ind]; split_ifs <;> norm_num
      _ = (K : ℝ) ^ r * ((sublevelSet (Ω M) (H M) t).card : ℝ) := by rw [rStep_branch_sum_martingale_invariance hmaps hbal M ind r]; congr 1; simp [ind, sublevelSet, Finset.sum_boole]
    unfold sublevelProb; rw [div_le_div_iff₀ (hcard_pos r) (by simpa using hcard_pos 0)]
    refine le_of_mul_le_mul_left ?_ (pow_pos hd_pos r)
    nlinarith [hsum_le, hK_eq r, (Nat.cast_nonneg (Ω M).card : (0 : ℝ) ≤ (Ω M).card)]
  have hmean : (c_min * (d : ℝ)) ^ r * (∑ y ∈ Ω M, H M y) / ((Ω M).card : ℝ) ≤ (∑ x ∈ Ω (M + r), H (M + r) x) / ((Ω (M + r)).card : ℝ) := by
    have hsum_ge : c_min ^ r * ((K : ℝ) ^ r * ∑ y ∈ Ω M, H M y) ≤ ∑ x ∈ Ω (M + r), H (M + r) x := by
      rw [← rStep_branch_sum_martingale_invariance hmaps hbal M (H M) r, Finset.mul_sum]; exact Finset.sum_le_sum fun x hx => rStep_branch_sum_le hc_pos.le hmaps hstep M r x hx
    rw [div_le_div_iff₀ (by simpa using hcard_pos 0) (hcard_pos r)]
    have hmul : (c_min * (d : ℝ)) ^ r * (∑ y ∈ Ω M, H M y) * ((Ω (M + r)).card : ℝ) = c_min ^ r * ((K : ℝ) ^ r * ∑ y ∈ Ω M, H M y) * ((Ω M).card : ℝ) := by
      rw [mul_pow]; linear_combination c_min ^ r * (∑ y ∈ Ω M, H M y) * hK_eq r
    rw [hmul]; exact mul_le_mul_of_nonneg_right hsum_ge (Nat.cast_nonneg _)
  refine ⟨hinc, hI_le, hmean, fun q hq hpos => ?_⟩
  have hsum_nm : (d : ℝ) ^ r * ∑ x ∈ Ω (M + r), (H (M + r) x) ^ (-q) ≤ c_min ^ (-(r : ℝ) * q) * ((K : ℝ) ^ r * ∑ y ∈ Ω M, (H M y) ^ (-q)) := by
    rw [Finset.mul_sum, ← rStep_branch_sum_martingale_invariance hmaps hbal M (fun y => (H M y) ^ (-q)) r, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    calc (d : ℝ) ^ r * (H (M + r) x) ^ (-q) = ∑ _ω : Fin r → Fin d, (H (M + r) x) ^ (-q) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]; simp
      _ ≤ c_min ^ (-(r : ℝ) * q) * ∑ ω : Fin r → Fin d, (H M (branchPath φ M r ω x)) ^ (-q) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ω _ => ?_
          have hcr : 0 < c_min ^ r := pow_pos hc_pos r; have hpω := hpos _ (branchPath_mem hmaps M r ω x hx)
          have hlb : c_min ^ r * H M (branchPath φ M r ω x) ≤ H (M + r) x :=
            (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun ω' _ => hnn M _ (branchPath_mem hmaps M r ω' x hx)) (Finset.mem_univ ω)) hcr.le).trans (rStep_branch_sum_le hc_pos.le hmaps hstep M r x hx)
          have hle := Real.rpow_le_rpow_of_nonpos (mul_pos hcr hpω) hlb (by linarith : -q ≤ 0)
          rw [Real.mul_rpow hcr.le hpω.le, ← Real.rpow_natCast c_min r, ← Real.rpow_mul hc_pos.le] at hle; simpa [mul_assoc] using hle
  rw [div_le_div_iff₀ (hcard_pos r) (by simpa using hcard_pos 0)]
  refine le_of_mul_le_mul_left ?_ (pow_pos hd_pos r)
  have heq : (d : ℝ) ^ r * (c_min ^ (-(r : ℝ) * q) * (∑ y ∈ Ω M, (H M y) ^ (-q)) * ((Ω (M + r)).card : ℝ)) =
      c_min ^ (-(r : ℝ) * q) * ((K : ℝ) ^ r * ∑ y ∈ Ω M, (H M y) ^ (-q)) * ((Ω M).card : ℝ) := by
    linear_combination (c_min ^ (-(r : ℝ) * q) * ∑ y ∈ Ω M, (H M y) ^ (-q)) * hK_eq r
  rw [heq]; nlinarith [hsum_nm, (Nat.cast_nonneg (Ω M).card : (0 : ℝ) ≤ (Ω M).card)]

/-! ## 2. Exact Krasikov-Lagarias Martingale & `(p - 1)`-Branch Cover -/
/-- Normalising eigenvalue `λ_p(α) = kirchhoffLam p α / p = p^(α - 1) / (2^α - 1)`. -/
def lamNorm (p : ℕ) (α : ℝ) : ℝ := kirchhoffLam p α / (p : ℝ)
/-- Uniform branch lower constant `c_min(p, d₀, α) = p (1 - 2^{-α}) 2^{-(p d₀ - 1) α}`. -/
def cMinBranch (p d₀ : ℕ) (α : ℝ) : ℝ := (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-((p * d₀ - 1 : ℕ) : ℝ) * α)
/-- Dual odd-branch operator using `oddChildDest` from `SB #672`. -/
def dualOp (p k : ℕ) (f : ℕ → ℝ) (s : ℕ) : ℝ := ∑ u ∈ coprimeModP p (k - 1), if oddChildDest p 1 k u = s then f u else 0
/-- Cycle-sum transfer operator for `c = 1` over period `D = φ(p^k)`. -/
def klCycleOp (p k : ℕ) (α : ℝ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  let D := Nat.totient (p ^ k)
  (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ * ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * dualOp p k f ((2 ^ j * r) % p ^ k)
/-- Exact stationary Krasikov-Lagarias martingale `statMart p α M` (`c = 1`, level `1 + M`). -/
def statMart (p : ℕ) (α : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun u => (p : ℝ)⁻¹ * ∑ j ∈ Finset.range p, klCycleOp p 2 α (fun _ => 1) (u + j * p) / lamNorm p α
  | M + 1 => fun r => klCycleOp p (2 + M) α (statMart p α M) r / lamNorm p α
private lemma lamNorm_pos {p : ℕ} {α : ℝ} (hp : p.Prime) (hα : 0 < α) : 0 < lamNorm p α :=
  div_pos (div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα))) (Nat.cast_pos.mpr hp.pos)
lemma cMinBranch_pos {p d₀ : ℕ} {α : ℝ} (hp : 2 ≤ p) (hα : 0 < α) : 0 < cMinBranch p d₀ α :=
  mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))) (Real.rpow_pos_of_pos (by norm_num) _)
private lemma branch_weight_div_lamNorm_eq {p : ℕ} {α : ℝ} (hp : 2 ≤ p) (hα : 0 < α) : ((p : ℝ) / 2) ^ α / lamNorm p α = (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := by
  unfold lamNorm kirchhoffLam; have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have h2a : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α).ne'
  have hsub : (2 : ℝ) ^ α - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα)).ne'
  rw [Real.div_rpow hp_pos.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hp_pos.ne', (Real.rpow_pos_of_pos hp_pos α).ne', h2a, hsub]
private lemma mod_eq_of_zmod_eq {n a b : ℕ} (hb : b < n) (h : (a : ZMod n) = (b : ZMod n)) : a % n = b := by
  have hm : a % n = b % n := (ZMod.natCast_eq_natCast_iff a b n).mp h; rwa [Nat.mod_eq_of_lt hb] at hm
private lemma isUnit_two_zmod_pow {p k : ℕ} (hp_odd : p % 2 = 1) : IsUnit (2 : ZMod (p ^ k)) :=
  (ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp_odd)).pow_right k)
private lemma two_mul_inv2_nat {p k : ℕ} (hp_odd : p % 2 = 1) : 2 * inv2Mod p k = p ^ k + 1 := by
  unfold inv2Mod; have : p ^ k % 2 = 1 := by rw [Nat.pow_mod, hp_odd, one_pow]; decide
  omega
private lemma two_mul_inv2_zmod {p k m : ℕ} (hp_odd : p % 2 = 1) (hm : m ≤ k) : (2 : ZMod (p ^ m)) * (inv2Mod p k : ZMod (p ^ m)) = 1 := by
  rcases Nat.pow_dvd_pow p hm with ⟨q, hq⟩
  have hc : ((2 * inv2Mod p k : ℕ) : ZMod (p ^ m)) = ((1 + q * p ^ m : ℕ) : ZMod (p ^ m)) := congrArg Nat.cast (by rw [two_mul_inv2_nat hp_odd, hq]; ring)
  simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] using hc

private lemma eq_of_two_pow_eq_mod_sq {p a b : ℕ} (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (ha : a < p * (p - 1)) (hb : b < p * (p - 1))
    (h : (2 : ZMod (p ^ 2)) ^ a = (2 : ZMod (p ^ 2)) ^ b) : a = b := by
  have h1 : ∀ x y, x ≤ y → y < p * (p - 1) → (2 : ZMod (p ^ 2)) ^ x = (2 : ZMod (p ^ 2)) ^ y → x = y := fun x y hxy hy hpow => by
    have hinv : (2 : ZMod (p ^ 2)) ^ x * (inv2Mod p 2 : ZMod (p ^ 2)) ^ x = 1 := by rw [← mul_pow, two_mul_inv2_zmod hp_odd le_rfl, one_pow]
    have hd := orderOf_dvd_of_pow_eq_one (by
      have := congrArg (· * (inv2Mod p 2 : ZMod (p ^ 2)) ^ x) hpow
      rw [hinv, show y = (y - x) + x by omega, pow_add, mul_assoc, hinv, mul_one] at this; exact this.symm)
    rw [hord2] at hd; have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega
  exact (le_total a b).elim (fun hle => h1 a b hle hb h) (fun hle => (h1 b a hle ha h.symm).symm)
private lemma oddChildDest_mul2_eq_zmod {p k u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) : (2 : ZMod (p ^ k)) * (oddChildDest p 1 k u : ZMod (p ^ k)) = ((p * u + 1 : ℕ) : ZMod (p ^ k)) := by
  have hpos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have hcast : (oddChildDest p 1 k u : ℤ) = (((p : ℤ) * u + 1) * (inv2Mod p k : ℤ)) % ((p ^ k : ℕ) : ℤ) := by unfold oddChildDest; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hmod : ((2 * oddChildDest p 1 k u : ℕ) : ℤ) ≡ ((p * u + 1 : ℕ) : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    rw [Int.ModEq, Nat.cast_mul, hcast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, show ((2 : ℕ) : ℤ) * (((p : ℤ) * u + 1) * inv2Mod p k) = ((p : ℤ) * u + 1) * ((2 * inv2Mod p k : ℕ) : ℤ) by push_cast; ring, two_mul_inv2_nat hp_odd]
    push_cast; simp [Int.mul_add, Int.add_emod, Int.mul_emod]
  simpa [Nat.cast_mul] using (ZMod.intCast_eq_intCast_iff _ _ (p ^ k)).mpr hmod
private lemma oddChildDest_mem_coprimeModP {p k u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) : oddChildDest p 1 k u ∈ coprimeModP p k := by
  have hpos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, fun h0 => ?_⟩
  · have hlt := Int.emod_lt_of_pos (((p : ℤ) * u + 1) * inv2Mod p k) hpos; unfold oddChildDest; exact_mod_cast (Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')).symm ▸ hlt
  · have hz := congrArg (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)) (oddChildDest_mul2_eq_zmod (p := p) (k := k) (u := u) hp hp_odd)
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
    have h0z : (oddChildDest p 1 k u : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero h0)
    have h1z : ((p * u + 1 : ℕ) : ZMod p) = 1 := by simp [Nat.cast_add, Nat.cast_mul]
    rw [map_mul, map_ofNat, ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_natCast (dvd_pow_self p (by omega : k ≠ 0)), ZMod.cast_natCast (dvd_pow_self p (by omega : k ≠ 0)), h0z, mul_zero, h1z] at hz; exact zero_ne_one hz
private lemma oddChildDest_injOn {p k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) : Set.InjOn (oddChildDest p 1 k) (coprimeModP p (k - 1)) := fun u₁ hu₁ u₂ hu₂ heq => by
  have h1 := oddChildDest_mul2_eq_zmod (p := p) (k := k) (u := u₁) hp hp_odd; have h2 := oddChildDest_mul2_eq_zmod (p := p) (k := k) (u := u₂) hp hp_odd; rw [heq] at h1
  have hmul : p * u₁ ≡ p * u₂ [MOD p * p ^ (k - 1)] := by rw [show p * p ^ (k - 1) = p ^ k by rw [← pow_succ', Nat.sub_add_cancel hk]]; exact Nat.ModEq.add_right_cancel' 1 ((ZMod.natCast_eq_natCast_iff _ _ (p ^ k)).mp (h1.symm.trans h2))
  exact (Nat.ModEq.mul_left_cancel' hp.ne_zero hmul).eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hu₁).1) (Finset.mem_range.mp (Finset.mem_filter.mp hu₂).1)
private lemma dualOp_oddChildDest_eq {p k u : ℕ} {f : ℕ → ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hu : u ∈ coprimeModP p (k - 1)) : dualOp p k f (oddChildDest p 1 k u) = f u := by
  unfold dualOp; rw [Finset.sum_eq_single u]; exact (by simp); exact fun v hv hne => ite_eq_right fun h => hne (oddChildDest_injOn hp hp_odd hk hv hu h); exact fun hn => absurd hu hn
private lemma coprimeModP_card_step {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : (coprimeModP p (k + 1)).card = p * (coprimeModP p k).card := by
  have hcard : ∀ n : ℕ, 1 ≤ n → (coprimeModP p n).card = Nat.totient (p ^ n) := fun n hn => by
    have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩; rw [← ZMod.card_units_eq_totient]
    refine Finset.card_bij (fun r hr => ZMod.unitOfCoprime r ((hp.coprime_iff_not_dvd.mpr fun hd => (Finset.mem_filter.mp hr).2 (Nat.mod_eq_zero_of_dvd hd)).symm.pow_right n)) (fun _ _ => Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ heq => by simpa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1), ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)] using congrArg (fun x : (ZMod (p ^ n))ˣ => (x : ZMod (p ^ n)).val) heq)
      (fun x _ => ⟨(x : ZMod (p ^ n)).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), fun h0 => Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.dvd_of_mod_eq_zero h0) (dvd_pow_self p (by omega : n ≠ 0)) ((ZMod.isUnit_iff_coprime _ _).mp (by simp))⟩, Units.ext (by simp)⟩)
  rw [hcard (k + 1) (by omega), hcard k hk, Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega)]
  simp only [Nat.add_sub_cancel]; rw [show p ^ k = p * p ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk]]; ring

private lemma isUnit_of_mod_ne {p n r : ℕ} (hp : p.Prime) (hr : r % p ≠ 0) : IsUnit (r : ZMod (p ^ n)) :=
  (ZMod.isUnit_iff_coprime r _).mpr ((hp.coprime_iff_not_dvd.mpr fun hd => hr (Nat.mod_eq_zero_of_dvd hd)).symm.pow_right n)
private lemma inv2_pow_mul_mod_ne {p k j s : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hs : s % p ≠ 0) (hk : 1 ≤ k) :
    ((inv2Mod p k) ^ j * s) % p ^ k % p ≠ 0 := by
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : k ≠ 0))]; intro h0
  rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with hi | hsp
  · have hd1 := dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hi) 2; rw [two_mul_inv2_nat hp_odd] at hd1; exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p (by omega : k ≠ 0))).mp hd1)
  · exact hs (Nat.mod_eq_zero_of_dvd hsp)
private lemma sum_klCycleOp_eq {p k : ℕ} {α : ℝ} {f : ℕ → ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k) (hα : 0 < α) :
    ∑ r ∈ coprimeModP p k, klCycleOp p k α f r = (p : ℝ) * lamNorm p α * ∑ u ∈ coprimeModP p (k - 1), f u := by
  set D := Nat.totient (p ^ k); set q : ℝ := (2 : ℝ) ^ (-α)
  have hD_pos : 1 ≤ D := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _; have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hmul_bij : ∀ j : ℕ, ∑ r ∈ coprimeModP p k, dualOp p k f ((2 ^ j * r) % p ^ k) = ∑ s ∈ coprimeModP p k, dualOp p k f s := fun j =>
    Finset.sum_bij (fun r _ => (2 ^ j * r) % p ^ k)
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos k)), by
        rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; intro h0
        rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with h2 | hrp
        · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2); have := hp.two_le; omega
        · exact (Finset.mem_filter.mp hr).2 (Nat.mod_eq_zero_of_dvd hrp)⟩)
      (fun r₁ hr₁ r₂ hr₂ heq => (Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp_odd)).pow j k).symm heq).eq_of_lt_of_lt
        (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1) (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1))
      (fun s hs => ⟨((inv2Mod p k) ^ j * s) % p ^ k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos k)), inv2_pow_mul_mod_ne hp hp_odd (Finset.mem_filter.mp hs).2 (by omega)⟩,
        mod_eq_of_zmod_eq (Finset.mem_range.mp (Finset.mem_filter.mp hs).1) (by
          rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← mul_assoc, ← mul_pow, Nat.cast_ofNat, two_mul_inv2_zmod hp_odd le_rfl, one_pow, one_mul])⟩)
      (fun _ _ => rfl)
  have hsum_dual : ∑ s ∈ coprimeModP p k, dualOp p k f s = ∑ u ∈ coprimeModP p (k - 1), f u := by
    unfold dualOp; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_ite_eq]; exact ite_eq_left (oddChildDest_mem_coprimeModP hp hp_odd (by omega : 1 ≤ k))
  have hqD_eq : (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) = q ^ D := by dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hgeom : ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) = (1 - q ^ D) / (1 - q) := by
    simp_rw [show ∀ j : ℕ, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) = q ^ j from fun j => by dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring]
    rw [geom_sum_eq hq1.ne]; field_simp [show q - 1 ≠ 0 by linarith, show 1 - q ≠ 0 by linarith]; ring
  unfold klCycleOp; dsimp only; rw [← Finset.mul_sum, Finset.sum_comm, hqD_eq]
  have hinner : ∑ j ∈ Finset.range D, ∑ r ∈ coprimeModP p k, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * dualOp p k f ((2 ^ j * r) % p ^ k) =
      (∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α)) * (((p : ℝ) / 2) ^ α * ∑ u ∈ coprimeModP p (k - 1), f u) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, hmul_bij j, hsum_dual]; ring
  rw [hinner, hgeom]
  have h1qD : 1 - q ^ D ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).ne'; have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have hmul : (1 - q)⁻¹ * ((p : ℝ) / 2) ^ α = (p : ℝ) * lamNorm p α := by
    have := congrArg (· * (lamNorm p α / (1 - q))) (branch_weight_div_lamNorm_eq hp.two_le hα); field_simp [(lamNorm_pos hp hα).ne', h1q] at this ⊢; linarith
  calc (1 - q ^ D)⁻¹ * ((1 - q ^ D) / (1 - q) * (((p : ℝ) / 2) ^ α * ∑ u ∈ coprimeModP p (k - 1), f u))
      = ((1 - q)⁻¹ * ((p : ℝ) / 2) ^ α) * ∑ u ∈ coprimeModP p (k - 1), f u := by field_simp [h1qD, h1q]
    _ = (p : ℝ) * lamNorm p α * ∑ u ∈ coprimeModP p (k - 1), f u := by rw [hmul]

/-- Exact non-negativity of `statMart p α M` on `coprimeModP p (1 + M)`. -/
theorem statMart_nonneg {p : ℕ} {α : ℝ} (hp : p.Prime) (hα : 0 < α) : ∀ M : ℕ, ∀ r ∈ coprimeModP p (1 + M), 0 ≤ statMart p α M r := by
  have hkl_nn : ∀ k f r, (∀ u ∈ coprimeModP p (k - 1), 0 ≤ f u) → 0 ≤ klCycleOp p k α f r := fun k f r hf => by
    unfold klCycleOp; have hD : (0 : ℝ) < (Nat.totient (p ^ k) : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (pow_pos hp.pos k))
    have hlt1 : (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun u hu => by split_ifs; exact hf u hu; exact le_rfl))
  intro M; induction M with
  | zero => exact fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => div_nonneg (hkl_nn 2 _ _ fun _ _ => zero_le_one) (lamNorm_pos hp hα).le)
  | succ M ih => exact fun r _ => div_nonneg (hkl_nn (2 + M) _ r fun u hu => ih u (by simpa [Nat.add_comm, show 2 + M - 1 = 1 + M by omega] using hu)) (lamNorm_pos hp hα).le

/-- Exact Haar mean conservation `E[statMart p α M] = 1` for all odd primes `p`, `α > 0`, `M : ℕ`. -/
theorem statMart_sum_eq_card {p : ℕ} {α : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) :
    ∀ M : ℕ, ∑ r ∈ coprimeModP p (1 + M), statMart p α M r = ((coprimeModP p (1 + M)).card : ℝ)
  | 0 => by
      have hfib : ∑ u ∈ coprimeModP p 1, ∑ j ∈ Finset.range p, klCycleOp p 2 α (fun _ => 1) (u + j * p) = ∑ r ∈ coprimeModP p 2, klCycleOp p 2 α (fun _ => 1) r := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun x _ => x.1 + x.2 * p)
          (fun ⟨u, j⟩ h => by
            rcases Finset.mem_product.mp h with ⟨hu, hj⟩; have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hu).1; have h2 := Finset.mem_range.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [pow_one] at h1; rw [pow_two]; nlinarith), by rw [Nat.add_mul_mod_self_right]; exact (Finset.mem_filter.mp hu).2⟩)
          (fun ⟨u₁, j₁⟩ h₁ ⟨u₂, j₂⟩ h₂ heq => by
            have hu₁ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).1; have hu₂ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).1
            rw [pow_one] at hu₁ hu₂
            have hum : u₁ = u₂ := by have := congrArg (· % p) heq; rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu₁, Nat.mod_eq_of_lt hu₂] at this
            subst hum; exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hp.pos (Nat.add_left_cancel heq)))
          (fun r hr => ⟨(r % p, r / p), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [pow_one]; exact Nat.mod_lt r hp.pos), by rw [Nat.mod_mod]; exact (Finset.mem_filter.mp hr).2⟩,
            Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [← pow_two]; exact Finset.mem_range.mp (Finset.mem_filter.mp hr).1))⟩, by dsimp only; rw [mul_comm, Nat.mod_add_div]⟩)
          (fun _ _ => rfl)
      unfold statMart; change ∑ r ∈ coprimeModP p 1, (p : ℝ)⁻¹ * ∑ j ∈ Finset.range p, klCycleOp p 2 α (fun _ => 1) (r + j * p) / lamNorm p α = ((coprimeModP p 1).card : ℝ)
      simp_rw [← Finset.sum_div]; rw [← Finset.mul_sum, ← Finset.sum_div, hfib, sum_klCycleOp_eq hp hp_odd (by decide) hα]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, show (2 : ℕ) - 1 = 1 by rfl]
      field_simp [(Nat.cast_pos.mpr hp.pos).ne', (lamNorm_pos hp hα).ne']
  | M + 1 => by
      unfold statMart
      rw [show 1 + (M + 1) = 2 + M by omega, ← Finset.sum_div, sum_klCycleOp_eq hp hp_odd (by omega) hα,
          show 2 + M - 1 = 1 + M by omega, statMart_sum_eq_card hp hp_odd hα M, show 2 + M = (1 + M) + 1 by omega, coprimeModP_card_step hp (by omega)]
      push_cast; field_simp [(lamNorm_pos hp hα).ne']

/-- Unique primitive-root branch pullback `φ_{p, M, i}(r)` hitting `2^j r mod p^{2+M}` for `j < p(p-1)`. -/
def klBranchMap (p M : ℕ) (i : Fin (p - 1)) (r : ℕ) : ℕ :=
  if h : ∃ w ∈ coprimeModP p (1 + M), w % p = i.val + 1 ∧ ∃ j < p * (p - 1), oddChildDest p 1 (2 + M) w = (2 ^ j * r) % p ^ (2 + M)
  then Classical.choose h else 0

private lemma exists_klBranch_hit {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (i : Fin (p - 1)) {r : ℕ} (hr : r ∈ coprimeModP p (2 + M)) :
    ∃ w ∈ coprimeModP p (1 + M), w % p = i.val + 1 ∧ ∃ j < p * (p - 1), oddChildDest p 1 (2 + M) w = (2 ^ j * r) % p ^ (2 + M) := by
  have : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  have h2u : IsUnit (2 : ZMod (p ^ 2)) := isUnit_two_zmod_pow hp_odd
  have hru : IsUnit (r : ZMod (p ^ 2)) := isUnit_of_mod_ne hp (Finset.mem_filter.mp hr).2
  have htu : IsUnit (((1 + p * (i.val + 1) : ℕ) : ZMod (p ^ 2))) := isUnit_of_mod_ne hp (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.one_lt]; decide)
  have hlt_i : 1 + p * (i.val + 1) < p ^ 2 := by
    rw [pow_two]; have h1 := Nat.mul_le_mul_left p (i.isLt : i.val + 1 ≤ p - 1)
    have h2 : p * (p - 1) + p = p * p := by rw [← Nat.mul_succ, show (p - 1).succ = p by have := hp.two_le; omega]
    have hp2 : 2 ≤ p := hp.two_le; linarith
  let f : Fin (p * (p - 1)) → (ZMod (p ^ 2))ˣ := fun j => h2u.unit ^ j.val
  have hcard : Fintype.card (Fin (p * (p - 1))) = Fintype.card (ZMod (p ^ 2))ˣ := by rw [Fintype.card_fin, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by decide)]; simp
  obtain ⟨j, hj⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun a b h => Fin.ext (eq_of_two_pow_eq_mod_sq hp_odd hord2 a.isLt b.isLt (by simpa [f] using congrArg Units.val h)), hcard⟩).2 (htu.unit * (h2u.unit * hru.unit)⁻¹)
  have hhit : (2 : ZMod (p ^ 2)) ^ (j.val + 1) * (r : ZMod (p ^ 2)) = ((1 + p * (i.val + 1) : ℕ) : ZMod (p ^ 2)) := by
    have hv : (2 : ZMod (p ^ 2)) ^ j.val = ((htu.unit * (h2u.unit * hru.unit)⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) := by simpa [f] using congrArg Units.val hj
    calc (2 : ZMod (p ^ 2)) ^ (j.val + 1) * (r : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) ^ j.val * ((2 : ZMod (p ^ 2)) * (r : ZMod (p ^ 2))) := by rw [pow_succ]; ring
      _ = ((htu.unit * (h2u.unit * hru.unit)⁻¹ * (h2u.unit * hru.unit) : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) := by rw [hv]; simp
      _ = ((1 + p * (i.val + 1) : ℕ) : ZMod (p ^ 2)) := by rw [inv_mul_cancel_right]; simp
  set s := (2 ^ j.val * r) % p ^ (2 + M)
  have h2s : (2 * s) % p ^ 2 = 1 + p * (i.val + 1) := mod_eq_of_zmod_eq hlt_i <| by
    have hm : (2 ^ j.val * r) % p ^ (2 + M) % p ^ 2 = (2 ^ j.val * r) % p ^ 2 := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : 2 ≤ 2 + M))
    rw [show ((2 * s : ℕ) : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) ^ (j.val + 1) * (r : ZMod (p ^ 2)) by dsimp [s]; rw [Nat.cast_mul, ← ZMod.natCast_mod ((2 ^ j.val * r) % p ^ (2 + M)) (p ^ 2), hm, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, pow_succ]; ring, hhit]
  set diff := (2 * s + p ^ (2 + M) - 1) % p ^ (2 + M)
  have h1le : 1 ≤ 2 * s + p ^ (2 + M) := by have := pow_pos hp.pos (2 + M); omega
  have hdm2 : diff % p ^ 2 = p * (i.val + 1) := by
    dsimp [diff]; rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : 2 ≤ 2 + M))]
    rcases Nat.pow_dvd_pow p (by omega : 2 ≤ 2 + M) with ⟨q, hq⟩
    have hdm : p ^ 2 * (2 * s / p ^ 2) + (1 + p * (i.val + 1)) = 2 * s := h2s ▸ Nat.div_add_mod (2 * s) (p ^ 2)
    have hsub : 2 * s + p ^ (2 + M) - 1 = p * (i.val + 1) + (2 * s / p ^ 2 + q) * p ^ 2 := by rw [hq, add_mul, mul_comm q (p ^ 2), mul_comm (2 * s / p ^ 2) (p ^ 2)]; omega
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hpd : p ∣ diff := Nat.dvd_of_mod_eq_zero (by have h := Nat.mod_mod_of_dvd diff (dvd_pow_self p (by decide : 2 ≠ 0)); rw [hdm2, Nat.mul_mod_right] at h; exact h.symm)
  set w := diff / p
  have hw_mod : w % p = i.val + 1 := by
    have hm := congrArg (· % p ^ 2) (Nat.mul_div_cancel' hpd); rw [hdm2] at hm
    rw [show p * w = p * (w % p) + (w / p) * p ^ 2 by have := Nat.div_add_mod w p; rw [pow_two]; nlinarith, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [pow_two]; nlinarith [Nat.mod_lt w hp.pos, hp.pos])] at hm
    exact Nat.eq_of_mul_eq_mul_left hp.pos hm
  have hw_mem : w ∈ coprimeModP p (1 + M) := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [show p ^ (1 + M) * p = p ^ (2 + M) by rw [← pow_succ]; congr 1; omega]; exact Nat.mod_lt _ (pow_pos hp.pos _))), by rw [hw_mod]; have := i.isLt; omega⟩
  have hdest : oddChildDest p 1 (2 + M) w = s := by
    have hz2 : ((p * w + 1 : ℕ) : ZMod (p ^ (2 + M))) = (2 : ZMod (p ^ (2 + M))) * (s : ZMod (p ^ (2 + M))) := by
      rw [Nat.mul_div_cancel' hpd]; dsimp [diff]; rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub h1le, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; simp
    have hz := (isUnit_two_zmod_pow (k := 2 + M) hp_odd).mul_left_cancel ((oddChildDest_mul2_eq_zmod hp hp_odd).trans hz2)
    have hdl := Finset.mem_range.mp (Finset.mem_filter.mp (oddChildDest_mem_coprimeModP hp hp_odd (k := 2 + M) (by omega) (u := w))).1
    exact ((ZMod.natCast_eq_natCast_iff _ _ (p ^ (2 + M))).mp hz).eq_of_lt_of_lt hdl (Nat.mod_lt _ (pow_pos hp.pos _))
  exact ⟨w, hw_mem, hw_mod, j.val, j.isLt, hdest⟩

/-- Exact properties of `klBranchMap` and exact `(p - 1)`-branch covering bound for every
primitive-root odd prime `p`, `M : ℕ`, `α > 0`, and non-negative `f`. -/
theorem klBranchMap_cover_and_fiber {p M : ℕ} {α : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hα : 0 < α) :
    (∀ i : Fin (p - 1), ∀ r ∈ coprimeModP p (2 + M), klBranchMap p M i r ∈ coprimeModP p (1 + M)) ∧
    (∀ y ∈ coprimeModP p (1 + M), ∑ i : Fin (p - 1), ((coprimeModP p (2 + M)).filter (fun r => klBranchMap p M i r = y)).card = p * (p - 1)) ∧
    (∀ f : ℕ → ℝ, (∀ w ∈ coprimeModP p (1 + M), 0 ≤ f w) → ∀ r ∈ coprimeModP p (2 + M),
      cMinBranch p (p - 1) α * ∑ i : Fin (p - 1), f (klBranchMap p M i r) ≤ klCycleOp p (2 + M) α f r / lamNorm p α) := by
  have hspec : ∀ (i : Fin (p - 1)) {r : ℕ}, r ∈ coprimeModP p (2 + M) →
      klBranchMap p M i r ∈ coprimeModP p (1 + M) ∧ (klBranchMap p M i r) % p = i.val + 1 ∧
      ∃ j < p * (p - 1), oddChildDest p 1 (2 + M) (klBranchMap p M i r) = (2 ^ j * r) % p ^ (2 + M) := fun i r hr => by
    have hex := exists_klBranch_hit hp hp_odd hord2 i hr
    have hsp := Classical.choose_spec hex; rwa [show klBranchMap p M i r = Classical.choose hex by unfold klBranchMap; exact dite_eq_left hex]
  have huniq_j : ∀ {r j₁ j₂ u₁ u₂ : ℕ}, r ∈ coprimeModP p (2 + M) → j₁ < p * (p - 1) → j₂ < p * (p - 1) →
      u₁ % p = u₂ % p → oddChildDest p 1 (2 + M) u₁ = (2 ^ j₁ * r) % p ^ (2 + M) →
      oddChildDest p 1 (2 + M) u₂ = (2 ^ j₂ * r) % p ^ (2 + M) → j₁ = j₂ := fun {r j₁ j₂ u₁ u₂} hr hj₁ hj₂ hum hd₁ hd₂ => by
    have hru : IsUnit (r : ZMod (p ^ 2)) := isUnit_of_mod_ne hp (Finset.mem_filter.mp hr).2
    have hzeq : ∀ u j, oddChildDest p 1 (2 + M) u = (2 ^ j * r) % p ^ (2 + M) → (2 : ZMod (p ^ 2)) ^ (j + 1) * (r : ZMod (p ^ 2)) = ((p * (u % p) + 1 : ℕ) : ZMod (p ^ 2)) := fun u j hd => by
      have h1 := congrArg (ZMod.castHom (Nat.pow_dvd_pow p (by omega : 2 ≤ 2 + M)) (ZMod (p ^ 2))) (oddChildDest_mul2_eq_zmod (p := p) (k := 2 + M) (u := u) hp hp_odd)
      rw [hd] at h1
      have hL : (ZMod.castHom (Nat.pow_dvd_pow p (by omega : 2 ≤ 2 + M)) (ZMod (p ^ 2)))
          ((2 : ZMod (p ^ (2 + M))) * (((2 ^ j * r) % p ^ (2 + M) : ℕ) : ZMod (p ^ (2 + M)))) = (2 : ZMod (p ^ 2)) ^ (j + 1) * (r : ZMod (p ^ 2)) := by
        simp only [map_mul, map_ofNat, map_natCast]
        rw [← ZMod.natCast_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : 2 ≤ 2 + M)), ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, pow_succ]; ring
      have hR : ((p * u + 1 : ℕ) : ZMod (p ^ 2)) = ((p * (u % p) + 1 : ℕ) : ZMod (p ^ 2)) := by
        rw [show p * u + 1 = p * (u % p) + 1 + (u / p) * p ^ 2 by have := Nat.div_add_mod u p; rw [pow_two]; nlinarith]; simp [Nat.cast_add, Nat.cast_mul]
      rw [hL, map_natCast, hR] at h1; exact h1
    exact eq_of_two_pow_eq_mod_sq hp_odd hord2 hj₁ hj₂ ((isUnit_two_zmod_pow hp_odd).mul_right_cancel
      (hru.mul_right_cancel (by have e1 := hzeq _ _ hd₁; have e2 := hzeq _ _ hd₂; rw [hum] at e1; simpa [pow_succ, mul_assoc] using e1.trans e2.symm)))
  refine ⟨fun i r hr => (hspec i hr).1, ?_, ?_⟩
  · intro y hy; have hmod_ne := (Finset.mem_filter.mp hy).2; have hmod_lt := Nat.mod_lt y hp.pos
    let i₀ : Fin (p - 1) := ⟨y % p - 1, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · set s := oddChildDest p 1 (2 + M) y
      have hsmem : s ∈ coprimeModP p (2 + M) := oddChildDest_mem_coprimeModP hp hp_odd (by omega)
      have hset : (coprimeModP p (2 + M)).filter (fun r => klBranchMap p M i₀ r = y) =
          (Finset.range (p * (p - 1))).image (fun j => ((inv2Mod p (2 + M)) ^ j * s) % p ^ (2 + M)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]; constructor
        · rintro ⟨hr, hby⟩; obtain ⟨j, hj, hd⟩ := (hspec i₀ hr).2.2; rw [hby] at hd
          refine ⟨j, hj, ?_⟩
          have hz : (((inv2Mod p (2 + M)) ^ j * s : ℕ) : ZMod (p ^ (2 + M))) = (r : ZMod (p ^ (2 + M))) := by
            have hd' : (s : ZMod (p ^ (2 + M))) = (2 : ZMod (p ^ (2 + M))) ^ j * (r : ZMod (p ^ (2 + M))) := by dsimp [s]; rw [hd, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            rw [Nat.cast_mul, Nat.cast_pow, hd', ← mul_assoc, ← mul_pow, mul_comm _ (2 : ZMod _), two_mul_inv2_zmod hp_odd le_rfl, one_pow, one_mul]
          exact mod_eq_of_zmod_eq (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) hz
        · rintro ⟨j, hj, rfl⟩
          have hrm : ((inv2Mod p (2 + M)) ^ j * s) % p ^ (2 + M) ∈ coprimeModP p (2 + M) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)), inv2_pow_mul_mod_ne hp hp_odd (Finset.mem_filter.mp hsmem).2 (by omega)⟩
          obtain ⟨hw_mem, hw_mod, j', hj', hd'⟩ := hspec i₀ hrm
          have hseq : s = (2 ^ j * (((inv2Mod p (2 + M)) ^ j * s) % p ^ (2 + M))) % p ^ (2 + M) := by
            have hz : (s : ZMod (p ^ (2 + M))) = ((2 ^ j * (((inv2Mod p (2 + M)) ^ j * s) % p ^ (2 + M)) : ℕ) : ZMod (p ^ (2 + M))) := by
              rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← mul_assoc, ← mul_pow, Nat.cast_ofNat, two_mul_inv2_zmod hp_odd le_rfl, one_pow, one_mul]
            exact (Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hsmem).1)).symm.trans ((ZMod.natCast_eq_natCast_iff _ _ (p ^ (2 + M))).mp hz)
          have hjeq := huniq_j hrm hj' hj (by rw [hw_mod]; dsimp [i₀]; omega) hd' hseq
          have h1M : 1 + M = 2 + M - 1 := by omega
          exact ⟨hrm, oddChildDest_injOn hp hp_odd (by omega) (h1M ▸ hw_mem) (h1M ▸ hy) (by rw [hd', hjeq, ← hseq])⟩
      rw [hset, Finset.card_image_of_injOn, Finset.card_range]
      intro j₁ hj₁ j₂ hj₂ heq
      have hsu : IsUnit (s : ZMod (p ^ 2)) := isUnit_of_mod_ne hp (Finset.mem_filter.mp hsmem).2
      have h2i2 : (2 : ZMod (p ^ 2)) * (inv2Mod p (2 + M) : ZMod (p ^ 2)) = 1 := two_mul_inv2_zmod hp_odd (by omega)
      have hpow_inv : (inv2Mod p (2 + M) : ZMod (p ^ 2)) ^ j₁ = (inv2Mod p (2 + M) : ZMod (p ^ 2)) ^ j₂ :=
        hsu.mul_right_cancel (by
          have hz := (ZMod.natCast_eq_natCast_iff _ _ (p ^ (2 + M))).mpr heq
          have h := congrArg (ZMod.castHom (Nat.pow_dvd_pow p (by omega : 2 ≤ 2 + M)) (ZMod (p ^ 2))) hz
          rw [map_natCast, map_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at h; exact h)
      have hiu : IsUnit ((inv2Mod p (2 + M) : ZMod (p ^ 2)) ^ j₁) := (Units.mkOfMulEqOne (inv2Mod p (2 + M) : ZMod (p ^ 2)) (2 : ZMod (p ^ 2)) (by rw [mul_comm]; exact h2i2)).isUnit.pow j₁
      exact eq_of_two_pow_eq_mod_sq hp_odd hord2 (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂)
        (hiu.mul_right_cancel (by rw [← mul_pow, h2i2, one_pow, hpow_inv, ← mul_pow, h2i2, one_pow]))
    · exact fun i _ hne => by rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun r hr heq => hne (Fin.ext (by have := (hspec i hr).2.1; rw [heq] at this; dsimp [i₀]; omega))
    · exact fun hn => absurd (Finset.mem_univ i₀) hn
  · intro f hf r hr
    choose j hj_lt hdest using fun i : Fin (p - 1) => (hspec i hr).2.2
    have hD_ge : p * (p - 1) ≤ Nat.totient (p ^ (2 + M)) := by
      rw [Nat.totient_prime_pow hp (by omega)]; have : p ≤ p ^ (2 + M - 1) := by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ 2 + M - 1)
      nlinarith
    have hj_inj : Function.Injective j := fun i₁ i₂ heq => by
      have h1M : 1 + M = 2 + M - 1 := by omega
      have hweq := oddChildDest_injOn hp hp_odd (by omega) (h1M ▸ (hspec i₁ hr).1) (h1M ▸ (hspec i₂ hr).1) (by rw [hdest i₁, hdest i₂, heq])
      exact Fin.ext (by have hm1 := (hspec i₁ hr).2.1; have hm2 := (hspec i₂ hr).2.1; rw [hweq] at hm1; omega)
    let term : ℕ → ℝ := fun m => (2 : ℝ) ^ (-((m : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * dualOp p (2 + M) f ((2 ^ m * r) % p ^ (2 + M))
    have hsub_sum : ∑ i : Fin (p - 1), term (j i) ≤ ∑ m ∈ Finset.range (Nat.totient (p ^ (2 + M))), term m := by
      rw [← Finset.sum_image (f := term) (fun a _ b _ h => hj_inj h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩; exact Finset.mem_range.mpr (lt_of_lt_of_le (hj_lt i) hD_ge))
        (fun m _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun u hu => by split_ifs; exact hf u (by simpa [show 2 + M - 1 = 1 + M by omega] using hu); exact le_rfl))
    have hterm_ge : ∀ i : Fin (p - 1), cMinBranch p (p - 1) α * f (klBranchMap p M i r) ≤ term (j i) / lamNorm p α := fun i => by
      dsimp [term]; rw [← hdest i, dualOp_oddChildDest_eq hp hp_odd (by omega) (by simpa [show 2 + M - 1 = 1 + M by omega] using (hspec i hr).1)]
      rw [show (2 : ℝ) ^ (-((j i : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * f (klBranchMap p M i r) / lamNorm p α = ((p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-((j i : ℕ) : ℝ) * α)) * f (klBranchMap p M i r) by rw [← branch_weight_div_lamNorm_eq hp.two_le hα]; ring]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        (mul_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)).le))) (hf _ (hspec i hr).1)
      have : ((j i : ℕ) : ℝ) ≤ ((p * (p - 1) - 1 : ℕ) : ℝ) := by exact_mod_cast (by have := hj_lt i; omega : j i ≤ p * (p - 1) - 1)
      nlinarith
    have hfac_ge1 : 1 ≤ (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (2 + M)) : ℕ) : ℝ) * α))⁻¹ := by
      have hDp : (0 : ℝ) < (Nat.totient (p ^ (2 + M)) : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (pow_pos hp.pos _))
      have hqD := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by nlinarith : -((Nat.totient (p ^ (2 + M)) : ℕ) : ℝ) * α < 0)
      have hqDp : 0 < (2 : ℝ) ^ (-((Nat.totient (p ^ (2 + M)) : ℕ) : ℝ) * α) := Real.rpow_pos_of_pos (by norm_num) _
      exact (one_le_inv₀ (by linarith)).mpr (by linarith)
    have hsum_nn : 0 ≤ (∑ m ∈ Finset.range (Nat.totient (p ^ (2 + M))), term m) / lamNorm p α :=
      div_nonneg (Finset.sum_nonneg fun m _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun u hu => by split_ifs; exact hf u (by simpa [show 2 + M - 1 = 1 + M by omega] using hu); exact le_rfl)) (lamNorm_pos hp hα).le
    unfold klCycleOp
    calc cMinBranch p (p - 1) α * ∑ i : Fin (p - 1), f (klBranchMap p M i r) = ∑ i : Fin (p - 1), cMinBranch p (p - 1) α * f (klBranchMap p M i r) := Finset.mul_sum ..
      _ ≤ (∑ i : Fin (p - 1), term (j i)) / lamNorm p α := by rw [Finset.sum_div]; exact Finset.sum_le_sum fun i _ => hterm_ge i
      _ ≤ (∑ m ∈ Finset.range (Nat.totient (p ^ (2 + M))), term m) / lamNorm p α := div_le_div_of_nonneg_right hsub_sum (lamNorm_pos hp hα).le
      _ ≤ (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (2 + M)) : ℕ) : ℝ) * α))⁻¹ * (∑ m ∈ Finset.range (Nat.totient (p ^ (2 + M))), term m) / lamNorm p α := by
            rw [mul_div_assoc]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac_ge1 hsum_nn

/-! ## 3. Principal Bundled Theorem (`SB #675`), Certified `p = 3, 5` Instances & Non-Vacuity -/
/-- Exact `c_min` rational specialisations matching the `R20-A` SymPy oracle. -/
theorem cMinBranch_certified_values : cMinBranch 3 2 1 = 3 / 64 ∧ cMinBranch 3 2 2 = 9 / 4096 ∧ cMinBranch 5 4 1 = 5 / 1048576 := by
  unfold cMinBranch; refine ⟨?_, ?_, ?_⟩ <;> norm_num [Real.rpow_neg]
/-- **Principal `SB #675` (`krasikov_martingale_sublevel_intersection_core`):** exact `r`-step sublevel
inclusion, `(p - 1)^r` branch-sum invariance, `c_min`-slack covering bounds, and `c_min * (p - 1) ≤ 1`
on `statMart p α` (`collatz_conjecture_closed = false`; no `β_r ≥ 1 + ε` claim). -/
theorem krasikov_martingale_sublevel_intersection_core {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hα : 0 < α) (M r : ℕ) (t : ℝ) :
    let Ω : ℕ → Finset ℕ := fun n => coprimeModP p (1 + n)
    let φ : ℕ → Fin (p - 1) → ℕ → ℕ := fun n i x => klBranchMap p n i x
    let c := cMinBranch p (p - 1) α
    sublevelSet (Ω (M + r)) (statMart p α (M + r)) (c ^ r * t) ⊆ rStepIntersection Ω φ M r (statMart p α M) t ∧
    (∑ x ∈ Ω (M + r), ∑ ω : Fin r → Fin (p - 1), statMart p α M (branchPath φ M r ω x) = ((p * (p - 1) : ℕ) : ℝ) ^ r * ((Ω M).card : ℝ)) ∧
    sublevelProb (Ω (M + r)) (statMart p α (M + r)) (c ^ r * t) ≤ ((rStepIntersection Ω φ M r (statMart p α M) t).card : ℝ) / ((Ω (M + r)).card : ℝ) ∧
    ((rStepIntersection Ω φ M r (statMart p α M) t).card : ℝ) / ((Ω (M + r)).card : ℝ) ≤ sublevelProb (Ω M) (statMart p α M) t ∧
    c * ((p - 1 : ℕ) : ℝ) ≤ 1 := by
  have hd : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hK : 1 ≤ p * (p - 1) := Nat.mul_pos hp.pos hd
  have hmaps : ∀ n i, ∀ x ∈ coprimeModP p (1 + (n + 1)), klBranchMap p n i x ∈ coprimeModP p (1 + n) := fun n i x hx => (klBranchMap_cover_and_fiber hp hp_odd hord2 hα).1 i x (by simpa [show 1 + (n + 1) = 2 + n by omega] using hx)
  have hbal : ∀ n, ∀ y ∈ coprimeModP p (1 + n), ∑ i : Fin (p - 1), ((coprimeModP p (1 + (n + 1))).filter (fun x => klBranchMap p n i x = y)).card = p * (p - 1) := fun n y hy => by simpa [show 1 + (n + 1) = 2 + n by omega] using (klBranchMap_cover_and_fiber hp hp_odd hord2 hα).2.1 y hy
  have hcard : ∀ n, ((coprimeModP p (1 + (n + 1))).card : ℝ) * ((p - 1 : ℕ) : ℝ) = ((p * (p - 1) : ℕ) : ℝ) * ((coprimeModP p (1 + n)).card : ℝ) := fun n => by rw [show 1 + (n + 1) = (1 + n) + 1 by omega, coprimeModP_card_step hp (by omega)]; push_cast; ring
  have hstep : ∀ n, ∀ x ∈ coprimeModP p (1 + (n + 1)), cMinBranch p (p - 1) α * ∑ i : Fin (p - 1), statMart p α n (klBranchMap p n i x) ≤ statMart p α (n + 1) x := fun n x hx => (klBranchMap_cover_and_fiber hp hp_odd hord2 hα).2.2 (statMart p α n) (statMart_nonneg hp hα n) x (by simpa [show 1 + (n + 1) = 2 + n by omega] using hx)
  have hΩ_ne : ∀ n, (coprimeModP p (1 + n)).Nonempty := fun n => ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (one_lt_pow₀ hp.one_lt (by omega)), by rw [Nat.mod_eq_of_lt hp.one_lt]; decide⟩⟩
  have hcov := rStep_cmin_slack_covering_bounds hd hK (cMinBranch_pos hp.two_le hα) hmaps hbal hcard (statMart_nonneg hp hα) hstep M r (hΩ_ne M) t
  have hinv := rStep_branch_sum_martingale_invariance hmaps hbal M (statMart p α M) r; rw [statMart_sum_eq_card hp hp_odd hα M] at hinv
  have hcd : cMinBranch p (p - 1) α * ((p - 1 : ℕ) : ℝ) ≤ 1 := by
    have h1 := (rStep_cmin_slack_covering_bounds hd hK (cMinBranch_pos hp.two_le hα) hmaps hbal hcard (statMart_nonneg hp hα) hstep M 1 (hΩ_ne M) t).2.2.1
    rw [statMart_sum_eq_card hp hp_odd hα M, statMart_sum_eq_card hp hp_odd hα (M + 1), div_self (Nat.cast_pos.mpr (hΩ_ne (M + 1)).card_pos).ne', mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (hΩ_ne M).card_pos).ne', pow_one] at h1; exact h1
  exact ⟨rStep_sublevel_subset_iInter (cMinBranch_pos hp.two_le hα) hmaps (statMart_nonneg hp hα) hstep M r t, hinv, hcov.1, hcov.2.1, hcd⟩
/-- Certified `p = 3` (`d₀ = 2`) and `p = 5` (`d₀ = 4`) primitive-root branch instances with non-vacuity witness. -/
theorem krasikov_martingale_sublevel_p3_p5_nonvacuous (α : ℝ) (hα : 0 < α) (M r : ℕ) (t : ℝ) :
    (sublevelSet (coprimeModP 3 (1 + (M + r))) (statMart 3 α (M + r)) (cMinBranch 3 2 α ^ r * t) ⊆ rStepIntersection (fun n => coprimeModP 3 (1 + n)) (fun n i x => klBranchMap 3 n i x) M r (statMart 3 α M) t) ∧
    (sublevelSet (coprimeModP 5 (1 + (M + r))) (statMart 5 α (M + r)) (cMinBranch 5 4 α ^ r * t) ⊆ rStepIntersection (fun n => coprimeModP 5 (1 + n)) (fun n i x => klBranchMap 5 n i x) M r (statMart 5 α M) t) ∧
    (∃ t₀ : ℝ, 0 < t₀ ∧ (sublevelSet (coprimeModP 3 (1 + 1)) (statMart 3 1 1) (cMinBranch 3 2 1 * t₀)).Nonempty) := by
  refine ⟨(krasikov_martingale_sublevel_intersection_core (by decide) (by decide) orderOf_two_mod_three_sq hα M r t).1, (krasikov_martingale_sublevel_intersection_core (by decide) (by decide) orderOf_two_mod_five_sq hα M r t).1, ?_⟩
  have h1_mem : (1 : ℕ) ∈ coprimeModP 3 2 := by decide
  refine ⟨(statMart 3 1 1 1 + 1) / cMinBranch 3 2 1, div_pos (by linarith [statMart_nonneg (p := 3) (α := 1) (by decide) one_pos 1 1 h1_mem]) (cMinBranch_pos (by decide) one_pos),
    ⟨1, Finset.mem_filter.mpr ⟨h1_mem, by rw [mul_div_cancel₀ _ (cMinBranch_pos (by decide) one_pos).ne']; linarith⟩⟩⟩

end
end CollatzAnalytic.KrasikovMartingaleSublevelIntersection
/- APAF Bioinformatics | KrasikovMartingaleSublevelIntersection.lean | Approved | 2026-12-26 -/
