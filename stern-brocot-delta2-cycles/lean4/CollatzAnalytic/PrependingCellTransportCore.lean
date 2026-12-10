/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.WassersteinIntervalCore

/-!
# Supporting Core: `3^a`-Cell Partition, Abel Summation, & `W₁` Convexity (`Track 27A-1`)

Isolates the non-Fourier real-line `3^a`-cell transport lemmas:
1. `realCell`, `cellMass`, `cellTV`, `w1CellDist`, and `w1CellDist_le_cellTV`.
2. `w1Dist_convex_combo` for arbitrary finite convex mixtures on `ZMod (2 ^ L)`.
3. `w1Dist_le_cell_mesh_add_w1CellDist`: Abel summation by parts proving
   `w1Dist L μ ≤ 2 / 3^a + w1CellDist a L μ + 3^a / 2^L` for every `IsProbWeight L μ`.
-/

namespace CollatzAnalytic.PrependingCellTransportCore

open scoped BigOperators
open Real
open CollatzAnalytic.WassersteinIntervalCore

private instance instNeZeroTwoPowPCT (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-- Index of `[r / 3^a, (r + 1) / 3^a)` containing `x.val / 2^L`. -/
def realCell (a L : ℕ) (x : ZMod (2 ^ L)) : ℕ :=
  (3 ^ a * x.val) / 2 ^ L

lemma realCell_lt (a L : ℕ) (x : ZMod (2 ^ L)) : realCell a L x < 3 ^ a := by
  unfold realCell
  rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0 < 2) L)]
  exact Nat.mul_lt_mul_of_pos_left x.val_lt (pow_pos (by decide : 0 < 3) a)

lemma gridPt_sub_realCell_bounds (a L : ℕ) (x : ZMod (2 ^ L)) :
    0 ≤ gridPt L x - (realCell a L x : ℝ) / (3 ^ a : ℝ) ∧
    gridPt L x - (realCell a L x : ℝ) / (3 ^ a : ℝ) < 1 / (3 ^ a : ℝ) := by
  unfold gridPt realCell
  have h2L : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  have h3a : (0 : ℝ) < (3 ^ a : ℝ) := by positivity
  have hdiv : 3 ^ a * x.val = ((3 ^ a * x.val) / 2 ^ L) * 2 ^ L + (3 ^ a * x.val) % 2 ^ L := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod (3 ^ a * x.val) (2 ^ L)).symm
  have hrem_nn : (0 : ℝ) ≤ (((3 ^ a * x.val) % 2 ^ L : ℕ) : ℝ) := Nat.cast_nonneg _
  have hrem_lt : (((3 ^ a * x.val) % 2 ^ L : ℕ) : ℝ) < (2 ^ L : ℝ) := by
    exact_mod_cast Nat.mod_lt _ (pow_pos (by decide : 0 < 2) L)
  have hnat_real : (3 ^ a : ℝ) * (x.val : ℝ) =
      (((3 ^ a * x.val) / 2 ^ L : ℕ) : ℝ) * (2 ^ L : ℝ) + (((3 ^ a * x.val) % 2 ^ L : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  have hdiff : (x.val : ℝ) / (2 ^ L : ℝ) - (((3 ^ a * x.val) / 2 ^ L : ℕ) : ℝ) / (3 ^ a : ℝ) =
      (((3 ^ a * x.val) % 2 ^ L : ℕ) : ℝ) / ((2 ^ L : ℝ) * (3 ^ a : ℝ)) := by
    field_simp [h2L.ne', h3a.ne']
    linarith
  rw [hdiff]
  refine ⟨div_nonneg hrem_nn (by positivity), ?_⟩
  rw [div_lt_div_iff₀ (by positivity) h3a]
  nlinarith

/-- Total weight of `μ` on cell `r < 3^a`. -/
noncomputable def cellMass (a L : ℕ) (μ : ZMod (2 ^ L) → ℝ) (r : ℕ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r), μ x

lemma sum_cellMass {a L : ℕ} {μ : ZMod (2 ^ L) → ℝ} (hsum : ∑ x : ZMod (2 ^ L), μ x = 1) :
    ∑ r ∈ Finset.range (3 ^ a), cellMass a L μ r = 1 := by
  unfold cellMass
  rw [← Finset.sum_biUnion]
  · have huniv : (Finset.range (3 ^ a)).biUnion
        (fun r => Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r)) = Finset.univ := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => ⟨realCell a L x, realCell_lt a L x, rfl⟩⟩
    rw [huniv, hsum]
  · intro r₁ _ r₂ _ hne
    exact Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (h1.symm.trans h2)

/-- Total variation distance on `3^a` cells relative to uniform `1 / 3^a`. -/
noncomputable def cellTV (a L : ℕ) (μ : ZMod (2 ^ L) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ r ∈ Finset.range (3 ^ a), |cellMass a L μ r - 1 / (3 ^ a : ℝ)|

/-- Discrete `W₁` cell CDF distance on `3^a` cells relative to uniform `1 / 3^a`. -/
noncomputable def w1CellDist (a L : ℕ) (μ : ZMod (2 ^ L) → ℝ) : ℝ :=
  (1 / (3 ^ a : ℝ)) *
    ∑ j ∈ Finset.range (3 ^ a), |∑ r ∈ Finset.range (j + 1), (cellMass a L μ r - 1 / (3 ^ a : ℝ))|

lemma w1CellDist_le_cellTV {a L : ℕ} {μ : ZMod (2 ^ L) → ℝ} (hμ : IsProbWeight L μ) :
    w1CellDist a L μ ≤ cellTV a L μ := by
  have hq_r : (0 : ℝ) < (3 ^ a : ℝ) := by positivity
  let d : ℕ → ℝ := fun r => cellMass a L μ r - 1 / (3 ^ a : ℝ)
  have hd_sum : ∑ r ∈ Finset.range (3 ^ a), d r = 0 := by
    dsimp [d]
    rw [Finset.sum_sub_distrib, sum_cellMass hμ.2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; field_simp [hq_r.ne']; ring
  have hj_le : ∀ j ∈ Finset.range (3 ^ a), |∑ r ∈ Finset.range (j + 1), d r| ≤ cellTV a L μ := by
    intro j hj
    have hjq : j < 3 ^ a := Finset.mem_range.mp hj
    have hsplit : Finset.range (3 ^ a) = Finset.range (j + 1) ∪ Finset.Ico (j + 1) (3 ^ a) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) (3 ^ a)) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2; simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega
    have hzero : (∑ r ∈ Finset.range (j + 1), d r) + ∑ r ∈ Finset.Ico (j + 1) (3 ^ a), d r = 0 := by
      rw [← Finset.sum_union hdisj, ← hsplit]; exact hd_sum
    have hneg : ∑ r ∈ Finset.range (j + 1), d r = -(∑ r ∈ Finset.Ico (j + 1) (3 ^ a), d r) := by linarith
    have h1 : |∑ r ∈ Finset.range (j + 1), d r| ≤ ∑ r ∈ Finset.range (j + 1), |d r| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : |∑ r ∈ Finset.range (j + 1), d r| ≤ ∑ r ∈ Finset.Ico (j + 1) (3 ^ a), |d r| := by
      rw [hneg, abs_neg]; exact Finset.abs_sum_le_sum_abs _ _
    have hsum_abs : (∑ r ∈ Finset.range (j + 1), |d r|) + ∑ r ∈ Finset.Ico (j + 1) (3 ^ a), |d r| =
        ∑ r ∈ Finset.range (3 ^ a), |d r| := by
      rw [← Finset.sum_union hdisj, ← hsplit]
    unfold cellTV
    change |∑ r ∈ Finset.range (j + 1), d r| ≤ (1 / 2 : ℝ) * ∑ r ∈ Finset.range (3 ^ a), |d r|
    linarith
  unfold w1CellDist
  calc (1 / (3 ^ a : ℝ)) * ∑ j ∈ Finset.range (3 ^ a), |∑ r ∈ Finset.range (j + 1), d r|
      ≤ (1 / (3 ^ a : ℝ)) * ∑ _j ∈ Finset.range (3 ^ a), cellTV a L μ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hj_le) (by positivity)
    _ = cellTV a L μ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; field_simp [hq_r.ne']

lemma w1Dist_convex_combo {ι : Type*} (I : Finset ι) (L : ℕ) (p : ι → ℝ)
    (μ : ι → ZMod (2 ^ L) → ℝ) (hp_nn : ∀ i ∈ I, 0 ≤ p i) (hp_sum : ∑ i ∈ I, p i = 1)
    (hμ : ∀ i ∈ I, IsProbWeight L (μ i)) :
    w1Dist L (fun x => ∑ i ∈ I, p i * μ i x) ≤ ∑ i ∈ I, p i * w1Dist L (μ i) := by
  have hrhs_nn : 0 ≤ ∑ i ∈ I, p i * w1Dist L (μ i) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hp_nn i hi) (w1Dist_nonneg L (μ i))
  refine w1Dist_le_of_forall hrhs_nn fun g hg => ?_
  have h1 : expectGrid L (fun x => ∑ i ∈ I, p i * μ i x) g =
      ∑ i ∈ I, p i * expectGrid L (μ i) g := by
    unfold expectGrid
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h2 : unifGrid L g = ∑ i ∈ I, p i * unifGrid L g := by
    calc unifGrid L g = (∑ i ∈ I, p i) * unifGrid L g := by rw [hp_sum, one_mul]
      _ = ∑ i ∈ I, p i * unifGrid L g := Finset.sum_mul _ _ _
  have hexp : expectGrid L (fun x => ∑ i ∈ I, p i * μ i x) g - unifGrid L g =
      ∑ i ∈ I, p i * (expectGrid L (μ i) g - unifGrid L g) := by
    conv_lhs => rw [h1, h2]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp]
  calc |∑ i ∈ I, p i * (expectGrid L (μ i) g - unifGrid L g)|
      ≤ ∑ i ∈ I, |p i * (expectGrid L (μ i) g - unifGrid L g)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ I, p i * |expectGrid L (μ i) g - unifGrid L g| := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [abs_mul, abs_of_nonneg (hp_nn i hi)]
    _ ≤ ∑ i ∈ I, p i * w1Dist L (μ i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact mul_le_mul_of_nonneg_left (abs_expectGrid_sub_unifGrid_le_w1Dist (hμ i hi) hg) (hp_nn i hi)

private lemma realCell_unif_card_diff_le (a L r : ℕ) (hr : r < 3 ^ a) :
    |((Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r)).card : ℝ) / (2 ^ L : ℝ) -
        1 / (3 ^ a : ℝ)| ≤ 1 / (2 ^ L : ℝ) := by
  let q := 3 ^ a
  let n2 := 2 ^ L
  have hq : 0 < q := pow_pos (by decide : 0 < 3) a
  have hn2 : 0 < n2 := pow_pos (by decide : 0 < 2) L
  let lo : ℕ := (r * n2 + q - 1) / q
  let hi : ℕ := ((r + 1) * n2 + q - 1) / q
  have hlo_bounds : r * n2 ≤ q * lo ∧ q * lo ≤ r * n2 + q - 1 := by
    have hrem := (Nat.div_add_mod (r * n2 + q - 1) q).symm
    change r * n2 + q - 1 = q * lo + (r * n2 + q - 1) % q at hrem
    have hm := Nat.mod_lt (r * n2 + q - 1) hq
    omega
  have hhi_bounds : (r + 1) * n2 ≤ q * hi ∧ q * hi ≤ (r + 1) * n2 + q - 1 := by
    have hrem := (Nat.div_add_mod ((r + 1) * n2 + q - 1) q).symm
    change (r + 1) * n2 + q - 1 = q * hi + ((r + 1) * n2 + q - 1) % q at hrem
    have hm := Nat.mod_lt ((r + 1) * n2 + q - 1) hq
    omega
  have hfilt : (Finset.univ.filter (fun x : ZMod n2 => realCell a L x = r)).card =
      (Finset.Ico lo hi).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ (fun _ _ _ _ h => by apply ZMod.val_injective; exact h) ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hx_eq : (q * x.val) / n2 = r := hx.2
      have hdiv_x := (Nat.div_add_mod (q * x.val) n2).symm
      rw [hx_eq, mul_comm n2 r] at hdiv_x
      have hrem_x := Nat.mod_lt (q * x.val) hn2
      have h1 : r * n2 ≤ q * x.val := by omega
      have h2 : q * x.val < (r + 1) * n2 := by rw [Nat.succ_mul]; omega
      have hlo : lo ≤ x.val := by
        by_contra hlt
        have : q * x.val + q ≤ q * lo := by
          have : x.val + 1 ≤ lo := not_le.mp hlt
          nlinarith
        omega
      have hhi : x.val < hi := by
        by_contra hge
        have : q * hi ≤ q * x.val := Nat.mul_le_mul_left q (not_lt.mp hge)
        omega
      exact Finset.mem_Ico.mpr ⟨hlo, hhi⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hhi_le : hi ≤ n2 := by
        have hrmul : (r + 1) * n2 ≤ q * n2 := Nat.mul_le_mul_right n2 hr
        have hq_hi : q * hi ≤ q * n2 + q - 1 := by omega
        by_contra hgt
        have hmul : q * (n2 + 1) ≤ q * hi := Nat.mul_le_mul_left q (not_le.mp hgt)
        have : q * (n2 + 1) = q * n2 + q := by ring
        omega
      have hk_lt : k < n2 := lt_of_lt_of_le hk.2 hhi_le
      refine ⟨(k : ZMod n2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hkval : ((k : ZMod n2)).val = k := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt]
        change (q * ((k : ZMod n2)).val) / n2 = r
        rw [hkval]
        have hlo_mul : r * n2 ≤ q * k := le_trans hlo_bounds.1 (Nat.mul_le_mul_left q hk.1)
        have hhi_mul : q * k < (r + 1) * n2 := by
          have h1 : q * (k + 1) ≤ q * hi := Nat.mul_le_mul_left q hk.2
          have h2 : q * (k + 1) = q * k + q := by ring
          omega
        exact Nat.div_eq_of_lt_le hlo_mul hhi_mul
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt]
  rw [hfilt, Nat.card_Ico]
  have hlo_le_hi : lo ≤ hi := by
    have : q * lo < q * hi + q := by rw [Nat.succ_mul] at hhi_bounds; omega
    by_contra hgt
    have : hi + 1 ≤ lo := not_le.mp hgt
    nlinarith
  have hq_real : (0 : ℝ) < (q : ℝ) := by positivity
  have hn2_real : (0 : ℝ) < (n2 : ℝ) := by positivity
  have hcard_mul : |(q : ℝ) * ((hi - lo : ℕ) : ℝ) - (n2 : ℝ)| ≤ (q : ℝ) := by
    have hcast : ((hi - lo : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) := Nat.cast_sub hlo_le_hi
    rw [hcast, mul_sub]
    have ha1 : (r : ℝ) * (n2 : ℝ) ≤ (q : ℝ) * (lo : ℝ) := by exact_mod_cast hlo_bounds.1
    have ha2 : (q : ℝ) * (lo : ℝ) ≤ (r : ℝ) * (n2 : ℝ) + (q : ℝ) - 1 := by
      have : (q * lo + 1 : ℕ) ≤ r * n2 + q := by omega
      have hre : ((q * lo + 1 : ℕ) : ℝ) ≤ ((r * n2 + q : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hre; linarith
    have hb1 : ((r : ℝ) + 1) * (n2 : ℝ) ≤ (q : ℝ) * (hi : ℝ) := by exact_mod_cast hhi_bounds.1
    have hb2 : (q : ℝ) * (hi : ℝ) ≤ ((r : ℝ) + 1) * (n2 : ℝ) + (q : ℝ) - 1 := by
      have : (q * hi + 1 : ℕ) ≤ (r + 1) * n2 + q := by omega
      have hre : ((q * hi + 1 : ℕ) : ℝ) ≤ (((r + 1) * n2 + q : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hre; linarith
    rw [abs_le]; constructor <;> linarith
  have hq_cast : (q : ℝ) = (3 ^ a : ℝ) := by dsimp [q]; push_cast; rfl
  have hn2_cast : (n2 : ℝ) = (2 ^ L : ℝ) := by dsimp [n2]; push_cast; rfl
  have hdiv_eq : ((hi - lo : ℕ) : ℝ) / (2 ^ L : ℝ) - 1 / (3 ^ a : ℝ) =
      ((q : ℝ) * ((hi - lo : ℕ) : ℝ) - (n2 : ℝ)) / ((q : ℝ) * (n2 : ℝ)) := by
    rw [← hq_cast, ← hn2_cast]; field_simp [hq_real.ne', hn2_real.ne']
  rw [hdiv_eq, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) * (n2 : ℝ))]
  calc |(q : ℝ) * ((hi - lo : ℕ) : ℝ) - (n2 : ℝ)| / ((q : ℝ) * (n2 : ℝ))
      ≤ (q : ℝ) / ((q : ℝ) * (n2 : ℝ)) := div_le_div_of_nonneg_right hcard_mul (by positivity)
    _ = 1 / (2 ^ L : ℝ) := by rw [← hn2_cast]; field_simp [hq_real.ne', hn2_real.ne']

lemma w1Dist_le_cell_mesh_add_w1CellDist (a L : ℕ) {μ : ZMod (2 ^ L) → ℝ}
    (hμ : IsProbWeight L μ) :
    w1Dist L μ ≤ 2 / (3 ^ a : ℝ) + w1CellDist a L μ + (3 ^ a : ℝ) / (2 ^ L : ℝ) := by
  have hq_pos : 0 < 3 ^ a := pow_pos (by decide : 0 < 3) a
  have hq_r : (0 : ℝ) < (3 ^ a : ℝ) := by positivity
  have h2L_r : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  have hrhs_nn : 0 ≤ 2 / (3 ^ a : ℝ) + w1CellDist a L μ + (3 ^ a : ℝ) / (2 ^ L : ℝ) := by
    unfold w1CellDist
    exact add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))) (by positivity)
  refine w1Dist_le_of_forall hrhs_nn fun g hg => ?_
  let g' : ℝ → ℝ := fun t => g t - g 0
  have hg'_lip : IsOneLip g' := fun u v hu0 hu1 hv0 hv1 => by
    dsimp [g']; rw [sub_sub_sub_cancel_right]; exact hg u v hu0 hu1 hv0 hv1
  have hg'_bd : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |g' t| ≤ 1 := fun t ht0 ht1 => by
    dsimp [g']; calc |g t - g 0| ≤ |t - 0| := hg t 0 ht0 ht1 (by norm_num) (by norm_num)
      _ = t := by rw [sub_zero, abs_of_nonneg ht0]
      _ ≤ 1 := ht1
  have hshift : expectGrid L μ g - unifGrid L g = expectGrid L μ g' - unifGrid L g' := by
    dsimp [g']; rw [expectGrid_sub_const hμ g (g 0), unifGrid_sub_const]; ring
  rw [hshift]
  let c : ℕ → ℝ := fun r => (r : ℝ) / (3 ^ a : ℝ)
  let u : ℕ → ℝ := fun r =>
    ((Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r)).card : ℝ) / (2 ^ L : ℝ)
  have hc_mem : ∀ r < 3 ^ a, 0 ≤ c r ∧ c r ≤ 1 := fun r hr => by
    dsimp [c]; refine ⟨div_nonneg (Nat.cast_nonneg r) hq_r.le, ?_⟩
    rw [div_le_one hq_r]; exact_mod_cast le_of_lt hr
  have hmesh1 : |expectGrid L μ g' - ∑ r ∈ Finset.range (3 ^ a), cellMass a L μ r * g' (c r)| ≤
      1 / (3 ^ a : ℝ) := by
    have hsplit : expectGrid L μ g' =
        ∑ r ∈ Finset.range (3 ^ a), ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r),
          μ x * g' (gridPt L x) := by
      unfold expectGrid
      rw [← Finset.sum_biUnion]
      · have huniv : (Finset.range (3 ^ a)).biUnion
            (fun r => Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r)) = Finset.univ := by
          ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ => trivial, fun _ => ⟨realCell a L x, realCell_lt a L x, rfl⟩⟩
        rw [huniv]
      · intro r₁ _ r₂ _ hne; exact Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (h1.symm.trans h2)
    have hsub : expectGrid L μ g' - ∑ r ∈ Finset.range (3 ^ a), cellMass a L μ r * g' (c r) =
        ∑ r ∈ Finset.range (3 ^ a), ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r),
          μ x * (g' (gridPt L x) - g' (c r)) := by
      rw [hsplit, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold cellMass; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsub]
    calc |∑ r ∈ Finset.range (3 ^ a), ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r),
            μ x * (g' (gridPt L x) - g' (c r))|
        ≤ ∑ r ∈ Finset.range (3 ^ a), ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r),
            |μ x * (g' (gridPt L x) - g' (c r))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ r ∈ Finset.range (3 ^ a), ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r),
            μ x * (1 / (3 ^ a : ℝ)) := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun x hx => ?_
          have hrx : realCell a L x = r := (Finset.mem_filter.mp hx).2
          have hx_icc := gridPt_mem_Icc L x
          have hc_icc := hc_mem r (Finset.mem_range.mp hr)
          have hbd := gridPt_sub_realCell_bounds a L x
          rw [hrx] at hbd
          have hlip := hg'_lip _ _ hx_icc.1 hx_icc.2 hc_icc.1 hc_icc.2
          have hgap : |gridPt L x - c r| ≤ 1 / (3 ^ a : ℝ) := by
            dsimp [c]; rw [abs_of_nonneg hbd.1]; exact le_of_lt hbd.2
          rw [abs_mul, abs_of_nonneg (hμ.1 x)]
          exact mul_le_mul_of_nonneg_left (hlip.trans hgap) (hμ.1 x)
      _ = 1 / (3 ^ a : ℝ) := by
          simp_rw [← Finset.sum_mul]
          change (∑ r ∈ Finset.range (3 ^ a), cellMass a L μ r) * (1 / (3 ^ a : ℝ)) = _
          rw [sum_cellMass hμ.2, one_mul]
  have hmesh2 : |unifGrid L g' - ∑ r ∈ Finset.range (3 ^ a), u r * g' (c r)| ≤ 1 / (3 ^ a : ℝ) := by
    have hunif_split : unifGrid L g' =
        ∑ r ∈ Finset.range (3 ^ a), ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r),
          (1 / (2 ^ L : ℝ)) * g' (gridPt L x) := by
      unfold unifGrid; rw [Finset.mul_sum, ← Finset.sum_biUnion]
      · have huniv : (Finset.range (3 ^ a)).biUnion
            (fun r => Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r)) = Finset.univ := by
          ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ => trivial, fun _ => ⟨realCell a L x, realCell_lt a L x, rfl⟩⟩
        rw [huniv]
      · intro r₁ _ r₂ _ hne; exact Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (h1.symm.trans h2)
    have hsub : unifGrid L g' - ∑ r ∈ Finset.range (3 ^ a), u r * g' (c r) =
        ∑ r ∈ Finset.range (3 ^ a), ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r),
          (1 / (2 ^ L : ℝ)) * (g' (gridPt L x) - g' (c r)) := by
      rw [hunif_split, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hur : u r * g' (c r) =
          ∑ _x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r),
            (1 / (2 ^ L : ℝ)) * g' (c r) := by
        rw [Finset.sum_const, nsmul_eq_mul]; dsimp [u]; ring
      rw [hur, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsub]
    calc |∑ r ∈ Finset.range (3 ^ a), ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r),
            (1 / (2 ^ L : ℝ)) * (g' (gridPt L x) - g' (c r))|
        ≤ ∑ r ∈ Finset.range (3 ^ a), ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r),
            |(1 / (2 ^ L : ℝ)) * (g' (gridPt L x) - g' (c r))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ r ∈ Finset.range (3 ^ a), ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r),
            (1 / (2 ^ L : ℝ)) * (1 / (3 ^ a : ℝ)) := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun x hx => ?_
          have hrx : realCell a L x = r := (Finset.mem_filter.mp hx).2
          have hx_icc := gridPt_mem_Icc L x
          have hc_icc := hc_mem r (Finset.mem_range.mp hr)
          have hbd := gridPt_sub_realCell_bounds a L x
          rw [hrx] at hbd
          have hlip := hg'_lip _ _ hx_icc.1 hx_icc.2 hc_icc.1 hc_icc.2
          have hgap : |gridPt L x - c r| ≤ 1 / (3 ^ a : ℝ) := by
            dsimp [c]; rw [abs_of_nonneg hbd.1]; exact le_of_lt hbd.2
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hlip.trans hgap) (by positivity)
      _ = 1 / (3 ^ a : ℝ) := by
          have hunif_prob : ∑ _x : ZMod (2 ^ L), (1 / (2 ^ L : ℝ)) = 1 := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; push_cast; field_simp [h2L_r.ne']
          simp_rw [← Finset.sum_mul]; rw [← Finset.sum_biUnion]
          · have huniv : (Finset.range (3 ^ a)).biUnion
                (fun r => Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r)) = Finset.univ := by
              ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun _ => trivial, fun _ => ⟨realCell a L x, realCell_lt a L x, rfl⟩⟩
            rw [huniv, hunif_prob, one_mul]
          · intro r₁ _ r₂ _ hne; exact Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (h1.symm.trans h2)
  have hmesh_unif : |∑ r ∈ Finset.range (3 ^ a), (1 / (3 ^ a : ℝ) - u r) * g' (c r)| ≤
      (3 ^ a : ℝ) / (2 ^ L : ℝ) := by
    calc |∑ r ∈ Finset.range (3 ^ a), (1 / (3 ^ a : ℝ) - u r) * g' (c r)|
        ≤ ∑ r ∈ Finset.range (3 ^ a), |(1 / (3 ^ a : ℝ) - u r) * g' (c r)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range (3 ^ a), (1 / (2 ^ L : ℝ)) * 1 := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrc := hc_mem r (Finset.mem_range.mp hr)
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (realCell_unif_card_diff_le a L r (Finset.mem_range.mp hr))
            (hg'_bd (c r) hrc.1 hrc.2) (abs_nonneg _) (by positivity)
      _ = (3 ^ a : ℝ) / (2 ^ L : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  let d : ℕ → ℝ := fun r => cellMass a L μ r - 1 / (3 ^ a : ℝ)
  let S : ℕ → ℝ := fun j => ∑ r ∈ Finset.range (j + 1), d r
  have hS_last : S (3 ^ a - 1) = 0 := by
    dsimp [S, d]; rw [Nat.sub_add_cancel hq_pos, Finset.sum_sub_distrib, sum_cellMass hμ.2,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp [hq_r.ne']; ring
  have habel_eq : ∑ r ∈ Finset.range (3 ^ a), d r * g' (c r) =
      ∑ j ∈ Finset.range (3 ^ a - 1), S j * (g' (c j) - g' (c (j + 1))) := by
    have hrec : ∀ n : ℕ, 1 ≤ n →
        ∑ r ∈ Finset.range n, d r * g' (c r) =
          S (n - 1) * g' (c (n - 1)) + ∑ j ∈ Finset.range (n - 1), S j * (g' (c j) - g' (c (j + 1))) := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp [S]
          · have ih' := ih hk
            rw [Finset.sum_range_succ, ih', Nat.succ_sub_one]
            have hS_step : S k = S (k - 1) + d k := by
              dsimp [S]; rw [Finset.sum_range_succ]; congr 1; rw [Nat.sub_add_cancel hk]
            have hkm1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
            conv_rhs => rw [hkm1, Finset.sum_range_succ, ← hkm1]
            rw [hS_step]
            ring
    rw [hrec (3 ^ a) hq_pos, hS_last, zero_mul, zero_add]
  have habel_le : |∑ r ∈ Finset.range (3 ^ a), d r * g' (c r)| ≤ w1CellDist a L μ := by
    rw [habel_eq]
    calc |∑ j ∈ Finset.range (3 ^ a - 1), S j * (g' (c j) - g' (c (j + 1)))|
        ≤ ∑ j ∈ Finset.range (3 ^ a - 1), |S j * (g' (c j) - g' (c (j + 1)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (3 ^ a - 1), |S j| * (1 / (3 ^ a : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_lt : j < 3 ^ a - 1 := Finset.mem_range.mp hj
          have hc0 := hc_mem j (by omega)
          have hc1 := hc_mem (j + 1) (by omega)
          have hlip := hg'_lip (c j) (c (j + 1)) hc0.1 hc0.2 hc1.1 hc1.2
          have hstep : |c j - c (j + 1)| = 1 / (3 ^ a : ℝ) := by
            dsimp [c]; push_cast
            rw [show ((j : ℝ) / (3 ^ a : ℝ)) - (((j : ℝ) + 1) / (3 ^ a : ℝ)) = -(1 / (3 ^ a : ℝ)) by ring,
              abs_neg, abs_of_nonneg (by positivity)]
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hlip.trans_eq hstep) (abs_nonneg _)
      _ = (1 / (3 ^ a : ℝ)) * ∑ j ∈ Finset.range (3 ^ a - 1), |S j| := by rw [← Finset.sum_mul]; ring
      _ ≤ (1 / (3 ^ a : ℝ)) * ∑ j ∈ Finset.range (3 ^ a), |S j| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _) (by positivity)
          exact Finset.range_mono (Nat.sub_le (3 ^ a) 1)
      _ = w1CellDist a L μ := rfl
  have hid : expectGrid L μ g' - unifGrid L g' =
      (expectGrid L μ g' - ∑ r ∈ Finset.range (3 ^ a), cellMass a L μ r * g' (c r)) +
      (∑ r ∈ Finset.range (3 ^ a), u r * g' (c r) - unifGrid L g') +
      (∑ r ∈ Finset.range (3 ^ a), (1 / (3 ^ a : ℝ) - u r) * g' (c r)) +
      (∑ r ∈ Finset.range (3 ^ a), d r * g' (c r)) := by
    have hsum_split : (∑ r ∈ Finset.range (3 ^ a), cellMass a L μ r * g' (c r)) -
        (∑ r ∈ Finset.range (3 ^ a), u r * g' (c r)) =
        (∑ r ∈ Finset.range (3 ^ a), (1 / (3 ^ a : ℝ) - u r) * g' (c r)) +
        (∑ r ∈ Finset.range (3 ^ a), d r * g' (c r)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by dsimp [d]; ring
    linarith
  have h12 := abs_add_le
    ((expectGrid L μ g' - ∑ r ∈ Finset.range (3 ^ a), cellMass a L μ r * g' (c r)) +
      (∑ r ∈ Finset.range (3 ^ a), u r * g' (c r) - unifGrid L g') +
      (∑ r ∈ Finset.range (3 ^ a), (1 / (3 ^ a : ℝ) - u r) * g' (c r)))
    (∑ r ∈ Finset.range (3 ^ a), d r * g' (c r))
  have h123 := abs_add_le
    ((expectGrid L μ g' - ∑ r ∈ Finset.range (3 ^ a), cellMass a L μ r * g' (c r)) +
      (∑ r ∈ Finset.range (3 ^ a), u r * g' (c r) - unifGrid L g'))
    (∑ r ∈ Finset.range (3 ^ a), (1 / (3 ^ a : ℝ) - u r) * g' (c r))
  have h12' := abs_add_le
    (expectGrid L μ g' - ∑ r ∈ Finset.range (3 ^ a), cellMass a L μ r * g' (c r))
    (∑ r ∈ Finset.range (3 ^ a), u r * g' (c r) - unifGrid L g')
  rw [abs_sub_comm (∑ r ∈ Finset.range (3 ^ a), u r * g' (c r)) (unifGrid L g')] at h12'
  have hadd : 1 / (3 ^ a : ℝ) + 1 / (3 ^ a : ℝ) = 2 / (3 ^ a : ℝ) := by ring
  rw [hid]
  linarith

end CollatzAnalytic.PrependingCellTransportCore

/- APAF Bioinformatics | PrependingCellTransportCore.lean | Approved | 2026-12-10 -/