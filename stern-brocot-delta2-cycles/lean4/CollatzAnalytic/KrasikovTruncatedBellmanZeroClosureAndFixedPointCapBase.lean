/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovTruncationTailShiftAndSandwichBase
import Mathlib.Order.FixedPoints
import Mathlib.Tactic

/-!
# Truncated-Bellman Zero-Closure & Fixed-Point Spectral Cap (`SB #695` Base)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; pure Mathlib + `SB #693` Base, zero legacy
`#613`/`#614`/`#689` hub imports) operator algebra for Wave L9 (`DE-0524`):

1. Normalised finite-`K` geometric weights `truncWeight` (`∑_{k=1}^K w_k = p`), truncated
   entry-band operator `truncEntryOp = (fullEntryOp - truncTailOp) / (1 - q^K)`, and exact
   finite-pair expansion `truncEntryOp_eq_finite_pair_sum` over `validStepPairs p K`.
2. Lift-fibre projection `redEntry`, `liftFibre`, `bellmanTruncOp`, and `mod p^2` branch
   determination `activeBranchesModP2` / `liftPreds`.
3. `α`-independent Knaster-Tarski `zeroClosure` (least fixed point containing `i₀`,
   stabilising in `≤ p^(B - 2)` steps) and `aliveSet` (greatest survival set), with soundness
   `bellman_zero_closure_sound`.
4. Universal all-`B ≥ 2` 1-branch rational fixed-point lift `one_branch_fp_lifts_all_B` and
   global Collatz-Wielandt spectral-radius cap `bellman_one_branch_fp_caps_global_rho`
   (`ρ_B^{(K)} ≤ truncWeight p K (2^{-α}) k_*`).
5. Exact `DE-0523` pre-halving `mod p^2` row-sum operator `prehalvingModP2RowSum`.
-/

namespace CollatzAnalytic.KrasikovTruncatedBellmanZeroClosureAndFixedPointCapBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovTruncationTailShiftAndSandwichBase

/-! ## 1. Modular Cast Helpers & Finite-`K` Truncated Operators -/

lemma natCast_mod_dvd_zmod (a : ℕ) {m n : ℕ} (h : m ∣ n) :
    ((a % n : ℕ) : ZMod m) = (a : ZMod m) := by
  rw [← ZMod.natCast_mod (a % n) m, Nat.mod_mod_of_dvd a h, ZMod.natCast_mod]

lemma inv_redP_eq_one {p B D : ℕ} (hp : p.Prime) (hB : 2 ≤ B)
    (hcop : Nat.Coprime D p) (hD1 : (D : ZMod p) = 1) :
    redP p B (D : ZMod (p ^ B))⁻¹ = 1 := by
  have : NeZero (p ^ B) := ⟨pow_ne_zero B hp.ne_zero⟩
  have hDu : (D : ZMod (p ^ B)) * (D : ZMod (p ^ B))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime D (p ^ B)).mpr (hcop.pow_right B))
  have hr := congrArg (redP p B) hDu
  rwa [redP_mul, redP_one, redP_natCast p B (by omega), hD1, one_mul] at hr

/-- Normalised finite-`K` geometric step weight `p (1 - q) q^(k - 1) / (1 - q^K)`. -/
def truncWeight (p K : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  (p : ℝ) * (1 - q) * q ^ (k - 1) / (1 - q ^ K)

lemma truncWeight_nonneg {p K : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hK : 1 ≤ K) (k : ℕ) :
    0 ≤ truncWeight p K q k := by
  unfold truncWeight
  exact div_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr hq1.le)) (pow_nonneg hq0.le _))
    (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).le

lemma truncWeight_sum_eq_p {p K : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, truncWeight p K q k = (p : ℝ) := by
  unfold truncWeight
  rw [← Finset.sum_div, ← Finset.mul_sum]
  have hsum : ∑ k ∈ Finset.Icc 1 K, q ^ (k - 1) = ∑ i ∈ Finset.range K, q ^ i :=
    Finset.sum_bij (fun k _ => k - 1)
      (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun a ha b hb h => by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
      (fun i hi => ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by
        have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
      (fun _ _ => rfl)
  rw [hsum, geom_sum_eq hq1.ne]
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne
  have h1qK : 1 - q ^ K ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).ne'
  rw [show (q ^ K - 1) / (q - 1) = (1 - q ^ K) / (1 - q) by field_simp [h1q, hq1_ne]; ring]
  field_simp [h1q, h1qK]

/-- Normalised truncated entry-band operator `(L_B^{(K)} v)(u)`. -/
def truncEntryOp (p B K : ℕ) (q : ℝ) (v : EntryState p B → ℝ) (u : LiftState p B) : ℝ :=
  (1 - q ^ K)⁻¹ * (fullEntryOp p B q v u - truncTailOp p B q K v u)

/-- Finite set of candidate `(j, t)` step pairs with `0 ≤ j < p - 1` and
`1 ≤ (p - 1)(t + 1) - j ≤ K`. -/
def validStepPairs (p K : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (p - 1) ×ˢ Finset.range ((K + p - 2) / (p - 1) + 1)).filter fun jt =>
    1 ≤ (p - 1) * (jt.2 + 1) - jt.1 ∧ (p - 1) * (jt.2 + 1) - jt.1 ≤ K

lemma mem_validStepPairs_of_le {p K j t : ℕ} (hp3 : 3 ≤ p)
    (hj : j < p - 1) (hle : (p - 1) * (t + 1) - j ≤ K) :
    (j, t) ∈ validStepPairs p K := by
  unfold validStepPairs
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, ?_⟩, ?_, hle⟩
  · have hd : t + 1 ≤ (K + p - 2) / (p - 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < p - 1)).mpr (by rw [mul_comm]; omega)
    exact Finset.mem_range.mpr (by omega)
  · dsimp only
    have hge : p - 1 ≤ (p - 1) * (t + 1) := Nat.le_mul_of_pos_right (p - 1) (by omega)
    omega

/-- Active `(j, t)` branches determined strictly by `u₂ ∈ ZMod (p ^ 2)`. -/
def activeBranchesModP2 (p K : ℕ) (u₂ : ZMod (p ^ 2)) : Finset (ℕ × ℕ) :=
  (validStepPairs p K).filter fun jt =>
    let w₂ : ZMod (p ^ 2) := (2 : ZMod (p ^ 2)) ^ ((p - 1) * (jt.2 + 1)) * u₂
    let y₂ : ℕ := (w₂.val - 1) / p
    y₂ % p ≠ 0 ∧ (2 : ZMod p) ^ jt.1 = (y₂ : ZMod p)

lemma mem_activeBranchesModP2_iff_lift_active {p B K j t : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hprim : orderOf (2 : ZMod p) = p - 1) (hB : 2 ≤ B)
    (u : LiftState p B) (hjt : (j, t) ∈ validStepPairs p K) :
    let w := mulPow2Lift p B ((p - 1) * (t + 1)) u
    let y := (w.1.val - 1) / p
    (j, t) ∈ activeBranchesModP2 p K (redP2 p B u.1) ↔ (y % p ≠ 0 ∧ stepJ p y = j) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : NeZero (p ^ B) := ⟨pow_ne_zero B hp.ne_zero⟩
  intro w y
  have hd_one : (2 : ZMod p) ^ ((p - 1) * (t + 1)) = 1 := by
    rw [pow_mul, two_pow_pred_eq_one_zmod hp hp3, one_pow]
  have hw2_eq : (2 : ZMod (p ^ 2)) ^ ((p - 1) * (t + 1)) * redP2 p B u.1 = redP2 p B w.1 := by
    rw [mulPow2Lift_val_eq (by omega) hd_one, redP2_mul p B hB, redP2_pow p B hB,
        show redP2 p B (2 : ZMod (p ^ B)) = (2 : ZMod (p ^ 2)) by
          simpa using redP2_natCast p B hB 2]
  set w₂ : ZMod (p ^ 2) := redP2 p B w.1
  set y₂ : ℕ := (w₂.val - 1) / p
  have hw2_cast : w₂ = (w.1.val : ZMod (p ^ 2)) := by
    simpa [ZMod.natCast_zmod_val] using redP2_natCast p B hB w.1.val
  let wLift2 : LiftState p B := ⟨(w₂.val : ZMod (p ^ B)), by
    rw [redP_natCast p B (by omega), hw2_cast, ZMod.val_natCast,
        natCast_mod_dvd_zmod w.1.val (dvd_pow_self p (by norm_num : 2 ≠ 0)),
        ← redP_natCast p B (by omega), ZMod.natCast_zmod_val, w.2]⟩
  have hred_eq : redP2 p B wLift2.1 = redP2 p B w.1 := by
    dsimp only [wLift2]; rw [redP2_natCast p B hB, ZMod.natCast_zmod_val]
  have hy_mod : y₂ % p = y % p := by
    have hv : wLift2.1.val = w₂.val := by
      dsimp only [wLift2]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt
        (lt_of_lt_of_le w₂.val_lt (Nat.pow_le_pow_right hp.pos hB))]
    simpa only [hv, y₂, y] using val_div_p_mod_p_congr_of_redP2_eq hp hB hred_eq
  have hy_zmod : (y₂ : ZMod p) = (y : ZMod p) := by
    rw [← ZMod.natCast_mod y₂ p, hy_mod, ZMod.natCast_mod]
  unfold activeBranchesModP2
  simp only [Finset.mem_filter, hjt, true_and, hw2_eq]
  change (y₂ % p ≠ 0 ∧ (2 : ZMod p) ^ j = (y₂ : ZMod p)) ↔ (y % p ≠ 0 ∧ stepJ p y = j)
  rw [hy_mod, hy_zmod]
  have hj_lt : j < p - 1 :=
    Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hjt).1).1
  constructor
  · rintro ⟨hne, heq⟩
    refine ⟨hne, ?_⟩
    have h2j := two_pow_stepJ_eq hp hp3 hprim hne
    rw [← heq] at h2j
    have h2u : (2 : ZMod p) ≠ 0 := fun h0 => by
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); omega
    by_contra hne_j
    have hsj_lt : stepJ p y < p - 1 := stepJ_lt hp3
    rcases lt_or_gt_of_ne hne_j with hlt | hgt
    · have hm : (2 : ZMod p) ^ (j - stepJ p y) * (2 : ZMod p) ^ stepJ p y =
          1 * (2 : ZMod p) ^ stepJ p y := by
        rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, h2j]
      have hdvd := orderOf_dvd_of_pow_eq_one (mul_right_cancel₀ (pow_ne_zero _ h2u) hm)
      rw [hprim] at hdvd
      have := Nat.le_of_dvd (by omega : 0 < j - stepJ p y) hdvd; omega
    · have hm : (2 : ZMod p) ^ (stepJ p y - j) * (2 : ZMod p) ^ j =
          1 * (2 : ZMod p) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hgt.le, one_mul, h2j.symm]
      have hdvd := orderOf_dvd_of_pow_eq_one (mul_right_cancel₀ (pow_ne_zero _ h2u) hm)
      rw [hprim] at hdvd
      have := Nat.le_of_dvd (by omega : 0 < stepJ p y - j) hdvd; omega
  · rintro ⟨hne, hjeq⟩
    exact ⟨hne, by rw [← hjeq]; exact two_pow_stepJ_eq hp hp3 hprim hne⟩

/-- Exact finite-pair expansion of `truncEntryOp` matching `req12_engine.rs` and `DE-0524`. -/
theorem truncEntryOp_eq_finite_pair_sum {p B K : ℕ} {q : ℝ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hprim : orderOf (2 : ZMod p) = p - 1)
    (hB : 2 ≤ B) (hK : 1 ≤ K) (hq0 : 0 < q) (hq1 : q < 1)
    (v : EntryState p B → ℝ) (u : LiftState p B) :
    truncEntryOp p B K q v u =
      ∑ jt ∈ activeBranchesModP2 p K (redP2 p B u.1),
        let w := mulPow2Lift p B ((p - 1) * (jt.2 + 1)) u
        truncWeight p K q ((p - 1) * (jt.2 + 1) - jt.1) *
          v (stepEntry p B ((w.1.val - 1) / p) jt.1) := by
  let d := p - 1
  let f : ℕ → ℝ := fun t =>
    q ^ (d * t) * stepBaseTerm p B q v (mulPow2Lift p B (d * (t + 1)) u)
  let g : ℕ → ℝ := fun t =>
    if K < d * (t + 1) - stepJOfLift p B (mulPow2Lift p B (d * (t + 1)) u)
    then f t else 0
  have hsum_f : Summable f := summable_fullEntry_terms hp hp3 hq0 hq1 v u
  have hsum_g : Summable g :=
    Summable.of_norm_bounded (summable_fullEntry_norm hp hp3 hq0 hq1 v u) fun t => by
      dsimp only [g]; split_ifs
      · exact le_rfl
      · simp; positivity
  let T : ℕ := (K + p - 2) / (p - 1) + 1
  have hsub_t : ∀ t : ℕ, f t - g t =
      if d * (t + 1) - stepJOfLift p B (mulPow2Lift p B (d * (t + 1)) u) ≤ K
      then f t else 0 := fun t => by
    dsimp only [g]; split_ifs with h1 h2 <;> first | omega | ring
  have hzero_hi : ∀ t : ℕ, T ≤ t → f t - g t = 0 := fun t ht => by
    rw [hsub_t t]
    have hj : stepJOfLift p B (mulPow2Lift p B (d * (t + 1)) u) < d := stepJ_lt hp3
    have hgt : K + p - 2 < d * (t + 1) := by
      have hdm : K + p - 2 < d * T := Nat.lt_mul_div_succ (K + p - 2) (by omega : 0 < d)
      exact lt_of_lt_of_le hdm (Nat.mul_le_mul_left d (by omega))
    rw [ite_eq_right (by dsimp only [d] at hj hgt ⊢; omega)]
  have hdiff : ∑' t : ℕ, (f t - g t) = ∑ t ∈ Finset.range T, (f t - g t) :=
    tsum_eq_sum fun t ht => hzero_hi t (Nat.le_of_not_lt (Finset.mem_range.not.mp ht))
  have htrunc_lhs : truncEntryOp p B K q v u =
      ∑ t ∈ Finset.range T, ((p : ℝ) * (1 - q) / (1 - q ^ K)) * (f t - g t) := by
    unfold truncEntryOp fullEntryOp truncTailOp
    rw [← mul_sub, ← hsum_f.tsum_sub hsum_g, hdiff, ← Finset.mul_sum]; ring
  rw [htrunc_lhs]
  let S : Finset (ℕ × ℕ) := activeBranchesModP2 p K (redP2 p B u.1)
  have hrewrite : ∑ t ∈ Finset.range T,
      ((p : ℝ) * (1 - q) / (1 - q ^ K)) * (f t - g t) =
      ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range d,
        if (j, t) ∈ S then
          let w := mulPow2Lift p B (d * (t + 1)) u
          truncWeight p K q (d * (t + 1) - j) * v (stepEntry p B ((w.1.val - 1) / p) j)
        else 0 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    set w := mulPow2Lift p B (d * (t + 1)) u
    set y := (w.1.val - 1) / p
    set j₀ := stepJ p y
    have hj₀_lt : j₀ < d := stepJ_lt hp3
    rw [hsub_t t]
    by_cases hy0 : y % p = 0
    · have hzero_r : ∀ j ∈ Finset.range d, (j, t) ∉ S := fun j _ hmem =>
        ((mem_activeBranchesModP2_iff_lift_active hp hp3 hprim hB u
          (Finset.mem_filter.mp hmem).1).mp hmem).1 hy0
      have hzero_l : (if d * (t + 1) - j₀ ≤ K then f t else 0) = 0 := by
        split_ifs
        · simp [f, stepBaseTerm, w, y, hy0]
        · rfl
      change ((p : ℝ) * (1 - q) / (1 - q ^ K)) *
        (if d * (t + 1) - j₀ ≤ K then f t else 0) = _
      rw [hzero_l, mul_zero]
      exact (Finset.sum_eq_zero fun j hj => ite_eq_right (hzero_r j hj)).symm
    · by_cases hle : d * (t + 1) - j₀ ≤ K
      · have hmem₀ : (j₀, t) ∈ S :=
          (mem_activeBranchesModP2_iff_lift_active hp hp3 hprim hB u
            (mem_validStepPairs_of_le hp3 hj₀_lt hle)).mpr ⟨hy0, rfl⟩
        have huniq : ∀ j ∈ Finset.range d, (j, t) ∈ S → j = j₀ := fun j _ hm =>
          ((mem_activeBranchesModP2_iff_lift_active hp hp3 hprim hB u
            (Finset.mem_filter.mp hm).1).mp hm).2.symm
        change ((p : ℝ) * (1 - q) / (1 - q ^ K)) *
          (if d * (t + 1) - j₀ ≤ K then f t else 0) = _
        rw [ite_eq_left hle, Finset.sum_eq_single j₀]
        · rw [ite_eq_left hmem₀]
          dsimp only [f, stepBaseTerm, truncWeight]
          rw [ite_eq_right hy0]
          have hd_pos : d * t + d = d * (t + 1) := by ring
          have hexp : d * (t + 1) - j₀ - 1 = d * t + (p - 2 - j₀) := by
            dsimp only [d] at hd_pos hj₀_lt ⊢; omega
          rw [hexp, pow_add]; ring
        · intro j hj hne; exact ite_eq_right fun hm => hne (huniq j hj hm)
        · intro hnot; exact absurd (Finset.mem_range.mpr hj₀_lt) hnot
      · have hnone : ∀ j ∈ Finset.range d, (j, t) ∉ S := fun j _ hm => by
          have hjt := (Finset.mem_filter.mp hm).1
          have hjeq := ((mem_activeBranchesModP2_iff_lift_active hp hp3 hprim hB u hjt).mp hm).2
          have hkj := (Finset.mem_filter.mp hjt).2.2
          rw [← hjeq] at hkj; exact hle hkj
        change ((p : ℝ) * (1 - q) / (1 - q ^ K)) *
          (if d * (t + 1) - j₀ ≤ K then f t else 0) = _
        rw [ite_eq_right hle, mul_zero]
        exact (Finset.sum_eq_zero fun j hj => ite_eq_right (hnone j hj)).symm
  rw [hrewrite, Finset.sum_comm, ← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ⟨j, t⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h => h.2, fun hm => by
    have h2 := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    exact ⟨⟨Finset.mem_range.mp h2.1, Finset.mem_range.mp h2.2⟩, hm⟩⟩

/-! ## 2. Entry Projection, Lift Fibres, Truncated Bellman, & Zero Closure -/

/-- Canonical reduction from `LiftState p B` (`mod p^B`) to `EntryState p B` (`mod p^(B-1)`). -/
def redEntry (p B : ℕ) [NeZero p] (u : LiftState p B) : EntryState p B :=
  if hB : 2 ≤ B then
    ⟨(u.1.val : ZMod (p ^ (B - 1))), by
      have : NeZero (p ^ B) := ⟨pow_ne_zero B (NeZero.ne p)⟩
      rw [redP_natCast p (B - 1) (by omega), ← redP_natCast p B (by omega),
          ZMod.natCast_zmod_val, u.2]⟩
  else ⟨1, redP_one p (B - 1)⟩

/-- Lift fibre above `i ∈ EntryState p B` (size `p`, i.e. `{i + r * p^(B-1) : r ∈ Fin p}`). -/
def liftFibre (p B : ℕ) [NeZero p] (i : EntryState p B) : Finset (LiftState p B) :=
  have : NeZero (p ^ B) := ⟨pow_ne_zero B (NeZero.ne p)⟩
  Finset.univ.filter fun u => redEntry p B u = i

lemma liftFibre_nonempty {p B : ℕ} [NeZero p] (hB : 2 ≤ B) (i : EntryState p B) :
    (liftFibre p B i).Nonempty := by
  have : NeZero (p ^ B) := ⟨pow_ne_zero B (NeZero.ne p)⟩
  have : NeZero (p ^ (B - 1)) := ⟨pow_ne_zero (B - 1) (NeZero.ne p)⟩
  have hlt : i.1.val < p ^ B :=
    lt_of_lt_of_le i.1.val_lt (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne p)) (by omega))
  let u : LiftState p B := ⟨(i.1.val : ZMod (p ^ B)), by
    rw [redP_natCast p B (by omega), ← redP_natCast p (B - 1) (by omega),
        ZMod.natCast_zmod_val, i.2]⟩
  refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Subtype.ext ?_⟩⟩
  unfold redEntry; simp only [dite_eq_left hB]
  change ((i.1.val : ZMod (p ^ B)).val : ZMod (p ^ (B - 1))) = i.1
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]

lemma mem_liftFibre_self {p B : ℕ} [NeZero p] (u : LiftState p B) :
    u ∈ liftFibre p B (redEntry p B u) :=
  have : NeZero (p ^ B) := ⟨pow_ne_zero B (NeZero.ne p)⟩
  Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩

/-- Finite-`K` truncated Bellman operator `B_B^{(K)}`. -/
def bellmanTruncOp (p B K : ℕ) [NeZero p] (q : ℝ)
    (v : EntryState p B → ℝ) (i : EntryState p B) : ℝ :=
  if h : (liftFibre p B i).Nonempty then
    (liftFibre p B i).inf' h (fun u => truncEntryOp p B K q v u)
  else 0

lemma bellmanTruncOp_le_truncEntryOp {p B K : ℕ} [NeZero p] {q : ℝ}
    {v : EntryState p B → ℝ} {i : EntryState p B} {u : LiftState p B}
    (hu : u ∈ liftFibre p B i) :
    bellmanTruncOp p B K q v i ≤ truncEntryOp p B K q v u := by
  unfold bellmanTruncOp; rw [dite_eq_left ⟨u, hu⟩]; exact Finset.inf'_le _ hu

lemma truncEntryOp_nonneg {p B K : ℕ} {q : ℝ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hB : 2 ≤ B) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) {v : EntryState p B → ℝ} (hv : ∀ i, 0 ≤ v i)
    (u : LiftState p B) :
    0 ≤ truncEntryOp p B K q v u := by
  rw [truncEntryOp_eq_finite_pair_sum hp hp3 hprim hB hK hq0 hq1]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (truncWeight_nonneg hq0 hq1 hK _) (hv _)

lemma bellmanTruncOp_nonneg {p B K : ℕ} [NeZero p] {q : ℝ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hB : 2 ≤ B) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) {v : EntryState p B → ℝ} (hv : ∀ i, 0 ≤ v i)
    (i : EntryState p B) :
    0 ≤ bellmanTruncOp p B K q v i := by
  unfold bellmanTruncOp
  split_ifs with h
  · exact (Finset.le_inf'_iff h _).mpr fun u _ =>
      truncEntryOp_nonneg hp hp3 hprim hB hK hq0 hq1 hv u
  · exact le_rfl

/-- Exact `α`-independent finite predecessor set of `u ∈ LiftState p B` in `EntryState p B`. -/
def liftPreds (p B K : ℕ) (u : LiftState p B) : Finset (EntryState p B) :=
  (activeBranchesModP2 p K (redP2 p B u.1)).image fun jt =>
    let w := mulPow2Lift p B ((p - 1) * (jt.2 + 1)) u
    stepEntry p B ((w.1.val - 1) / p) jt.1

/-- `liftPreds` branches depend only on `redP2 p B u.1` (reusing `SB #693`). -/
lemma liftPreds_mod_p2_branch_eq {p B K : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hB : 2 ≤ B)
    {u₁ u₂ : LiftState p B} (h12 : redP2 p B u₁.1 = redP2 p B u₂.1) :
    activeBranchesModP2 p K (redP2 p B u₁.1) = activeBranchesModP2 p K (redP2 p B u₂.1) ∧
    ∀ jt ∈ activeBranchesModP2 p K (redP2 p B u₁.1),
      ((mulPow2Lift p B ((p - 1) * (jt.2 + 1)) u₁).1.val - 1) / p % p =
      ((mulPow2Lift p B ((p - 1) * (jt.2 + 1)) u₂).1.val - 1) / p % p := by
  refine ⟨by rw [h12], fun jt _ => ?_⟩
  have hd_one : (2 : ZMod p) ^ ((p - 1) * (jt.2 + 1)) = 1 := by
    rw [pow_mul, two_pow_pred_eq_one_zmod hp hp3, one_pow]
  refine val_div_p_mod_p_congr_of_redP2_eq hp hB ?_
  rw [mulPow2Lift_val_eq (by omega) hd_one, mulPow2Lift_val_eq (by omega) hd_one,
      redP2_mul p B hB, redP2_mul p B hB, h12]

/-- Cardinality of `EntryState p B` is `p ^ (B - 2)` for `p ≥ 2`, `B ≥ 2`. -/
lemma card_entryState {p B : ℕ} [NeZero p] (hp2 : 2 ≤ p) (hB : 2 ≤ B) :
    Fintype.card (EntryState p B) = p ^ (B - 2) := by
  have : NeZero (p ^ (B - 1)) := ⟨pow_ne_zero (B - 1) (NeZero.ne p)⟩
  have : NeZero (p ^ (B - 2)) := ⟨pow_ne_zero (B - 2) (NeZero.ne p)⟩
  have heq_pow : p ^ (B - 1) = p ^ (B - 2) * p := by rw [← pow_succ]; congr 1; omega
  let e : Fin (p ^ (B - 2)) ≃ EntryState p B := {
    toFun := fun k => ⟨((k.val * p + 1 : ℕ) : ZMod (p ^ (B - 1))), by
      rw [redP_natCast p (B - 1) (by omega)]; simp⟩
    invFun := fun v => ⟨v.1.val / p,
      (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr (heq_pow ▸ v.1.val_lt)⟩
    left_inv := fun k => Fin.ext <| by
      dsimp only
      have hk : k.val + 1 ≤ p ^ (B - 2) := k.isLt
      have hlt : k.val * p + 1 < p ^ (B - 1) := by
        rw [heq_pow]
        have := Nat.mul_le_mul_right p hk
        nlinarith
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
          Nat.mul_comm, Nat.mul_add_div (by omega : 0 < p),
          Nat.div_eq_of_lt (by omega : 1 < p), add_zero]
    right_inv := fun v => Subtype.ext <| by
      dsimp only
      have : Fact (1 < p) := ⟨by omega⟩
      have hz : (v.1.val : ZMod p) = (1 : ZMod p) := by
        have := redP_natCast p (B - 1) (by omega) v.1.val
        rw [ZMod.natCast_zmod_val, v.2] at this; exact this.symm
      have hm : v.1.val % p = 1 := by
        have hv := congrArg ZMod.val hz; rwa [ZMod.val_natCast, ZMod.val_one] at hv
      rw [show v.1.val / p * p + 1 = v.1.val by
            have := Nat.div_add_mod v.1.val p; rw [mul_comm] at this; omega,
          ZMod.natCast_zmod_val]
  }
  simpa [Fintype.card_fin] using (Fintype.card_congr e).symm

/-- One monotone `α`-independent zero-propagation step on `EntryState p B`. -/
def zeroPropStep (p B K : ℕ) [NeZero p] (Z : Finset (EntryState p B)) :
    Finset (EntryState p B) :=
  have : NeZero (p ^ (B - 1)) := ⟨pow_ne_zero (B - 1) (NeZero.ne p)⟩
  Z ∪ Finset.univ.filter fun i => ∃ u ∈ liftFibre p B i, liftPreds p B K u ⊆ Z

lemma zeroPropStep_mono {p B K : ℕ} [NeZero p] : Monotone (zeroPropStep p B K) := by
  intro Z₁ Z₂ h12 i hi
  unfold zeroPropStep at hi ⊢
  rcases Finset.mem_union.mp hi with h | h
  · exact Finset.mem_union_left _ (h12 h)
  · rcases (Finset.mem_filter.mp h).2 with ⟨u, hu, hsub⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, u, hu, hsub.trans h12⟩)

lemma subset_zeroPropStep {p B K : ℕ} [NeZero p] (Z : Finset (EntryState p B)) :
    Z ⊆ zeroPropStep p B K Z := Finset.subset_union_left

/-- Least zero-closure containing `i₀` (stabilises in `≤ p^(B - 2)` steps). -/
def zeroClosure (p B K : ℕ) [NeZero p] (i₀ : EntryState p B) : Finset (EntryState p B) :=
  (zeroPropStep p B K)^[p ^ (B - 2)] {i₀}

/-- Greatest survival set disjoint from `zeroClosure p B K i₀` (`α`-independent). -/
def aliveSet (p B K : ℕ) [NeZero p] (i₀ : EntryState p B) : Finset (EntryState p B) :=
  have : NeZero (p ^ (B - 1)) := ⟨pow_ne_zero (B - 1) (NeZero.ne p)⟩
  Finset.univ \ zeroClosure p B K i₀

lemma zeroClosure_lfp_and_aliveSet_gfp {p B K : ℕ} [NeZero p] (hp2 : 2 ≤ p) (hB : 2 ≤ B)
    (i₀ : EntryState p B) :
    have : NeZero (p ^ (B - 1)) := ⟨pow_ne_zero (B - 1) (NeZero.ne p)⟩
    let Zinf := zeroClosure p B K i₀
    let A := aliveSet p B K i₀
    i₀ ∈ Zinf ∧
    zeroPropStep p B K Zinf = Zinf ∧
    (∀ Z : Finset (EntryState p B), i₀ ∈ Z → zeroPropStep p B K Z = Z → Zinf ⊆ Z) ∧
    (∀ i ∈ A, ∀ u ∈ liftFibre p B i, (liftPreds p B K u ∩ A).Nonempty) ∧
    (∀ S : Finset (EntryState p B), i₀ ∉ S →
      (∀ i ∈ S, ∀ u ∈ liftFibre p B i, (liftPreds p B K u ∩ S).Nonempty) → S ⊆ A) := by
  have : NeZero (p ^ (B - 1)) := ⟨pow_ne_zero (B - 1) (NeZero.ne p)⟩
  set f := zeroPropStep p B K
  have hmono : Monotone f := zeroPropStep_mono
  have hinfl : ∀ Z, Z ⊆ f Z := subset_zeroPropStep
  have hiter_sub : ∀ n, ({i₀} : Finset (EntryState p B)) ⊆ f^[n] {i₀} := fun n => by
    induction n with
    | zero => exact Finset.Subset.rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hinfl _)
  have hcard : Fintype.card (EntryState p B) = p ^ (B - 2) := card_entryState hp2 hB
  have hfix_exists : ∃ k ≤ p ^ (B - 2), f (f^[k] {i₀}) = f^[k] {i₀} := by
    by_contra hall
    push Not at hall
    have hgrow : ∀ k ≤ p ^ (B - 2), k + 1 ≤ (f^[k] {i₀}).card := fun k hk => by
      induction k with
      | zero => simp
      | succ k ih =>
          have hlt := Finset.card_lt_card
            (ssubset_iff_subset_ne.mpr ⟨hinfl _, (hall k (by omega)).symm⟩)
          rw [Function.iterate_succ_apply']; have := ih (by omega); omega
    have hle : (f^[p ^ (B - 2)] {i₀}).card ≤ p ^ (B - 2) := by
      simpa [hcard] using Finset.card_le_univ (f^[p ^ (B - 2)] {i₀})
    have := hgrow (p ^ (B - 2)) le_rfl; omega
  rcases hfix_exists with ⟨k, hk, hfk⟩
  have hstab : ∀ m, f^[k + m] {i₀} = f^[k] {i₀} := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.add_succ, Function.iterate_succ_apply', ih, hfk]
  have hZ_fix : f (zeroClosure p B K i₀) = zeroClosure p B K i₀ := by
    have hZ_eq : zeroClosure p B K i₀ = f^[k] {i₀} := by
      unfold zeroClosure; simpa [Nat.add_sub_of_le hk] using hstab (p ^ (B - 2) - k)
    rw [hZ_eq, hfk]
  have hleast : ∀ Z, i₀ ∈ Z → f Z = Z → zeroClosure p B K i₀ ⊆ Z := fun Z hZi hZf => by
    have : ∀ n, f^[n] {i₀} ⊆ Z := fun n => by
      induction n with
      | zero => exact Finset.singleton_subset_iff.mpr hZi
      | succ n ih => rw [Function.iterate_succ_apply', ← hZf]; exact hmono ih
    exact this (p ^ (B - 2))
  refine ⟨hiter_sub (p ^ (B - 2)) (Finset.mem_singleton_self i₀), hZ_fix, hleast, ?_, ?_⟩
  · intro i hi u hu
    by_contra hempty
    have hsub : liftPreds p B K u ⊆ zeroClosure p B K i₀ := fun j hj => by
      by_contra hnot
      exact hempty ⟨j, Finset.mem_inter.mpr ⟨hj, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩⟩⟩
    have hmem : i ∈ f (zeroClosure p B K i₀) :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, u, hu, hsub⟩)
    rw [hZ_fix] at hmem; exact (Finset.mem_sdiff.mp hi).2 hmem
  · intro S hSi0 hSsurv
    have hcomp_fix : f (Finset.univ \ S) = Finset.univ \ S := by
      ext i; constructor
      · intro hi
        rcases Finset.mem_union.mp hi with h | h
        · exact h
        · rcases (Finset.mem_filter.mp h).2 with ⟨u, hu, hsub⟩
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiS => ?_⟩
          rcases hSsurv i hiS u hu with ⟨j, hj⟩
          exact (Finset.mem_sdiff.mp (hsub (Finset.mem_inter.mp hj).1)).2
            (Finset.mem_inter.mp hj).2
      · intro hi; exact hinfl _ hi
    have hsub := hleast (Finset.univ \ S) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hSi0⟩) hcomp_fix
    exact fun i hiS => Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiZ =>
      (Finset.mem_sdiff.mp (hsub hiZ)).2 hiS⟩

/-- Soundness: if `ρ > 0`, `v ≥ 0`, `ρ v ≤ B_B^{(K)} v`, and `v i₀ = 0`, then `v ≡ 0` on
`zeroClosure p B K i₀` (so `aliveSet = ∅ ⇒ v ≡ 0` identically). -/
theorem bellman_zero_closure_sound {p B K : ℕ} [NeZero p] {q ρ : ℝ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hprim : orderOf (2 : ZMod p) = p - 1)
    (hB : 2 ≤ B) (hK : 1 ≤ K) (hq0 : 0 < q) (hq1 : q < 1) (hρ : 0 < ρ)
    (v : EntryState p B → ℝ) (hv_nn : ∀ i, 0 ≤ v i)
    (hsub : ∀ i, ρ * v i ≤ bellmanTruncOp p B K q v i)
    (i₀ : EntryState p B) (hi0 : v i₀ = 0) :
    (∀ i ∈ zeroClosure p B K i₀, v i = 0) ∧
    (aliveSet p B K i₀ = ∅ → ∀ i, v i = 0) := by
  have : NeZero (p ^ (B - 1)) := ⟨pow_ne_zero (B - 1) hp.ne_zero⟩
  have hstep : ∀ Z : Finset (EntryState p B),
      (∀ i ∈ Z, v i = 0) → ∀ i ∈ zeroPropStep p B K Z, v i = 0 := by
    intro Z hZ i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact hZ i h
    · rcases (Finset.mem_filter.mp h).2 with ⟨u, hu, hpsub⟩
      have hzero_op : truncEntryOp p B K q v u = 0 := by
        rw [truncEntryOp_eq_finite_pair_sum hp hp3 hprim hB hK hq0 hq1]
        refine Finset.sum_eq_zero fun jt hjt => ?_
        dsimp only
        have hmem : stepEntry p B (((mulPow2Lift p B ((p - 1) * (jt.2 + 1)) u).1.val - 1) / p) jt.1 ∈
            liftPreds p B K u := Finset.mem_image.mpr ⟨jt, hjt, rfl⟩
        rw [hZ _ (hpsub hmem), mul_zero]
      have hle : ρ * v i ≤ 0 := le_trans (hsub i)
        (le_trans (bellmanTruncOp_le_truncEntryOp hu) (le_of_eq hzero_op))
      exact (mul_eq_zero.mp (le_antisymm hle (mul_nonneg hρ.le (hv_nn i)))).resolve_left hρ.ne'
  have hall : ∀ n, ∀ i ∈ (zeroPropStep p B K)^[n] {i₀}, v i = 0 := fun n => by
    induction n with
    | zero => intro i hi; rw [Finset.mem_singleton.mp hi]; exact hi0
    | succ n ih => intro i hi; rw [Function.iterate_succ_apply'] at hi; exact hstep _ ih i hi
  have hzc : ∀ i ∈ zeroClosure p B K i₀, v i = 0 := hall (p ^ (B - 2))
  refine ⟨hzc, fun hemp i => hzc i ?_⟩
  by_contra hnot
  have : i ∈ aliveSet p B K i₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩
  rw [hemp] at this; exact Finset.notMem_empty i this

end

end CollatzAnalytic.KrasikovTruncatedBellmanZeroClosureAndFixedPointCapBase
