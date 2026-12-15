/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ChernoffDiscretePMF
import CollatzAnalytic.Section7PascalCore
import CollatzAnalytic.Section7HoldPMF

/-!
# `CollatzAnalytic.Section7StopProcess`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology
noncomputable section
open Classical

/-- Tilted exponential martingale / Chernoff bound for `stopAt r` along `v 1 - 4 * v 0`. -/
theorem stopAt_drift_chernoff :
    ∃ c_mgf C_mgf : ℝ, 0 < c_mgf ∧ 0 < C_mgf ∧
      ∀ (r : ℕ) (t : ℝ), |t| ≤ c_mgf →
        Summable (fun v : Fin 2 → ℤ => stopAt r v * Real.exp (t * ((v 1 : ℝ) - 4 * (v 0 : ℝ)))) ∧
        (∑' v : Fin 2 → ℤ, stopAt r v * Real.exp (t * ((v 1 : ℝ) - 4 * (v 0 : ℝ)))) ≤
          Real.exp (C_mgf * (r : ℝ) * t ^ 2) := by
  obtain ⟨c_mgf, C_mgf, hc, hC, hmgf⟩ := holdPMF_drift_mgf_bound
  refine ⟨c_mgf, C_mgf, hc, hC, fun r t ht => ?_⟩
  let ψ : (Fin 2 → ℤ) → ℝ := fun v => Real.exp (t * ((v 1 : ℝ) - 4 * (v 0 : ℝ)))
  have hψ_pos : ∀ v, 0 < ψ v := fun _ => Real.exp_pos _
  have hψ_add : ∀ w u, ψ (w + u) = ψ w * ψ u := fun w u => by
    dsimp [ψ]
    rw [← Real.exp_add]
    congr 1
    simp; ring
  have hψ_sub : ∀ v w, ψ v = ψ w * ψ (v - w) := fun v w => by
    have h := hψ_add w (v - w)
    simpa [add_sub_cancel] using h
  obtain ⟨hhold_sum, hhold_bd⟩ := hmgf t ht
  set Et : ℝ := Real.exp (C_mgf * t ^ 2)
  have hEt_ge1 : 1 ≤ Et := Real.one_le_exp (mul_nonneg hC.le (sq_nonneg t))
  cases r with
  | zero =>
    have hfn : (fun v : Fin 2 → ℤ => stopAt 0 v * ψ v) = fun v => if v = 0 then (1 : ℝ) else 0 := by
      ext v; simp only [stopAt]; by_cases hv : v = 0 <;> simp [hv, ψ]
    rw [hfn]
    refine ⟨(hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).summable, ?_⟩
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero]
    exact (hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).tsum_eq.le
  | succ r =>
    set R : ℕ := r + 1
    let exitT : ℕ → (Fin 2 → ℤ) → ℝ := fun m v =>
      if (R : ℤ) ≤ v 0 then ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) else 0
    have hexit_nn : ∀ m v, 0 ≤ exitT m v := fun m v => by
      dsimp [exitT]; split_ifs
      · exact tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)
      · exact le_rfl
    have hstep_gen : ∀ (m : ℕ) (hsum_m : Summable (fun w : Fin 2 → ℤ => stopPre m R w * ψ w)),
        Summable (fun v : Fin 2 → ℤ => stopPre (m + 1) R v * ψ v) ∧
        Summable (fun v : Fin 2 → ℤ => exitT m v * ψ v) ∧
        (∑' v : Fin 2 → ℤ, stopPre (m + 1) R v * ψ v) + (∑' v : Fin 2 → ℤ, exitT m v * ψ v) ≤
          (∑' w : Fin 2 → ℤ, stopPre m R w * ψ w) * Et := by
      intro m hsum_m
      have hprod : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
          (stopPre m R p.1 * ψ p.1) * (holdPMF p.2 * ψ p.2)) :=
        (summable_prod_of_nonneg fun p => mul_nonneg (mul_nonneg (stopPre_nonneg _ _ _) (hψ_pos _).le)
          (mul_nonneg (holdPMF_nonneg _) (hψ_pos _).le)).mpr
          ⟨fun w => hhold_sum.mul_left (stopPre m R w * ψ w),
            by simp_rw [tsum_mul_left]; exact hsum_m.mul_right _⟩
      have hprod_add : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
          stopPre m R p.1 * holdPMF p.2 * ψ (p.1 + p.2)) := by
        refine hprod.congr fun p => ?_
        rw [hψ_add]; ring
      have hvw : Summable (fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
          ψ q.1 * (stopPre m R q.2 * holdPMF (q.1 - q.2))) :=
        summable_conv_swap3 (stopPre m R) holdPMF ψ hprod_add
      have hvw_pair := (summable_prod_of_nonneg fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
          mul_nonneg (hψ_pos _).le (mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _))).mp hvw
      have hconv_sum : Summable (fun v : Fin 2 → ℤ =>
          ψ v * ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w)) := by
        simpa [← tsum_mul_left] using hvw_pair.2
      have hsplit : ∀ v : Fin 2 → ℤ,
          stopPre (m + 1) R v * ψ v + exitT m v * ψ v =
            ψ v * ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) := fun v => by
        rw [← add_mul, mul_comm _ (ψ v)]
        congr 1
        exact stopPre_succ_add_exitT m R v
      have hs1 : Summable (fun v => stopPre (m + 1) R v * ψ v) :=
        Summable.of_nonneg_of_le (fun v => mul_nonneg (stopPre_nonneg _ _ _) (hψ_pos _).le)
          (fun v => by rw [← hsplit v]; linarith only [mul_nonneg (hexit_nn m v) (hψ_pos v).le])
          hconv_sum
      have hse : Summable (fun v => exitT m v * ψ v) :=
        Summable.of_nonneg_of_le (fun v => mul_nonneg (hexit_nn m v) (hψ_pos _).le)
          (fun v => by rw [← hsplit v]; linarith only [mul_nonneg (stopPre_nonneg (m + 1) R v) (hψ_pos v).le])
          hconv_sum
      refine ⟨hs1, hse, ?_⟩
      rw [← hs1.tsum_add hse]
      simp_rw [hsplit]
      have htot : (∑' v : Fin 2 → ℤ, ψ v * ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w)) =
          (∑' w : Fin 2 → ℤ, stopPre m R w * ψ w) * (∑' u : Fin 2 → ℤ, holdPMF u * ψ u) := by
        have h1 : (∑' v : Fin 2 → ℤ, ψ v * ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w)) =
            ∑' q : (Fin 2 → ℤ) × (Fin 2 → ℤ), ψ q.1 * (stopPre m R q.2 * holdPMF (q.1 - q.2)) := by
          simp_rw [← tsum_mul_left]
          exact (hvw.tsum_prod' hvw_pair.1).symm
        rw [h1, tsum_conv_swap3 (stopPre m R) holdPMF ψ]
        have hcongr_p : (∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), stopPre m R p.1 * holdPMF p.2 * ψ (p.1 + p.2)) =
            ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), (stopPre m R p.1 * ψ p.1) * (holdPMF p.2 * ψ p.2) :=
          tsum_congr fun p => by rw [hψ_add]; ring
        rw [hcongr_p, hprod.tsum_prod' fun w => hhold_sum.mul_left (stopPre m R w * ψ w)]
        simp_rw [tsum_mul_left]
        exact tsum_mul_right
      rw [htot]
      exact mul_le_mul_of_nonneg_left hhold_bd (tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (hψ_pos _).le)
    have hsum_pre_all : ∀ m : ℕ, Summable (fun v : Fin 2 → ℤ => stopPre m R v * ψ v) := fun m => by
      induction m with
      | zero =>
        have h0_eq : (fun v : Fin 2 → ℤ => stopPre 0 R v * ψ v) = fun v => if v = 0 then (1 : ℝ) else 0 := by
          ext v
          by_cases hv : v = 0
          · subst hv; simp [stopPre, R, ψ]
          · simp [stopPre, R, ψ, hv]
        rw [h0_eq]; exact (hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).summable.congr fun v => by simp [eq_comm]
      | @succ m ih => exact (hstep_gen m ih).1
    have hsum_exit_all : ∀ m : ℕ, Summable (fun v : Fin 2 → ℤ => exitT m v * ψ v) :=
      fun m => (hstep_gen m (hsum_pre_all m)).2.1
    have htele : ∀ M : ℕ,
        (∑' v : Fin 2 → ℤ, stopPre M R v * ψ v) + ∑ m ∈ Finset.range M, (∑' v : Fin 2 → ℤ, exitT m v * ψ v) ≤
          Et ^ M := by
      intro M
      induction M with
      | zero =>
        have h0_eq : (fun v : Fin 2 → ℤ => stopPre 0 R v * ψ v) = fun v => if v = 0 then (1 : ℝ) else 0 := by
          ext v
          by_cases hv : v = 0
          · subst hv; simp [stopPre, R, ψ]
          · simp [stopPre, R, ψ, hv]
        simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero]
        rw [h0_eq]
        exact (hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).tsum_eq.le
      | @succ M ih =>
        have hst := (hstep_gen M (hsum_pre_all M)).2.2
        have h_et_nn : 0 ≤ Et := by positivity
        have hmul := mul_le_mul_of_nonneg_right ih h_et_nn
        have hnonneg_sum : 0 ≤ ∑ m ∈ Finset.range M, (∑' v : Fin 2 → ℤ, exitT m v * ψ v) :=
          Finset.sum_nonneg fun m _ => tsum_nonneg fun v => mul_nonneg (hexit_nn m v) (hψ_pos v).le
        have hle_mul : (∑ m ∈ Finset.range M, (∑' v : Fin 2 → ℤ, exitT m v * ψ v)) ≤
            (∑ m ∈ Finset.range M, (∑' v : Fin 2 → ℤ, exitT m v * ψ v)) * Et :=
          le_mul_of_one_le_right hnonneg_sum hEt_ge1
        rw [Finset.sum_range_succ, pow_succ]
        linarith
    have hstop_eq : (fun v : Fin 2 → ℤ => stopAt (r + 1) v * ψ v) =
        fun v => ∑ m ∈ Finset.range R, exitT m v * ψ v := by
      ext v; dsimp [exitT, R, stopAt]; rw [ite_mul, zero_mul, Finset.sum_mul]; split_ifs <;> simp
    have hs_tot : Summable (fun v : Fin 2 → ℤ => stopAt (r + 1) v * ψ v) := by
      rw [hstop_eq]; exact summable_sum fun m _ => hsum_exit_all m
    refine ⟨hs_tot, ?_⟩
    have htot := htele R
    have hR0 : ∑' v : Fin 2 → ℤ, stopPre R R v * ψ v = 0 := by
      have h0 : (fun v : Fin 2 → ℤ => stopPre R R v * ψ v) = fun _ => 0 := by
        ext v; rw [stopPre_eq_zero_of_le (le_refl R) v, zero_mul]
      rw [h0, tsum_zero]
    rw [hR0, zero_add] at htot
    rw [hstop_eq, tsum_finset_sum' (Finset.range R) fun m _ => hsum_exit_all m]
    have hpow_eq : Et ^ R = Real.exp (C_mgf * ((r + 1 : ℕ) : ℝ) * t ^ 2) := by
      dsimp [Et, R]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    exact htot.trans_eq hpow_eq

/-- Elementary `ℤ²` Gaussian-exponential summability (`∑' z, exp(-c * intVecL2Norm z) < ∞`). -/
theorem summable_exp_neg_intVecL2Norm {c : ℝ} (hc : 0 < c) :
    Summable (fun z : Fin 2 → ℤ => Real.exp (-c * intVecL2Norm z)) := by
  have h1d : ∀ a : ℝ, 0 < a → Summable (fun k : ℤ => Real.exp (-a * |(k : ℝ)|)) := fun a ha => by
    have hpos : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ))) := by
      have hg := summable_geometric_of_lt_one (Real.exp_pos (-a)).le (Real.exp_lt_one_iff.mpr (by linarith))
      refine hg.congr fun n => ?_
      rw [← Real.exp_nat_mul]; congr 1; ring
    refine (summable_int_iff_summable_nat_and_neg).mpr ⟨?_, ?_⟩
    · exact hpos.congr fun n => by
        simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · exact hpos.congr fun n => by
        simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hc2 : 0 < c / 2 := half_pos hc
  have hprod : Summable (fun p : ℤ × ℤ =>
      Real.exp (-(c / 2) * |(p.1 : ℝ)|) * Real.exp (-(c / 2) * |(p.2 : ℝ)|)) :=
    (h1d (c / 2) hc2).mul_of_nonneg (h1d (c / 2) hc2) (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    { toFun := fun z => (z 0, z 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun p => by simp }
  refine (e.symm.summable_iff (f := fun z : Fin 2 → ℤ => Real.exp (-c * intVecL2Norm z))).mp ?_
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun p => ?_) hprod
  have hnorm : |(p.1 : ℝ)| + |(p.2 : ℝ)| ≤ 2 * intVecL2Norm ![p.1, p.2] := by
    unfold intVecL2Norm vecL2Norm
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hsq : (|(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 2 ≤ (2 * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ^ 2 := by
      rw [add_sq, mul_pow, Real.sq_sqrt (by positivity), sq_abs, sq_abs]
      have hcs : 2 * |(p.1 : ℝ)| * |(p.2 : ℝ)| ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (|(p.1 : ℝ)| - |(p.2 : ℝ)|), sq_abs (p.1 : ℝ), sq_abs (p.2 : ℝ)]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  change -c * intVecL2Norm (e.symm p) ≤ -(c / 2) * |(p.1 : ℝ)| + -(c / 2) * |(p.2 : ℝ)|
  dsimp [e]
  nlinarith [hc]

/-- Product splitting of `taoG` across two independent coordinate bounds. -/
theorem taoG_le_mul_of_max_le (m : ℕ) (x y a : ℝ) (hx : |x| ≤ a) (hy : |y| ≤ a) :
    taoG m (2 * a) ≤ taoG m x * taoG m y := by
  have ha0 : 0 ≤ a := le_trans (abs_nonneg x) hx
  have h2a0 : 0 ≤ 2 * a := by linarith
  unfold taoG
  split_ifs with hm
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have h1 : |x| + |y| ≤ |2 * a| := by rw [abs_of_nonneg h2a0]; linarith
      linarith)
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hsq : x ^ 2 + y ^ 2 ≤ (2 * a) ^ 2 := by
      have hx2 : x ^ 2 ≤ a ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
      have hy2 : y ^ 2 ≤ a ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
      nlinarith
    have h1 : Real.exp (-((2 * a) ^ 2 / (m : ℝ))) ≤ Real.exp (-(x ^ 2 / (m : ℝ))) * Real.exp (-(y ^ 2 / (m : ℝ))) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        rw [← neg_add, neg_le_neg_iff, ← add_div]
        exact div_le_div_of_nonneg_right hsq hm_pos.le)
    have h2 : Real.exp (-|2 * a|) ≤ Real.exp (-|x|) * Real.exp (-|y|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by rw [abs_of_nonneg (by positivity)]; linarith)
    nlinarith [Real.exp_pos (-(x ^ 2 / (m : ℝ))), Real.exp_pos (-(y ^ 2 / (m : ℝ))),
      Real.exp_pos (-|x|), Real.exp_pos (-|y|)]

/-- `taoG m x` is monotone non-decreasing in `m ≥ 1`. -/
theorem taoG_mono_scale {m r : ℕ} (hm : 1 ≤ m) (hmr : m ≤ r) (x : ℝ) :
    taoG m x ≤ taoG r x := by
  have hm0 : m ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  unfold taoG
  rw [if_neg hm0, if_neg hr0]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmr_r : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmr
  refine add_le_add (Real.exp_le_exp.mpr ?_) le_rfl
  exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg x) hm_pos hmr_r)

/-- Lattice bucket sum: `∑ m ∈ range r, taoG r (c * |x - 4 * m|) ≤ C * √(max r 1)`. -/
private theorem sum_range_taoG_le_sqrt {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (x : ℝ),
      ∑ m ∈ Finset.range r, taoG r (c * |x - 4 * (m : ℝ)|) ≤ C * Real.sqrt (max r 1 : ℝ) := by
  set α : ℝ := min (c ^ 2) c
  have hα_pos : 0 < α := lt_min (sq_pos_of_pos hc) hc
  have hq0 : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
  have hq1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set S_geo : ℝ := 1 / (1 - Real.exp (-α))
  have hS_pos : 0 < S_geo := by dsimp [S_geo]; positivity
  refine ⟨16 * (2 + S_geo), by positivity, fun r x => ?_⟩
  by_cases hr0 : r = 0
  · subst hr0; simp; positivity
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hmax_r : max (r : ℝ) 1 = (r : ℝ) := max_eq_left (by exact_mod_cast hr1)
  set K : ℕ := Nat.floor (Real.sqrt (r : ℝ)) + 1
  have hK_pos : 1 ≤ K := by dsimp [K]; omega
  have hK_ge_sqrt : Real.sqrt (r : ℝ) ≤ (K : ℝ) := by
    dsimp [K]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hK_le_2sqrt : (K : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      simpa using Real.sqrt_le_sqrt this
    have hfl : (Nat.floor (Real.sqrt (r : ℝ)) : ℝ) ≤ Real.sqrt (r : ℝ) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    dsimp [K]; push_cast; linarith
  let x₀ : ℤ := Int.floor x
  let bucket : ℕ → ℕ := fun m => (x₀ - 4 * (m : ℤ)).natAbs / K
  let M_max : ℕ := (Finset.range r).sup bucket + 1
  have hmap : ∀ m ∈ Finset.range r, bucket m ∈ Finset.range M_max := fun m hm =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hm))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hcard_fib : ∀ k : ℕ, ((Finset.range r).filter (fun m => bucket m = k)).card ≤ 2 * (K + 1) := by
    intro k
    let F : Finset ℕ := (Finset.range r).filter (fun m => bucket m = k)
    let Fpos : Finset ℕ := Finset.filter (fun m : ℕ => x₀ ≤ 4 * (m : ℤ)) F
    let Fneg : Finset ℕ := Finset.filter (fun m : ℕ => 4 * (m : ℤ) < x₀) F
    have hsplit_F : F.card ≤ Fpos.card + Fneg.card := by
      have hun : F = Fpos ∪ Fneg := by
        ext m; simp only [Finset.mem_union, Finset.mem_filter, Fpos, Fneg]
        constructor
        · intro hm; by_cases h : x₀ ≤ 4 * (m : ℤ); exact Or.inl ⟨hm, h⟩; exact Or.inr ⟨hm, by omega⟩
        · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
      rw [hun]
      exact Finset.card_union_le _ _
    have hpos_card : Fpos.card ≤ K + 1 := by
      by_cases hne : Fpos.Nonempty
      · set m₀ : ℕ := Fpos.min' hne
        have hm₀ := Finset.min'_mem Fpos hne
        have hsub : Fpos ⊆ Finset.Icc m₀ (m₀ + K) := by
          intro m hm
          have hm₀_le : m₀ ≤ m := Finset.min'_le Fpos m hm
          have hb0 : bucket m₀ = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₀).1).2
          have hb : bucket m = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
          have hx₀ : x₀ ≤ 4 * (m₀ : ℤ) := (Finset.mem_filter.mp hm₀).2
          have hx : x₀ ≤ 4 * (m : ℤ) := (Finset.mem_filter.mp hm).2
          dsimp [bucket] at hb0 hb
          have hlo : (k * K : ℤ) ≤ 4 * (m₀ : ℤ) - x₀ := by
            have hdiv := Nat.div_mul_le_self (x₀ - 4 * (m₀ : ℤ)).natAbs K
            rw [hb0, show (x₀ - 4 * (m₀ : ℤ)).natAbs = (4 * (m₀ : ℤ) - x₀).natAbs by
              rw [← Int.natAbs_neg (x₀ - 4 * (m₀ : ℤ)), neg_sub]] at hdiv
            zify at hdiv
            rw [abs_of_nonneg (by omega)] at hdiv
            linarith
          have hhi : 4 * (m : ℤ) - x₀ < ((k + 1) * K : ℤ) := by
            have hdiv := Nat.lt_mul_div_succ (x₀ - 4 * (m : ℤ)).natAbs (by omega : 0 < K)
            rw [hb, show (x₀ - 4 * (m : ℤ)).natAbs = (4 * (m : ℤ) - x₀).natAbs by
              rw [← Int.natAbs_neg (x₀ - 4 * (m : ℤ)), neg_sub]] at hdiv
            zify at hdiv
            rw [abs_of_nonneg (by omega)] at hdiv
            linarith
          have heq : ((k + 1 : ℕ) : ℤ) * (K : ℤ) = ((k * K : ℕ) : ℤ) + (K : ℤ) := by push_cast; ring
          have hdif : 4 * (m : ℤ) - 4 * (m₀ : ℤ) < (K : ℤ) := by
            push_cast at hhi hlo; linarith [heq, hhi, hlo]
          exact Finset.mem_Icc.mpr ⟨hm₀_le, by omega⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hneg_card : Fneg.card ≤ K + 1 := by
      by_cases hne : Fneg.Nonempty
      · set m₀ : ℕ := Fneg.min' hne
        have hm₀ := Finset.min'_mem Fneg hne
        have hsub : Fneg ⊆ Finset.Icc m₀ (m₀ + K) := by
          intro m hm
          have hm₀_le : m₀ ≤ m := Finset.min'_le Fneg m hm
          have hb0 : bucket m₀ = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₀).1).2
          have hb : bucket m = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
          have hx₀ : 4 * (m₀ : ℤ) < x₀ := (Finset.mem_filter.mp hm₀).2
          have hx : 4 * (m : ℤ) < x₀ := (Finset.mem_filter.mp hm).2
          dsimp [bucket] at hb0 hb
          have hhi : x₀ - 4 * (m₀ : ℤ) < ((k + 1) * K : ℤ) := by
            have hdiv := Nat.lt_mul_div_succ (x₀ - 4 * (m₀ : ℤ)).natAbs (by omega : 0 < K)
            rw [hb0] at hdiv
            zify at hdiv
            rw [abs_of_nonneg (by omega)] at hdiv
            linarith
          have hlo : (k * K : ℤ) ≤ x₀ - 4 * (m : ℤ) := by
            have hdiv := Nat.div_mul_le_self (x₀ - 4 * (m : ℤ)).natAbs K
            rw [hb] at hdiv
            zify at hdiv
            rw [abs_of_nonneg (by omega)] at hdiv
            linarith
          have heq : ((k + 1 : ℕ) : ℤ) * (K : ℤ) = ((k * K : ℕ) : ℤ) + (K : ℤ) := by push_cast; ring
          have hdif : 4 * (m : ℤ) - 4 * (m₀ : ℤ) < (K : ℤ) := by
            push_cast at hhi hlo; linarith [heq, hhi, hlo]
          exact Finset.mem_Icc.mpr ⟨hm₀_le, by omega⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    exact hsplit_F.trans (by omega)
  have hfib_bd : ∀ k : ℕ,
      (∑ m ∈ (Finset.range r).filter (fun m => bucket m = k), taoG r (c * |x - 4 * (m : ℝ)|)) ≤
        (2 * (K + 1 : ℝ)) * (if k = 0 then (2 : ℝ) else 2 * Real.exp (-α * ((k - 1 : ℕ) : ℝ))) := by
    intro k
    have hpt : ∀ m ∈ (Finset.range r).filter (fun m => bucket m = k),
        taoG r (c * |x - 4 * (m : ℝ)|) ≤
          if k = 0 then (2 : ℝ) else 2 * Real.exp (-α * ((k - 1 : ℕ) : ℝ)) := by
      intro m hm
      have hbk : bucket m = k := (Finset.mem_filter.mp hm).2
      split_ifs with hk0
      · unfold taoG; rw [if_neg hr0]
        have h1 : Real.exp (-((c * |x - 4 * (m : ℝ)|) ^ 2 / (r : ℝ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        have h2 : Real.exp (-abs (c * |x - 4 * (m : ℝ)|)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
        linarith only [h1, h2]
      · have hfl_lo : (x₀ : ℝ) ≤ x := Int.floor_le x
        have hfl_hi : x < (x₀ : ℝ) + 1 := Int.lt_floor_add_one x
        have hnat_ge : k * K ≤ (x₀ - 4 * (m : ℤ)).natAbs := by
          dsimp [bucket] at hbk; rw [← hbk]; exact Nat.div_mul_le_self _ _
        have hreal_ge : ((k : ℝ) * (K : ℝ)) - 1 ≤ |x - 4 * (m : ℝ)| := by
          have hnat_r : (k : ℝ) * (K : ℝ) ≤ |(x₀ : ℝ) - 4 * (m : ℝ)| := by
            have hnat_z : ((k * K : ℕ) : ℝ) ≤ ((x₀ - 4 * (m : ℤ)).natAbs : ℝ) := by exact_mod_cast hnat_ge
            have hab : ((x₀ - 4 * (m : ℤ)).natAbs : ℝ) = |(x₀ : ℝ) - 4 * (m : ℝ)| := by
              have hz : ((x₀ - 4 * (m : ℤ)).natAbs : ℤ) = |x₀ - 4 * (m : ℤ)| := (Int.abs_eq_natAbs _).symm
              have hr := congrArg (Int.cast : ℤ → ℝ) hz
              simpa using hr
            push_cast at hnat_z
            linarith
          have htri : |(x₀ : ℝ) - 4 * (m : ℝ)| ≤ |x - 4 * (m : ℝ)| + |x - (x₀ : ℝ)| := by
            have h1 := abs_sub_le (x₀ : ℝ) x (4 * (m : ℝ))
            rw [abs_sub_comm (x₀ : ℝ) x] at h1
            linarith
          have hxx0 : |x - (x₀ : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          linarith
        have hkm1 : ((k - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ) ≤ |x - 4 * (m : ℝ)| := by
          have hk1_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
          have hK1 : 1 ≤ (K : ℝ) := by exact_mod_cast hK_pos
          nlinarith [hK_ge_sqrt, hreal_ge]
        have hmono := taoG_mono_abs (n := r) (y := c * (((k - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ)))
          (x := c * |x - 4 * (m : ℝ)|) (by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left hkm1 hc.le)
        refine le_trans hmono ?_
        unfold taoG; rw [if_neg hr0]
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
        have hsq_term : -((c * (((k - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ))) ^ 2 / (r : ℝ)) ≤
            -α * ((k - 1 : ℕ) : ℝ) := by
          have hsq_eq : (c * (((k - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ))) ^ 2 / (r : ℝ) =
              c ^ 2 * ((k - 1 : ℕ) : ℝ) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hr_pos.le]; field_simp [hr_pos.ne']
          rw [hsq_eq]
          have hle_k : ((k - 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) ^ 2 := by
            have : (k - 1 : ℕ) ≤ (k - 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
            exact_mod_cast this
          have hα1 : α ≤ c ^ 2 := min_le_left _ _
          nlinarith [Nat.cast_nonneg (α := ℝ) (k - 1)]
        have hlin_term : -|c * (((k - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ))| ≤ -α * ((k - 1 : ℕ) : ℝ) := by
          rw [abs_of_nonneg (by positivity)]
          have h1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
            have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            simpa using Real.sqrt_le_sqrt this
          have hα2 : α ≤ c := min_le_right _ _
          have hk1_nn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have ha : α * ((k - 1 : ℕ) : ℝ) ≤ c * ((k - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hα2 hk1_nn
          have hb : c * ((k - 1 : ℕ) : ℝ) ≤ c * (((k - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ)) := by
            rw [mul_comm ((k - 1 : ℕ) : ℝ) (Real.sqrt _), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le h1) hk1_nn
          linarith only [ha, hb]
        linarith [Real.exp_le_exp.mpr hsq_term, Real.exp_le_exp.mpr hlin_term]
    refine le_trans (Finset.sum_le_sum hpt) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (((Finset.range r).filter (fun m => bucket m = k)).card : ℝ) ≤ 2 * (K + 1 : ℝ) := by
      exact_mod_cast hcard_fib k
    refine mul_le_mul_of_nonneg_right hcard_r ?_
    split_ifs <;> positivity
  refine le_trans (Finset.sum_le_sum fun k _ => hfib_bd k) ?_
  rw [← Finset.mul_sum]
  have hsum_k : (∑ k ∈ Finset.range M_max, if k = 0 then (2 : ℝ) else 2 * Real.exp (-α * ((k - 1 : ℕ) : ℝ))) ≤
      2 * (2 + S_geo) := by
    have hsplit_0 : ∀ k ∈ Finset.range M_max,
        (if k = 0 then (2 : ℝ) else 2 * Real.exp (-α * ((k - 1 : ℕ) : ℝ))) ≤
          (if k = 0 then (2 : ℝ) else 0) + 2 * (if k = 0 then (0 : ℝ) else (Real.exp (-α)) ^ (k - 1)) := by
      intro k _; split_ifs with hk
      · linarith
      · rw [zero_add, ← Real.exp_nat_mul, mul_comm (-α)]
    refine le_trans (Finset.sum_le_sum hsplit_0) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0_le : ∑ k ∈ Finset.range M_max, (if k = 0 then (2 : ℝ) else 0) ≤ 2 := by
      by_cases hM : 0 < M_max
      · rw [Finset.sum_eq_single 0] <;> simp [hM]
      · simp [Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hM)]
    have hgeo_le : ∑ k ∈ Finset.range M_max, (if k = 0 then (0 : ℝ) else (Real.exp (-α)) ^ (k - 1)) ≤ S_geo := by
      have hsub : ∑ k ∈ Finset.range M_max, (if k = 0 then (0 : ℝ) else (Real.exp (-α)) ^ (k - 1)) ≤
          ∑ j ∈ Finset.range M_max, (Real.exp (-α)) ^ j := by
        cases M_max with
        | zero => simp
        | succ M =>
          rw [Finset.sum_range_succ', if_pos rfl, add_zero]
          rw [Finset.sum_range_succ]
          have hnon : 0 ≤ (Real.exp (-α)) ^ M := pow_nonneg hq0 _
          have heq : ∑ i ∈ Finset.range M, (if i + 1 = 0 then (0 : ℝ) else (Real.exp (-α)) ^ (i + 1 - 1)) =
              ∑ i ∈ Finset.range M, (Real.exp (-α)) ^ i :=
            Finset.sum_congr rfl fun i _ => by simp
          linarith
      exact hsub.trans (((hasSum_geometric_of_lt_one hq0 hq1).summable.sum_le_tsum _
        fun j _ => pow_nonneg hq0 _).trans_eq ((hasSum_geometric_of_lt_one hq0 hq1).tsum_eq.trans (one_div _).symm))
    linarith
  have hK1_le : (K + 1 : ℝ) ≤ 4 * Real.sqrt (max r 1 : ℝ) := by
    rw [hmax_r]
    have h1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      simpa using Real.sqrt_le_sqrt this
    linarith [hK_le_2sqrt]
  calc
    2 * (K + 1 : ℝ) * (∑ k ∈ Finset.range M_max, if k = 0 then (2 : ℝ) else 2 * Real.exp (-α * ((k - 1 : ℕ) : ℝ)))
      ≤ 2 * (4 * Real.sqrt (max r 1 : ℝ)) * (2 * (2 + S_geo)) :=
        mul_le_mul (by linarith) hsum_k (Finset.sum_nonneg fun k _ => by split_ifs <;> positivity) (by positivity)
    _ = 16 * (2 + S_geo) * Real.sqrt (max r 1 : ℝ) := by ring

/-- Weighted `m⁻¹` sum over `1 ≤ m < r` for `w₀ ≥ r / 2`. -/
theorem sum_Ico_m_inv_taoG_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (w₀ : ℝ), 1 ≤ r → (r : ℝ) / 2 ≤ w₀ →
      ∑ m ∈ Finset.Ico 1 r, (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|) ≤
        C * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C_sqrt, hCs_pos, hsqrt⟩ := sum_range_taoG_le_sqrt hc
  set a : ℝ := min (c ^ 2 / 16) (c / 4)
  have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
  have hr_exp_bd : ∀ r : ℕ, 1 ≤ r → (r : ℝ) * Real.exp (-a * (r : ℝ)) ≤ (2 / a) ^ 2 * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro r hr1
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    -- Since `(1 + x)^2 / 2 ≤ exp x` for `x ≥ 0`, `x^2 / 2 ≤ exp x`:
    have hx : 0 ≤ a * (r : ℝ) := by positivity
    have hpoly : (a * (r : ℝ)) ^ 2 / 2 ≤ Real.exp (a * (r : ℝ)) := by
      have h2 := Real.sum_le_exp_of_nonneg hx 3
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      linarith
    have hinv : Real.exp (-a * (r : ℝ)) ≤ 2 / (a ^ 2 * (r : ℝ) ^ 2) := by
      rw [show -a * (r : ℝ) = -(a * (r : ℝ)) by ring, Real.exp_neg, le_div_iff₀ (by positivity)]
      calc
        (Real.exp (a * (r : ℝ)))⁻¹ * (a ^ 2 * (r : ℝ) ^ 2)
          ≤ (Real.exp (a * (r : ℝ)))⁻¹ * (2 * Real.exp (a * (r : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (by nlinarith [hpoly]) (by positivity)
        _ = 2 := by field_simp [(Real.exp_pos _).ne']
    have hr12 : (1 : ℝ) ≤ (r : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast hr1) (by norm_num)
    have hpow : (r : ℝ) * (r : ℝ) ^ (-(1 / 2 : ℝ)) = (r : ℝ) ^ (1 / 2 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (r : ℝ)]
      rw [← Real.rpow_add hr_pos]; norm_num
    have hinv2 : (r : ℝ)⁻¹ ≤ (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hr_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hr_pos _)
        ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr1) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _))
    calc
      (r : ℝ) * Real.exp (-a * (r : ℝ)) ≤ (r : ℝ) * (2 / (a ^ 2 * (r : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hinv hr_pos.le
      _ = (2 / a ^ 2) * (r : ℝ)⁻¹ := by field_simp [hr_pos.ne']
      _ ≤ (2 / a) ^ 2 * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hle_a : 2 / a ^ 2 ≤ (2 / a) ^ 2 := by
          rw [div_pow]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg a)
        exact mul_le_mul hle_a hinv2 (by positivity) (by positivity)
  refine ⟨2 * (2 / a) ^ 2 + 16 * C_sqrt, by positivity, fun r w₀ hr1 hw₀ => ?_⟩
  have hmax : max (r : ℝ) 1 = (r : ℝ) := max_eq_left (by exact_mod_cast hr1)
  have hsplit : ∑ m ∈ Finset.Ico 1 r, (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|) =
      (∑ m ∈ (Finset.Ico 1 r).filter (fun m => 16 * m ≤ r), (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|)) +
      (∑ m ∈ (Finset.Ico 1 r).filter (fun m => r < 16 * m), (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 r) (fun m => 16 * m ≤ r)]
    congr 1
    refine Finset.sum_congr (by ext m; simp [not_le]) (fun _ _ => rfl)
  rw [hsplit]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hlow : ∑ m ∈ (Finset.Ico 1 r).filter (fun m => 16 * m ≤ r), (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|) ≤
      2 * (2 / a) ^ 2 * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hpt : ∀ m ∈ (Finset.Ico 1 r).filter (fun m => 16 * m ≤ r),
        (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|) ≤ 2 * Real.exp (-a * (r : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
      have hmr : m < r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
      have h16 : 16 * m ≤ r := (Finset.mem_filter.mp hm).2
      have hm_inv : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm1)
      have hdist : (r : ℝ) / 4 ≤ |w₀ - 4 * (m : ℝ)| := by
        have h16r : 4 * (m : ℝ) ≤ (r : ℝ) / 4 := by
          have : (16 : ℝ) * (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast h16
          linarith
        have hpos_d : (r : ℝ) / 4 ≤ w₀ - 4 * (m : ℝ) := by linarith
        exact le_trans hpos_d (le_abs_self _)
      have htg : taoG m (c * |w₀ - 4 * (m : ℝ)|) ≤ taoG m (c * ((r : ℝ) / 4)) :=
        taoG_mono_abs (by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left hdist hc.le)
      have htg2 : taoG m (c * ((r : ℝ) / 4)) ≤ 2 * Real.exp (-a * (r : ℝ)) := by
        unfold taoG; rw [if_neg (by omega : m ≠ 0)]
        have hmr_r : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmr.le
        have h1 : -((c * ((r : ℝ) / 4)) ^ 2 / (m : ℝ)) ≤ -a * (r : ℝ) := by
          have hdiv : (r : ℝ) ^ 2 / (r : ℝ) ≤ (r : ℝ) ^ 2 / (m : ℝ) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hmr_r
          have ha1 : a ≤ c ^ 2 / 16 := min_le_left _ _
          have hsq : (c * ((r : ℝ) / 4)) ^ 2 = (c ^ 2 / 16) * (r : ℝ) ^ 2 := by ring
          rw [hsq]
          have hmul_r : a * (r : ℝ) ≤ (c ^ 2 / 16) * (r : ℝ) := mul_le_mul_of_nonneg_right ha1 hr_pos.le
          have hdiv2 : (c ^ 2 / 16) * (r : ℝ) ≤ (c ^ 2 / 16) * (r : ℝ) ^ 2 / (m : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < m))]; nlinarith [hr_pos, hmr_r]
          linarith
        have h2 : -|c * ((r : ℝ) / 4)| ≤ -a * (r : ℝ) := by
          rw [abs_of_nonneg (by positivity)]
          have ha2 : a ≤ c / 4 := min_le_right _ _
          nlinarith [hr_pos]
        linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
      calc
        (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|) ≤ 1 * (2 * Real.exp (-a * (r : ℝ))) :=
          mul_le_mul hm_inv (le_trans htg htg2) (taoG_nonneg _ _) zero_le_one
        _ = 2 * Real.exp (-a * (r : ℝ)) := one_mul _
    refine le_trans (Finset.sum_le_sum hpt) ?_
    have hcard_le : (((Finset.Ico 1 r).filter (fun m => 16 * m ≤ r)).card : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      (((Finset.Ico 1 r).filter (fun m => 16 * m ≤ r)).card : ℝ) * (2 * Real.exp (-a * (r : ℝ)))
        ≤ (r : ℝ) * (2 * Real.exp (-a * (r : ℝ))) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2 * ((r : ℝ) * Real.exp (-a * (r : ℝ))) := by ring
      _ ≤ 2 * ((2 / a) ^ 2 * (r : ℝ) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left (hr_exp_bd r hr1) (by norm_num)
      _ = 2 * (2 / a) ^ 2 * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hmax]; ring
  have hhigh : ∑ m ∈ (Finset.Ico 1 r).filter (fun m => r < 16 * m), (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|) ≤
      16 * C_sqrt * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hpt : ∀ m ∈ (Finset.Ico 1 r).filter (fun m => r < 16 * m),
        (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|) ≤
          (16 / (r : ℝ)) * taoG r (c * |w₀ - 4 * (m : ℝ)|) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
      have hmr : m < r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
      have h16 : r < 16 * m := (Finset.mem_filter.mp hm).2
      have hm_inv : (m : ℝ)⁻¹ ≤ 16 / (r : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < m)) hr_pos]
        have : (r : ℝ) ≤ 16 * (m : ℝ) := by exact_mod_cast h16.le
        linarith
      exact mul_le_mul hm_inv (taoG_mono_scale hm1 hmr.le _) (taoG_nonneg _ _) (by positivity)
    have hsub : (Finset.Ico 1 r).filter (fun m => r < 16 * m) ⊆ Finset.range r := fun m hm =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
    calc
      ∑ m ∈ (Finset.Ico 1 r).filter (fun m => r < 16 * m), (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|)
        ≤ ∑ m ∈ (Finset.Ico 1 r).filter (fun m => r < 16 * m), (16 / (r : ℝ)) * taoG r (c * |w₀ - 4 * (m : ℝ)|) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ m ∈ Finset.range r, (16 / (r : ℝ)) * taoG r (c * |w₀ - 4 * (m : ℝ)|) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => mul_nonneg (by positivity) (taoG_nonneg _ _)
      _ = (16 / (r : ℝ)) * ∑ m ∈ Finset.range r, taoG r (c * |w₀ - 4 * (m : ℝ)|) := (Finset.mul_sum _ _ _).symm
      _ ≤ (16 / (r : ℝ)) * (C_sqrt * Real.sqrt (max r 1 : ℝ)) := mul_le_mul_of_nonneg_left (hsqrt r w₀) (by positivity)
      _ = 16 * C_sqrt * ((r : ℝ) ^ (1 / 2 : ℝ) * (r : ℝ) ^ (-1 : ℝ)) := by
        rw [hmax, Real.sqrt_eq_rpow, Real.rpow_neg_one]; ring
      _ = 16 * C_sqrt * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hmax, ← Real.rpow_add hr_pos]; norm_num
  linarith

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7StopProcess.lean | Approved | 2026-12-07 -/
