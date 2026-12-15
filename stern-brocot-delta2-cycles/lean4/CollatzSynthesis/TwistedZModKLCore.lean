/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.SyracuseGeomExpectation
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section6ZModFourier
import CollatzAnalytic.Section6FineScaleDecay
import CollatzSynthesis.TwistedZModFourierCore

/-!
# `CollatzSynthesis.TwistedZModKLCore`
-/

namespace CollatzSynthesis.Tier3BClosure

open scoped BigOperators Classical
open CollatzLean CollatzAnalytic CollatzSynthesis
noncomputable section

theorem norm_geomTupleExpect_le_real (m : ℕ) (B : ℝ) (hB : 0 ≤ B) (G : List ℕ → ℂ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → ‖G l‖ ≤ B) :
    ‖geomTupleExpect m G‖ ≤ geomRealTupleExpect m (fun l => ‖G l‖) := by
  induction m generalizing G with
  | zero => exact le_rfl
  | succ m ih =>
    simp only [geomTupleExpect, geomExpect, geomRealTupleExpect, geomRealExpect]
    have hs_norm : Summable (fun k : ℕ => ‖(1 / 2 : ℂ) ^ (k + 1) *
        geomTupleExpect m (fun l => G ((k + 1) :: l))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B / 2))
      rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, pow_succ]
      have hbd := norm_geomTupleExpect_le m B hB _ fun l hl hm => hG ((k + 1) :: l) (by simp [hl])
        fun x hx => by rcases List.mem_cons.mp hx with rfl | h <;> [omega; exact hm x h]
      calc (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * ‖geomTupleExpect m (fun l => G ((k + 1) :: l))‖
          ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * B := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (B / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
    have hs_real : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) *
        geomRealTupleExpect m (fun l => ‖G ((k + 1) :: l)‖)) :=
      t22ZMod_summable_geomReal_bd
        (g := fun a => geomRealTupleExpect m (fun l => ‖G (a :: l)‖)) B fun a ha => by
        rw [abs_of_nonneg (geomRealTupleExpect_nonneg fun _ _ _ => norm_nonneg _)]
        exact geomRealTupleExpect_le_const m B hB _ fun l hl hm =>
          ⟨norm_nonneg _, hG (a :: l) (by simp [hl]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h <;> [exact ha; exact hm x h]⟩
    refine (norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum (fun k => ?_) hs_real)
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left (ih _ fun l hl hm => hG ((k + 1) :: l) (by simp [hl])
      fun x hx => by rcases List.mem_cons.mp hx with rfl | h <;> [omega; exact hm x h]) (by positivity)

theorem geomTupleExpect_ofReal (m : ℕ) (B : ℝ) (_hB : 0 ≤ B) (G : List ℕ → ℝ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l ∧ G l ≤ B) :
    geomTupleExpect m (fun l => (G l : ℂ)) = (geomRealTupleExpect m G : ℂ) := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih =>
    simp only [geomTupleExpect, geomExpect, geomRealTupleExpect, geomRealExpect]
    have hstep : ∀ k : ℕ, geomTupleExpect m (fun l => (G ((k + 1) :: l) : ℂ)) =
        (geomRealTupleExpect m (fun l => G ((k + 1) :: l)) : ℂ) := fun k =>
      ih _ fun l hl hm => hG ((k + 1) :: l) (by simp [hl])
        fun x hx => by rcases List.mem_cons.mp hx with rfl | h <;> [omega; exact hm x h]
    simp_rw [hstep]
    have hcast : ∀ k : ℕ, ((1 / 2 : ℂ) ^ (k + 1)) *
        (geomRealTupleExpect m (fun l => G ((k + 1) :: l)) : ℂ) =
        (((1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => G ((k + 1) :: l)) : ℝ) : ℂ) :=
      fun _ => by push_cast; rfl
    simp_rw [hcast]
    exact (Complex.ofReal_tsum _).symm

theorem exp_mul_poly_le_const {r : ℝ} (_hr0 : 0 < r) (hr1 : r < 1) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ K * r ^ n ≤ C := by
  have hbern : ∀ (y : ℝ), 0 ≤ y → y ≤ 1 → ∀ m : ℕ, 1 - (m : ℝ) * y ≤ (1 - y) ^ m := by
    intro y _ hy1 m
    induction m with
    | zero => simp
    | succ m ih =>
      by_cases hm : 1 ≤ ((m : ℝ) + 1) * y
      · have : 0 ≤ (1 - y) ^ (m + 1) := pow_nonneg (by linarith) _
        push_cast; linarith
      · have hstep : (1 - (m : ℝ) * y) * (1 - y) ≤ (1 - y) ^ (m + 1) := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
        have hdrop : 1 - ((m + 1 : ℕ) : ℝ) * y ≤ (1 - (m : ℝ) * y) * (1 - y) := by
          push_cast; nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ m) (sq_nonneg y)]
        exact hdrop.trans hstep
  let N₀ : ℕ := Nat.ceil ((K : ℝ) / (1 - r))
  have hstep_dec : ∀ n : ℕ, N₀ ≤ n →
      ((n + 2 : ℕ) : ℝ) ^ K * r ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) ^ K * r ^ n := by
    intro n hn
    have hnr : (K : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 - r := by
      have hdiv_le : (K : ℝ) / (1 - r) ≤ ((n + 2 : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : N₀ ≤ n + 2))
      rw [div_le_iff₀ (by linarith : 0 < 1 - r)] at hdiv_le
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hb := hbern (1 / ((n + 2 : ℕ) : ℝ)) (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 ≤ n + 2))) K
    have hr_le : r ≤ (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ K := by
      have hk_mul : (K : ℝ) * (1 / ((n + 2 : ℕ) : ℝ)) = (K : ℝ) / ((n + 2 : ℕ) : ℝ) := by ring
      linarith
    have h1sub_eq : (1 - 1 / ((n + 2 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by
      push_cast; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]; ring
    rw [h1sub_eq, div_pow, le_div_iff₀ (by positivity)] at hr_le
    rw [pow_succ']
    calc ((n + 2 : ℕ) : ℝ) ^ K * (r * r ^ n) = (r * ((n + 2 : ℕ) : ℝ) ^ K) * r ^ n := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ K * r ^ n := mul_le_mul_of_nonneg_right hr_le (by positivity)
  have htail : ∀ t : ℕ, ((N₀ + t + 1 : ℕ) : ℝ) ^ K * r ^ (N₀ + t) ≤
      ((N₀ + 1 : ℕ) : ℝ) ^ K * r ^ N₀ := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      calc ((N₀ + (t + 1) + 1 : ℕ) : ℝ) ^ K * r ^ (N₀ + (t + 1))
          = ((N₀ + t + 2 : ℕ) : ℝ) ^ K * r ^ (N₀ + t + 1) := by
            rw [show N₀ + (t + 1) + 1 = N₀ + t + 2 by omega, show N₀ + (t + 1) = N₀ + t + 1 by omega]
        _ ≤ ((N₀ + t + 1 : ℕ) : ℝ) ^ K * r ^ (N₀ + t) := hstep_dec (N₀ + t) (by omega)
        _ ≤ ((N₀ + 1 : ℕ) : ℝ) ^ K * r ^ N₀ := ih
  let C : ℝ := max 1 (∑ i ∈ Finset.range (N₀ + 1), ((i + 1 : ℕ) : ℝ) ^ K * r ^ i)
  refine ⟨C, by positivity, fun n => ?_⟩
  by_cases hn : n ≤ N₀
  · exact (Finset.single_le_sum (s := Finset.range (N₀ + 1))
      (f := fun i => ((i + 1 : ℕ) : ℝ) ^ K * r ^ i)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  · have hht : ((n + 1 : ℕ) : ℝ) ^ K * r ^ n ≤ ((N₀ + 1 : ℕ) : ℝ) ^ K * r ^ N₀ := by
      simpa [show N₀ + (n - N₀) = n by omega] using htail (n - N₀)
    refine hht.trans ?_
    exact (Finset.single_le_sum (s := Finset.range (N₀ + 1))
      (f := fun i => ((i + 1 : ℕ) : ℝ) ^ K * r ^ i)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)

/-- Kullback-Leibler divergence `D_KL(p ‖ Unif(ZMod (3^N))) = ∑ x, p(x) log(3^N p(x))`. -/
def syrUniformKL (N : ℕ) (p : ZMod (3 ^ N) → ℝ) : ℝ :=
  ∑ x : ZMod (3 ^ N), if p x = 0 then 0 else p x * Real.log ((3 : ℝ) ^ N * p x)

private lemma t22ZMod_kl_step_le_three_l1 (k : ℕ) (p : ZMod (3 ^ (k + 1)) → ℝ)
    (hp0 : ∀ w, 0 ≤ p w) :
    let p₀ := marginal3 (k + 1) k (Nat.le_succ k) p
    let φ := projMod3Pow (k + 1) k (Nat.le_succ k)
    syrUniformKL (k + 1) p - syrUniformKL k p₀ ≤
      3 * ∑ w : ZMod (3 ^ (k + 1)), |p w - (1 / 3 : ℝ) * p₀ (φ w)| := by
  intro p₀ φ
  have hzero_diff : ∑ w : ZMod (3 ^ (k + 1)), (p w - (1 / 3 : ℝ) * p₀ (φ w)) = 0 := by
    have hz := congrArg Complex.re (zmodFT_liftDiff k p 0)
    have hd : 3 ∣ (0 : ZMod (3 ^ (k + 1))).val := by simp
    simp only [hd, ↓reduceIte, Complex.zero_re] at hz
    unfold zmodFT liftDiff at hz
    simpa [p₀, φ, stdChar_zero] using hz
  have hmrg_kl : syrUniformKL k p₀ =
      ∑ w : ZMod (3 ^ (k + 1)),
        if p₀ (φ w) = 0 then 0 else p w * Real.log ((3 : ℝ) ^ k * p₀ (φ w)) := by
    unfold syrUniformKL
    have hterm : ∀ u : ZMod (3 ^ k),
        (if p₀ u = 0 then (0 : ℝ) else p₀ u * Real.log ((3 : ℝ) ^ k * p₀ u)) =
          ∑ w : ZMod (3 ^ (k + 1)),
            if φ w = u then
              (if p₀ (φ w) = 0 then 0 else p w * Real.log ((3 : ℝ) ^ k * p₀ (φ w)))
            else 0 := by
      intro u
      by_cases hu0 : p₀ u = 0
      · simp only [hu0, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hw : φ w = u <;> simp [hw, hu0]
      · simp only [hu0, ↓reduceIte]
        have h1 : ∀ w : ZMod (3 ^ (k + 1)),
            (if φ w = u then
              (if p₀ (φ w) = 0 then (0 : ℝ) else p w * Real.log ((3 : ℝ) ^ k * p₀ (φ w)))
            else 0) =
            (if φ w = u then p w else 0) * Real.log ((3 : ℝ) ^ k * p₀ u) := by
          intro w
          by_cases hw : φ w = u
          · simp [hw, hu0]
          · simp [hw]
        simp_rw [h1, ← Finset.sum_mul]
        rfl
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (φ w)]
    simp
  have hpt : ∀ w : ZMod (3 ^ (k + 1)),
      (if p w = 0 then (0 : ℝ) else p w * Real.log ((3 : ℝ) ^ (k + 1) * p w)) -
        (if p₀ (φ w) = 0 then 0 else p w * Real.log ((3 : ℝ) ^ k * p₀ (φ w))) ≤
      3 * |p w - (1 / 3 : ℝ) * p₀ (φ w)| + (p w - (1 / 3 : ℝ) * p₀ (φ w)) := by
    intro w
    set q := p w
    set M := p₀ (φ w)
    have hq0 : 0 ≤ q := hp0 w
    have hq_le_M : q ≤ M := by
      dsimp [q, M, p₀, marginal3]
      have h1 := Finset.single_le_sum (f := fun x => if φ x = φ w then p x else 0)
        (fun x _ => by split_ifs <;> [exact hp0 x; exact le_rfl]) (Finset.mem_univ w)
      simpa using h1
    by_cases hqz : q = 0
    · have hM0 : 0 ≤ M := le_trans hq0 hq_le_M
      by_cases hMz : M = 0
      · simp [hqz, hMz]
      · simp only [hqz, hMz, ↓reduceIte, zero_mul, sub_zero, zero_sub, abs_neg]
        rw [abs_of_nonneg (by positivity : 0 ≤ 1 / 3 * M)]
        linarith
    · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqz)
      have hM_pos : 0 < M := lt_of_lt_of_le hq_pos hq_le_M
      simp only [hqz, hM_pos.ne', ↓reduceIte]
      have hlog_diff : q * Real.log ((3 : ℝ) ^ (k + 1) * q) - q * Real.log ((3 : ℝ) ^ k * M) =
          q * Real.log (3 * q / M) := by
        have hratio : ((3 : ℝ) ^ (k + 1) * q) / ((3 : ℝ) ^ k * M) = 3 * q / M := by
          rw [pow_succ']
          field_simp [show (3 : ℝ) ^ k ≠ 0 by positivity, hM_pos.ne']
        rw [← mul_sub, ← Real.log_div (by positivity) (by positivity), hratio]
      rw [hlog_diff]
      have h1 : q * Real.log (3 * q / M) ≤ q * (3 * q / M - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hq0
      have h2 : q * (3 * q / M - 1) = 3 * ((q - 1 / 3 * M) ^ 2 / M) + (q - 1 / 3 * M) := by
        field_simp [hM_pos.ne']; ring
      have habs_le_M : |q - 1 / 3 * M| ≤ M := by
        rw [abs_le]; constructor <;> linarith
      have h3 : (q - 1 / 3 * M) ^ 2 / M ≤ |q - 1 / 3 * M| := by
        rw [div_le_iff₀ hM_pos, ← sq_abs, sq]
        exact mul_le_mul_of_nonneg_left habs_le_M (abs_nonneg _)
      linarith
  rw [hmrg_kl]; unfold syrUniformKL
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun w _ => hpt w).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hzero_diff, add_zero]

private lemma t22ZMod_sum_inv_sq_le_two (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have hrec : ∀ k : ℕ,
        ∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) ≤
          2 - 1 / ((k + 1 : ℕ) : ℝ) := by
      intro k; induction k with
      | zero => simp; norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ (n := k + 1)]
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / (((k + 1 + 1 : ℕ) : ℝ) ^ 2) ≤
            1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 1 + 1 : ℕ) : ℝ) := by
          have h12 : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
          rw [h12]
          have hdiff : 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
              1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
            field_simp [hk1.ne', hk2.ne']; push_cast; ring
          rw [hdiff, one_div_le_one_div (by positivity) (by positivity)]
          push_cast; nlinarith
        linarith
    have h0 : 0 ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    linarith [hrec m]

/-- **Unconditional `3`-Adic KL Regularity (`syracIterDist_kl_regularity`):**
    Derived directly from `CollatzAnalytic.tao_proposition_1_14 2`. -/
theorem syracIterDist_kl_regularity :
    ∃ C_KL : ℝ, 0 ≤ C_KL ∧ ∀ s : ℕ, 1 ≤ s → syrUniformKL s (syracIterDist s s) ≤ C_KL := by
  obtain ⟨C₂, hC₂_pos, hprop14⟩ := CollatzAnalytic.tao_proposition_1_14 2
  refine ⟨Real.log 3 + 6 * C₂, by positivity, fun s hs => ?_⟩
  have hkl1 : syrUniformKL 1 (syracIterDist 1 1) ≤ Real.log 3 := by
    unfold syrUniformKL
    calc ∑ x : ZMod (3 ^ 1),
          (if syracIterDist 1 1 x = 0 then (0 : ℝ)
           else syracIterDist 1 1 x * Real.log ((3 : ℝ) ^ 1 * syracIterDist 1 1 x))
        ≤ ∑ x : ZMod (3 ^ 1), syracIterDist 1 1 x * Real.log 3 := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx0 : syracIterDist 1 1 x = 0
          · simp [hx0]
          · have hx_pos : 0 < syracIterDist 1 1 x :=
              lt_of_le_of_ne (syracIterDist_nonneg 1 1 x) (Ne.symm hx0)
            have hx_le1 : syracIterDist 1 1 x ≤ 1 := syracIterDist_le_one 1 1 x
            simp only [hx0, ↓reduceIte, pow_one]
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_log (by positivity) (by linarith)) hx_pos.le
      _ = (∑ x : ZMod (3 ^ 1), syracIterDist 1 1 x) * Real.log 3 := (Finset.sum_mul _ _ _).symm
      _ = Real.log 3 := by rw [syracIterDist_sum_eq_one 1 1, one_mul]
  have hstep_kl : ∀ j : ℕ, 1 ≤ j →
      syrUniformKL (j + 1) (syracIterDist (j + 1) (j + 1)) -
        syrUniformKL j (syracIterDist j j) ≤
      3 * C₂ * (1 / ((j : ℝ) ^ 2)) := by
    intro j hj
    have hmrg : marginal3 (j + 1) j (Nat.le_succ j) (syracIterDist (j + 1) (j + 1)) =
        syracIterDist j j := by
      funext u
      rw [marginal3_syracIterDist (Nat.le_succ j) u, syracIterDist_eq_of_le (Nat.le_succ j) u]
    have hkl_diff := t22ZMod_kl_step_le_three_l1 j (syracIterDist (j + 1) (j + 1))
      (syracIterDist_nonneg (j + 1) (j + 1))
    dsimp only at hkl_diff
    rw [hmrg] at hkl_diff
    have hp14 := hprop14 j (j + 1) (j + 1) hj (Nat.le_succ j) le_rfl
    have hrew_p14 :
        (∑ w : ZMod (3 ^ (j + 1)),
          |syracIterDist (j + 1) (j + 1) w -
            (1 / 3 : ℝ) * syracIterDist j j (projMod3Pow (j + 1) j (Nat.le_succ j) w)|) ≤
        C₂ * (1 / ((j : ℝ) ^ 2)) := by
      have h1 : ∀ w : ZMod (3 ^ (j + 1)),
          syracIterDist (j + 1) j (projMod3Pow (j + 1) j (Nat.le_succ j) w) =
            syracIterDist j j (projMod3Pow (j + 1) j (Nat.le_succ j) w) :=
        fun _ => syracIterDist_eq_of_le (Nat.le_succ j) _
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
      have hrpow : (j : ℝ) ^ (-((2 : ℕ) : ℝ)) = 1 / ((j : ℝ) ^ 2) := by
        rw [Real.rpow_neg hj_pos.le, Real.rpow_natCast, one_div]
      simpa [Nat.add_sub_cancel_left, pow_one, h1, hrpow] using hp14
    have hmul3 := mul_le_mul_of_nonneg_left hrew_p14 (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  have htele : syrUniformKL (n + 1) (syracIterDist (n + 1) (n + 1)) -
      syrUniformKL 1 (syracIterDist 1 1) =
      ∑ i ∈ Finset.range n,
        (syrUniformKL (i + 1 + 1) (syracIterDist (i + 1 + 1) (i + 1 + 1)) -
          syrUniformKL (i + 1) (syracIterDist (i + 1) (i + 1))) := by
    exact (Finset.sum_range_sub
      (fun k => syrUniformKL (k + 1) (syracIterDist (k + 1) (k + 1))) n).symm
  have hsum_bd :
      ∑ i ∈ Finset.range n,
        (syrUniformKL (i + 1 + 1) (syracIterDist (i + 1 + 1) (i + 1 + 1)) -
          syrUniformKL (i + 1) (syracIterDist (i + 1) (i + 1))) ≤
      3 * C₂ * ∑ i ∈ Finset.range n, (1 : ℝ) / (((i + 1 : ℕ) : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hstep_kl (i + 1) (by omega)
  have h2 := t22ZMod_sum_inv_sq_le_two n
  nlinarith

end
end CollatzSynthesis.Tier3BClosure

/- APAF Bioinformatics | TwistedZModKLCore.lean | Approved | 2026-12-07 -/
