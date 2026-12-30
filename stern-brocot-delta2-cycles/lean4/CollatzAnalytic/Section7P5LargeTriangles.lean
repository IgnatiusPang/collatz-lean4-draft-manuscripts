/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7P5PascalAndPairCore
import CollatzAnalytic.Section7P5TriangleWhiteMoat
import CollatzAnalytic.Section7P5StopChernoff
import CollatzAnalytic.Section7P5RenewalAndStrip
import CollatzAnalytic.Section7StripCovering

/-!
# `CollatzAnalytic.Section7P5LargeTriangles`

Stage B (4 of 6) for `SB #729`: general-`q₀` `geomPairTupleExpectQ0` subslice,
append-product, and Chernoff deviation bounds around `μ₂(q₀) = 2 / (1 - q₀)`,
`SubintervalGoodQ0`, and `tao_lemma_7_10_p5_large_triangles` uniformly across
`q₀ ∈ [163 / 256, 327 / 512]`.

Exports: `geomPairTupleExpectQ0_subslice`, `geomPairTupleExpectQ0_append_nonneg_mul`,
`geomPairTupleExpectQ0_chernoff_dev`, `SubintervalGoodQ0`, `subinterval_dev_all_q0`,
`geomPairTupleExpectQ0_subinterval_bad_le`, `HitLargeTriangleP5`,
`tao_lemma_7_10_p5_large_triangles`.

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`.
Pure discrete `tsum` and `Finset.sum` arguments; zero Bochner integrals authored,
zero `sorryAx`, zero `native_decide`/`Lean.ofReduceBool`, zero `maxHeartbeats`,
and zero legacy hub imports (`ChristoffelCycles`, `NoChristoffelCycles`, `TwoSwapCycles`).
-/

namespace CollatzAnalytic

open scoped BigOperators
open Filter Topology CollatzLean
noncomputable section
open Classical

/-! ## 1. General-`q₀` Subslice, Append-Product, and Chernoff Deviation Bounds -/

theorem geomPairTupleExpectQ0_append_nonneg_mul {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (a b : ℕ) (B_F B_G M : ℝ) (F : List ℕ → ℝ) (G : List ℕ → List ℕ → ℝ)
    (hF : ∀ cs₁, cs₁.length = a → (∀ c ∈ cs₁, 2 ≤ c) → 0 ≤ F cs₁ ∧ F cs₁ ≤ B_F)
    (hG : ∀ cs₁ cs₂, cs₁.length = a → cs₂.length = b →
      (∀ c ∈ cs₁, 2 ≤ c) → (∀ c ∈ cs₂, 2 ≤ c) → 0 ≤ G cs₁ cs₂ ∧ G cs₁ cs₂ ≤ B_G)
    (hmul : ∀ cs₁, cs₁.length = a → (∀ c ∈ cs₁, 2 ≤ c) →
      geomPairTupleExpectQ0 q₀ b (fun cs₂ => G cs₁ cs₂) ≤ M) (hM0 : 0 ≤ M) :
    geomPairTupleExpectQ0 q₀ (a + b) (fun cs => F (cs.take a) * G (cs.take a) (cs.drop a)) ≤
      M * geomPairTupleExpectQ0 q₀ a F := by
  induction a generalizing F G with
  | zero =>
    simp only [zero_add, List.take_zero, List.drop_zero, geomPairTupleExpectQ0]
    rw [geomPairTupleExpectQ0_mul_const]
    exact (mul_le_mul_of_nonneg_left (hmul [] rfl fun _ hc => by simp at hc)
      (hF [] rfl fun _ hc => by simp at hc).1).trans_eq (mul_comm _ _)
  | succ a ih =>
    rw [Nat.succ_add]; simp only [geomPairTupleExpectQ0]
    have hpt : ∀ c, 2 ≤ c →
        geomPairTupleExpectQ0 q₀ (a + b) (fun cs =>
          F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1))) ≤
        M * geomPairTupleExpectQ0 q₀ a (fun cs₁ => F (c :: cs₁)) := fun c hc => by
      have hcgr := geomPairTupleExpectQ0_congr_len q₀ (a + b)
        (fun cs => F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1)))
        (fun cs => F (c :: cs.take a) * G (c :: cs.take a) (cs.drop a)) fun _ _ _ => rfl
      rw [hcgr]
      exact ih (fun cs₁ => F (c :: cs₁)) (fun cs₁ cs₂ => G (c :: cs₁) cs₂)
        (fun cs₁ hl h2 => hF (c :: cs₁) (by simp [hl]) fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hc) (h2 x))
        (fun cs₁ cs₂ h1 h2 hc1 hc2 => hG (c :: cs₁) cs₂ (by simp [h1]) h2
          (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hc) (hc1 x)) hc2)
        (fun cs₁ hl h2 => hmul (c :: cs₁) (by simp [hl]) fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hc) (h2 x))
    let B : ℝ := max (B_F * B_G) (M * B_F)
    have hB_F : 0 ≤ B_F := by
      have hh := hF (List.replicate (a + 1) 2) List.length_replicate fun x hx => by simp at hx; omega
      exact hh.1.trans hh.2
    exact (geomPairExpectQ0_mono_of_bd hq0 hq1 B
      (fun c hc => geomPairTupleExpectQ0_nonneg hq0 fun cs hl h2 => by
        have htlen : ((c :: cs).take (a + 1)).length = a + 1 := by simp; omega
        have hdlen : ((c :: cs).drop (a + 1)).length = b := by simp; omega
        have hc2 : ∀ x ∈ c :: cs, 2 ≤ x := fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hc) (h2 x)
        exact mul_nonneg (hF _ htlen fun x hx => hc2 x (List.mem_of_mem_take hx)).1
          (hG _ _ htlen hdlen (fun x hx => hc2 x (List.mem_of_mem_take hx)) (fun x hx => hc2 x (List.mem_of_mem_drop hx))).1)
      hpt
      (fun c hc => (mul_le_mul_of_nonneg_left (geomPairTupleExpectQ0_le_const hq0 hq1 a B_F _ fun cs₁ hl h2 =>
        hF (c :: cs₁) (by simp [hl]) fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hc) (h2 x)) hM0).trans (le_max_right _ _))).trans_eq
      (geomPairExpectQ0_mul_left q₀ M _)

theorem geomPairTupleExpectQ0_subslice {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (i t m : ℕ) (hit : i + t ≤ m) (Q : List ℕ → Prop) :
    geomPairTupleExpectQ0 q₀ m (fun cs => if Q ((cs.drop i).take t) then 1 else 0) =
      geomPairTupleExpectQ0 q₀ t (fun sub => if Q sub then 1 else 0) := by
  have htake : ∀ (a b : ℕ) (R : List ℕ → Prop),
      geomPairTupleExpectQ0 q₀ (a + b) (fun cs => if R (cs.take a) then 1 else 0) =
        geomPairTupleExpectQ0 q₀ a (fun cs => if R cs then 1 else 0) := by
    intro a b R; induction a generalizing R with
    | zero =>
      simp only [zero_add, List.take_zero, geomPairTupleExpectQ0]
      by_cases h : R [] <;> simp [h, geomPairTupleExpectQ0_const hq0 hq1]
    | succ a ih =>
      rw [Nat.succ_add]; simp only [geomPairTupleExpectQ0]
      refine congrArg (geomPairExpectQ0 q₀) (funext fun s => ?_)
      exact (geomPairTupleExpectQ0_congr_len q₀ (a + b)
        (fun cs => if R ((s :: cs).take (a + 1)) then (1 : ℝ) else 0)
        (fun cs => if R (s :: cs.take a) then (1 : ℝ) else 0) fun _ _ _ => rfl).trans
        (ih fun sub => R (s :: sub))
  have hdrop : ∀ (j r : ℕ) (_ : j ≤ r) (R : List ℕ → Prop),
      geomPairTupleExpectQ0 q₀ r (fun cs => if R (cs.drop j) then 1 else 0) =
        geomPairTupleExpectQ0 q₀ (r - j) (fun sub => if R sub then 1 else 0) := by
    intro j r hjr R; induction j generalizing r R with
    | zero => simp
    | succ j ih => cases r with
      | zero => omega
      | succ r =>
        simp only [geomPairTupleExpectQ0, Nat.succ_sub_succ]
        rw [show (fun c => geomPairTupleExpectQ0 q₀ r (fun cs => if R ((c :: cs).drop (j + 1)) then (1 : ℝ) else 0)) =
          fun _ => geomPairTupleExpectQ0 q₀ (r - j) (fun sub => if R sub then (1 : ℝ) else 0) by
            funext c; exact (geomPairTupleExpectQ0_congr_len q₀ r _ (fun cs => if R (cs.drop j) then 1 else 0)
              fun _ _ _ => rfl).trans (ih r (by omega) R), geomPairExpectQ0_const hq0 hq1]
  rw [hdrop i m (by omega) (fun sub => Q (sub.take t)), show m - i = t + (m - i - t) by omega]
  exact htake t (m - i - t) Q

private theorem geomPairTupleExpectQ0_markov_exp {q₀ : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (m : ℕ) (P : List ℕ → Prop) (u thr : ℝ) (hu0 : 0 < u) (hqu : q₀ * u < 1) (hthr : 0 < thr)
    (himp : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → P cs → thr ≤ u ^ cs.sum) :
    geomPairTupleExpectQ0 q₀ m (fun cs => if P cs then (1 : ℝ) else 0) ≤
      thr⁻¹ * (((1 - q₀) * u / (1 - q₀ * u)) ^ 2) ^ m := by
  have hsum_mgf := pascalWQ0_mgf_eq hq0 hu0 hqu
  have hbase : ∀ (k : ℕ) (Q : List ℕ → Prop) (B : ℝ), 0 ≤ B →
      (∀ cs, cs.length = k → (∀ c ∈ cs, 2 ≤ c) → (if Q cs then (1 : ℝ) else 0) ≤ B * u ^ cs.sum) →
      geomPairTupleExpectQ0 q₀ k (fun cs => if Q cs then (1 : ℝ) else 0) ≤
        B * (((1 - q₀) * u / (1 - q₀ * u)) ^ 2) ^ k := by
    intro k; induction k with
    | zero =>
      intro Q B _ hQ; simp only [geomPairTupleExpectQ0, pow_zero, mul_one]
      simpa using hQ [] rfl fun _ hc => by simp at hc
    | succ k ih =>
      intro Q B hB hQ; simp only [geomPairTupleExpectQ0]
      have hM_nn : 0 ≤ (((1 - q₀) * u / (1 - q₀ * u)) ^ 2) ^ k := by positivity
      have hstep : ∀ c, 2 ≤ c →
          geomPairTupleExpectQ0 q₀ k (fun cs => if Q (c :: cs) then (1 : ℝ) else 0) ≤
            (B * (((1 - q₀) * u / (1 - q₀ * u)) ^ 2) ^ k) * u ^ c := fun c hc =>
        (ih (fun cs => Q (c :: cs)) (B * u ^ c) (by positivity) fun cs hl h2 => by
          have := hQ (c :: cs) (by simp [hl]) (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hc) (h2 x))
          simpa [List.sum_cons, pow_add, mul_assoc] using this).trans_eq (by ring)
      rw [geomPairExpectQ0_eq_pascal_tsum]
      have hsi : Summable (fun b : ℕ => pascalWQ0 q₀ b * geomPairTupleExpectQ0 q₀ k (fun cs => if Q (b :: cs) then (1 : ℝ) else 0)) :=
        Summable.of_nonneg_of_le
          (fun b => mul_nonneg (pascalWQ0_nonneg hq0 b) (geomPairTupleExpectQ0_nonneg hq0 fun _ _ _ => by split_ifs <;> norm_num))
          (fun b => mul_le_of_le_one_right (pascalWQ0_nonneg hq0 b) (geomPairTupleExpectQ0_le_const hq0 hq1 k 1 _ fun _ _ _ => by split_ifs <;> constructor <;> norm_num))
          (hasSum_pascalWQ0 hq0 hq1).summable
      have hpt : ∀ b : ℕ, pascalWQ0 q₀ b * geomPairTupleExpectQ0 q₀ k (fun cs => if Q (b :: cs) then (1 : ℝ) else 0) ≤
          (B * (((1 - q₀) * u / (1 - q₀ * u)) ^ 2) ^ k) * (pascalWQ0 q₀ b * u ^ b) := fun b => by
        by_cases hb : 2 ≤ b
        · exact (mul_le_mul_of_nonneg_left (hstep b hb) (pascalWQ0_nonneg hq0 b)).trans_eq (by ring)
        · simp [pascalWQ0, hb]
      exact (hsi.tsum_le_tsum hpt (hsum_mgf.summable.mul_left _)).trans_eq
        (by rw [tsum_mul_left, hsum_mgf.tsum_eq, pow_succ]; ring)
  exact hbase m P thr⁻¹ (inv_nonneg.mpr hthr.le) fun cs hl h2 => by
    by_cases hp : P cs
    · rw [ite_eq_left hp]; exact (one_le_inv_mul₀ hthr |>.mpr (himp cs hl h2 hp))
    · rw [ite_eq_right hp]; positivity

private lemma p5_chernoff_mgf_comb {u c_s s D a δ : ℝ} {t : ℕ}
    (hu_pos : 0 < u) (hcs_pos : 0 < c_s) (hs_bd : u ^ s ≤ Real.exp (-D * δ / 2))
    (hf_bd : u ^ (-2 * a) * c_s ^ (-(2 : ℝ)) ≤ Real.exp (20 * δ ^ 2))
    (h20tδ : 20 * (t : ℝ) * δ ^ 2 ≤ D * δ / 4) :
    (u ^ (2 * (1 + a) * (t : ℝ) - s))⁻¹ * ((u / c_s) ^ 2) ^ t ≤ Real.exp (-D * δ / 4) := by
  have hsq_eq : ((u / c_s) ^ 2) ^ t = u ^ (2 * (t : ℝ)) * (c_s ^ (-(2 : ℝ))) ^ t := by
    rw [div_pow, div_eq_mul_inv, mul_pow, ← pow_mul, ← Real.rpow_natCast u (2 * t)]; push_cast; congr 1
    rw [← inv_pow, Real.rpow_neg hcs_pos.le, ← Real.inv_rpow hcs_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrhs_eq : (u ^ (2 * (1 + a) * (t : ℝ) - s))⁻¹ * ((u / c_s) ^ 2) ^ t =
      u ^ s * (u ^ (-2 * a) * c_s ^ (-(2 : ℝ))) ^ t := by
    rw [← Real.rpow_neg hu_pos.le, show -(2 * (1 + a) * (t : ℝ) - s) = s + (-2 * a * (t : ℝ) - 2 * (t : ℝ)) by ring,
      Real.rpow_add hu_pos, Real.rpow_sub hu_pos, hsq_eq, mul_pow,
      show (u ^ (-2 * a)) ^ t = u ^ (-2 * a * (t : ℝ)) by rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le],
      div_eq_mul_inv, ← Real.rpow_neg hu_pos.le]
    calc u ^ s * (u ^ (-2 * a * (t : ℝ)) * u ^ (-(2 * (t : ℝ)))) * (u ^ (2 * (t : ℝ)) * (c_s ^ (-(2 : ℝ))) ^ t)
        = u ^ s * (u ^ (-2 * a * (t : ℝ)) * ((u ^ (-(2 * (t : ℝ))) * u ^ (2 * (t : ℝ))) * (c_s ^ (-(2 : ℝ))) ^ t)) := by ring
      _ = u ^ s * (u ^ (-2 * a * (t : ℝ)) * (c_s ^ (-(2 : ℝ))) ^ t) := by rw [← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  have hbase_nn : 0 ≤ u ^ (-2 * a) * c_s ^ (-(2 : ℝ)) := mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.rpow_nonneg hcs_pos.le _)
  have hpow_bd : (u ^ (-2 * a) * c_s ^ (-(2 : ℝ))) ^ t ≤ Real.exp (20 * (t : ℝ) * δ ^ 2) :=
    (pow_le_pow_left₀ hbase_nn hf_bd t).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
  rw [hrhs_eq]; exact (mul_le_mul hs_bd hpow_bd (pow_nonneg hbase_nn _) (Real.exp_nonneg _)).trans
    ((by rw [← Real.exp_add] : _ = _).trans_le (Real.exp_le_exp.mpr (by linarith)))

private lemma p5_chernoff_side_setup {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) (t : ℕ) (D : ℝ) (ht : 1 ≤ t) :
    let δ : ℝ := min (1 / 8 : ℝ) (D / (80 * (t : ℝ))); let a : ℝ := q₀ / (1 - q₀)
    0 < q₀ ∧ q₀ < 1 ∧ 0 < a ∧ a ≤ 2 ∧ 2 / (1 - q₀) = 2 * (1 + a) ∧
      (0 ≤ D → 0 ≤ δ ∧ δ ≤ 1 / 8 ∧ 20 * (t : ℝ) * δ ^ 2 ≤ D * δ / 4) := by
  intro δ a
  have hq0 : 0 < q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  refine ⟨hq0, hq1, div_pos hq0 (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith),
    by dsimp [a]; field_simp [sub_ne_zero.mpr hq1.ne']; ring, fun hD => ?_⟩
  have hδ0 : 0 ≤ δ := le_min (by norm_num) (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 / 8 : ℝ) (D / (80 * (t : ℝ)))) (by positivity : 0 ≤ 20 * (t : ℝ))
  have heq : 20 * (t : ℝ) * (D / (80 * (t : ℝ))) = D / 4 := by field_simp [ht_pos.ne']; ring
  exact ⟨hδ0, min_le_left _ _, by nlinarith [mul_le_mul_of_nonneg_right (h1.trans_eq heq) hδ0]⟩

private lemma p5_chernoff_exp_prod {u c_s a b₁ b₂ d₁ d₂ δ : ℝ}
    (hu_pos : 0 < u) (hcs_pos : 0 < c_s) (ha0 : 0 ≤ a) (h1 : u⁻¹ ≤ b₁) (h2 : c_s⁻¹ ≤ b₂)
    (hb1 : b₁ ≤ Real.exp d₁) (hb2 : b₂ ≤ Real.exp d₂) (hd : 2 * a * d₁ + 2 * d₂ ≤ 20 * δ ^ 2) :
    u ^ (-2 * a) * c_s ^ (-(2 : ℝ)) ≤ Real.exp (20 * δ ^ 2) := by
  have he1 : u ^ (-2 * a) ≤ Real.exp (2 * a * d₁) := by
    rw [show -2 * a = -(2 * a) by ring, Real.rpow_neg hu_pos.le, ← Real.inv_rpow hu_pos.le]
    exact (Real.rpow_le_rpow (inv_nonneg.mpr hu_pos.le) (h1.trans hb1) (by positivity)).trans_eq (by rw [← Real.exp_mul]; congr 1; ring)
  have he2 : c_s ^ (-(2 : ℝ)) ≤ Real.exp (2 * d₂) := by
    rw [Real.rpow_neg hcs_pos.le, ← Real.inv_rpow hcs_pos.le]
    exact (Real.rpow_le_rpow (inv_nonneg.mpr hcs_pos.le) (h2.trans hb2) (by norm_num)).trans_eq (by rw [← Real.exp_mul]; congr 1; ring)
  exact (mul_le_mul he1 he2 (Real.rpow_nonneg hcs_pos.le _) (Real.exp_nonneg _)).trans ((by rw [← Real.exp_add] : _ = _).trans_le (Real.exp_le_exp.mpr hd))

private lemma p5_chernoff_upper_one {q₀ D : ℝ} {t : ℕ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) (ht : 1 ≤ t) (hD : 0 ≤ D) :
    let δ : ℝ := min (1 / 8 : ℝ) (D / (80 * (t : ℝ)))
    geomPairTupleExpectQ0 q₀ t (fun cs => if (2 / (1 - q₀)) * (t : ℝ) + D ≤ (cs.sum : ℝ) then (1 : ℝ) else 0) ≤ Real.exp (-D * δ / 4) := by
  intro δ; set a : ℝ := q₀ / (1 - q₀)
  obtain ⟨hq0, hq1, ha_pos, ha_le2, hμ_eq, hδ_pack⟩ := p5_chernoff_side_setup hlo hhi t D ht
  obtain ⟨hδ0, hδ18, h20tδ⟩ := hδ_pack hD
  set u : ℝ := 1 + δ; have hu_pos : 0 < u := by dsimp [u]; linarith
  have hqu : q₀ * u < 1 := by dsimp [u]; nlinarith
  have h1ad_pos : 0 < 1 - a * δ := by nlinarith
  have hmkv := geomPairTupleExpectQ0_markov_exp hq0.le hq1 t
    (fun cs => (2 / (1 - q₀)) * (t : ℝ) + D ≤ (cs.sum : ℝ)) u (u ^ ((2 / (1 - q₀)) * (t : ℝ) + D))
    hu_pos hqu (Real.rpow_pos_of_pos hu_pos _) fun cs _ _ hp => by rw [← Real.rpow_natCast u cs.sum]; exact Real.rpow_le_rpow_of_exponent_le (by dsimp [u]; linarith) hp
  have hmgf_eq : (1 - q₀) * u / (1 - q₀ * u) = u / (1 - a * δ) := by
    rw [div_eq_div_iff (by linarith) h1ad_pos.ne']; dsimp [a, u]; field_simp [show 1 - q₀ ≠ 0 by linarith]; ring
  have hf_bd : u ^ (-2 * a) * (1 - a * δ) ^ (-(2 : ℝ)) ≤ Real.exp (20 * δ ^ 2) := by
    have hsub : a * δ ≤ 1 / 4 := by nlinarith
    have h1 : u⁻¹ ≤ 1 - δ + δ ^ 2 := (inv_le_iff_one_le_mul₀ hu_pos).mpr (by dsimp [u]; nlinarith [pow_nonneg hδ0 3])
    have h2 : (1 - a * δ)⁻¹ ≤ 1 + a * δ + 2 * (a * δ) ^ 2 := (inv_le_iff_one_le_mul₀ h1ad_pos).mpr (by nlinarith [mul_nonneg (sq_nonneg (a * δ)) (by linarith : (0 : ℝ) ≤ 1 - 2 * (a * δ))])
    exact p5_chernoff_exp_prod (b₁ := 1 - δ + δ ^ 2) (b₂ := 1 + a * δ + 2 * (a * δ) ^ 2) (d₁ := -δ + δ ^ 2) (d₂ := a * δ + 2 * (a * δ) ^ 2) hu_pos h1ad_pos ha_pos.le h1 h2
      (by linarith [Real.add_one_le_exp (-δ + δ ^ 2)]) (by linarith [Real.add_one_le_exp (a * δ + 2 * (a * δ) ^ 2)])
      (by nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : 2 * a + 4 * a ^ 2 ≤ 20) (sq_nonneg δ)])
  have hD_bd : u ^ (-D) ≤ Real.exp (-D * δ / 2) := by
    have hleD : 1 - δ / 2 ≤ Real.exp (-δ / 2) := by linarith [Real.add_one_le_exp (-δ / 2)]
    rw [Real.rpow_neg hu_pos.le, ← Real.inv_rpow hu_pos.le]
    exact (Real.rpow_le_rpow (inv_nonneg.mpr hu_pos.le) (((inv_le_iff_one_le_mul₀ hu_pos).mpr (by dsimp [u]; nlinarith)).trans hleD) hD).trans_eq (by rw [← Real.exp_mul]; congr 1; ring)
  exact hmkv.trans (by rw [hmgf_eq, hμ_eq]; simpa [sub_neg_eq_add] using p5_chernoff_mgf_comb (s := -D) (D := D) hu_pos h1ad_pos hD_bd hf_bd h20tδ)

private lemma p5_chernoff_lower_one {q₀ D : ℝ} {t : ℕ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) (ht : 1 ≤ t) (hD : 0 ≤ D) :
    let δ : ℝ := min (1 / 8 : ℝ) (D / (80 * (t : ℝ)))
    geomPairTupleExpectQ0 q₀ t (fun cs => if (cs.sum : ℝ) + D ≤ (2 / (1 - q₀)) * (t : ℝ) then (1 : ℝ) else 0) ≤ Real.exp (-D * δ / 4) := by
  intro δ; set a : ℝ := q₀ / (1 - q₀)
  obtain ⟨hq0, hq1, ha_pos, ha_le2, hμ_eq, hδ_pack⟩ := p5_chernoff_side_setup hlo hhi t D ht
  obtain ⟨hδ0, hδ18, h20tδ⟩ := hδ_pack hD
  set u : ℝ := 1 - δ; have hu_pos : 0 < u := by dsimp [u]; linarith
  have hqu : q₀ * u < 1 := by dsimp [u]; nlinarith
  have h1ad_pos : 0 < 1 + a * δ := by positivity
  have hmkv := geomPairTupleExpectQ0_markov_exp hq0.le hq1 t
    (fun cs => (cs.sum : ℝ) + D ≤ (2 / (1 - q₀)) * (t : ℝ)) u (u ^ ((2 / (1 - q₀)) * (t : ℝ) - D))
    hu_pos hqu (Real.rpow_pos_of_pos hu_pos _) fun cs _ _ hp => by
      rw [← Real.rpow_natCast u cs.sum]; exact Real.rpow_le_rpow_of_exponent_ge hu_pos (by dsimp [u]; linarith) (by linarith)
  have hmgf_eq : (1 - q₀) * u / (1 - q₀ * u) = u / (1 + a * δ) := by
    rw [div_eq_div_iff (by linarith) h1ad_pos.ne']; dsimp [a, u]; field_simp [show 1 - q₀ ≠ 0 by linarith]; ring
  have hf_bd : u ^ (-2 * a) * (1 + a * δ) ^ (-(2 : ℝ)) ≤ Real.exp (20 * δ ^ 2) := by
    have h1 : u⁻¹ ≤ 1 + δ + 2 * δ ^ 2 := (inv_le_iff_one_le_mul₀ hu_pos).mpr
      (by dsimp [u]; nlinarith [mul_nonneg (sq_nonneg δ) (by linarith : (0 : ℝ) ≤ 1 - 2 * δ)])
    have h2 : (1 + a * δ)⁻¹ ≤ 1 - a * δ + (a * δ) ^ 2 := (inv_le_iff_one_le_mul₀ h1ad_pos).mpr (by nlinarith [pow_nonneg (mul_nonneg ha_pos.le hδ0) 3])
    exact p5_chernoff_exp_prod (b₁ := 1 + δ + 2 * δ ^ 2) (b₂ := 1 - a * δ + (a * δ) ^ 2)
      (d₁ := δ + 2 * δ ^ 2) (d₂ := -(a * δ) + (a * δ) ^ 2) hu_pos h1ad_pos ha_pos.le h1 h2
      (by linarith [Real.add_one_le_exp (δ + 2 * δ ^ 2)]) (by linarith [Real.add_one_le_exp (-(a * δ) + (a * δ) ^ 2)])
      (by nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : 4 * a + 2 * a ^ 2 ≤ 20) (sq_nonneg δ)])
  have hD_bd : u ^ D ≤ Real.exp (-D * δ / 2) := by
    have hu_exp : u ≤ Real.exp (-δ / 2) := by dsimp [u]; linarith [Real.add_one_le_exp (-δ / 2)]
    exact (Real.rpow_le_rpow hu_pos.le hu_exp hD).trans_eq (by rw [← Real.exp_mul]; congr 1; ring)
  exact hmkv.trans (by rw [hmgf_eq, hμ_eq]; exact p5_chernoff_mgf_comb hu_pos h1ad_pos hD_bd hf_bd h20tδ)

/-- General-`q₀` Chernoff deviation bound around `μ₂(q₀) * t` on `[163 / 256, 327 / 512]`. -/
theorem geomPairTupleExpectQ0_chernoff_dev {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512)
    (t : ℕ) (D : ℝ) (ht : 1 ≤ t) (hD : 0 ≤ D) :
    let δ : ℝ := min (1 / 8 : ℝ) (D / (80 * (t : ℝ)))
    geomPairTupleExpectQ0 q₀ t (fun cs =>
        if D ≤ |(cs.sum : ℝ) - (2 / (1 - q₀)) * (t : ℝ)| then 1 else 0) ≤
      2 * Real.exp (-D * δ / 4) := by
  intro δ
  have hq0 : 0 ≤ q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  have hupper := p5_chernoff_upper_one hlo hhi ht hD
  have hlower := p5_chernoff_lower_one hlo hhi ht hD
  have hmono := geomPairTupleExpectQ0_mono_of_bd hq0 hq1 t 2
    (fun cs => if D ≤ |(cs.sum : ℝ) - (2 / (1 - q₀)) * (t : ℝ)| then (1 : ℝ) else 0)
    (fun cs => (if (2 / (1 - q₀)) * (t : ℝ) + D ≤ (cs.sum : ℝ) then (1 : ℝ) else 0) +
      (if (cs.sum : ℝ) + D ≤ (2 / (1 - q₀)) * (t : ℝ) then 1 else 0))
    (fun _ _ _ => by split_ifs <;> norm_num)
    (fun cs _ _ => by
      by_cases h : D ≤ |(cs.sum : ℝ) - (2 / (1 - q₀)) * (t : ℝ)|
      · rw [ite_eq_left h]; rcases le_abs.mp h with hp | hn
        · rw [ite_eq_left (by linarith : (2 / (1 - q₀)) * (t : ℝ) + D ≤ (cs.sum : ℝ))]; split_ifs <;> norm_num
        · rw [ite_eq_left (by linarith : (cs.sum : ℝ) + D ≤ (2 / (1 - q₀)) * (t : ℝ))]; split_ifs <;> norm_num
      · rw [ite_eq_right h]; split_ifs <;> norm_num)
    (fun _ _ _ => by split_ifs <;> norm_num)
  rw [geomPairTupleExpectQ0_add_of_bd hq0 hq1 t 1 _ _
    (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
    (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)] at hmono
  linarith

/-! ## 2. `SubintervalGoodQ0` and `tao_lemma_7_10_p5_large_triangles` -/

def SubintervalGoodQ0 (q₀ : ℝ) (L₂ m : ℕ) (cs : List ℕ) : Prop :=
  ∀ i t : ℕ, i + t ≤ m → L₂ ^ 3 ≤ t →
    |(((cs.drop i).take t).sum : ℝ) - (2 / (1 - q₀)) * (t : ℝ)| < (Nat.sqrt t : ℝ) * (L₂ : ℝ)

theorem subinterval_dev_all_q0 {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512)
    {C_max L₂ m : ℕ} {cs : List ℕ} (hsmall : HasSmallJumps C_max cs)
    (hsub : SubintervalGoodQ0 q₀ L₂ m cs) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    |(((cs.drop i).take (j - i)).sum : ℝ) - (2 / (1 - q₀)) * ((j - i : ℕ) : ℝ)| ≤
      (Nat.sqrt (j - i) : ℝ) * (L₂ : ℝ) + ((C_max + 6) * L₂ ^ 3 : ℝ) := by
  by_cases hbig : L₂ ^ 3 ≤ j - i
  · linarith [hsub i (j - i) (by omega) hbig, (by positivity : (0 : ℝ) ≤ ((C_max + 6) * L₂ ^ 3 : ℝ))]
  · have hlt : j - i < L₂ ^ 3 := Nat.lt_of_not_ge hbig
    have hsum_le : ((cs.drop i).take (j - i)).sum ≤ (j - i) * C_max :=
      (List.sum_le_length_nsmul _ _ fun c hc => hsmall c (List.mem_of_mem_drop (List.mem_of_mem_take hc))).trans
        (Nat.mul_le_mul_right C_max (by simp [List.length_take, List.length_drop]))
    have hμ_hi : 2 / (1 - q₀) ≤ 6 := (mu2_bounds_p5 hlo hhi).2.trans (by norm_num)
    have hlt_r : ((j - i : ℕ) : ℝ) ≤ (L₂ : ℝ) ^ 3 := by exact_mod_cast hlt.le
    have hsum_r : (((cs.drop i).take (j - i)).sum : ℝ) ≤ (L₂ : ℝ) ^ 3 * (C_max : ℝ) :=
      ((by exact_mod_cast hsum_le : (((cs.drop i).take (j - i)).sum : ℝ) ≤ ((j - i : ℕ) : ℝ) * (C_max : ℝ))).trans (by nlinarith)
    have habs : |(((cs.drop i).take (j - i)).sum : ℝ) - (2 / (1 - q₀)) * ((j - i : ℕ) : ℝ)| ≤ ((C_max + 6) * L₂ ^ 3 : ℝ) := by
      rw [abs_le]; constructor <;> nlinarith [show (0 : ℝ) ≤ (((cs.drop i).take (j - i)).sum : ℝ) by positivity,
        show (0 : ℝ) ≤ 2 / (1 - q₀) by linarith [(mu2_bounds_p5 hlo hhi).1]]
    linarith [show (0 : ℝ) ≤ (Nat.sqrt (j - i) : ℝ) * (L₂ : ℝ) by positivity]

theorem geomPairTupleExpectQ0_subinterval_bad_le {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512)
    (m L₂ : ℕ) (hL : 2 ≤ L₂) :
    geomPairTupleExpectQ0 q₀ m (fun cs => if SubintervalGoodQ0 q₀ L₂ m cs then (0 : ℝ) else 1) ≤
      2 * ((m : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 1280) := by
  have hq0 : 0 ≤ q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  set S : Finset (ℕ × ℕ) :=
    (Finset.range m ×ˢ Finset.range (m + 1)).filter fun p => p.1 + p.2 ≤ m ∧ L₂ ^ 3 ≤ p.2
  let Q : (ℕ × ℕ) → List ℕ → Prop := fun p cs =>
    (Nat.sqrt p.2 : ℝ) * (L₂ : ℝ) ≤ |(((cs.drop p.1).take p.2).sum : ℝ) - (2 / (1 - q₀)) * (p.2 : ℝ)|
  have hcongr := geomPairTupleExpectQ0_congr_len q₀ m
    (fun cs => if SubintervalGoodQ0 q₀ L₂ m cs then (0 : ℝ) else 1)
    (fun cs => if ¬ SubintervalGoodQ0 q₀ L₂ m cs then (1 : ℝ) else 0)
    fun cs _ _ => by by_cases h : SubintervalGoodQ0 q₀ L₂ m cs <;> simp [h]
  rw [hcongr]
  have hmono := geomPairTupleExpectQ0_mono_of_bd hq0 hq1 m (S.card + 1 : ℝ)
    (fun cs => if ¬ SubintervalGoodQ0 q₀ L₂ m cs then (1 : ℝ) else 0)
    (fun cs => ∑ p ∈ S, if Q p cs then (1 : ℝ) else 0)
    (fun _ _ _ => by split_ifs <;> norm_num)
    (fun cs _ _ => by
      by_cases hbad : ¬ SubintervalGoodQ0 q₀ L₂ m cs
      · rw [ite_eq_left hbad]
        have hbad' := hbad
        simp only [SubintervalGoodQ0, not_forall, not_lt] at hbad'
        rcases hbad' with ⟨i, t, hit, htL, hb⟩
        have ht1 : 1 ≤ t := (Nat.one_le_pow 3 L₂ (by omega)).trans htL
        have hpm : (i, t) ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hit, htL⟩
        have hq_it : Q (i, t) cs := hb
        have h1 : (1 : ℝ) ≤ if Q (i, t) cs then (1 : ℝ) else 0 := by rw [ite_eq_left hq_it]
        exact h1.trans (Finset.single_le_sum (f := fun p => if Q p cs then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hpm)
      · rw [ite_eq_right hbad]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    (fun _ _ _ => (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> norm_num).trans (by simp))
  have hu := hmono.trans (geomPairTupleExpectQ0_finset_sum_le hq0 hq1 S m
    (fun p cs => if Q p cs then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num))
  have hterm : ∀ p ∈ S, geomPairTupleExpectQ0 q₀ m (fun cs => if Q p cs then (1 : ℝ) else 0) ≤
      2 * Real.exp (-((L₂ : ℝ) ^ 2) / 1280) := fun p hp => by
    rcases (Finset.mem_filter.mp hp).2 with ⟨hit, htL⟩
    have ht1 : 1 ≤ p.2 := (Nat.one_le_pow 3 L₂ (by omega)).trans htL
    rw [geomPairTupleExpectQ0_subslice hq0 hq1 p.1 p.2 m hit (fun sub =>
      (Nat.sqrt p.2 : ℝ) * (L₂ : ℝ) ≤ |(sub.sum : ℝ) - (2 / (1 - q₀)) * (p.2 : ℝ)|)]
    have hch := geomPairTupleExpectQ0_chernoff_dev hlo hhi p.2 ((Nat.sqrt p.2 : ℝ) * (L₂ : ℝ)) ht1 (by positivity)
    refine hch.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    set D : ℝ := (Nat.sqrt p.2 : ℝ) * (L₂ : ℝ)
    have ht_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr ht1
    have hsq_ge : (p.2 : ℝ) / 4 ≤ (Nat.sqrt p.2 : ℝ) ^ 2 := by
      have hs1 : 1 ≤ Nat.sqrt p.2 := Nat.sqrt_pos.mpr (by have := Nat.pow_le_pow_left hL 3; omega)
      have hlt : p.2 < 4 * (Nat.sqrt p.2) ^ 2 :=
        (Nat.lt_succ_sqrt p.2).trans_le (by rw [← sq]; exact (Nat.pow_le_pow_left (by omega : Nat.sqrt p.2 + 1 ≤ 2 * Nat.sqrt p.2) 2).trans_eq (by ring))
      linarith [show (p.2 : ℝ) < 4 * (Nat.sqrt p.2 : ℝ) ^ 2 by exact_mod_cast hlt]
    by_cases hsm : D ≤ 10 * (p.2 : ℝ)
    · rw [min_eq_right ((div_le_iff₀ (by positivity)).mpr (by linarith))]
      have hD2 : (p.2 : ℝ) / 4 * (L₂ : ℝ) ^ 2 ≤ D ^ 2 := (mul_le_mul_of_nonneg_right hsq_ge (by positivity)).trans_eq (by dsimp [D]; ring)
      have hdiv : ((L₂ : ℝ) ^ 2) / 1280 ≤ D * (D / (80 * (p.2 : ℝ))) / 4 := by
        rw [show D * (D / (80 * (p.2 : ℝ))) / 4 = D ^ 2 / (320 * (p.2 : ℝ)) by ring, le_div_iff₀ (by positivity)]
        linarith
      linarith
    · rw [min_eq_left ((le_div_iff₀ (by positivity)).mpr (by linarith))]
      have hL2_t : (L₂ : ℝ) ^ 2 ≤ (p.2 : ℝ) := by exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < L₂) (by decide : 2 ≤ 3)).trans htL
      linarith
  have hcard : S.card ≤ m ^ 2 := by
    let S' := (Finset.range m ×ˢ Finset.Icc 1 m).filter fun p => p.1 + p.2 ≤ m ∧ L₂ ^ 3 ≤ p.2
    have hsub : S ⊆ S' := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hm, hit, htL⟩
      rcases Finset.mem_product.mp hm with ⟨hp1, _⟩
      have hp21 : 1 ≤ p.2 := (Nat.one_le_pow 3 L₂ (by omega)).trans htL
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, Finset.mem_Icc.mpr ⟨hp21, by omega⟩⟩, hit, htL⟩
    exact ((Finset.card_le_card hsub).trans (Finset.card_le_card (Finset.filter_subset _ _))).trans_eq
      (by rw [Finset.card_product, Finset.card_range, Nat.card_Icc]; simp [sq])
  exact (hu.trans (Finset.sum_le_card_nsmul _ _ _ hterm)).trans
    (by rw [nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (S.card : ℝ) ≤ (m : ℝ) ^ 2) (by positivity)).trans_eq (by ring))

/-- Event that a small-jump suffix `rem` after black point `(k_x, l_x)` hits a large black
    `p = 5` triangle (`pointVal2P5 ≥ D_y`) within `[l_wall + 1, l_wall + T]`. -/
def HitLargeTriangleP5 (n k_x l_x T C_max D_y m_rem : ℕ) (ξ : ZMod (5 ^ n)) (rem : List ℕ) : Prop :=
  HasSmallJumps C_max rem ∧ ∃ j ≤ m_rem, ∃ t ∈ Finset.Icc 1 T,
    (rem.take j).sum = pointVal2P5 n k_x l_x ξ + t ∧
      isBlackP5 n (k_x - 2 * j) (pointWallP5 n k_x l_x ξ + t) ξ ∧
      D_y ≤ pointVal2P5 n (k_x - 2 * j) (pointWallP5 n k_x l_x ξ + t) ξ

private lemma p5_large_tri_win_alg {N_s W Kc Lc Dy dx Δ r12 : ℝ}
    (hKc1 : 1 ≤ Kc) (hW0 : 0 ≤ W) (hLc0 : 0 ≤ Lc) (hDy0 : 0 < Dy)
    (hΔ0 : 0 ≤ Δ) (hr0 : 0 ≤ r12)
    (hrp12 : r12 ≤ 5 / Real.sqrt (dx + 1))
    (hN6 : N_s ≤ 6 + 5 * Δ / Dy)
    (hΔ_sq : Δ / Real.sqrt (dx + 1) ≤ 2 * Kc * Lc) :
    N_s * (14 * W * r12) ≤ 1024 * Kc * W * (1 / Real.sqrt (dx + 1) + Lc / Dy) := by
  have hmid : N_s * (14 * W * r12) ≤ (6 + 5 * Δ / Dy) * (14 * W * (5 / Real.sqrt (dx + 1))) :=
    mul_le_mul hN6 (mul_le_mul_of_nonneg_left hrp12 (by positivity)) (by positivity) (by positivity)
  have hmid_eq : (6 + 5 * Δ / Dy) * (14 * W * (5 / Real.sqrt (dx + 1))) =
      420 * W * (1 / Real.sqrt (dx + 1)) + 350 * W * ((Δ / Real.sqrt (dx + 1)) / Dy) := by ring
  have hterm1 : 420 * W * (1 / Real.sqrt (dx + 1)) ≤ 1024 * Kc * W * (1 / Real.sqrt (dx + 1)) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hterm2 : 350 * W * ((Δ / Real.sqrt (dx + 1)) / Dy) ≤ 1024 * Kc * W * (Lc / Dy) := by
    have hstep := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hΔ_sq hDy0.le) (by positivity : 0 ≤ 350 * W)
    have hrew : 350 * W * (2 * Kc * Lc / Dy) = 700 * (Kc * W * (Lc / Dy)) := by ring
    exact hstep.trans (by rw [hrew]; nlinarith [show 0 ≤ Kc * W * (Lc / Dy) by positivity])
  linarith

private lemma p5_taoG_tail_bound {c : ℝ} (hc : 0 < c) {K_c L_cut d_x Δ j : ℕ}
    (hK_ge : Nat.ceil (1 / c) ≤ K_c) (hΔ_eq : Δ = K_c * L_cut * (Nat.sqrt (d_x + 1) + 1))
    (hΔ_le_dx : Δ ≤ d_x) (hK1 : 1 ≤ K_c) (hj : j ≤ d_x) :
    taoG (j + 1) (c * (Δ : ℝ)) ≤ 2 * Real.exp (-((L_cut : ℝ) ^ 2)) := by
  have hcK : (1 : ℝ) ≤ c * (K_c : ℝ) :=
    ((div_le_iff₀ hc).mp ((Nat.le_ceil _).trans (by exact_mod_cast hK_ge))).trans_eq (mul_comm _ _)
  set M : ℝ := (L_cut : ℝ) * ((Nat.sqrt (d_x + 1) : ℝ) + 1)
  have hcΔ_ge : M ≤ c * (Δ : ℝ) := by
    rw [show (Δ : ℝ) = (K_c : ℝ) * M by rw [hΔ_eq]; dsimp [M]; push_cast; ring, ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hcK
  have hsq_exp : (L_cut : ℝ) ^ 2 ≤ (c * (Δ : ℝ)) ^ 2 / (j + 1 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have hsqrt_gt : (d_x + 1 : ℝ) ≤ ((Nat.sqrt (d_x + 1) : ℝ) + 1) ^ 2 := by
      exact_mod_cast (by rw [sq]; exact (Nat.lt_succ_sqrt (d_x + 1)).le)
    calc (L_cut : ℝ) ^ 2 * (j + 1 : ℝ)
        ≤ (L_cut : ℝ) ^ 2 * ((Nat.sqrt (d_x + 1) : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left
            ((by exact_mod_cast (by omega : j + 1 ≤ d_x + 1) : (j + 1 : ℝ) ≤ d_x + 1).trans hsqrt_gt)
            (by positivity)
      _ = M ^ 2 := by dsimp [M]; ring
      _ ≤ (c * (Δ : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hcΔ_ge 2
  have hL_lt_sq : (L_cut : ℝ) ≤ (Nat.sqrt (d_x + 1) : ℝ) + 1 := by
    have h2 : L_cut * (Nat.sqrt (d_x + 1) + 1) ≤ d_x := by
      have : 1 * (L_cut * (Nat.sqrt (d_x + 1) + 1)) ≤ K_c * L_cut * (Nat.sqrt (d_x + 1) + 1) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_right _ hK1
      omega
    have h3 : (L_cut : ℝ) * ((Nat.sqrt (d_x + 1) : ℝ) + 1) ≤ ((Nat.sqrt (d_x + 1) : ℝ) + 1) ^ 2 := by
      have h2r : (L_cut : ℝ) * ((Nat.sqrt (d_x + 1) : ℝ) + 1) ≤ (d_x : ℝ) := by exact_mod_cast h2
      have hsq : (d_x : ℝ) + 1 ≤ ((Nat.sqrt (d_x + 1) : ℝ) + 1) ^ 2 := by
        exact_mod_cast (by rw [sq]; exact (Nat.lt_succ_sqrt (d_x + 1)).le)
      linarith
    exact le_of_mul_le_mul_right (by rwa [sq] at h3) (by positivity)
  have habs_exp : (L_cut : ℝ) ^ 2 ≤ |c * (Δ : ℝ)| := by
    rw [abs_of_nonneg (by positivity)]
    exact ((by rw [sq]; exact mul_le_mul_of_nonneg_left hL_lt_sq (by positivity) : (L_cut : ℝ) ^ 2 ≤ M)).trans hcΔ_ge
  unfold taoG; rw [ite_eq_right (Nat.succ_ne_zero j)]; push_cast
  linarith [Real.exp_le_exp.mpr (neg_le_neg hsq_exp), Real.exp_le_exp.mpr (neg_le_neg habs_exp)]

private lemma p5_large_tri_tail_bound {q₀ c C : ℝ} (hq0 : 0 ≤ q₀) (hq1 : q₀ < 1)
    (hc : 0 < c) (hC : 0 < C) {K_c L_cut d_x Δ T m_rem : ℕ} (hK1 : 1 ≤ K_c)
    (hK_ge : Nat.ceil (1 / c) ≤ K_c) (hΔ_eq : Δ = K_c * L_cut * (Nat.sqrt (d_x + 1) + 1))
    (hΔ_le_dx : Δ ≤ d_x)
    (hpt : ∀ (j L₀ : ℕ), (geomPairTupleExpectQ0 q₀ j fun l => if l.sum = L₀ then 1 else 0) ≤
      7 * C * ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * taoG (j + 1) (c * |(L₀ : ℝ) + 3 - (2 / (1 - q₀)) * ((j + 1 : ℕ) : ℝ)|)) :
    geomPairTupleExpectQ0 q₀ m_rem (fun rem =>
        if ∃ p ∈ Finset.range (d_x + 1) ×ˢ Finset.Icc 1 T,
          p.1 ≤ m_rem ∧ (rem.take p.1).sum = d_x + p.2 ∧
            (Δ : ℝ) < |(d_x + p.2 + 3 : ℝ) - (2 / (1 - q₀)) * ((p.1 + 1 : ℕ) : ℝ)|
        then (1 : ℝ) else 0) ≤
      1024 * (K_c : ℝ) * C * (((d_x + 1) * T : ℕ) : ℝ) * Real.exp (-((L_cut : ℝ) ^ 2)) := by
  set TailIdx := Finset.range (d_x + 1) ×ˢ Finset.Icc 1 T
  let tailEv : (ℕ × ℕ) → List ℕ → Prop := fun p rem =>
    p.1 ≤ m_rem ∧ (rem.take p.1).sum = d_x + p.2 ∧
      (Δ : ℝ) < |(d_x + p.2 + 3 : ℝ) - (2 / (1 - q₀)) * ((p.1 + 1 : ℕ) : ℝ)|
  have hKc1 : (1 : ℝ) ≤ (K_c : ℝ) := by exact_mod_cast hK1
  have h1 := geomPairTupleExpectQ0_mono_of_bd hq0 hq1 m_rem (TailIdx.card + 1 : ℝ)
    (fun rem => if ∃ p ∈ TailIdx, tailEv p rem then (1 : ℝ) else 0)
    (fun rem => ∑ p ∈ TailIdx, if tailEv p rem then (1 : ℝ) else 0)
    (fun _ _ _ => by split_ifs <;> norm_num)
    (fun rem _ _ => by
      by_cases hpt_c : ∃ p ∈ TailIdx, tailEv p rem
      · rw [ite_eq_left hpt_c]; rcases hpt_c with ⟨p, hp, hpev⟩
        exact (show (1 : ℝ) ≤ if tailEv p rem then (1 : ℝ) else 0 by rw [ite_eq_left hpev]).trans
          (Finset.single_le_sum (f := fun p => if tailEv p rem then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hp)
      · rw [ite_eq_right hpt_c]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    (fun _ _ _ => (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> norm_num).trans (by simp))
  have h2 := h1.trans (geomPairTupleExpectQ0_finset_sum_le hq0 hq1 TailIdx m_rem _
    (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num))
  have hp_bd : ∀ p ∈ TailIdx, geomPairTupleExpectQ0 q₀ m_rem (fun rem => if tailEv p rem then (1 : ℝ) else 0) ≤
      1024 * (K_c : ℝ) * C * Real.exp (-((L_cut : ℝ) ^ 2)) := by
    rintro ⟨j, t⟩ hp_mem
    simp only [TailIdx, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp_mem
    by_cases hjm : j ≤ m_rem
    · have hmp := geomPairTupleExpectQ0_mono_of_bd hq0 hq1 m_rem 1
        (fun rem => if tailEv (j, t) rem then (1 : ℝ) else 0)
        (fun rem => if (rem.take j).sum = d_x + t then (1 : ℝ) else 0)
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun rem _ _ => by
          by_cases hev : tailEv (j, t) rem
          · rw [ite_eq_left hev, ite_eq_left hev.2.1]
          · rw [ite_eq_right hev]; split_ifs <;> norm_num)
        (fun _ _ _ => by split_ifs <;> norm_num)
      rw [geomPairTupleExpectQ0_take hq0 hq1 j m_rem hjm (fun l => if l.sum = d_x + t then (1 : ℝ) else 0)] at hmp
      by_cases hgap : (Δ : ℝ) < |(d_x + t + 3 : ℝ) - (2 / (1 - q₀)) * ((j + 1 : ℕ) : ℝ)|
      · have hG := taoG_mono_abs (n := j + 1) (y := c * (Δ : ℝ))
          (x := c * |(d_x + t + 3 : ℝ) - (2 / (1 - q₀)) * ((j + 1 : ℕ) : ℝ)|)
          (by rw [abs_of_nonneg (mul_nonneg hc.le (abs_nonneg _)), abs_of_nonneg (mul_nonneg hc.le (Nat.cast_nonneg Δ))]; exact mul_le_mul_of_nonneg_left hgap.le hc.le)
        have htao := p5_taoG_tail_bound hc hK_ge hΔ_eq hΔ_le_dx hK1 (by omega : j ≤ d_x)
        have hrp1 : ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ j + 1)) (by norm_num)
        have hptj : geomPairTupleExpectQ0 q₀ j (fun l => if l.sum = d_x + t then (1 : ℝ) else 0) ≤
            7 * C * ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * taoG (j + 1) (c * |(d_x + t + 3 : ℝ) - (2 / (1 - q₀)) * ((j + 1 : ℕ) : ℝ)|) := by
          simpa [Nat.cast_add] using hpt j (d_x + t)
        calc _ ≤ 7 * C * 1 * (2 * Real.exp (-((L_cut : ℝ) ^ 2))) :=
              hmp.trans (hptj.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrp1 (by positivity))
                (hG.trans htao) (taoG_nonneg _ _) (by positivity)))
          _ ≤ _ := by nlinarith [mul_pos hC (Real.exp_pos (-((L_cut : ℝ) ^ 2)))]
      · rw [geomPairTupleExpectQ0_congr_len q₀ m_rem _ (fun _ => 0) fun rem _ _ => by
          refine ite_eq_right fun ⟨_, _, hg⟩ => ?_; exact hgap (by push_cast at hg ⊢; exact hg),
          geomPairTupleExpectQ0_const hq0 hq1]; positivity
    · rw [geomPairTupleExpectQ0_congr_len q₀ m_rem _ (fun _ => 0) fun rem _ _ => by simp [tailEv, hjm],
        geomPairTupleExpectQ0_const hq0 hq1]; positivity
  exact (h2.trans (Finset.sum_le_card_nsmul _ _ _ hp_bd)).trans_eq
    (by simp [TailIdx, Finset.card_product, Finset.card_range, Nat.card_Icc, nsmul_eq_mul]; ring)

/-- **Tao (2022), Lemma 7.10 for `p = 5` (large triangles are rare shortly after a wall):**
    uniform across `q₀ ∈ [163 / 256, 327 / 512]`. -/
theorem tao_lemma_7_10_p5_large_triangles {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) :
    ∃ K_c : ℕ, ∃ C₁ : ℝ, 1 ≤ K_c ∧ 0 < C₁ ∧
      ∀ {n k_x l_x T C_max D_y L_cut m_rem : ℕ} {ξ : ZMod (5 ^ n)},
        k_x ≤ n → 2 * m_rem + 11 ≤ k_x → ¬ 5 ∣ ξ.val → isBlackP5 n k_x l_x ξ →
        1 ≤ T → 2 ≤ C_max → 2 * T ≤ D_y → 12 ≤ D_y → 1 ≤ L_cut →
        10 * (K_c * L_cut * (Nat.sqrt (pointVal2P5 n k_x l_x ξ + 1) + 1)) + 10 * T ≤
          pointVal2P5 n k_x l_x ξ →
        geomPairTupleExpectQ0 q₀ m_rem (fun rem =>
            if HitLargeTriangleP5 n k_x l_x T C_max D_y m_rem ξ rem then (1 : ℝ) else 0) ≤
          C₁ * ((T * (C_max + 1) : ℕ) : ℝ) *
              (1 / Real.sqrt (pointVal2P5 n k_x l_x ξ + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) +
            C₁ * (((pointVal2P5 n k_x l_x ξ + 1) * T : ℕ) : ℝ) *
              Real.exp (-((L_cut : ℝ) ^ 2)) := by
  have hq0 : 0 ≤ q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  set μ₂ : ℝ := 2 / (1 - q₀)
  have ⟨hμ_lo, hμ_hi⟩ := mu2_bounds_p5 hlo hhi
  obtain ⟨c, C, hc, hC, hpt⟩ := geomPairTupleExpectQ0_sum_eq_le hlo hhi
  set K_c : ℕ := Nat.ceil (1 / c) + 1
  refine ⟨K_c, 1024 * (K_c : ℝ) * C, by omega, by positivity, ?_⟩
  intro n k_x l_x T C_max D_y L_cut m_rem ξ hk hm11 hξ hb hT1 hC2 h2T h12D hL1 hdx_big
  set d_x := pointVal2P5 n k_x l_x ξ
  set Δ : ℕ := K_c * L_cut * (Nat.sqrt (d_x + 1) + 1)
  have hΔ_bd : 10 * Δ + 10 * T ≤ d_x := hdx_big
  set H_step : ℕ := D_y / 12
  set j_min : ℕ := Nat.floor (((d_x : ℝ) - (Δ : ℝ) - 2) / μ₂)
  set j_max : ℕ := Nat.floor (((d_x : ℝ) + (T : ℝ) + (Δ : ℝ)) / μ₂)
  have hμ_pos : 0 < μ₂ := by linarith
  have hΔ_ge4 : 4 ≤ Δ := by
    have hceil_pos : 1 ≤ Nat.ceil (1 / c) := Nat.ceil_pos.mpr (by positivity)
    have hKc2 : 2 ≤ K_c := by dsimp [K_c]; omega
    have hsq1 : 1 ≤ Nat.sqrt (d_x + 1) := Nat.sqrt_pos.mpr (by omega)
    dsimp [Δ]
    exact (by norm_num : 4 ≤ 2 * 1 * (1 + 1)).trans
      (Nat.mul_le_mul (Nat.mul_le_mul hKc2 hL1) (by omega))
  have hj_min_dx : d_x / 12 ≤ j_min := by
    have hdb : 10 * (Δ : ℝ) + 10 * (T : ℝ) ≤ (d_x : ℝ) := by exact_mod_cast hΔ_bd
    have hdx_ge : (40 : ℝ) ≤ (d_x : ℝ) := by
      have : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_ge4
      linarith [Nat.cast_nonneg (α := ℝ) T]
    have hnum : ((d_x / 12 : ℕ) : ℝ) * μ₂ ≤ (d_x : ℝ) - (Δ : ℝ) - 2 := by
      have hdiv : ((d_x / 12 : ℕ) : ℝ) ≤ (d_x : ℝ) / 12 := by
        linarith [show (12 : ℝ) * ((d_x / 12 : ℕ) : ℝ) ≤ (d_x : ℝ) by exact_mod_cast Nat.mul_div_le d_x 12]
      nlinarith [Nat.cast_nonneg (α := ℝ) T]
    exact Nat.le_floor ((le_div_iff₀ hμ_pos).mpr hnum)
  have hj_max_dx : 5 * j_max ≤ d_x := by
    have hdx_nonneg : 0 ≤ ((d_x : ℝ) + (T : ℝ) + (Δ : ℝ)) / μ₂ := by positivity
    have hfl : (j_max : ℝ) ≤ ((d_x : ℝ) + (T : ℝ) + (Δ : ℝ)) / μ₂ := Nat.floor_le hdx_nonneg
    have hmul : 5 * (j_max : ℝ) ≤ (d_x : ℝ) := by
      have hdb : 10 * (Δ : ℝ) + 10 * (T : ℝ) ≤ (d_x : ℝ) := by exact_mod_cast hΔ_bd
      have : (j_max : ℝ) * μ₂ ≤ (d_x : ℝ) + (T : ℝ) + (Δ : ℝ) := (le_div_iff₀ hμ_pos).mp hfl
      nlinarith
    exact_mod_cast hmul
  set stepW : ℕ := H_step + 1
  set N_strips : ℕ := (j_max - j_min) / stepW + 1
  let stripEv : ℕ → List ℕ → Prop := fun q rem =>
    stripHitEvP5 n k_x l_x T C_max D_y (j_min + q * stepW)
      (min (min (j_min + q * stepW + H_step) j_max) m_rem) ξ rem
  let P_win : List ℕ → Prop := fun rem => ∃ q ∈ Finset.range N_strips, stripEv q rem
  let tailEv : (ℕ × ℕ) → List ℕ → Prop := fun p rem =>
    p.1 ≤ m_rem ∧ (rem.take p.1).sum = d_x + p.2 ∧ (Δ : ℝ) < |(d_x + p.2 + 3 : ℝ) - μ₂ * ((p.1 + 1 : ℕ) : ℝ)|
  let TailIdx := Finset.range (d_x + 1) ×ˢ Finset.Icc 1 T
  let P_tail : List ℕ → Prop := fun rem => ∃ p ∈ TailIdx, tailEv p rem
  have hsplit : geomPairTupleExpectQ0 q₀ m_rem (fun rem =>
        if HitLargeTriangleP5 n k_x l_x T C_max D_y m_rem ξ rem then (1 : ℝ) else 0) ≤
      geomPairTupleExpectQ0 q₀ m_rem (fun rem => if P_win rem then 1 else 0) +
        geomPairTupleExpectQ0 q₀ m_rem (fun rem => if P_tail rem then 1 else 0) := by
    rw [← geomPairTupleExpectQ0_add_of_bd hq0 hq1 m_rem 1 _ _
      (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)]
    refine geomPairTupleExpectQ0_mono_of_bd hq0 hq1 m_rem 2 _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun rem _ h2 => by
        by_cases hhit : HitLargeTriangleP5 n k_x l_x T C_max D_y m_rem ξ rem
        · simp only [hhit, ↓reduceIte]
          rcases hhit with ⟨hsm, j, hjm, t, ht_mem, hsum_j, hblk_j, hDy_j⟩
          have ht_bd := Finset.mem_Icc.mp ht_mem
          have h2j : 2 * j ≤ (rem.take j).sum := by
            have hs : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := fun l hl => by
              induction l with | nil => simp | cons a as ih =>
                have := hl a List.mem_cons_self; have := ih fun x hx => hl x (List.mem_cons_of_mem _ hx); simp; omega
            simpa [List.length_take_of_le (by omega : j ≤ rem.length)] using hs (rem.take j) fun x hx => h2 x (List.mem_of_mem_take hx)
          by_cases hwin : |(d_x + t + 3 : ℝ) - μ₂ * ((j + 1 : ℕ) : ℝ)| ≤ (Δ : ℝ)
          · have h1 := (abs_le.mp hwin).1; have h2r := (abs_le.mp hwin).2
            have hjr : (d_x : ℝ) + (t : ℝ) + 3 - Δ ≤ μ₂ * ((j : ℝ) + 1) := by push_cast at h2r; linarith
            have hjl : μ₂ * ((j : ℝ) + 1) ≤ (d_x : ℝ) + (t : ℝ) + 3 + Δ := by push_cast at h1; linarith
            have hj_lo : j_min ≤ j := by
              have hdb : 10 * (Δ : ℝ) + 10 * (T : ℝ) ≤ (d_x : ℝ) := by exact_mod_cast hΔ_bd
              have h1t : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_bd.1
              have hnum : ((d_x : ℝ) - (Δ : ℝ) - 2) / μ₂ ≤ (j : ℝ) := by
                rw [div_le_iff₀ hμ_pos]; nlinarith
              exact Nat.floor_le_of_le hnum
            have hj_hi : j ≤ j_max := by
              have htT : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht_bd.2
              have hnum : (j : ℝ) ≤ ((d_x : ℝ) + (T : ℝ) + (Δ : ℝ)) / μ₂ := by
                rw [le_div_iff₀ hμ_pos]; nlinarith
              exact Nat.le_floor hnum
            set q : ℕ := (j - j_min) / stepW
            have hq_mem : q ∈ Finset.range N_strips := Finset.mem_range.mpr (by dsimp [q, N_strips]; have := Nat.div_le_div_right (show j - j_min ≤ j_max - j_min by omega) (c := stepW); omega)
            have hdiv_r := Nat.div_add_mod (j - j_min) stepW
            have hmod := Nat.mod_lt (j - j_min) (by dsimp [stepW]; omega : 0 < stepW)
            have hcomm : q * stepW = stepW * q := mul_comm _ _
            have hj_in : j ∈ Finset.Icc (j_min + q * stepW) (min (min (j_min + q * stepW + H_step) j_max) m_rem) :=
              Finset.mem_Icc.mpr ⟨by dsimp [q] at hdiv_r hcomm ⊢; omega, le_min (le_min (by dsimp [q, stepW] at hdiv_r hmod hcomm ⊢; omega) hj_hi) hjm⟩
            have hpw : P_win rem := ⟨q, hq_mem, hsm, j, Finset.mem_filter.mpr ⟨hj_in, t, ht_mem, hblk_j, hDy_j⟩, t, ht_mem, hsum_j⟩
            simp [hpw]; split_ifs <;> norm_num
          · push Not at hwin
            have hpt_ev : P_tail rem := ⟨(j, t), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), ht_mem⟩, hjm, hsum_j, hwin⟩
            simp [hpt_ev]; split_ifs <;> norm_num
        · simp only [hhit, ↓reduceIte]; split_ifs <;> norm_num)
      (fun _ _ _ => by split_ifs <;> norm_num)
  have hKc1 : (1 : ℝ) ≤ (K_c : ℝ) := by exact_mod_cast (by omega : 1 ≤ K_c)
  have hwin_le : geomPairTupleExpectQ0 q₀ m_rem (fun rem => if P_win rem then (1 : ℝ) else 0) ≤
      1024 * (K_c : ℝ) * C * ((T * (C_max + 1) : ℕ) : ℝ) *
        (1 / Real.sqrt (d_x + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) := by
    have h1 := geomPairTupleExpectQ0_mono_of_bd hq0 hq1 m_rem (N_strips + 1 : ℝ)
      (fun rem => if P_win rem then (1 : ℝ) else 0)
      (fun rem => ∑ q ∈ Finset.range N_strips, if stripEv q rem then (1 : ℝ) else 0)
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun rem _ _ => by
        by_cases hw : P_win rem
        · rw [ite_eq_left hw]
          rcases hw with ⟨q, hq, hsev⟩
          have h1s : (1 : ℝ) ≤ if stripEv q rem then (1 : ℝ) else 0 := by rw [ite_eq_left hsev]
          exact h1s.trans (Finset.single_le_sum (f := fun q => if stripEv q rem then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hq)
        · rw [ite_eq_right hw]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      (fun _ _ _ => (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> norm_num).trans (by simp))
    have h2 := h1.trans (geomPairTupleExpectQ0_finset_sum_le hq0 hq1 (Finset.range N_strips) m_rem _
      (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num))
    have hq_bd : ∀ q ∈ Finset.range N_strips, geomPairTupleExpectQ0 q₀ m_rem (fun rem => if stripEv q rem then (1 : ℝ) else 0) ≤
        14 * C * ((T * (C_max + 1) : ℕ) : ℝ) * ((((d_x / 12 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := fun q _ => by
      dsimp only [stripEv]
      by_cases hle : j_min + q * stepW ≤ min (min (j_min + q * stepW + H_step) j_max) m_rem
      · exact strip_hit_prob_le_p5 hlo hhi hk h2T h12D
          (by
            have hle1 : min (min (j_min + q * stepW + H_step) j_max) m_rem ≤ j_min + q * stepW + H_step :=
              le_trans (min_le_left _ _) (min_le_left _ _)
            dsimp [H_step] at hle1; omega)
          (min_le_right _ _) hm11 (by omega)
          (by
            have hle2 : min (min (j_min + q * stepW + H_step) j_max) m_rem ≤ j_max :=
              le_trans (min_le_left _ _) (min_le_right _ _)
            omega) hξ hb hc hC hpt
      · rw [geomPairTupleExpectQ0_congr_len q₀ m_rem _ (fun _ => 0) fun rem _ _ => by
          refine ite_eq_right fun ⟨_, j, hj, _⟩ => ?_
          have hjb := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1; omega,
          geomPairTupleExpectQ0_const hq0 hq1]; positivity
    have hsum_q : geomPairTupleExpectQ0 q₀ m_rem (fun rem => if P_win rem then (1 : ℝ) else 0) ≤
        (N_strips : ℝ) * (14 * C * ((T * (C_max + 1) : ℕ) : ℝ) * ((((d_x / 12 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) := by
      have hc := Finset.sum_le_card_nsmul (Finset.range N_strips)
        (fun q => geomPairTupleExpectQ0 q₀ m_rem (fun rem => if stripEv q rem then (1 : ℝ) else 0)) _ hq_bd
      rw [Finset.card_range, nsmul_eq_mul] at hc; exact h2.trans hc
    have hrp12 : ((((d_x / 12 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ≤ 5 / Real.sqrt (d_x + 1 : ℝ) := by
      have hsq_pos : 0 < Real.sqrt (d_x + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsq12_pos : 0 < Real.sqrt ((d_x / 12 : ℕ) + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [le_div_iff₀ hsq_pos, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      have h25 : (d_x + 1 : ℝ) ≤ 25 * ((d_x / 12 : ℕ) + 1 : ℝ) := by
        exact_mod_cast (by omega : d_x + 1 ≤ 25 * (d_x / 12 + 1))
      have hsq : Real.sqrt (d_x + 1 : ℝ) ≤ 5 * Real.sqrt ((d_x / 12 : ℕ) + 1 : ℝ) :=
        (Real.sqrt_le_sqrt h25).trans_eq
          (by rw [Real.sqrt_mul (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
      calc (Real.sqrt ((d_x / 12 : ℕ) + 1 : ℝ))⁻¹ * Real.sqrt (d_x + 1 : ℝ)
          ≤ (Real.sqrt ((d_x / 12 : ℕ) + 1 : ℝ))⁻¹ * (5 * Real.sqrt ((d_x / 12 : ℕ) + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 5 := by field_simp [hsq12_pos.ne']
    exact hsum_q.trans (by
      have hN6 : (N_strips : ℝ) ≤ 6 + 5 * (Δ : ℝ) / (D_y : ℝ) := by
        have hstep_ge : (D_y : ℝ) ≤ 12 * (stepW : ℝ) := by
          exact_mod_cast (by dsimp [stepW, H_step]; omega : D_y ≤ 12 * stepW)
        have hdiv : (N_strips : ℝ) ≤ 1 + ((j_max - j_min : ℕ) : ℝ) / (stepW : ℝ) := by
          dsimp [N_strips]; push_cast
          linarith [show (((j_max - j_min) / stepW : ℕ) : ℝ) ≤ ((j_max - j_min : ℕ) : ℝ) / (stepW : ℝ) from Nat.cast_div_le]
        have hj_r : ((j_max - j_min : ℕ) : ℝ) ≤ (2 * (T : ℝ) + 4 * (Δ : ℝ)) / 11 + 2 := by
          by_cases hle : j_min ≤ j_max
          · rw [Nat.cast_sub hle]
            have hfl_hi : (j_max : ℝ) ≤ ((d_x : ℝ) + (T : ℝ) + (Δ : ℝ)) / μ₂ := Nat.floor_le (by positivity)
            have hfl_lo : ((d_x : ℝ) - (Δ : ℝ) - 2) / μ₂ - 1 < (j_min : ℝ) := Nat.sub_one_lt_floor _
            have hdiff : (j_max : ℝ) - (j_min : ℝ) ≤ ((T : ℝ) + 2 * (Δ : ℝ) + 2) / μ₂ + 1 := by
              have hsub_eq : ((d_x : ℝ) + (T : ℝ) + (Δ : ℝ)) / μ₂ - ((d_x : ℝ) - (Δ : ℝ) - 2) / μ₂ =
                  ((T : ℝ) + 2 * (Δ : ℝ) + 2) / μ₂ := by ring
              linarith
            have hmu_div : ((T : ℝ) + 2 * (Δ : ℝ) + 2) / μ₂ ≤ (2 * (T : ℝ) + 4 * (Δ : ℝ) + 4) / 11 := by
              rw [div_le_div_iff₀ hμ_pos (by norm_num)]; nlinarith [Nat.cast_nonneg (α := ℝ) T, Nat.cast_nonneg (α := ℝ) Δ]
            linarith
          · have : j_max - j_min = 0 := Nat.sub_eq_zero_of_le (by omega)
            rw [this]; simp; positivity
        have hinv : (stepW : ℝ)⁻¹ ≤ 12 / (D_y : ℝ) := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have ht1 := mul_le_mul hj_r hinv (by positivity) (by positivity)
        rw [← div_eq_mul_inv] at ht1
        have h2t : (24 * (T : ℝ) / 11 + 24) / (D_y : ℝ) ≤ 5 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [show (2 * T : ℝ) ≤ D_y by exact_mod_cast h2T, show (12 : ℝ) ≤ D_y by exact_mod_cast h12D]
        calc (N_strips : ℝ) ≤ 1 + ((2 * (T : ℝ) + 4 * (Δ : ℝ)) / 11 + 2) * (12 / (D_y : ℝ)) := by linarith
          _ = 1 + (24 * (T : ℝ) / 11 + 24) / (D_y : ℝ) + (48 * (Δ : ℝ) / 11) / (D_y : ℝ) := by ring
          _ ≤ 1 + 5 + 5 * (Δ : ℝ) / (D_y : ℝ) :=
            add_le_add (by linarith) (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) Δ]) (by positivity))
          _ = 6 + 5 * (Δ : ℝ) / (D_y : ℝ) := by ring
      have hsq_nat : (Nat.sqrt (d_x + 1) : ℝ) + 1 ≤ 2 * Real.sqrt (d_x + 1 : ℝ) := by
        linarith [Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ d_x + 1) : (1 : ℝ) ≤ d_x + 1),
          Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le (d_x + 1) : (Nat.sqrt (d_x + 1) : ℝ) ^ 2 ≤ d_x + 1)]
      have hΔ_sq : (Δ : ℝ) / Real.sqrt (d_x + 1 : ℝ) ≤ 2 * (K_c : ℝ) * (L_cut : ℝ) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]; dsimp [Δ]; push_cast
        exact (mul_le_mul_of_nonneg_left hsq_nat (by positivity)).trans_eq (by ring)
      have hW_eq : (N_strips : ℝ) * (14 * C * ((T * (C_max + 1) : ℕ) : ℝ) *
            ((((d_x / 12 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) =
          (N_strips : ℝ) * (14 * (C * ((T * (C_max + 1) : ℕ) : ℝ)) *
            ((((d_x / 12 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) := by ring
      rw [hW_eq]
      exact (p5_large_tri_win_alg hKc1 (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) hrp12 hN6 hΔ_sq).trans_eq (by ring))
  have htail_le : geomPairTupleExpectQ0 q₀ m_rem (fun rem => if P_tail rem then (1 : ℝ) else 0) ≤
      1024 * (K_c : ℝ) * C * (((d_x + 1) * T : ℕ) : ℝ) * Real.exp (-((L_cut : ℝ) ^ 2)) :=
    p5_large_tri_tail_bound hq0 hq1 hc hC (by dsimp [K_c]; omega) (by dsimp [K_c]; omega) rfl (by omega) hpt
  linarith

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7P5LargeTriangles.lean | Approved | 2026-12-28 -/
