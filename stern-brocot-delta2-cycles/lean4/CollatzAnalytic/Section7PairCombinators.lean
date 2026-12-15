/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ChernoffDiscretePMF
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section7PascalCore
import CollatzAnalytic.Section7HoldPMF

/-!
# `CollatzAnalytic.Section7PairCombinators`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology CollatzLean
noncomputable section
open Classical

theorem hasSum_pascalW_split_geom :
    HasSum (fun s : ℕ => ((s + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) 1 := by
  have hfn : (fun s : ℕ => ((s + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) =
      fun s => (1 / 4 : ℝ) * (((s + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ s) := by
    ext s; rw [pow_add]; ring
  rw [hfn]
  have hbase := (hasSum_coe_add_one_mul_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
  convert hbase using 1
  norm_num

theorem geomPairExpect_const' (C : ℝ) : geomPairExpect (fun _ => C) = C := by
  rw [geomPairExpect_eq_pascal_tsum]
  rw [show (fun b : ℕ => pascalW b * C) = fun b => C * pascalW b by ext b; ring]
  rw [tsum_mul_left, hasSum_pascalW.tsum_eq, mul_one]

theorem geomPairExpect_mono_of_bd (C : ℝ) {f g : ℕ → ℝ}
    (hf0 : ∀ c, 2 ≤ c → 0 ≤ f c) (hfg : ∀ c, 2 ≤ c → f c ≤ g c)
    (hgC : ∀ c, 2 ≤ c → g c ≤ C) :
    geomPairExpect f ≤ geomPairExpect g := by
  have hC0 : 0 ≤ C := by
    have := hgC 2 le_rfl
    have := hf0 2 le_rfl
    have := hfg 2 le_rfl
    linarith
  have hsum_C : Summable (fun b : ℕ => pascalW b * C) :=
    hasSum_pascalW.summable.mul_right C
  have hsf : Summable (fun b : ℕ => pascalW b * f b) := by
    refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_) hsum_C
    · by_cases hb : 2 ≤ b
      · exact mul_nonneg (pascalW_nonneg b) (hf0 b hb)
      · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
        rw [h0, zero_mul]
    · by_cases hb : 2 ≤ b
      · exact mul_le_mul_of_nonneg_left ((hfg b hb).trans (hgC b hb)) (pascalW_nonneg b)
      · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
        rw [h0, zero_mul, zero_mul]
  have hsg : Summable (fun b : ℕ => pascalW b * g b) := by
    refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_) hsum_C
    · by_cases hb : 2 ≤ b
      · exact mul_nonneg (pascalW_nonneg b) ((hf0 b hb).trans (hfg b hb))
      · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
        rw [h0, zero_mul]
    · by_cases hb : 2 ≤ b
      · exact mul_le_mul_of_nonneg_left (hgC b hb) (pascalW_nonneg b)
      · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
        rw [h0, zero_mul, zero_mul]
  rw [geomPairExpect_eq_pascal_tsum, geomPairExpect_eq_pascal_tsum]
  exact hsf.tsum_le_tsum (fun b => by
    by_cases hb : 2 ≤ b
    · exact mul_le_mul_of_nonneg_left (hfg b hb) (pascalW_nonneg b)
    · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
      rw [h0, zero_mul, zero_mul]) hsg

theorem geomPairExpect_add_of_bd (C : ℝ) {f g : ℕ → ℝ}
    (hf : ∀ c, 2 ≤ c → 0 ≤ f c ∧ f c ≤ C)
    (hg : ∀ c, 2 ≤ c → 0 ≤ g c ∧ g c ≤ C) :
    geomPairExpect (fun c => f c + g c) = geomPairExpect f + geomPairExpect g := by
  have hC0 : 0 ≤ C := by linarith [(hf 2 le_rfl).1, (hf 2 le_rfl).2]
  have hsum_C : Summable (fun b : ℕ => pascalW b * C) := hasSum_pascalW.summable.mul_right C
  have hsf : Summable (fun b : ℕ => pascalW b * f b) := by
    refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_) hsum_C
    · by_cases hb : 2 ≤ b
      · exact mul_nonneg (pascalW_nonneg b) (hf b hb).1
      · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
        rw [h0, zero_mul]
    · by_cases hb : 2 ≤ b
      · exact mul_le_mul_of_nonneg_left (hf b hb).2 (pascalW_nonneg b)
      · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
        rw [h0, zero_mul, zero_mul]
  have hsg : Summable (fun b : ℕ => pascalW b * g b) := by
    refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_) hsum_C
    · by_cases hb : 2 ≤ b
      · exact mul_nonneg (pascalW_nonneg b) (hg b hb).1
      · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
        rw [h0, zero_mul]
    · by_cases hb : 2 ≤ b
      · exact mul_le_mul_of_nonneg_left (hg b hb).2 (pascalW_nonneg b)
      · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
        rw [h0, zero_mul, zero_mul]
  rw [geomPairExpect_eq_pascal_tsum, geomPairExpect_eq_pascal_tsum, geomPairExpect_eq_pascal_tsum]
  have hfn : (fun b : ℕ => pascalW b * (f b + g b)) = fun b => pascalW b * f b + pascalW b * g b := by
    ext b; ring
  rw [hfn, hsf.tsum_add hsg]

theorem geomPairTupleExpect_congr_len (m : ℕ) (G₁ G₂ : List ℕ → ℝ)
    (h : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → G₁ cs = G₂ cs) :
    geomPairTupleExpect m G₁ = geomPairTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => exact h [] rfl fun _ hc => by simp at hc
  | succ m ih =>
    simp only [geomPairTupleExpect, geomPairExpect]
    congr 1; funext s; congr 1
    exact ih (fun cs => G₁ ((s + 2) :: cs)) (fun cs => G₂ ((s + 2) :: cs)) fun cs hlen h2 =>
      h ((s + 2) :: cs) (by simp [hlen]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]

theorem geomPairTupleExpect_const (m : ℕ) (C : ℝ) :
    geomPairTupleExpect m (fun _ => C) = C := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [geomPairTupleExpect, ih]
    exact geomPairExpect_const' C

theorem geomPairTupleExpect_mul_const (m : ℕ) (a : ℝ) (G : List ℕ → ℝ) :
    geomPairTupleExpect m (fun cs => a * G cs) = a * geomPairTupleExpect m G := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih =>
    simp only [geomPairTupleExpect]
    have hr : (fun c => geomPairTupleExpect m (fun cs => a * G (c :: cs))) =
        fun c => a * geomPairTupleExpect m (fun cs => G (c :: cs)) := by
      funext c; exact ih (fun cs => G (c :: cs))
    rw [hr, geomPairExpect_mul_left]

theorem geomPairTupleExpect_add_of_bd (m : ℕ) (C : ℝ) (G₁ G₂ : List ℕ → ℝ)
    (h1 : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G₁ cs ∧ G₁ cs ≤ C)
    (h2 : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G₂ cs ∧ G₂ cs ≤ C) :
    geomPairTupleExpect m (fun cs => G₁ cs + G₂ cs) =
      geomPairTupleExpect m G₁ + geomPairTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => rfl
  | succ m ih =>
    have hC0 : 0 ≤ C := by
      have h0 := h1 (List.replicate (m + 1) 2) (List.length_replicate)
        (fun x hx => by rw [List.mem_replicate.mp hx |>.2])
      linarith [h0.1, h0.2]
    simp only [geomPairTupleExpect]
    have hcon : (fun c => geomPairTupleExpect m (fun cs => G₁ (c :: cs) + G₂ (c :: cs))) =
        fun c => if 2 ≤ c then
          geomPairTupleExpect m (fun cs => G₁ (c :: cs)) + geomPairTupleExpect m (fun cs => G₂ (c :: cs))
        else geomPairTupleExpect m (fun cs => G₁ (c :: cs) + G₂ (c :: cs)) := by
      funext c
      split_ifs with hc
      · exact ih _ _
          (fun cs hl h2c => h1 (c :: cs) (by simp [hl]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm])
          (fun cs hl h2c => h2 (c :: cs) (by simp [hl]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm])
      · rfl
    have heq_s : geomPairExpect (fun c => geomPairTupleExpect m (fun cs => G₁ (c :: cs) + G₂ (c :: cs))) =
        geomPairExpect (fun c => geomPairTupleExpect m (fun cs => G₁ (c :: cs)) +
          geomPairTupleExpect m (fun cs => G₂ (c :: cs))) := by
      unfold geomPairExpect
      congr 1; funext s
      congr 1
      exact ih _ _
        (fun cs hl h2c => h1 ((s + 2) :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2c x hm])
        (fun cs hl h2c => h2 ((s + 2) :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2c x hm])
    rw [heq_s]
    refine geomPairExpect_add_of_bd C
      (fun c hc => ⟨geomPairTupleExpect_nonneg (fun cs hl h2c => (h1 (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]).1),
        geomPairTupleExpect_le_const m C hC0 _ fun cs hl h2c => h1 (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]⟩)
      (fun c hc => ⟨geomPairTupleExpect_nonneg (fun cs hl h2c => (h2 (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]).1),
        geomPairTupleExpect_le_const m C hC0 _ fun cs hl h2c => h2 (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]⟩)

theorem geomPairTupleExpect_mono_of_bd (m : ℕ) (C : ℝ) (G₁ G₂ : List ℕ → ℝ)
    (h1 : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G₁ cs)
    (h12 : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → G₁ cs ≤ G₂ cs)
    (h2 : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → G₂ cs ≤ C) :
    geomPairTupleExpect m G₁ ≤ geomPairTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => exact h12 [] rfl fun _ hc => by simp at hc
  | succ m ih =>
    have hC0 : 0 ≤ C := by
      have hb := List.length_replicate (n := m + 1) (a := 2)
      have h2m : ∀ x ∈ List.replicate (m + 1) 2, 2 ≤ x := fun x hx => by
        rw [(List.mem_replicate.mp hx).2]
      linarith [h1 _ hb h2m, h12 _ hb h2m, h2 _ hb h2m]
    simp only [geomPairTupleExpect]
    refine geomPairExpect_mono_of_bd C ?_ ?_ ?_
    · intro c hc
      exact geomPairTupleExpect_nonneg fun cs hl h2c => h1 (c :: cs) (by simp [hl]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]
    · intro c hc
      exact ih _ _
        (fun cs hl h2c => h1 (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm])
        (fun cs hl h2c => h12 (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm])
        (fun cs hl h2c => h2 (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm])
    · intro c hc
      exact geomPairTupleExpect_le_const m C hC0 _ fun cs hl h2c =>
        ⟨le_trans (h1 (c :: cs) (by simp [hl]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm])
          (h12 (c :: cs) (by simp [hl]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]),
         h2 (c :: cs) (by simp [hl]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]⟩

theorem geomPairTupleExpect_prefix_stopping_le (m : ℕ) (stop : List ℕ → Bool)
    (P : List ℕ → Prop)
    (huniq : ∀ a b, stop a = true → b ≠ [] → stop (a ++ b) = false)
    (p : ℝ) (hp0 : 0 ≤ p)
    (hp : ∀ pref, pref.length ≤ m → (∀ c ∈ pref, 2 ≤ c) → stop pref = true →
      geomPairTupleExpect (m - pref.length) (fun rem => if P (pref ++ rem) then 1 else 0) ≤ p) :
    geomPairTupleExpect m (fun cs => if P cs ∧ ∃ j ≤ m, stop (cs.take j) = true then 1 else 0) ≤ p := by
  induction m generalizing stop P with
  | zero =>
    by_cases h0 : stop [] = true
    · have hbase := hp [] le_rfl (fun _ hc => by simp at hc) h0
      simp only [Nat.sub_zero, List.nil_append, geomPairTupleExpect] at hbase
      simpa [geomPairTupleExpect, h0] using hbase
    · have hf : stop [] = false := Bool.eq_false_iff.mpr h0
      simp [geomPairTupleExpect, hf, hp0]
  | succ m ih =>
    by_cases h0 : stop [] = true
    · have hcongr : geomPairTupleExpect (m + 1)
          (fun cs => if P cs ∧ ∃ j ≤ m + 1, stop (cs.take j) = true then 1 else 0) =
          geomPairTupleExpect (m + 1) (fun cs => if P ([] ++ cs) then 1 else 0) := by
        refine geomPairTupleExpect_congr_len (m + 1) _ _ fun cs _ _ => ?_
        have hex : ∃ j ≤ m + 1, stop (cs.take j) = true := ⟨0, Nat.zero_le _, by simp [h0]⟩
        simp [hex]
      rw [hcongr]
      have hbase := hp [] (Nat.zero_le _) (fun _ hc => by simp at hc) h0
      simpa using hbase
    · have hf : stop [] = false := Bool.eq_false_iff.mpr h0
      simp only [geomPairTupleExpect]
      have hpt : ∀ c, 2 ≤ c →
          geomPairTupleExpect m (fun rem =>
            if P (c :: rem) ∧ ∃ j ≤ m + 1, stop ((c :: rem).take j) = true then (1 : ℝ) else 0) ≤ p := by
        intro c hc
        let stop' : List ℕ → Bool := fun l => stop (c :: l)
        let P' : List ℕ → Prop := fun l => P (c :: l)
        have huniq' : ∀ a b, stop' a = true → b ≠ [] → stop' (a ++ b) = false := by
          intro a b ha hb; exact huniq (c :: a) b ha hb
        have hp' : ∀ pref, pref.length ≤ m → (∀ x ∈ pref, 2 ≤ x) → stop' pref = true →
            geomPairTupleExpect (m - pref.length) (fun rem => if P' (pref ++ rem) then 1 else 0) ≤ p := by
          intro pref hlen h2pref hst
          have hbig := hp (c :: pref) (by simp [hlen])
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2pref x hm]) hst
          simpa [P', List.length_cons, Nat.succ_sub_succ] using hbig
        have hih := ih stop' P' huniq' hp'
        have hcongr : geomPairTupleExpect m (fun rem =>
              if P (c :: rem) ∧ ∃ j ≤ m + 1, stop ((c :: rem).take j) = true then (1 : ℝ) else 0) =
            geomPairTupleExpect m (fun rem =>
              if P' rem ∧ ∃ j ≤ m, stop' (rem.take j) = true then (1 : ℝ) else 0) := by
          refine geomPairTupleExpect_congr_len m _ _ fun rem _ _ => ?_
          have heq_ex : (∃ j ≤ m + 1, stop ((c :: rem).take j) = true) ↔
              ∃ j ≤ m, stop' (rem.take j) = true := by
            constructor
            · rintro ⟨j, hj, hst⟩
              cases j with
              | zero => simp [hf] at hst
              | succ j' => exact ⟨j', by omega, by simpa [stop', List.take_succ_cons] using hst⟩
            · rintro ⟨j', hj', hst⟩
              exact ⟨j' + 1, by omega, by simpa [stop', List.take_succ_cons] using hst⟩
          simp only [P', heq_ex]
        rw [hcongr]
        exact hih
      have hmono : geomPairExpect (fun c => geomPairTupleExpect m (fun rem =>
            if P (c :: rem) ∧ ∃ j ≤ m + 1, stop ((c :: rem).take j) = true then 1 else 0)) ≤
          geomPairExpect (fun _ => p) := by
        refine geomPairExpect_mono_of_bd (max 1 p)
          (fun c _ => geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
          hpt (fun _ _ => le_max_right 1 p)
      exact le_trans hmono (le_of_eq (geomPairExpect_const' p))

/-- `Pascal` MGF: `geomPairExpect (fun c => t ^ c) = t^2 / (2 - t)^2` for `0 < t < 2`. -/
theorem pascal_mgf_eq (t : ℝ) (ht0 : 0 < t) (ht2 : t < 2) :
    HasSum (fun b : ℕ => pascalW b * t ^ b) (t ^ 2 / (2 - t) ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  have h01 : ∑ i ∈ Finset.range 2, pascalW i * t ^ i = 0 := by
    simp [Finset.sum_range_succ]
  rw [h01, sub_zero]
  have hr : 0 ≤ t / 2 := div_nonneg ht0.le (by norm_num)
  have hr1 : t / 2 < 1 := (div_lt_one (by norm_num)).mpr ht2
  have hbase := (hasSum_coe_add_one_mul_pow hr hr1).mul_left ((t / 2) ^ 2)
  have hfn : (fun s : ℕ => pascalW (s + 2) * t ^ (s + 2)) =
      fun s => (t / 2) ^ 2 * (((s + 1 : ℕ) : ℝ) * (t / 2) ^ s) := by
    ext s
    unfold pascalW
    rw [if_pos (by omega)]
    have hsub : s + 2 - 1 = s + 1 := by omega
    rw [hsub]
    ring
  rw [hfn]
  convert hbase using 1
  have hne : (2 - t) ≠ 0 := sub_ne_zero.mpr ht2.ne'
  field_simp [hne]

theorem geomPairTupleExpect_exp_mul (m : ℕ) (t : ℝ) (ht0 : 0 < t) (ht2 : t < 2) :
    geomPairTupleExpect m (fun cs => t ^ cs.sum) = (t ^ 2 / (2 - t) ^ 2) ^ m := by
  induction m with
  | zero => simp [geomPairTupleExpect]
  | succ m ih =>
    simp only [geomPairTupleExpect]
    have hcon : (fun c : ℕ => geomPairTupleExpect m (fun cs => t ^ (c :: cs).sum)) =
        fun c => (t ^ 2 / (2 - t) ^ 2) ^ m * t ^ c := by
      funext c
      have hpow : (fun cs : List ℕ => t ^ (c :: cs).sum) = fun cs => t ^ c * t ^ cs.sum := by
        ext cs; rw [List.sum_cons, pow_add]
      rw [hpow, geomPairTupleExpect_mul_const, ih, mul_comm]
    rw [hcon, geomPairExpect_mul_left, geomPairExpect_eq_pascal_tsum, (pascal_mgf_eq t ht0 ht2).tsum_eq,
      pow_succ]
    ring

/-- `geomPairTupleExpect` of any nonneg unbounded MGF vs indicator of `t ^ cs.sum`: Markov upper bound. -/
theorem geomPairTupleExpect_indicator_le_pascal_mgf (m : ℕ) (P : List ℕ → Prop)
    (t C : ℝ) (ht0 : 0 < t) (ht2 : t < 2) (hC0 : 0 ≤ C)
    (hbd : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → P cs → C ≤ t ^ cs.sum) :
    geomPairTupleExpect m (fun cs => if P cs then C else 0) ≤ (t ^ 2 / (2 - t) ^ 2) ^ m := by
  have hle : geomPairTupleExpect m (fun cs => if P cs then C else 0) ≤
      geomPairTupleExpect m (fun cs => t ^ cs.sum) := by
    induction m generalizing P C with
    | zero =>
      simp only [geomPairTupleExpect]
      split_ifs with hp
      · exact hbd [] rfl (fun _ hc => by simp at hc) hp
      · simp
    | succ m ih =>
      simp only [geomPairTupleExpect]
      have hpt : ∀ c, 2 ≤ c →
          geomPairTupleExpect m (fun cs => if P (c :: cs) then C else 0) ≤
            (t ^ 2 / (2 - t) ^ 2) ^ m * t ^ c := by
        intro c hc
        have hstep := ih (fun cs => P (c :: cs)) (C / t ^ c) (div_nonneg hC0 (pow_nonneg ht0.le c))
          (fun cs hl h2 hp => by
            rw [div_le_iff₀ (pow_pos ht0 c), mul_comm (t ^ cs.sum) (t ^ c), ← pow_add, ← List.sum_cons]
            exact hbd (c :: cs) (by simp [hl]) (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]) hp)
        have hmul_eq : geomPairTupleExpect m (fun cs => if P (c :: cs) then C else 0) =
            t ^ c * geomPairTupleExpect m (fun cs => if P (c :: cs) then C / t ^ c else 0) := by
          have hfn : (fun cs : List ℕ => if P (c :: cs) then C else 0) =
              fun cs => t ^ c * if P (c :: cs) then C / t ^ c else 0 := by
            ext cs; split_ifs
            · exact (mul_div_cancel₀ C (pow_pos ht0 c).ne').symm
            · exact (mul_zero _).symm
          rw [hfn, geomPairTupleExpect_mul_const]
        rw [hmul_eq]
        exact (mul_le_mul_of_nonneg_left hstep (pow_nonneg ht0.le c)).trans_eq
          (by rw [geomPairTupleExpect_exp_mul m t ht0 ht2, mul_comm])
      have hterm : ∀ b : ℕ, pascalW b * geomPairTupleExpect m (fun cs => if P (b :: cs) then C else 0) ≤
          ((t ^ 2 / (2 - t) ^ 2) ^ m) * (pascalW b * t ^ b) := by
        intro b
        by_cases hb : 2 ≤ b
        · calc pascalW b * geomPairTupleExpect m (fun cs => if P (b :: cs) then C else 0)
              ≤ pascalW b * ((t ^ 2 / (2 - t) ^ 2) ^ m * t ^ b) :=
                mul_le_mul_of_nonneg_left (hpt b hb) (pascalW_nonneg b)
            _ = (t ^ 2 / (2 - t) ^ 2) ^ m * (pascalW b * t ^ b) := by ring
        · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
          rw [h0, zero_mul, zero_mul, mul_zero]
      have hsum_rhs : HasSum (fun b => (t ^ 2 / (2 - t) ^ 2) ^ m * (pascalW b * t ^ b))
          ((t ^ 2 / (2 - t) ^ 2) ^ (m + 1)) := by
        convert (pascal_mgf_eq t ht0 ht2).mul_left ((t ^ 2 / (2 - t) ^ 2) ^ m) using 1
        rw [pow_succ]
      have hsum_lhs : Summable (fun b => pascalW b *
            geomPairTupleExpect m (fun cs => if P (b :: cs) then C else 0)) := by
        refine Summable.of_nonneg_of_le (fun b => mul_nonneg (pascalW_nonneg b)
          (geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> linarith)) hterm hsum_rhs.summable
      rw [geomPairExpect_eq_pascal_tsum]
      have hres := (hsum_lhs.tsum_le_tsum hterm hsum_rhs.summable).trans_eq hsum_rhs.tsum_eq
      have heq_m : geomPairTupleExpect (m + 1) (fun cs => t ^ cs.sum) = (t ^ 2 / (2 - t) ^ 2) ^ (m + 1) :=
        geomPairTupleExpect_exp_mul (m + 1) t ht0 ht2
      exact hres.trans_eq heq_m.symm
  exact hle.trans_eq (geomPairTupleExpect_exp_mul m t ht0 ht2)

/-- Markov Chernoff bound directly to `(t^2 / (2-t)^2)^m`: avoids redundant equality conversion. -/
theorem geomPairTupleExpect_markov_exp (m : ℕ) (P : List ℕ → Prop)
    (t C : ℝ) (ht0 : 0 < t) (ht2 : t < 2) (hC0 : 0 < C)
    (hbd : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → P cs → C ≤ t ^ cs.sum) :
    geomPairTupleExpect m (fun cs => if P cs then (1 : ℝ) else 0) ≤
      C⁻¹ * (t ^ 2 / (2 - t) ^ 2) ^ m := by
  have h1 := geomPairTupleExpect_indicator_le_pascal_mgf m P t C ht0 ht2 hC0.le hbd
  have heq : (fun cs : List ℕ => if P cs then C else 0) = fun cs => C * (if P cs then (1 : ℝ) else 0) := by
    ext cs; split_ifs <;> ring
  rw [heq, geomPairTupleExpect_mul_const] at h1
  exact (le_inv_mul_iff₀ hC0).mpr (by simpa [mul_comm] using h1)

/-- Single-step `Pascal` jump tail: `geomPairExpect (fun c => if J < c then 1 else 0) ≤ 4 * (4 / 5)^J`. -/
theorem geomPairExpect_jump_gt_le (J : ℕ) :
    geomPairExpect (fun c => if J < c then (1 : ℝ) else 0) ≤ (4 : ℝ) * (4 / 5 : ℝ) ^ J := by
  have ht0 : (0 : ℝ) < 5 / 4 := by norm_num
  have ht2 : (5 / 4 : ℝ) < 2 := by norm_num
  have h1 := geomPairTupleExpect_markov_exp 1 (fun cs => J < cs.sum)
    (5 / 4) ((5 / 4 : ℝ) ^ J) ht0 ht2 (by positivity) fun cs hl _ hp => by
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h1' : geomPairExpect (fun c => if J < c then (1 : ℝ) else 0) ≤
      (((5 / 4 : ℝ) ^ J)⁻¹) * ((5 / 4 : ℝ) ^ 2 / (2 - (5 / 4 : ℝ)) ^ 2) ^ 1 := by
    convert h1 using 2
    simp [geomPairTupleExpect]
  refine le_trans h1' ?_
  have hrw : ((5 / 4 : ℝ) ^ J)⁻¹ * ((5 / 4 : ℝ) ^ 2 / (2 - (5 / 4 : ℝ)) ^ 2) ^ 1 =
      (25 / 9 : ℝ) * (4 / 5 : ℝ) ^ J := by
    rw [pow_one, ← inv_pow, show (5 / 4 : ℝ)⁻¹ = (4 / 5 : ℝ) by norm_num]; ring
  rw [hrw]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Union bound for max `Pascal` jump `> J` across `s` steps. -/
theorem geomPairTupleExpect_exists_jump_gt_le (s J : ℕ) :
    geomPairTupleExpect s (fun cs => if ∃ c ∈ cs, J < c then (1 : ℝ) else 0) ≤
      (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J) := by
  induction s with
  | zero => simp [geomPairTupleExpect]
  | succ s ih =>
    simp only [geomPairTupleExpect]
    have hpt : ∀ c : ℕ, 2 ≤ c →
        geomPairTupleExpect s (fun cs => if ∃ x ∈ (c :: cs), J < x then (1 : ℝ) else 0) ≤
          (if J < c then (1 : ℝ) else 0) + (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J) := by
      intro c _
      by_cases hc : J < c
      · simp only [hc, ↓reduceIte]
        have h1 : geomPairTupleExpect s (fun cs => if ∃ x ∈ (c :: cs), J < x then (1 : ℝ) else 0) ≤ 1 :=
          geomPairTupleExpect_le_const s 1 zero_le_one _ fun _ _ _ => by split_ifs <;> norm_num
        linarith [show (0 : ℝ) ≤ (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J) by positivity]
      · simp only [hc, ↓reduceIte, zero_add]
        have hcon : geomPairTupleExpect s (fun cs => if ∃ x ∈ (c :: cs), J < x then (1 : ℝ) else 0) =
            geomPairTupleExpect s (fun cs => if ∃ x ∈ cs, J < x then (1 : ℝ) else 0) := by
          refine geomPairTupleExpect_congr_len s _ _ fun cs _ _ => ?_
          simp [List.mem_cons, hc]
        rw [hcon]
        exact ih
    let B : ℝ := 1 + (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J)
    have hmono : geomPairExpect (fun c => geomPairTupleExpect s (fun cs => if ∃ x ∈ (c :: cs), J < x then (1 : ℝ) else 0)) ≤
        geomPairExpect (fun c => (if J < c then (1 : ℝ) else 0) + (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J)) :=
      geomPairExpect_mono_of_bd B
        (fun _ _ => geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
        hpt
        (fun _ _ => by dsimp [B]; split_ifs <;> linarith [show (0 : ℝ) ≤ (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J) by positivity])
    refine le_trans hmono ?_
    rw [geomPairExpect_add_of_bd B
      (fun _ _ => ⟨by split_ifs <;> norm_num, by dsimp [B]; split_ifs <;> linarith [show (0 : ℝ) ≤ (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J) by positivity]⟩)
      (fun _ _ => ⟨by positivity, by dsimp [B]; linarith⟩)]
    rw [geomPairExpect_const']
    have hj := geomPairExpect_jump_gt_le J
    push_cast
    linarith

theorem prod_mk_inj_right {α β : Type*} (a : α) :
    Function.Injective (Prod.mk a : β → α × β) :=
  fun _ _ h => (Prod.mk.inj h).2

theorem tsum_comp_le_of_nonneg' {α β : Type*} {f : β → ℝ} {i : α → β}
    (hf0 : ∀ b, 0 ≤ f b) (hf : Summable f) (hi : Function.Injective i) :
    (∑' a, f (i a)) ≤ ∑' b, f b := by
  have h1 : (∑' a, f (i a)) = ∑' x : Set.range i, f x.1 :=
    (Equiv.ofInjective i hi).tsum_eq (fun x : Set.range i => f x.1)
  have h2 : (∑' x : Set.range i, f x.1) = ∑' b, (Set.range i).indicator f b :=
    tsum_subtype (Set.range i) f
  rw [h1, h2]
  exact (hf.indicator (Set.range i)).tsum_le_tsum
    (fun b => by dsimp [Set.indicator]; split_ifs; exact le_rfl; exact hf0 b) hf

theorem isDiscretePMF_le_one {d : ℕ} {P : (Fin d → ℤ) → ℝ}
    (hP : IsDiscretePMF d P) (v : Fin d → ℤ) : P v ≤ 1 :=
  (hP.summable.le_tsum v fun _ _ => hP.nonneg _).trans_eq hP.tsum_eq_one

theorem pascalPrimeConv_succ_sum (j : ℕ) (g : ℕ → ℝ) (hg0 : ∀ L, 0 ≤ g L) (hg1 : ∀ L, g L ≤ 1) :
    ∑' L : ℕ, pascalPrimeConv (j + 1) L * g L =
      ∑' b : ℕ, pascalPrimeW b * ∑' L' : ℕ, pascalPrimeConv j L' * g (b + L') := by
  let F : ℕ × ℕ → ℝ := fun q =>
    if q.2 ≤ q.1 then pascalPrimeW q.2 * pascalPrimeConv j (q.1 - q.2) * g q.1 else 0
  have hF_nn : ∀ q, 0 ≤ F q := fun q => by
    dsimp [F]; split_ifs
    · exact mul_nonneg (mul_nonneg (pascalPrimeW_nonneg _) (pascalPrimeConv_nonneg _ _)) (hg0 _)
    · exact le_rfl
  have hcol : ∀ b : ℕ, HasSum (fun L : ℕ => F (L, b))
      (pascalPrimeW b * ∑' L' : ℕ, pascalPrimeConv j L' * g (b + L')) := by
    intro b
    have hs' : Summable (fun L' : ℕ => pascalPrimeW b * (pascalPrimeConv j L' * g (b + L'))) :=
      Summable.of_nonneg_of_le
        (fun L' => mul_nonneg (pascalPrimeW_nonneg b) (mul_nonneg (pascalPrimeConv_nonneg j L') (hg0 _)))
        (fun L' =>
          calc pascalPrimeW b * (pascalPrimeConv j L' * g (b + L'))
              ≤ pascalPrimeW b * pascalPrimeConv j L' :=
                mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pascalPrimeConv_nonneg _ _) (hg1 _))
                  (pascalPrimeW_nonneg _))
        ((hasSum_pascalPrimeConv j).summable.mul_left _)
    have hshift : HasSum (fun L : ℕ => F (L, b)) (∑' L' : ℕ, pascalPrimeW b * (pascalPrimeConv j L' * g (b + L'))) := by
      rw [← hasSum_nat_add_iff' b]
      have hpref : ∑ i ∈ Finset.range b, F (i, b) = 0 := Finset.sum_eq_zero fun i hi => by
        have : ¬ b ≤ i := by have := Finset.mem_range.mp hi; omega
        dsimp [F]; rw [if_neg this]
      rw [hpref, sub_zero]
      have hfn : (fun L' : ℕ => F (L' + b, b)) = fun L' => pascalPrimeW b * (pascalPrimeConv j L' * g (b + L')) := by
        ext L'; dsimp [F]; rw [if_pos (by omega), Nat.add_sub_cancel, Nat.add_comm L' b, mul_assoc]
      rw [hfn]
      exact hs'.hasSum
    simpa [tsum_mul_left] using hshift
  have hrow : ∀ L : ℕ, Summable (fun b : ℕ => F (L, b)) := fun L =>
    summable_of_ne_finset_zero (s := Finset.range (L + 1)) fun b hb => by
      have : ¬ b ≤ L := fun hle => hb (Finset.mem_range.mpr (by omega))
      dsimp [F]; rw [if_neg this]
  have houter : Summable (fun b : ℕ => ∑' L : ℕ, F (L, b)) := by
    have heq : (fun b : ℕ => ∑' L : ℕ, F (L, b)) =
        fun b => pascalPrimeW b * ∑' L' : ℕ, pascalPrimeConv j L' * g (b + L') :=
      funext fun b => (hcol b).tsum_eq
    rw [heq]
    refine Summable.of_nonneg_of_le
      (fun b => mul_nonneg (pascalPrimeW_nonneg b) (tsum_nonneg fun L' =>
        mul_nonneg (pascalPrimeConv_nonneg _ _) (hg0 _)))
      (fun b => ?_) hasSum_pascalPrimeW.summable
    have hbd : ∑' L' : ℕ, pascalPrimeConv j L' * g (b + L') ≤ 1 := by
      have hss : Summable (fun L' : ℕ => pascalPrimeConv j L' * g (b + L')) :=
        Summable.of_nonneg_of_le (fun L' => mul_nonneg (pascalPrimeConv_nonneg _ _) (hg0 _))
          (fun L' => mul_le_of_le_one_right (pascalPrimeConv_nonneg _ _) (hg1 _))
          (hasSum_pascalPrimeConv j).summable
      exact (hss.tsum_le_tsum (fun L' => mul_le_of_le_one_right (pascalPrimeConv_nonneg _ _) (hg1 _))
        (hasSum_pascalPrimeConv j).summable).trans_eq (hasSum_pascalPrimeConv j).tsum_eq
    exact mul_le_of_le_one_right (pascalPrimeW_nonneg b) hbd
  have hsum_F : Summable F := by
    have hswap : Summable (fun p : ℕ × ℕ => F (p.2, p.1)) :=
      (summable_prod_of_nonneg fun p => hF_nn (p.2, p.1)).mpr
        ⟨fun b => (hcol b).summable, houter⟩
    exact (Equiv.prodComm ℕ ℕ).summable_iff.mp hswap
  have h1 := hsum_F.tsum_prod' hrow
  have h2 := ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hsum_F).tsum_prod' (fun b => (hcol b).summable)
  have hswap_eq : (∑' p : ℕ × ℕ, F p) = ∑' p : ℕ × ℕ, F p.swap :=
    (Equiv.prodComm ℕ ℕ).tsum_eq F |>.symm
  have hrow_val : ∀ L : ℕ, (∑' b : ℕ, F (L, b)) = pascalPrimeConv (j + 1) L * g L := by
    intro L
    rw [tsum_eq_sum (s := Finset.range (L + 1)) fun b hb => by
      have : ¬ b ≤ L := fun hle => hb (Finset.mem_range.mpr (by omega))
      dsimp [F]; rw [if_neg this]]
    have heq_f : ∀ b ∈ Finset.range (L + 1), F (L, b) = (pascalPrimeW b * pascalPrimeConv j (L - b)) * g L := by
      intro b hb; dsimp [F]; rw [if_pos (by have := Finset.mem_range.mp hb; omega)]
    rw [Finset.sum_congr rfl heq_f, ← Finset.sum_mul]
    rfl
  calc
    ∑' L : ℕ, pascalPrimeConv (j + 1) L * g L
      = ∑' L : ℕ, ∑' b : ℕ, F (L, b) := tsum_congr fun L => (hrow_val L).symm
    _ = ∑' p : ℕ × ℕ, F p := h1.symm
    _ = ∑' p : ℕ × ℕ, F p.swap := hswap_eq
    _ = ∑' b : ℕ, ∑' L : ℕ, F (L, b) := h2
    _ = ∑' b : ℕ, pascalPrimeW b * ∑' L' : ℕ, pascalPrimeConv j L' * g (b + L') :=
        tsum_congr fun b => (hcol b).tsum_eq

theorem vec2_inj_snd (a : ℤ) : Function.Injective (fun L : ℕ => ![a, (L : ℤ)]) := fun L₁ L₂ h => by
  have := congrArg (fun f : Fin 2 → ℤ => f 1) h
  simp at this
  exact_mod_cast this

theorem tsum_hold_fib_eq (f : (Fin 2 → ℤ) → ℝ)
    (hf0 : ∀ v, ¬ (1 ≤ v 0 ∧ 3 ≤ v 1) → f v = 0) :
    ∑' v : Fin 2 → ℤ, f v = ∑' p : ℕ × ℕ, f ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] := by
  have hs1 : ∑' v : Fin 2 → ℤ, f v =
      ∑' x : {v : Fin 2 → ℤ // 1 ≤ v 0 ∧ 3 ≤ v 1}, f x.1 :=
    (tsum_congr fun v => by
      dsimp [Set.indicator]; split_ifs with hv; exact rfl; exact hf0 v hv).trans
      (tsum_subtype {v : Fin 2 → ℤ | 1 ≤ v 0 ∧ 3 ≤ v 1} f).symm
  rw [hs1, ← holdSupportEquiv.tsum_eq]
  rfl

theorem summable_hold_fib {f : (Fin 2 → ℤ) → ℝ} (hf : Summable f) :
    Summable (fun p : ℕ × ℕ => f ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)]) :=
  hf.comp_injective fun p₁ p₂ h => by
    have h0 := congrArg (fun g : Fin 2 → ℤ => g 0) h
    have h1 := congrArg (fun g : Fin 2 → ℤ => g 1) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext <;> omega

theorem holdPMF_fib_eq (j L : ℕ) :
    holdPMF ![((j + 1 : ℕ) : ℤ), ((L + 3 : ℕ) : ℤ)] =
      (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j * pascalPrimeConv j L := by
  dsimp only [holdPMF]
  rw [if_pos (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; constructor <;> omega)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : (((j + 1 : ℕ) : ℤ) - 1).toNat = j := by omega
  have h2 : (((L + 3 : ℕ) : ℤ) - 3).toNat = L := by omega
  rw [h1, h2]

theorem stopPre_support_nonneg {m R : ℕ} {v : Fin 2 → ℤ} (h : stopPre m R v ≠ 0) :
    0 ≤ v 0 ∧ 0 ≤ v 1 := by
  induction m generalizing v with
  | zero =>
    unfold stopPre at h; split_ifs at h with hr
    · rw [hr.2]; simp
    · contradiction
  | @succ m ih =>
    unfold stopPre at h; split_ifs at h with hvR
    · by_contra hnot
      have hz_fn : (fun u : Fin 2 → ℤ => if 1 ≤ u 0 then stopPre m R (v - u) * holdPMF u else 0) =
          fun _ => 0 := by
        ext u; split_ifs with hu1
        · by_cases hs : stopPre m R (v - u) = 0
          · simp [hs]
          · by_cases hh : holdPMF u = 0
            · simp [hh]
            · obtain ⟨hv0, hv1⟩ := ih hs
              obtain ⟨hu0', hu1', _⟩ := holdPMF_support hh
              exfalso; apply hnot; refine ⟨?_, ?_⟩
              · have : v 0 = (v - u) 0 + u 0 := by simp
                omega
              · have : v 1 = (v - u) 1 + u 1 := by simp
                omega
        · rfl
      exact h (by rw [hz_fn, tsum_zero])
    · contradiction

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7PairCombinators.lean | Approved | 2026-12-07 -/
