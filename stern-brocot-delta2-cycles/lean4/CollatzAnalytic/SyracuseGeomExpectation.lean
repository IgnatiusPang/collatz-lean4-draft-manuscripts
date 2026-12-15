/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.SyracuseValuationCylinders
import Mathlib.Data.ZMod.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `CollatzAnalytic.SyracuseGeomExpectation`
-/

namespace CollatzAnalytic

open scoped BigOperators
open CollatzLean
noncomputable section

/-- Exact integer rescaled offset `2^B * F(l)` (`∑_{i=1}^s 3^(i-1) * 2^(B - (a₁+..+a_i))`). -/
def syracIterScaledNat (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => 2 ^ (B - a) + 3 * syracIterScaledNat (B - a) l

theorem syracIterScaledNat_snoc (l : List ℕ) (a : ℕ) :
    syracIterScaledNat (l.sum + a) (l ++ [a]) = 2 ^ a * syracIterScaledNat l.sum l + 3 ^ l.length := by
  induction l with
  | nil => simp [syracIterScaledNat]
  | cons b l ih =>
    simp only [List.cons_append, List.sum_cons, List.length_cons, syracIterScaledNat]
    have h1 : b + l.sum + a - b = l.sum + a := by omega
    have h2 : b + l.sum - b = l.sum := by omega
    rw [h1, h2, ih, pow_succ']
    ring

theorem syracIterScaledNat_le (B : ℕ) (l : List ℕ) :
    syracIterScaledNat B l ≤ l.length * 3 ^ l.length * 2 ^ B := by
  induction l generalizing B with
  | nil => simp [syracIterScaledNat]
  | cons a l ih =>
    simp only [syracIterScaledNat, List.length_cons]
    have h1 : 2 ^ (B - a) ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (Nat.sub_le B a)
    have h2 : syracIterScaledNat (B - a) l ≤ l.length * 3 ^ l.length * 2 ^ B := by
      refine le_trans (ih (B - a)) ?_
      exact Nat.mul_le_mul_left _ h1
    rw [pow_succ']
    have hpow3 : 1 ≤ 3 ^ l.length := Nat.one_le_pow _ 3 (by decide)
    have hpow2 : 1 ≤ 2 ^ B := Nat.one_le_pow _ 2 (by decide)
    nlinarith

theorem syracIterScaledNat_odd_of_ne_nil {l : List ℕ} (hl : l ≠ []) (hpos : ∀ a ∈ l, 1 ≤ a) :
    syracIterScaledNat l.sum l % 2 = 1 := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton l a _ =>
    rw [List.sum_append, List.sum_singleton, syracIterScaledNat_snoc]
    cases l with
    | nil => simp [syracIterScaledNat]
    | cons b l' =>
      have ha : 1 ≤ a := hpos a (by simp)
      obtain ⟨t, ht⟩ := two_dvd_pow_of_pos ha
      have h3_odd : 3 ^ (b :: l').length % 2 = 1 := by
        have : ∀ e : ℕ, 3 ^ e % 2 = 1 := by
          intro e; induction e with | zero => decide | succ e ih => rw [pow_succ]; omega
        exact this _
      rw [ht, mul_assoc]
      omega

theorem syracIterScaledNat_zmod_eq (k : ℕ) (l : List ℕ) :
    ((syracIterScaledNat l.sum l : ℕ) : ZMod (3 ^ k)) =
      (2 : ZMod (3 ^ k)) ^ l.sum * syracIterOffset (halfMod3Pow k) l := by
  induction l with
  | nil => simp [syracIterScaledNat, syracIterOffset]
  | cons a l ih =>
    simp only [List.sum_cons, syracIterScaledNat, syracIterOffset_cons]
    have hsub : a + l.sum - a = l.sum := by omega
    rw [hsub]
    push_cast
    rw [ih]
    have hinv : (2 : ZMod (3 ^ k)) ^ a * (halfMod3Pow k) ^ a = 1 := by
      rw [← mul_pow, two_mul_halfMod3Pow, one_pow]
    calc
      (2 : ZMod (3 ^ k)) ^ l.sum + 3 * ((2 : ZMod (3 ^ k)) ^ l.sum * syracIterOffset (halfMod3Pow k) l)
          = (2 : ZMod (3 ^ k)) ^ l.sum * (1 + 3 * syracIterOffset (halfMod3Pow k) l) := by ring
      _ = ((2 : ZMod (3 ^ k)) ^ a * (halfMod3Pow k) ^ a) *
            ((2 : ZMod (3 ^ k)) ^ l.sum * (1 + 3 * syracIterOffset (halfMod3Pow k) l)) := by
            rw [hinv, one_mul]
      _ = (2 : ZMod (3 ^ k)) ^ (a + l.sum) *
            ((halfMod3Pow k) ^ a * (1 + 3 * syracIterOffset (halfMod3Pow k) l)) := by
            rw [pow_add]; ring

/-- **Tao Lemma 6.2 Fixed-`(length, sum)` `ℕ`-Injectivity:** distinct positive exponent tuples
    of the same length and sum yield distinct exact rescaled integers `syracIterScaledNat l.sum l`. -/
theorem syracIterScaledNat_injective :
    ∀ {l₁ l₂ : List ℕ}, l₁.length = l₂.length → l₁.sum = l₂.sum →
      (∀ a ∈ l₁, 1 ≤ a) → (∀ a ∈ l₂, 1 ≤ a) →
      syracIterScaledNat l₁.sum l₁ = syracIterScaledNat l₂.sum l₂ → l₁ = l₂ := by
  intro l₁
  induction l₁ using List.reverseRecOn with
  | nil =>
    intro l₂ hlen _ _ _ _
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | append_singleton l₁' a₁ ih =>
    intro l₂ hlen hsum hpos₁ hpos₂ hval
    induction l₂ using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton l₂' a₂ _ =>
      have hlen' : l₁'.length = l₂'.length := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      cases l₁' with
      | nil =>
        cases l₂' with
        | nil =>
          simp only [List.nil_append, List.sum_singleton] at hsum
          simp [hsum]
        | cons _ _ => simp at hlen'
      | cons b₁ t₁ =>
        cases l₂' with
        | nil => simp at hlen'
        | cons b₂ t₂ =>
          set u₁ : List ℕ := b₁ :: t₁
          set u₂ : List ℕ := b₂ :: t₂
          have hu1_pos : ∀ x ∈ u₁, 1 ≤ x := fun x hx =>
            hpos₁ x (List.mem_append.mpr (Or.inl hx))
          have hu2_pos : ∀ x ∈ u₂, 1 ≤ x := fun x hx =>
            hpos₂ x (List.mem_append.mpr (Or.inl hx))
          have hu1_odd : syracIterScaledNat u₁.sum u₁ % 2 = 1 :=
            syracIterScaledNat_odd_of_ne_nil (by simp [u₁]) hu1_pos
          have hu2_odd : syracIterScaledNat u₂.sum u₂ % 2 = 1 :=
            syracIterScaledNat_odd_of_ne_nil (by simp [u₂]) hu2_pos
          rw [List.sum_append, List.sum_singleton, List.sum_append, List.sum_singleton,
            syracIterScaledNat_snoc, syracIterScaledNat_snoc, hlen'] at hval
          have hmul_eq : 2 ^ a₁ * syracIterScaledNat u₁.sum u₁ =
              2 ^ a₂ * syracIterScaledNat u₂.sum u₂ := by omega
          obtain ⟨ha, hrec⟩ := two_pow_mul_odd_eq_cancel hu1_odd hu2_odd hmul_eq
          have hsum' : u₁.sum = u₂.sum := by
            simp only [List.sum_append, List.sum_singleton] at hsum
            omega
          have hu_eq : u₁ = u₂ := ih hlen' hsum' hu1_pos hu2_pos hrec
          rw [hu_eq, ha]

/-- Single-step `Geom(1/2)` real expectation `∑_{a ≥ 1} 2^(-a) * g(a)`. -/
def geomRealExpect (g : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * g (k + 1)

/-- Iterated `Geom(1/2)^m` real expectation over `m`-tuples `List ℕ`. -/
def geomRealTupleExpect : ℕ → (List ℕ → ℝ) → ℝ
  | 0, G => G []
  | m + 1, G => geomRealExpect (fun a => geomRealTupleExpect m (fun l => G (a :: l)))

theorem geomRealExpect_const_one : geomRealExpect (fun _ => 1) = 1 := by
  unfold geomRealExpect
  have h : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (1 : ℝ)) = fun k => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    funext k; rw [pow_succ']; ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem summable_geomRealExpect_of_bounded {g : ℕ → ℝ} (B : ℝ) (hg : ∀ a, 1 ≤ a → |g a| ≤ B) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * g (k + 1)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hg 1 (le_refl 1))
  have hgeom : Summable (fun k : ℕ => (B / 2) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (B / 2)
  refine Summable.of_norm_bounded_eventually_nat hgeom (Filter.Eventually.of_forall fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_succ']
  have := mul_le_mul_of_nonneg_left (hg (k + 1) (by omega)) (by positivity : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k)
  linarith

theorem geomRealTupleExpect_const_one (m : ℕ) :
    geomRealTupleExpect m (fun _ => 1) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [geomRealTupleExpect, ih, geomRealExpect_const_one]

theorem geomRealTupleExpect_nonneg {m : ℕ} {G : List ℕ → ℝ}
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l) :
    0 ≤ geomRealTupleExpect m G := by
  induction m generalizing G with
  | zero => exact hG [] rfl (fun _ ha => by simp at ha)
  | succ m ih =>
    simp only [geomRealTupleExpect, geomRealExpect]
    refine tsum_nonneg fun k => mul_nonneg (by positivity) ?_
    exact ih fun l hl hpos => hG ((k + 1) :: l) (by simp [hl]) fun a ha => by
      rcases List.mem_cons.mp ha with rfl | hmem
      · omega
      · exact hpos a hmem

theorem geomRealExpect_mul_left (c : ℝ) (g : ℕ → ℝ) :
    geomRealExpect (fun a => c * g a) = c * geomRealExpect g := by
  unfold geomRealExpect
  have h : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (c * g (k + 1))) =
      fun k => c * ((1 / 2 : ℝ) ^ (k + 1) * g (k + 1)) := by
    funext k; ring
  rw [h, tsum_mul_left]

theorem geomRealTupleExpect_mul_left (m : ℕ) (c : ℝ) (G : List ℕ → ℝ) :
    geomRealTupleExpect m (fun l => c * G l) = c * geomRealTupleExpect m G := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih =>
    simp only [geomRealTupleExpect]
    simp_rw [ih]
    exact geomRealExpect_mul_left c _

private theorem geomRealExpect_le_const (C : ℝ) (hC : 0 ≤ C) (g : ℕ → ℝ)
    (hg : ∀ a, 1 ≤ a → 0 ≤ g a ∧ g a ≤ C) : geomRealExpect g ≤ C := by
  unfold geomRealExpect
  have hsum1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * g (k + 1)) := by
    refine summable_geomRealExpect_of_bounded C fun a ha => ?_
    have := hg a ha
    rw [abs_of_nonneg this.1]
    exact this.2
  have hsum2 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * C) :=
    summable_geomRealExpect_of_bounded C fun _ _ => le_of_eq (abs_of_nonneg hC)
  have hts : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * g (k + 1)) ≤
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * C :=
    hsum1.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (hg (k + 1) (by omega)).2 (by positivity)) hsum2
  have hrhs : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * C) = C := by
    have h1 := geomRealExpect_mul_left C (fun _ => 1)
    rw [geomRealExpect_const_one, mul_one] at h1
    simpa [geomRealExpect] using h1
  exact hts.trans_eq hrhs

theorem geomRealTupleExpect_le_const (m : ℕ) (C : ℝ) (hC : 0 ≤ C) (G : List ℕ → ℝ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l ∧ G l ≤ C) :
    geomRealTupleExpect m G ≤ C := by
  induction m generalizing G with
  | zero => exact (hG [] rfl (fun _ ha => by simp at ha)).2
  | succ m ih =>
    simp only [geomRealTupleExpect]
    refine geomRealExpect_le_const C hC _ fun a ha => ?_
    refine ⟨geomRealTupleExpect_nonneg ?_, ih _ ?_⟩
    · intro l hl hpos
      exact (hG (a :: l) (by simp [hl]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact hpos x hm]).1
    · intro l hl hpos
      exact hG (a :: l) (by simp [hl]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact hpos x hm]

private theorem geomRealExpect_le_mul_of_le (g f : ℕ → ℝ) (K : ℝ)
    (hg0 : ∀ a, 1 ≤ a → 0 ≤ g a) (hg1 : ∀ a, 1 ≤ a → g a ≤ 1)
    (hf_sum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * f (k + 1)))
    (hle : ∀ a, 1 ≤ a → g a ≤ K * f a) :
    geomRealExpect g ≤ K * geomRealExpect f := by
  unfold geomRealExpect
  have hsum1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * g (k + 1)) := by
    refine summable_geomRealExpect_of_bounded 1 fun a ha => ?_
    rw [abs_of_nonneg (hg0 a ha)]
    exact hg1 a ha
  have hsum2 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (K * f (k + 1))) := by
    have : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (K * f (k + 1))) =
        fun k => K * ((1 / 2 : ℝ) ^ (k + 1) * f (k + 1)) := by
      funext k; ring
    rw [this]
    exact hf_sum.mul_left K
  have hts := hsum1.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (hle (k + 1) (by omega)) (by positivity)) hsum2
  have hmul : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (K * f (k + 1))) =
      K * ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * f (k + 1) := by
    have : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (K * f (k + 1))) =
        fun k => K * ((1 / 2 : ℝ) ^ (k + 1) * f (k + 1)) := by
      funext k; ring
    rw [this, tsum_mul_left]
  exact hts.trans_eq hmul

theorem geomRealTupleExpect_indicator_le_prod {m : ℕ} {P : List ℕ → Prop} [DecidablePred P]
    {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf_nn : ∀ a, 0 ≤ f a)
    (hf_sum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * f (k + 1)))
    (hmaj : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → P l → 1 ≤ C * (l.map f).prod) :
    geomRealTupleExpect m (fun l => if P l then 1 else 0) ≤ C * (geomRealExpect f) ^ m := by
  induction m generalizing P C with
  | zero =>
    by_cases h0 : P []
    · simp only [geomRealTupleExpect, h0, ↓reduceIte, pow_zero, mul_one]
      simpa using hmaj [] rfl (fun _ ha => by simp at ha) h0
    · simp only [geomRealTupleExpect, h0, ↓reduceIte, pow_zero, mul_one]
      exact hC
  | succ m ih =>
    simp only [geomRealTupleExpect]
    let g : ℕ → ℝ := fun a => geomRealTupleExpect m (fun l => if P (a :: l) then 1 else 0)
    change geomRealExpect g ≤ C * (geomRealExpect f) ^ (m + 1)
    have hE_nn : 0 ≤ geomRealExpect f :=
      tsum_nonneg fun k => mul_nonneg (by positivity) (hf_nn (k + 1))
    have hpoint : ∀ a, 1 ≤ a → g a ≤ (C * (geomRealExpect f) ^ m) * f a := by
      intro a ha
      have hsub := ih (hC := mul_nonneg hC (hf_nn a)) (P := fun l => P (a :: l)) ?_
      · dsimp [g]
        linarith
      · intro l hl hpos hPa
        have h1 := hmaj (a :: l) (by simp [hl]) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact hpos x hm]) hPa
        simp only [List.map_cons, List.prod_cons] at h1
        linarith
    have hg0 : ∀ a, 1 ≤ a → 0 ≤ g a := fun a _ =>
      geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
    have hg1 : ∀ a, 1 ≤ a → g a ≤ 1 := fun a _ =>
      geomRealTupleExpect_le_const m 1 (by norm_num) _ fun _ _ _ => by
        split_ifs <;> constructor <;> norm_num
    have hbd := geomRealExpect_le_mul_of_le g f (C * (geomRealExpect f) ^ m) hg0 hg1 hf_sum hpoint
    have hrhs : (C * (geomRealExpect f) ^ m) * geomRealExpect f = C * (geomRealExpect f) ^ (m + 1) := by
      rw [pow_succ']
      ring
    exact hbd.trans_eq hrhs

theorem summable_geomRealExpect_pow_ratio {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * t ^ (k + 1)) := by
  have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * t ^ (k + 1)) =
      fun k => (t / 2) * (t / 2) ^ k := by
    funext k; rw [pow_succ']; ring
  rw [hrew]
  exact (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left (t / 2)

theorem geomRealExpect_pow_ratio {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    geomRealExpect (fun a => t ^ a) = t / (2 - t) := by
  unfold geomRealExpect
  have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * t ^ (k + 1)) =
      fun k => (t / 2) * (t / 2) ^ k := by
    funext k; rw [pow_succ']; ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
  have h2t : 2 - t ≠ 0 := by linarith
  field_simp [h2t]

theorem list_map_pow_prod (t : ℝ) (l : List ℕ) :
    (l.map (fun a => t ^ a)).prod = t ^ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, pow_add]

/-- **Lower Rational Chernoff Bound (`4 * A_m + D ≤ 7 * m`):** uses exponential tilt `t = 4 / 5`
    (`𝔼[(4/5)^a] = 2/3`) to prove exact exponential decay below rate `7 / 4 < 2`. -/
theorem geomRealTupleExpect_lower_chernoff (m D : ℕ) :
    geomRealTupleExpect m (fun l => if 4 * l.sum + D ≤ 7 * m then 1 else 0) ≤
      (5 / 4 : ℝ) ^ ((7 * m - D) / 4) * (2 / 3 : ℝ) ^ m := by
  classical
  have hind := geomRealTupleExpect_indicator_le_prod (m := m)
    (P := fun l => 4 * l.sum + D ≤ 7 * m) (f := fun a => (4 / 5 : ℝ) ^ a)
    (C := (5 / 4 : ℝ) ^ ((7 * m - D) / 4)) (by positivity) (fun a => by positivity)
    (summable_geomRealExpect_pow_ratio (by norm_num) (by norm_num)) ?_
  · rw [geomRealExpect_pow_ratio (by norm_num) (by norm_num)] at hind
    simpa [show ((4 / 5 : ℝ) / (2 - 4 / 5) = 2 / 3) from by norm_num] using hind
  · intro l _ _ hle
    have hB_le : l.sum ≤ (7 * m - D) / 4 := by omega
    rw [list_map_pow_prod]
    have hpow : (4 / 5 : ℝ) ^ ((7 * m - D) / 4) ≤ (4 / 5 : ℝ) ^ l.sum :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hB_le
    calc
      (1 : ℝ) = (5 / 4 : ℝ) ^ ((7 * m - D) / 4) * (4 / 5 : ℝ) ^ ((7 * m - D) / 4) := by
        rw [← mul_pow]; norm_num
      _ ≤ (5 / 4 : ℝ) ^ ((7 * m - D) / 4) * (4 / 5 : ℝ) ^ l.sum :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Uniform power-form lower Chernoff (`4 * A_m ≤ 7 * m` has probability `≤ (78125 / 82944) ^ (m / 4)`). -/
theorem geomRealTupleExpect_lower_chernoff_pow (m : ℕ) :
    geomRealTupleExpect m (fun l => if 4 * l.sum ≤ 7 * m then 1 else 0) ≤
      (78125 / 82944 : ℝ) ^ (m / 4) := by
  classical
  have h1 := geomRealTupleExpect_lower_chernoff m 0
  simp only [Nat.sub_zero] at h1
  refine le_trans h1 ?_
  set q : ℕ := m / 4
  set r : ℕ := m % 4
  have hm : m = 4 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have hdiv : (7 * m) / 4 = 7 * q + (7 * r) / 4 := by omega
  rw [hdiv, hm, pow_add, pow_add]
  have hq : (5 / 4 : ℝ) ^ (7 * q) * (2 / 3 : ℝ) ^ (4 * q) = (78125 / 82944 : ℝ) ^ q := by
    rw [pow_mul, pow_mul, ← mul_pow]
    norm_num
  have hreorg : ((5 / 4 : ℝ) ^ (7 * q) * (5 / 4 : ℝ) ^ (7 * r / 4)) *
      ((2 / 3 : ℝ) ^ (4 * q) * (2 / 3 : ℝ) ^ r) =
      ((5 / 4 : ℝ) ^ (7 * q) * (2 / 3 : ℝ) ^ (4 * q)) *
        ((5 / 4 : ℝ) ^ (7 * r / 4) * (2 / 3 : ℝ) ^ r) := by ring
  rw [hreorg, hq]
  have hrem_le : (5 / 4 : ℝ) ^ (7 * r / 4) * (2 / 3 : ℝ) ^ r ≤ 1 := by
    rcases hr with h | h | h | h <;> simp [h] <;> norm_num
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 78125 / 82944) q]

/-- **Tight Upper Rational Chernoff Bound (`5 * l.sum ≥ 11 * m`):** shows deviations above
    `11 / 5 > 2` decay exponentially at rate `(5/4)^5 * (9/10)^11 < 1`. -/
theorem geomRealTupleExpect_upper_chernoff_eleven_fifths (m D : ℕ) :
    geomRealTupleExpect m (fun l => if 11 * m + D ≤ 5 * l.sum then 1 else 0) ≤
      (9 / 10 : ℝ) ^ ((11 * m + D + 4) / 5) * (5 / 4 : ℝ) ^ m := by
  classical
  have hind := geomRealTupleExpect_indicator_le_prod (m := m)
    (P := fun l => 11 * m + D ≤ 5 * l.sum) (f := fun a => (10 / 9 : ℝ) ^ a)
    (C := (9 / 10 : ℝ) ^ ((11 * m + D + 4) / 5)) (by positivity) (fun a => by positivity)
    (summable_geomRealExpect_pow_ratio (by norm_num) (by norm_num)) ?_
  · rw [geomRealExpect_pow_ratio (by norm_num) (by norm_num)] at hind
    simpa [show ((10 / 9 : ℝ) / (2 - 10 / 9) = 5 / 4) from by norm_num] using hind
  · intro l _ _ hle
    have hB_ge : (11 * m + D + 4) / 5 ≤ l.sum := by omega
    rw [list_map_pow_prod]
    have hpow : (10 / 9 : ℝ) ^ ((11 * m + D + 4) / 5) ≤ (10 / 9 : ℝ) ^ l.sum :=
      pow_le_pow_right₀ (by norm_num) hB_ge
    calc
      (1 : ℝ) = (9 / 10 : ℝ) ^ ((11 * m + D + 4) / 5) * (10 / 9 : ℝ) ^ ((11 * m + D + 4) / 5) := by
        rw [← mul_pow]; norm_num
      _ ≤ (9 / 10 : ℝ) ^ ((11 * m + D + 4) / 5) * (10 / 9 : ℝ) ^ l.sum :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

theorem geomRealExpect_tail_ge (J : ℕ) :
    geomRealExpect (fun a => if J ≤ a then 1 else 0) ≤ (1 / 2 : ℝ) ^ (J - 1) := by
  cases J with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, Nat.zero_sub, pow_zero]
    exact le_of_eq geomRealExpect_const_one
  | succ J' =>
    unfold geomRealExpect
    have hsumm : Summable (fun k : ℕ =>
        (1 / 2 : ℝ) ^ (k + 1) * (if J' + 1 ≤ k + 1 then (1 : ℝ) else 0)) :=
      summable_geomRealExpect_of_bounded (g := fun a => if J' + 1 ≤ a then (1 : ℝ) else 0) 1
        fun a _ => by split_ifs <;> norm_num
    have hsplit := hsumm.sum_add_tsum_nat_add J'
    have hhead : ∑ r ∈ Finset.range J',
        (1 / 2 : ℝ) ^ (r + 1) * (if J' + 1 ≤ r + 1 then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr_lt : r < J' := Finset.mem_range.mp hr
      simp [show ¬ J' + 1 ≤ r + 1 by omega]
    have hshift : (fun r : ℕ =>
        (1 / 2 : ℝ) ^ (r + J' + 1) * (if J' + 1 ≤ r + J' + 1 then (1 : ℝ) else 0)) =
        fun r => (1 / 2 : ℝ) ^ (J' + 1) * (1 / 2 : ℝ) ^ r := by
      funext r
      simp [show r + J' + 1 = (J' + 1) + r by omega, pow_add]
    rw [hhead, zero_add] at hsplit
    rw [← hsplit, hshift, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have : (1 / 2 : ℝ) ^ (J' + 1) * (1 - 1 / 2 : ℝ)⁻¹ = (1 / 2 : ℝ) ^ J' := by
      rw [pow_succ']
      ring
    exact le_of_eq this

lemma t22ZMod_summable_geomReal_bd {g : ℕ → ℝ} (B : ℝ) (hg : ∀ a, 1 ≤ a → |g a| ≤ B) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * g (k + 1)) := by
  have hgeom : Summable (fun k : ℕ => (B / 2) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (B / 2)
  refine Summable.of_norm_bounded_eventually_nat hgeom (Filter.Eventually.of_forall fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_succ']
  have := mul_le_mul_of_nonneg_left (hg (k + 1) (by omega))
    (by positivity : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k)
  linarith

theorem geomRealTupleExpect_congr_len (m : ℕ) (G₁ G₂ : List ℕ → ℝ)
    (h : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → G₁ l = G₂ l) :
    geomRealTupleExpect m G₁ = geomRealTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => exact h [] rfl fun _ hm => by simp at hm
  | succ m ih =>
    simp only [geomRealTupleExpect, geomRealExpect]; congr 1; funext k; congr 1
    exact ih _ _ fun l hl hm => h ((k + 1) :: l) (by simp [hl])
      fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem]

theorem geomRealTupleExpect_append_split (m₁ m₂ : ℕ) (F : List ℕ → List ℕ → ℝ) :
    geomRealTupleExpect (m₁ + m₂) (fun l => F (l.take m₁) (l.drop m₁)) =
      geomRealTupleExpect m₁ (fun l₁ => geomRealTupleExpect m₂ (fun l₂ => F l₁ l₂)) := by
  induction m₁ generalizing F with
  | zero => simp [geomRealTupleExpect]
  | succ m₁ ih =>
    rw [Nat.succ_add]; simp only [geomRealTupleExpect]; congr 1; funext a
    exact ih (fun l₁ l₂ => F (a :: l₁) l₂)

theorem geomRealTupleExpect_add_of_bd (m : ℕ) (B : ℝ) (hB : 0 ≤ B) (G₁ G₂ : List ℕ → ℝ)
    (h1 : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → 0 ≤ G₁ l ∧ G₁ l ≤ B)
    (h2 : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → 0 ≤ G₂ l ∧ G₂ l ≤ B) :
    geomRealTupleExpect m (fun l => G₁ l + G₂ l) =
      geomRealTupleExpect m G₁ + geomRealTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => rfl
  | succ m ih =>
    simp only [geomRealTupleExpect, geomRealExpect]
    have hstep : ∀ k : ℕ, geomRealTupleExpect m (fun l => G₁ ((k + 1) :: l) + G₂ ((k + 1) :: l)) =
        geomRealTupleExpect m (fun l => G₁ ((k + 1) :: l)) +
          geomRealTupleExpect m (fun l => G₂ ((k + 1) :: l)) := fun k =>
      ih _ _
        (fun l hl hm => h1 _ (by simp [hl]) fun x hx => by rcases List.mem_cons.mp hx with rfl | h <;> [omega; exact hm x h])
        (fun l hl hm => h2 _ (by simp [hl]) fun x hx => by rcases List.mem_cons.mp hx with rfl | h <;> [omega; exact hm x h])
    simp_rw [hstep, mul_add]
    have hs : ∀ G : List ℕ → ℝ, (∀ l, l.length = m + 1 → (∀ c ∈ l, 1 ≤ c) → 0 ≤ G l ∧ G l ≤ B) →
        Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => G ((k + 1) :: l))) :=
      fun G hG => t22ZMod_summable_geomReal_bd
        (g := fun a => geomRealTupleExpect m (fun l => G (a :: l))) B fun a ha => by
        rw [abs_of_nonneg (geomRealTupleExpect_nonneg fun l hl hm => (hG _ (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h <;> [exact ha; exact hm x h]).1)]
        exact geomRealTupleExpect_le_const m B hB _ fun l hl hm => hG _ (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h <;> [exact ha; exact hm x h]
    exact (hs G₁ h1).tsum_add (hs G₂ h2)

theorem geomRealTupleExpect_finset_sum_of_bd {ι : Type*} (s : Finset ι) (m : ℕ)
    (B : ℝ) (hB : 0 ≤ B) (F : ι → List ℕ → ℝ)
    (hbd : ∀ i ∈ s, ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → 0 ≤ F i l ∧ F i l ≤ B) :
    geomRealTupleExpect m (fun l => ∑ i ∈ s, F i l) =
      ∑ i ∈ s, geomRealTupleExpect m (F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring,
      geomRealTupleExpect_mul_left, zero_mul]
  | @insert a s ha ih =>
    have hsum_fn : (fun l => ∑ i ∈ insert a s, F i l) = fun l => F a l + ∑ i ∈ s, F i l :=
      funext fun _ => Finset.sum_insert ha
    rw [hsum_fn]
    have ha_bd := hbd a (Finset.mem_insert_self _ _)
    have hs_bd : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) →
        0 ≤ ∑ i ∈ s, F i l ∧ ∑ i ∈ s, F i l ≤ (s.card : ℝ) * B := fun l hl hm =>
      ⟨Finset.sum_nonneg fun i hi => (hbd i (Finset.mem_insert_of_mem hi) l hl hm).1,
       (Finset.sum_le_sum fun i hi => (hbd i (Finset.mem_insert_of_mem hi) l hl hm).2).trans_eq
         (by rw [Finset.sum_const, nsmul_eq_mul])⟩
    rw [geomRealTupleExpect_add_of_bd m (max B ((s.card : ℝ) * B)) (le_max_of_le_left hB)
      (F a) (fun l => ∑ i ∈ s, F i l)
      (fun l hl hm => ⟨(ha_bd l hl hm).1, (ha_bd l hl hm).2.trans (le_max_left _ _)⟩)
      (fun l hl hm => ⟨(hs_bd l hl hm).1, (hs_bd l hl hm).2.trans (le_max_right _ _)⟩),
      Finset.sum_insert ha, ih (fun i hi => hbd i (Finset.mem_insert_of_mem hi))]

theorem geomRealTupleExpect_mono_of_bd (m : ℕ) (B : ℝ) (hB : 0 ≤ B) (G₁ G₂ : List ℕ → ℝ)
    (h1 : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → 0 ≤ G₁ l ∧ G₁ l ≤ B)
    (h2 : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → 0 ≤ G₂ l ∧ G₂ l ≤ B)
    (hle : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → G₁ l ≤ G₂ l) :
    geomRealTupleExpect m G₁ ≤ geomRealTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => exact hle [] rfl fun _ hm => by simp at hm
  | succ m ih =>
    simp only [geomRealTupleExpect, geomRealExpect]
    have hs : ∀ G : List ℕ → ℝ, (∀ l, l.length = m + 1 → (∀ c ∈ l, 1 ≤ c) → 0 ≤ G l ∧ G l ≤ B) →
        Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => G ((k + 1) :: l))) :=
      fun G hG => t22ZMod_summable_geomReal_bd
        (g := fun a => geomRealTupleExpect m (fun l => G (a :: l))) B fun a ha => by
        rw [abs_of_nonneg (geomRealTupleExpect_nonneg fun l hl hm => (hG _ (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h <;> [exact ha; exact hm x h]).1)]
        exact geomRealTupleExpect_le_const m B hB _ fun l hl hm => hG _ (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h <;> [exact ha; exact hm x h]
    exact (hs G₁ h1).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (ih _ _
      (fun l hl hm => h1 _ (by simp [hl]) fun x hx => by rcases List.mem_cons.mp hx with rfl | h <;> [omega; exact hm x h])
      (fun l hl hm => h2 _ (by simp [hl]) fun x hx => by rcases List.mem_cons.mp hx with rfl | h <;> [omega; exact hm x h])
      (fun l hl hm => hle _ (by simp [hl]) fun x hx => by rcases List.mem_cons.mp hx with rfl | h <;> [omega; exact hm x h]))
      (by positivity)) (hs G₂ h2)


end
end CollatzAnalytic

/- APAF Bioinformatics | SyracuseGeomExpectation.lean | Approved | 2026-12-07 -/
