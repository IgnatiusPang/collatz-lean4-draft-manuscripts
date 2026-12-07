/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import PostTaoBridge.TwistedComplexZModFourier
import PostTaoBridge.TwistedSyracuseCharacteristic

/-!
# Campaign 16 Phase 2B (Part 1A): Real `Geom(1/2)^m` Expectations & Rational Chernoff Tails

Provides real `Geom(1/2)^m` tuple expectations (`geomRealExpect`, `geomRealTupleExpect`),
bridges to complex `geomTupleExpect` (`norm_geomTupleExpect_le_real`, `geomTupleExpect_ofReal`),
proves rational MGF Chernoff bounds (`prefixBad_union`, `lower_chernoff_pow`,
`upper_chernoff_eleven_fifths`), and proves `exp_mul_poly_le_const`.
-/

namespace PostTaoBridge.TwistedSection6StepDecay

open scoped BigOperators Classical
open PostTaoBridge.TwistedPrefixGoodInjectivity

noncomputable section

/-- Non-vanishing `NeZero (3 ^ k)` instance for `ZMod (3 ^ k)` character sums. -/
instance neZero_three_pow (k : ℕ) : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩

/-- Unit-modulus helper for real halving-sum twists `exp(i * θ * n)`. -/
theorem norm_exp_twist (θ : ℝ) (n : ℕ) :
    ‖Complex.exp (((θ * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (θ * (n : ℝ))

/-- Membership upper bound `a ∈ l → a ≤ l.sum` on `List ℕ`. -/
theorem nat_le_list_sum {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := ih hm; omega

/-- Single-step `Geom(1/2)` real expectation `∑_{a ≥ 1} 2^(-a) * g(a)`. -/
def geomRealExpect (g : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * g (k + 1)

/-- Iterated `Geom(1/2)^m` real expectation over `m`-tuples `List ℕ`. -/
def geomRealTupleExpect : ℕ → (List ℕ → ℝ) → ℝ
  | 0, G => G []
  | m + 1, G => geomRealExpect (fun a => geomRealTupleExpect m (fun l => G (a :: l)))

theorem geomRealExpect_const_one : geomRealExpect (fun _ => 1) = 1 := by
  unfold geomRealExpect
  have h : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (1 : ℝ)) =
      fun k => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by funext k; rw [pow_succ']; ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

theorem geomRealTupleExpect_const_one (m : ℕ) : geomRealTupleExpect m (fun _ => 1) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [geomRealTupleExpect, ih, geomRealExpect_const_one]

theorem geomRealExpect_mul_left (c : ℝ) (g : ℕ → ℝ) :
    geomRealExpect (fun a => c * g a) = c * geomRealExpect g := by
  unfold geomRealExpect
  have h : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (c * g (k + 1))) =
      fun k => c * ((1 / 2 : ℝ) ^ (k + 1) * g (k + 1)) := by funext k; ring
  rw [h, tsum_mul_left]

theorem geomRealTupleExpect_mul_left (m : ℕ) (c : ℝ) (G : List ℕ → ℝ) :
    geomRealTupleExpect m (fun l => c * G l) = c * geomRealTupleExpect m G := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih => simp only [geomRealTupleExpect]; simp_rw [ih]; exact geomRealExpect_mul_left c _

theorem summable_geomRealExpect_of_bounded {g : ℕ → ℝ} (B : ℝ) (hg : ∀ a, 1 ≤ a → |g a| ≤ B) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * g (k + 1)) := by
  have hgeom : Summable (fun k : ℕ => (B / 2) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (B / 2)
  refine Summable.of_norm_bounded_eventually_nat hgeom (Filter.Eventually.of_forall fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_succ']
  have := mul_le_mul_of_nonneg_left (hg (k + 1) (by omega))
    (by positivity : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k)
  linarith

theorem geomRealTupleExpect_nonneg {m : ℕ} {G : List ℕ → ℝ}
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l) :
    0 ≤ geomRealTupleExpect m G := by
  induction m generalizing G with
  | zero => exact hG [] rfl fun _ ha => by simp at ha
  | succ m ih =>
    simp only [geomRealTupleExpect, geomRealExpect]
    refine tsum_nonneg fun k => mul_nonneg (by positivity) ?_
    exact ih fun l hl hp => hG ((k + 1) :: l) (by simp [hl]) fun a ha => by
      rcases List.mem_cons.mp ha with rfl | hm <;> [omega; exact hp a hm]

theorem geomRealTupleExpect_le_const (m : ℕ) (C : ℝ) (hC : 0 ≤ C) (G : List ℕ → ℝ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l ∧ G l ≤ C) :
    geomRealTupleExpect m G ≤ C := by
  induction m generalizing G with
  | zero => exact (hG [] rfl fun _ ha => by simp at ha).2
  | succ m ih =>
    simp only [geomRealTupleExpect, geomRealExpect]
    have hstep : ∀ k : ℕ, 0 ≤ geomRealTupleExpect m (fun l => G ((k + 1) :: l)) ∧
        geomRealTupleExpect m (fun l => G ((k + 1) :: l)) ≤ C := fun k =>
      ⟨geomRealTupleExpect_nonneg fun l hl hp =>
        (hG ((k + 1) :: l) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact hp x hm]).1,
       ih _ fun l hl hp => hG ((k + 1) :: l) (by simp [hl]) fun x hx => by
         rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact hp x hm]⟩
    have hs1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) *
        geomRealTupleExpect m (fun l => G ((k + 1) :: l))) :=
      summable_geomRealExpect_of_bounded
        (g := fun a => geomRealTupleExpect m (fun l => G (a :: l))) C fun a ha => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
        rw [abs_of_nonneg (hstep k).1]; exact (hstep k).2
    have hs2 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * C) :=
      summable_geomRealExpect_of_bounded C fun _ _ => le_of_eq (abs_of_nonneg hC)
    have hts := hs1.tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left (hstep k).2 (by positivity)) hs2
    have hrhs : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * C) = C := by
      have h1 := geomRealExpect_mul_left C (fun _ => 1)
      rw [geomRealExpect_const_one] at h1
      simpa only [geomRealExpect, mul_one] using h1
    exact hts.trans_eq hrhs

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
      fun G hG => summable_geomRealExpect_of_bounded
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
      fun G hG => summable_geomRealExpect_of_bounded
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
      summable_geomRealExpect_of_bounded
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

private lemma twGeom_list_map_pow_prod (t : ℝ) (l : List ℕ) :
    (l.map fun a => t ^ a).prod = t ^ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, pow_add]

private lemma twGeom_geomRealExpect_pow_ratio {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * t ^ (k + 1)) ∧
      geomRealExpect (fun a => t ^ a) = t / (2 - t) := by
  have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * t ^ (k + 1)) =
      fun k => (t / 2) * (t / 2) ^ k := funext fun k => by rw [pow_succ']; ring
  refine ⟨by rw [hrew]; exact (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _, ?_⟩
  unfold geomRealExpect
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
  field_simp [show (2 - t : ℝ) ≠ 0 by linarith]

theorem geomRealTupleExpect_indicator_le_prod {m : ℕ} {P : List ℕ → Prop} [DecidablePred P]
    {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf_nn : ∀ a, 0 ≤ f a)
    (hf_sum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * f (k + 1)))
    (hmaj : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → P l → 1 ≤ C * (l.map f).prod) :
    geomRealTupleExpect m (fun l => if P l then 1 else 0) ≤ C * (geomRealExpect f) ^ m := by
  induction m generalizing P C with
  | zero =>
    by_cases h0 : P []
    · simpa [geomRealTupleExpect, h0] using hmaj [] rfl (fun _ ha => by simp at ha) h0
    · simp [geomRealTupleExpect, h0, hC]
  | succ m ih =>
    let g : ℕ → ℝ := fun a => geomRealTupleExpect m (fun l => if P (a :: l) then 1 else 0)
    change (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * g (k + 1)) ≤ C * (geomRealExpect f) ^ (m + 1)
    have hpoint : ∀ a, 1 ≤ a → g a ≤ (C * (geomRealExpect f) ^ m) * f a := fun a ha => by
      have hsub := ih (hC := mul_nonneg hC (hf_nn a)) (P := fun l => P (a :: l)) fun l hl hp hPa => by
        have h1 := hmaj (a :: l) (by simp [hl])
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact ha; exact hp x hm]) hPa
        simp only [List.map_cons, List.prod_cons] at h1; linarith
      dsimp [g]; linarith
    have hs1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * g (k + 1)) :=
      summable_geomRealExpect_of_bounded 1 fun a _ => by
        rw [abs_of_nonneg (geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)]
        exact geomRealTupleExpect_le_const m 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num
    have hs2 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * ((C * (geomRealExpect f) ^ m) * f (k + 1))) := by
      have : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * ((C * (geomRealExpect f) ^ m) * f (k + 1))) =
          fun k => (C * (geomRealExpect f) ^ m) * ((1 / 2 : ℝ) ^ (k + 1) * f (k + 1)) :=
        funext fun _ => by ring
      rw [this]; exact hf_sum.mul_left _
    have hts := hs1.tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left (hpoint (k + 1) (by omega)) (by positivity)) hs2
    refine hts.trans_eq ?_
    have hmul : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * ((C * (geomRealExpect f) ^ m) * f (k + 1))) =
        (C * (geomRealExpect f) ^ m) * geomRealExpect f :=
      geomRealExpect_mul_left (C * (geomRealExpect f) ^ m) f
    rw [hmul, pow_succ]; ring

theorem geomRealTupleExpect_tilted_lower_chernoff (k D₀ : ℕ) :
    geomRealTupleExpect k (fun l => if 4 * l.sum + 4 * D₀ < 7 * k then (1 : ℝ) else 0) ≤
      (3 / 4 : ℝ) ^ D₀ := by
  by_cases h4D : 7 * k ≤ 4 * D₀
  · have hz : geomRealTupleExpect k (fun l => if 4 * l.sum + 4 * D₀ < 7 * k then (1 : ℝ) else 0) = 0 := by
      refine (geomRealTupleExpect_congr_len k _ (fun _ => 0) fun l _ _ => ?_).trans ?_
      · simp [show ¬ 4 * l.sum + 4 * D₀ < 7 * k by omega]
      · rw [show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring,
          geomRealTupleExpect_mul_left, zero_mul]
    rw [hz]; positivity
  · have hlt : 4 * D₀ < 7 * k := Nat.lt_of_not_ge h4D
    let E : ℕ := (7 * k - 4 * D₀ - 1) / 4
    obtain ⟨hsum, hval⟩ := twGeom_geomRealExpect_pow_ratio (t := 3 / 4) (by norm_num) (by norm_num)
    have hind := geomRealTupleExpect_indicator_le_prod (m := k)
      (P := fun l => 4 * l.sum + 4 * D₀ < 7 * k) (f := fun a => (3 / 4 : ℝ) ^ a)
      (C := (4 / 3 : ℝ) ^ E) (by positivity) (fun _ => by positivity) hsum fun l _ _ hP => by
      have hsum_le : l.sum ≤ E := by dsimp [E]; omega
      rw [twGeom_list_map_pow_prod]
      calc (1 : ℝ) = (4 / 3 : ℝ) ^ E * (3 / 4 : ℝ) ^ E := by rw [← mul_pow]; norm_num
        _ ≤ (4 / 3 : ℝ) ^ E * (3 / 4 : ℝ) ^ l.sum :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hsum_le)
              (by positivity)
    rw [hval, show ((3 / 4 : ℝ) / (2 - 3 / 4) : ℝ) = 3 / 5 by norm_num] at hind
    have h4pow : ((4 / 3 : ℝ) ^ E * (3 / 5 : ℝ) ^ k) ^ 4 ≤ ((3 / 4 : ℝ) ^ D₀) ^ 4 := by
      have hE_le : ((4 / 3 : ℝ) ^ E) ^ 4 ≤ (4 / 3 : ℝ) ^ (7 * k - 4 * D₀) := by
        rw [← pow_mul, mul_comm E 4]; exact pow_le_pow_right₀ (by norm_num) (by dsimp [E]; omega)
      have hsplit : (4 / 3 : ℝ) ^ (7 * k - 4 * D₀) =
          (4 / 3 : ℝ) ^ (7 * k) * (3 / 4 : ℝ) ^ (4 * D₀) := by
        calc (4 / 3 : ℝ) ^ (7 * k - 4 * D₀)
            = (4 / 3 : ℝ) ^ (7 * k - 4 * D₀) * ((4 / 3 : ℝ) ^ (4 * D₀) * (3 / 4 : ℝ) ^ (4 * D₀)) := by
              rw [← mul_pow]; norm_num
          _ = ((4 / 3 : ℝ) ^ (7 * k - 4 * D₀) * (4 / 3 : ℝ) ^ (4 * D₀)) * (3 / 4 : ℝ) ^ (4 * D₀) := by ring
          _ = (4 / 3 : ℝ) ^ (7 * k) * (3 / 4 : ℝ) ^ (4 * D₀) := by
              rw [← pow_add, Nat.sub_add_cancel hlt.le]
      have hratio : (4 / 3 : ℝ) ^ (7 * k) * (3 / 5 : ℝ) ^ (4 * k) ≤ 1 := by
        calc (4 / 3 : ℝ) ^ (7 * k) * (3 / 5 : ℝ) ^ (4 * k)
            = ((4 / 3 : ℝ) ^ 7 * (3 / 5 : ℝ) ^ 4) ^ k := by rw [pow_mul, pow_mul, mul_pow]
          _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      calc ((4 / 3 : ℝ) ^ E * (3 / 5 : ℝ) ^ k) ^ 4
          = ((4 / 3 : ℝ) ^ E) ^ 4 * (3 / 5 : ℝ) ^ (4 * k) := by
            rw [mul_pow, ← pow_mul (3 / 5 : ℝ) k 4, mul_comm k 4]
        _ ≤ (4 / 3 : ℝ) ^ (7 * k - 4 * D₀) * (3 / 5 : ℝ) ^ (4 * k) :=
            mul_le_mul_of_nonneg_right hE_le (by positivity)
        _ = ((4 / 3 : ℝ) ^ (7 * k) * (3 / 5 : ℝ) ^ (4 * k)) * (3 / 4 : ℝ) ^ (4 * D₀) := by
            rw [hsplit]; ring
        _ ≤ 1 * (3 / 4 : ℝ) ^ (4 * D₀) := mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = ((3 / 4 : ℝ) ^ D₀) ^ 4 := by rw [one_mul, ← pow_mul, mul_comm D₀ 4]
    exact hind.trans ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp h4pow)

theorem geomRealTupleExpect_prefixBad_union (m D₀ : ℕ) :
    geomRealTupleExpect m (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) ≤
      (m : ℝ) * (3 / 4 : ℝ) ^ D₀ := by
  have himp : ∀ l : List ℕ, l.length = m → (∀ c ∈ l, 1 ≤ c) →
      (if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) ≤
        ∑ r ∈ Finset.range m, if 4 * (l.take (r + 1)).sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0 := by
    intro l hlen _
    by_cases hp : PrefixGood D₀ l
    · simp only [hp, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · simp only [hp, not_false_eq_true, ↓reduceIte]
      dsimp [PrefixGood] at hp; push Not at hp
      obtain ⟨r, hr, hbad⟩ := hp
      have hrm : r ∈ Finset.range m := Finset.mem_range.mpr (by rw [← hlen]; exact hr)
      simpa [hbad] using Finset.single_le_sum (s := Finset.range m)
        (f := fun i => if 4 * (l.take (i + 1)).sum + 4 * D₀ < 7 * (i + 1) then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hrm
  have hmono := geomRealTupleExpect_mono_of_bd m (max 1 (m : ℝ)) (by positivity) _ _
    (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
    (fun _ _ _ => ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num,
      (Finset.sum_le_sum fun _ _ => (by split_ifs <;> norm_num : _ ≤ (1 : ℝ))).trans
        (by simp)⟩) himp
  rw [geomRealTupleExpect_finset_sum_of_bd (Finset.range m) m 1 (by norm_num)
    (fun r l => if 4 * (l.take (r + 1)).sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0)
    (fun _ _ _ _ _ => by split_ifs <;> norm_num)] at hmono
  have hterm : ∀ r ∈ Finset.range m,
      geomRealTupleExpect m
        (fun l => if 4 * (l.take (r + 1)).sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0) ≤
      (3 / 4 : ℝ) ^ D₀ := by
    intro r hr
    have hm : m = (r + 1) + (m - (r + 1)) := by have := Finset.mem_range.mp hr; omega
    rw [hm, geomRealTupleExpect_append_split (r + 1) (m - (r + 1))
      (fun l₁ _ => if 4 * l₁.sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0)]
    have hconst1 : (fun l₁ : List ℕ => geomRealTupleExpect (m - (r + 1))
        (fun _ => if 4 * l₁.sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0)) =
        fun l₁ => if 4 * l₁.sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0 := funext fun l₁ => by
      rw [show (fun _ : List ℕ => if 4 * l₁.sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0) =
          fun _ => (if 4 * l₁.sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0) * 1 by funext _; ring,
        geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]
    simp_rw [hconst1]
    exact geomRealTupleExpect_tilted_lower_chernoff (r + 1) D₀
  exact (hmono.trans (Finset.sum_le_sum hterm)).trans_eq (by simp)

theorem geomRealTupleExpect_lower_chernoff_pow (m : ℕ) :
    geomRealTupleExpect m (fun l => if 4 * l.sum ≤ 7 * m then (1 : ℝ) else 0) ≤
      (78125 / 82944 : ℝ) ^ (m / 4) := by
  obtain ⟨hsum, hval⟩ := twGeom_geomRealExpect_pow_ratio (t := 4 / 5) (by norm_num) (by norm_num)
  have hind := geomRealTupleExpect_indicator_le_prod (m := m)
    (P := fun l => 4 * l.sum ≤ 7 * m) (f := fun a => (4 / 5 : ℝ) ^ a)
    (C := (5 / 4 : ℝ) ^ ((7 * m) / 4)) (by positivity) (fun _ => by positivity) hsum fun l _ _ hle => by
    rw [twGeom_list_map_pow_prod]
    calc (1 : ℝ) = (5 / 4 : ℝ) ^ ((7 * m) / 4) * (4 / 5 : ℝ) ^ ((7 * m) / 4) := by rw [← mul_pow]; norm_num
      _ ≤ (5 / 4 : ℝ) ^ ((7 * m) / 4) * (4 / 5 : ℝ) ^ l.sum :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
  rw [hval, show ((4 / 5 : ℝ) / (2 - 4 / 5) : ℝ) = 2 / 3 by norm_num] at hind
  refine hind.trans ?_
  set q : ℕ := m / 4; set r : ℕ := m % 4
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rw [show (7 * m) / 4 = 7 * q + (7 * r) / 4 by omega, show m = 4 * q + r by omega, pow_add, pow_add]
  have hq : (5 / 4 : ℝ) ^ (7 * q) * (2 / 3 : ℝ) ^ (4 * q) = (78125 / 82944 : ℝ) ^ q := by
    rw [pow_mul, pow_mul, ← mul_pow]; norm_num
  have hrem_le : (5 / 4 : ℝ) ^ (7 * r / 4) * (2 / 3 : ℝ) ^ r ≤ 1 := by
    rcases hr with h | h | h | h <;> simp [h] <;> norm_num
  calc ((5 / 4 : ℝ) ^ (7 * q) * (5 / 4 : ℝ) ^ (7 * r / 4)) * ((2 / 3 : ℝ) ^ (4 * q) * (2 / 3 : ℝ) ^ r)
      = (78125 / 82944 : ℝ) ^ q * ((5 / 4 : ℝ) ^ (7 * r / 4) * (2 / 3 : ℝ) ^ r) := by rw [← hq]; ring
    _ ≤ (78125 / 82944 : ℝ) ^ q * 1 := mul_le_mul_of_nonneg_left hrem_le (by positivity)
    _ = (78125 / 82944 : ℝ) ^ q := mul_one _

theorem geomRealTupleExpect_upper_chernoff_eleven_fifths (m : ℕ) :
    geomRealTupleExpect m (fun l => if 11 * m ≤ 5 * l.sum then (1 : ℝ) else 0) ≤
      (9 / 10 : ℝ) ^ ((11 * m + 4) / 5) * (5 / 4 : ℝ) ^ m := by
  obtain ⟨hsum, hval⟩ := twGeom_geomRealExpect_pow_ratio (t := 10 / 9) (by norm_num) (by norm_num)
  have hind := geomRealTupleExpect_indicator_le_prod (m := m)
    (P := fun l => 11 * m ≤ 5 * l.sum) (f := fun a => (10 / 9 : ℝ) ^ a)
    (C := (9 / 10 : ℝ) ^ ((11 * m + 4) / 5)) (by positivity) (fun _ => by positivity) hsum
    fun l _ _ hle => by
      rw [twGeom_list_map_pow_prod]
      calc (1 : ℝ) = (9 / 10 : ℝ) ^ ((11 * m + 4) / 5) * (10 / 9 : ℝ) ^ ((11 * m + 4) / 5) := by
            rw [← mul_pow]; norm_num
        _ ≤ (9 / 10 : ℝ) ^ ((11 * m + 4) / 5) * (10 / 9 : ℝ) ^ l.sum :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  rw [hval, show ((10 / 9 : ℝ) / (2 - 10 / 9) : ℝ) = 5 / 4 by norm_num] at hind
  exact hind

theorem exp_mul_poly_le_const {r : ℝ} (_hr0 : 0 < r) (hr1 : r < 1) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ K * r ^ n ≤ C := by
  have hbern : ∀ (y : ℝ), 0 ≤ y → y ≤ 1 → ∀ m : ℕ, 1 - (m : ℝ) * y ≤ (1 - y) ^ m := by
    intro y hy0 hy1 m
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

end
end PostTaoBridge.TwistedSection6StepDecay

/- APAF Bioinformatics | TwistedRealGeomChernoff.lean | Approved | 2026-12-07 -/
