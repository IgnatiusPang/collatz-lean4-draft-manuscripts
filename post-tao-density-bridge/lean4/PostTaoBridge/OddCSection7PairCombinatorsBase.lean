/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exponential
import PostTaoBridge.OddCSection7PairExpectationBase
import PostTaoBridge.OddCSection7WhiteContractionCore

/-!
# Odd-`c` Section 7 Pair Combinators & Pascal MGF Base (`PT #287` Base)

Foundational real pair-sum expectation combinators, prefix stopping-time bound, Pascal MGF
(`t^2 / (2 - t)^2` for `0 < t < 2`), Markov exponential bound, and jump tails supporting
`OddCSection7PairCombinatorsCore` (`PT #287`).

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSection7PairCombinatorsBase

open scoped BigOperators
open PostTaoBridge.OddCSection7PairExpectationBase

noncomputable section
open Classical

/-! ## 1. Pascal Weights & Pair-Tuple Expectation Combinators -/

/-- Pascal pair-sum probability mass function `ℙ(a₁ + a₂ = b)` for i.i.d. `Geom(1/2)` steps. -/
def pascalW (b : ℕ) : ℝ :=
  if 2 ≤ b then ((b - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ b else 0

theorem pascalW_nonneg (b : ℕ) : 0 ≤ pascalW b := by
  unfold pascalW
  split_ifs <;> positivity

/-- Exact closed-form `HasSum` for `∑_{s ≥ 0} (s + 1) * r^s = (1 - r)⁻²` (`0 ≤ r < 1`). -/
theorem hasSum_coe_add_one_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun s : ℕ => ((s + 1 : ℕ) : ℝ) * r ^ s) ((1 - r) ^ 2)⁻¹ := by
  have hsum_range : ∀ N : ℕ,
      (1 - r) ^ 2 * (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k) =
        1 - ((N + 1 : ℕ) : ℝ) * r ^ N + (N : ℝ) * r ^ (N + 1) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; rw [pow_succ r N, pow_succ r (N + 1)]; ring
  have hpow0 : Filter.Tendsto (fun N : ℕ => r ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hnpow0 : Filter.Tendsto (fun N : ℕ => (N : ℝ) * r ^ N) Filter.atTop (nhds 0) := by
    by_cases hrz : r = 0
    · subst hrz
      exact tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN => by
        simp [zero_pow (by omega : N ≠ 0)]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
      set s : ℝ := (r + 1) / 2
      have hrs : r < s := by dsimp [s]; linarith
      set δ : ℝ := s / r - 1
      have hδ_pos : 0 < δ := by
        have : 1 < s / r := (one_lt_div hr_pos).mpr hrs; linarith
      have hber : ∀ N : ℕ, 1 + (N : ℝ) * δ ≤ (1 + δ) ^ N := by
        intro N; induction N with
        | zero => simp
        | succ N ih =>
          have hsq : 0 ≤ (N : ℝ) * δ * δ := by positivity
          calc 1 + ((N + 1 : ℕ) : ℝ) * δ ≤ (1 + (N : ℝ) * δ) * (1 + δ) := by
                push_cast; linarith
            _ ≤ (1 + δ) ^ N * (1 + δ) := mul_le_mul_of_nonneg_right ih (by linarith)
            _ = (1 + δ) ^ (N + 1) := (pow_succ (1 + δ) N).symm
      have hten : Filter.Tendsto (fun N : ℕ => s ^ N / δ) Filter.atTop (nhds 0) := by
        simpa [zero_div] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by dsimp [s]; linarith)
            (by dsimp [s]; linarith)).div_const δ
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hten
        (fun N => by positivity) (fun N => ?_)
      have h1 : (N : ℝ) * δ ≤ (s / r) ^ N := by
        have hb := hber N; rw [show 1 + δ = s / r by dsimp [δ]; ring] at hb; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 N)
      rw [div_pow, div_mul_cancel₀ _ (pow_pos hr_pos N).ne'] at h2
      exact (le_div_iff₀ hδ_pos).mpr (by linarith)
  have h1r_ne : (1 - r) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).mpr ?_
  have hrhs_tend : Filter.Tendsto
      (fun N : ℕ => (1 - ((N + 1 : ℕ) : ℝ) * r ^ N + (N : ℝ) * r ^ (N + 1)) / (1 - r) ^ 2)
      Filter.atTop (nhds (((1 - r) ^ 2)⁻¹)) := by
    have ht_a : Filter.Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * r ^ N) Filter.atTop (nhds 0) := by
      have : (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * r ^ N) = fun N : ℕ => (N : ℝ) * r ^ N + r ^ N := by
        ext N; push_cast; ring
      rw [this]; simpa using hnpow0.add hpow0
    have ht_b : Filter.Tendsto (fun N : ℕ => (N : ℝ) * r ^ (N + 1)) Filter.atTop (nhds 0) := by
      have : (fun N : ℕ => (N : ℝ) * r ^ (N + 1)) = fun N : ℕ => r * ((N : ℝ) * r ^ N) := by
        ext N; rw [pow_succ]; ring
      rw [this]; simpa using hnpow0.const_mul r
    have hnum := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_a).add ht_b
    simpa [one_div] using hnum.div_const ((1 - r) ^ 2)
  have heq : (fun N : ℕ => ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k) =
      fun N => (1 - ((N + 1 : ℕ) : ℝ) * r ^ N + (N : ℝ) * r ^ (N + 1)) / (1 - r) ^ 2 := by
    ext N; rw [← hsum_range N]; field_simp [h1r_ne]
  rw [heq]; exact hrhs_tend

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

theorem hasSum_pascalW : HasSum pascalW 1 := by
  rw [← hasSum_nat_add_iff' 2]
  have h01 : ∑ i ∈ Finset.range 2, pascalW i = 0 := by
    simp [Finset.sum_range_succ, pascalW]
  rw [h01, sub_zero]
  have hfn : (fun s : ℕ => pascalW (s + 2)) =
      fun s => ((s + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s + 2) := by
    ext s
    unfold pascalW
    rw [ite_eq_left (by omega)]
    have hsub : s + 2 - 1 = s + 1 := by omega
    rw [hsub]
  rw [hfn]
  exact hasSum_pascalW_split_geom

theorem geomPairExpect_eq_pascal_tsum (g : ℕ → ℝ) :
    geomPairExpect g = ∑' b : ℕ, pascalW b * g b := by
  have hbij : (∑' s : ℕ, pascalW (s + 2) * g (s + 2)) = ∑' b : ℕ, pascalW b * g b := by
    refine Function.Injective.tsum_eq (f := fun b : ℕ => pascalW b * g b)
      (g := fun s : ℕ => s + 2) (fun _ _ h => Nat.add_right_cancel h) ?_
    intro b hb
    have hge2 : 2 ≤ b := by
      by_contra hlt
      apply hb
      have : pascalW b = 0 := by unfold pascalW; rw [ite_eq_right hlt]
      simp [this]
    exact ⟨b - 2, Nat.sub_add_cancel hge2⟩
  unfold geomPairExpect
  rw [← hbij]
  congr 1; ext s
  unfold pascalW
  rw [ite_eq_left (by omega)]
  have hsub : s + 2 - 1 = s + 1 := by omega
  rw [hsub]; push_cast; rfl

theorem geomPairExpect_mono_of_bd (C : ℝ) {f g : ℕ → ℝ}
    (hf0 : ∀ c, 2 ≤ c → 0 ≤ f c) (hfg : ∀ c, 2 ≤ c → f c ≤ g c)
    (hgC : ∀ c, 2 ≤ c → g c ≤ C) :
    geomPairExpect f ≤ geomPairExpect g := by
  have hsf : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * f (s + 2)) :=
    Summable.of_nonneg_of_le
      (fun s => mul_nonneg (by positivity) (hf0 (s + 2) (by omega)))
      (fun s => mul_le_mul_of_nonneg_left ((hfg (s + 2) (by omega)).trans (hgC (s + 2) (by omega)))
        (by positivity))
      (summable_diag_pair_weights C)
  have hsg : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)) :=
    Summable.of_nonneg_of_le
      (fun s => mul_nonneg (by positivity) ((hf0 (s + 2) (by omega)).trans (hfg (s + 2) (by omega))))
      (fun s => mul_le_mul_of_nonneg_left (hgC (s + 2) (by omega)) (by positivity))
      (summable_diag_pair_weights C)
  unfold geomPairExpect
  exact hsf.tsum_le_tsum
    (fun s => mul_le_mul_of_nonneg_left (hfg (s + 2) (by omega)) (by positivity)) hsg

theorem geomPairExpect_add_of_bd (C : ℝ) {f g : ℕ → ℝ}
    (hf : ∀ c, 2 ≤ c → 0 ≤ f c ∧ f c ≤ C)
    (hg : ∀ c, 2 ≤ c → 0 ≤ g c ∧ g c ≤ C) :
    geomPairExpect (fun c => f c + g c) = geomPairExpect f + geomPairExpect g := by
  have hsf : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * f (s + 2)) :=
    Summable.of_nonneg_of_le
      (fun s => mul_nonneg (by positivity) (hf (s + 2) (by omega)).1)
      (fun s => mul_le_mul_of_nonneg_left (hf (s + 2) (by omega)).2 (by positivity))
      (summable_diag_pair_weights C)
  have hsg : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)) :=
    Summable.of_nonneg_of_le
      (fun s => mul_nonneg (by positivity) (hg (s + 2) (by omega)).1)
      (fun s => mul_le_mul_of_nonneg_left (hg (s + 2) (by omega)).2 (by positivity))
      (summable_diag_pair_weights C)
  unfold geomPairExpect
  have hfn : (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (f (s + 2) + g (s + 2))) =
      fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * f (s + 2) +
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2) := by
    ext s; ring
  rw [hfn, hsf.tsum_add hsg]

theorem geomPairExpect_const_val (C : ℝ) : geomPairExpect (fun _ => C) = C := by
  have h := geomPairExpect_mul_left C (fun _ => 1)
  rw [geomPairExpect_const_one, mul_one] at h
  exact h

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
    exact geomPairExpect_const_val C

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
      have h0 := h1 (List.replicate (m + 1) 2) List.length_replicate
        (fun x hx => by rw [(List.mem_replicate.mp hx).2])
      linarith [h0.1, h0.2]
    simp only [geomPairTupleExpect]
    have heq_s : geomPairExpect (fun c => geomPairTupleExpect m (fun cs => G₁ (c :: cs) + G₂ (c :: cs))) =
        geomPairExpect (fun c => geomPairTupleExpect m (fun cs => G₁ (c :: cs)) +
          geomPairTupleExpect m (fun cs => G₂ (c :: cs))) := by
      unfold geomPairExpect
      congr 1; funext s; congr 1
      exact ih _ _
        (fun cs hl h2c => h1 ((s + 2) :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2c x hm])
        (fun cs hl h2c => h2 ((s + 2) :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2c x hm])
    rw [heq_s]
    refine geomPairExpect_add_of_bd C
      (fun c hc => ⟨geomPairTupleExpect_nonneg fun cs hl h2c =>
          (h1 (c :: cs) (by simp [hl]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]).1,
        geomPairTupleExpect_le_const m C hC0 _ fun cs hl h2c =>
          h1 (c :: cs) (by simp [hl]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]⟩)
      (fun c hc => ⟨geomPairTupleExpect_nonneg fun cs hl h2c =>
          (h2 (c :: cs) (by simp [hl]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]).1,
        geomPairTupleExpect_le_const m C hC0 _ fun cs hl h2c =>
          h2 (c :: cs) (by simp [hl]) fun x hx => by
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

theorem geomPairTupleExpect_finset_sum_le {α : Type*} (S : Finset α) (m : ℕ)
    (F : α → List ℕ → ℝ) (hF0 : ∀ a cs, 0 ≤ F a cs) (hF1 : ∀ a cs, F a cs ≤ 1) :
    geomPairTupleExpect m (fun cs => ∑ a ∈ S, F a cs) ≤
      ∑ a ∈ S, geomPairTupleExpect m (F a) := by
  induction S using Finset.induction_on with
  | empty => simp [geomPairTupleExpect_const]
  | @insert a s has ih =>
    have hsum_bd : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) →
        0 ≤ (∑ b ∈ s, F b cs) ∧ (∑ b ∈ s, F b cs) ≤ (s.card + 1 : ℝ) := fun cs _ _ =>
      ⟨Finset.sum_nonneg fun b _ => hF0 b cs,
        le_trans (Finset.sum_le_card_nsmul _ _ 1 fun b _ => hF1 b cs)
          (by simp only [nsmul_eq_mul, mul_one]; linarith)⟩
    have ha_bd : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) →
        0 ≤ F a cs ∧ F a cs ≤ (s.card + 1 : ℝ) := fun cs _ _ =>
      ⟨hF0 a cs, le_trans (hF1 a cs) (by linarith [Nat.cast_nonneg (α := ℝ) s.card])⟩
    have hadd := geomPairTupleExpect_add_of_bd m (s.card + 1 : ℝ) (F a) (fun cs => ∑ b ∈ s, F b cs)
      ha_bd hsum_bd
    have hcon : geomPairTupleExpect m (fun cs => ∑ x ∈ insert a s, F x cs) =
        geomPairTupleExpect m (fun cs => F a cs + ∑ b ∈ s, F b cs) :=
      geomPairTupleExpect_congr_len m _ _ fun cs _ _ => Finset.sum_insert has
    rw [hcon, hadd, Finset.sum_insert has]
    linarith

theorem geomPairTupleExpect_take (a m : ℕ) (ham : a ≤ m) (F : List ℕ → ℝ) :
    geomPairTupleExpect m (fun cs => F (cs.take a)) = geomPairTupleExpect a F := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ham
  induction a generalizing F with
  | zero =>
    simp only [zero_add, List.take_zero, geomPairTupleExpect]
    exact geomPairTupleExpect_const b (F [])
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [geomPairTupleExpect]
    unfold geomPairExpect
    congr 1; funext s; congr 1
    dsimp only
    have hcon : geomPairTupleExpect (a + b) (fun cs => F (((s + 2) :: cs).take (a + 1))) =
        geomPairTupleExpect (a + b) (fun cs => F ((s + 2) :: cs.take a)) :=
      geomPairTupleExpect_congr_len (a + b) _ _ fun _ _ _ => rfl
    rw [hcon]
    exact ih (fun sub => F ((s + 2) :: sub)) (Nat.le_add_right a b)

theorem geomPairTupleExpect_append_nonneg_mul (a b : ℕ) (B_F B_G M : ℝ)
    (F : List ℕ → ℝ) (G : List ℕ → List ℕ → ℝ)
    (hF : ∀ cs₁, cs₁.length = a → (∀ c ∈ cs₁, 2 ≤ c) → 0 ≤ F cs₁ ∧ F cs₁ ≤ B_F)
    (hG : ∀ cs₁ cs₂, cs₁.length = a → cs₂.length = b →
      (∀ c ∈ cs₁, 2 ≤ c) → (∀ c ∈ cs₂, 2 ≤ c) → 0 ≤ G cs₁ cs₂ ∧ G cs₁ cs₂ ≤ B_G)
    (hmul : ∀ cs₁, cs₁.length = a → (∀ c ∈ cs₁, 2 ≤ c) →
      geomPairTupleExpect b (fun cs₂ => G cs₁ cs₂) ≤ M)
    (hM0 : 0 ≤ M) :
    geomPairTupleExpect (a + b) (fun cs => F (cs.take a) * G (cs.take a) (cs.drop a)) ≤
      M * geomPairTupleExpect a F := by
  induction a generalizing F G with
  | zero =>
    simp only [zero_add, List.take_zero, List.drop_zero, geomPairTupleExpect]
    have hF0 := hF [] rfl fun _ hc => by simp at hc
    rw [geomPairTupleExpect_mul_const b (F []) (fun cs₂ => G [] cs₂)]
    calc F [] * geomPairTupleExpect b (fun cs₂ => G [] cs₂)
        ≤ F [] * M := mul_le_mul_of_nonneg_left (hmul [] rfl fun _ hc => by simp at hc) hF0.1
      _ = M * F [] := mul_comm _ _
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [geomPairTupleExpect]
    have hB_F : 0 ≤ B_F := by
      have hh := hF (List.replicate (a + 1) 2) List.length_replicate fun x hx => by simp at hx; omega
      exact le_trans hh.1 hh.2
    have hB_G : 0 ≤ B_G := by
      have hh := hG (List.replicate (a + 1) 2) (List.replicate b 2)
        List.length_replicate List.length_replicate
        (fun x hx => by simp at hx; omega) (fun x hx => by simp at hx; omega)
      exact le_trans hh.1 hh.2
    have hpt : ∀ c, 2 ≤ c →
        geomPairTupleExpect (a + b) (fun cs =>
          F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1))) ≤
        M * geomPairTupleExpect a (fun cs₁ => F (c :: cs₁)) := by
      intro c hc
      have hcon :
          geomPairTupleExpect (a + b) (fun cs =>
            F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1))) =
          geomPairTupleExpect (a + b) (fun cs => F (c :: cs.take a) * G (c :: cs.take a) (cs.drop a)) :=
        geomPairTupleExpect_congr_len (a + b) _ _ fun cs _ _ => by
          simp [List.take_succ_cons, List.drop_succ_cons]
      rw [hcon]
      exact ih (fun cs₁ => F (c :: cs₁)) (fun cs₁ cs₂ => G (c :: cs₁) cs₂)
        (fun cs₁ hlen h2 => hF (c :: cs₁) (by simp [hlen])
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]))
        (fun cs₁ cs₂ h1 h2 hc1 hc2 => hG (c :: cs₁) cs₂ (by simp [h1]) h2
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact hc1 x hm]) hc2)
        (fun cs₁ hlen h2 => hmul (c :: cs₁) (by simp [hlen])
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]))
    let B : ℝ := max (B_F * B_G) (M * B_F)
    have hmono :
        geomPairExpect (fun c => geomPairTupleExpect (a + b) (fun cs =>
          F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1)))) ≤
        geomPairExpect (fun c => M * geomPairTupleExpect a (fun cs₁ => F (c :: cs₁))) := by
      refine geomPairExpect_mono_of_bd B
        (fun c hc => geomPairTupleExpect_nonneg fun cs hlen h2 => ?_)
        hpt (fun c hc => ?_)
      · have htlen : ((c :: cs).take (a + 1)).length = a + 1 := by simp; omega
        have hdlen : ((c :: cs).drop (a + 1)).length = b := by simp; omega
        have hc2 : ∀ x ∈ c :: cs, 2 ≤ x := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]
        exact mul_nonneg (hF ((c :: cs).take (a + 1)) htlen fun x hx => hc2 x (List.mem_of_mem_take hx)).1
          (hG ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1)) htlen hdlen
            (fun x hx => hc2 x (List.mem_of_mem_take hx))
            (fun x hx => hc2 x (List.mem_of_mem_drop hx))).1
      · have h1 : geomPairTupleExpect a (fun cs₁ => F (c :: cs₁)) ≤ B_F :=
          geomPairTupleExpect_le_const a B_F hB_F _ fun cs₁ hlen h2 =>
            hF (c :: cs₁) (by simp [hlen])
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm])
        exact le_trans (mul_le_mul_of_nonneg_left h1 hM0) (le_max_right _ _)
    exact le_trans hmono (le_of_eq (geomPairExpect_mul_left M _))

theorem geomPairTupleExpect_subslice (i t m : ℕ) (hit : i + t ≤ m) (Q : List ℕ → Prop) :
    geomPairTupleExpect m (fun cs => if Q ((cs.drop i).take t) then 1 else 0) =
      geomPairTupleExpect t (fun sub => if Q sub then 1 else 0) := by
  have hdrop : ∀ (j r : ℕ), j ≤ r → ∀ (R : List ℕ → Prop),
      geomPairTupleExpect r (fun cs => if R (cs.drop j) then 1 else 0) =
        geomPairTupleExpect (r - j) (fun sub => if R sub then 1 else 0) := by
    intro j r hjr R
    induction j generalizing r R with
    | zero => simp
    | succ j ih =>
      cases r with
      | zero => omega
      | succ r =>
        simp only [geomPairTupleExpect]
        have hcon : (fun c => geomPairTupleExpect r (fun cs => if R ((c :: cs).drop (j + 1)) then (1 : ℝ) else 0)) =
            fun _ => geomPairTupleExpect (r - j) (fun sub => if R sub then (1 : ℝ) else 0) := by
          funext c
          have hcon1 : geomPairTupleExpect r (fun cs => if R ((c :: cs).drop (j + 1)) then (1 : ℝ) else 0) =
              geomPairTupleExpect r (fun cs => if R (cs.drop j) then (1 : ℝ) else 0) :=
            geomPairTupleExpect_congr_len r _ _ fun _ _ _ => rfl
          rw [hcon1]
          exact ih r (by omega) R
        rw [hcon, geomPairExpect_const_val]
        simp [Nat.succ_sub_succ]
  rw [hdrop i m (by omega) (fun sub => Q (sub.take t))]
  exact geomPairTupleExpect_take t (m - i) (by omega) (fun sub => if Q sub then 1 else 0)

/-! ## 2. Prefix Stopping-Time Bound, Pascal MGF, & Jump Tails -/

theorem geomPairTupleExpect_prefix_stopping_le (m : ℕ) (stop : List ℕ → Bool)
    (P : List ℕ → Prop)
    (p : ℝ) (hp0 : 0 ≤ p)
    (hp : ∀ pref, pref.length ≤ m → (∀ c ∈ pref, 2 ≤ c) → stop pref = true →
      geomPairTupleExpect (m - pref.length) (fun rem => if P (pref ++ rem) then 1 else 0) ≤ p) :
    geomPairTupleExpect m (fun cs => if P cs ∧ ∃ j ≤ m, stop (cs.take j) = true then 1 else 0) ≤ p := by
  induction m generalizing stop P with
  | zero =>
    by_cases h0 : stop [] = true
    · have hbase := hp [] le_rfl (fun _ hc => by simp at hc) h0
      simp only [List.nil_append] at hbase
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
        have hp' : ∀ pref, pref.length ≤ m → (∀ x ∈ pref, 2 ≤ x) → stop' pref = true →
            geomPairTupleExpect (m - pref.length) (fun rem => if P' (pref ++ rem) then 1 else 0) ≤ p := by
          intro pref hlen h2pref hst
          have hbig := hp (c :: pref) (by simp [hlen])
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2pref x hm]) hst
          simpa [P', List.length_cons, Nat.succ_sub_succ] using hbig
        have hih := ih stop' P' hp'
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
          geomPairExpect (fun _ => p) :=
        geomPairExpect_mono_of_bd (max 1 p)
          (fun _ _ => geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
          hpt (fun _ _ => le_max_right 1 p)
      exact le_trans hmono (le_of_eq (geomPairExpect_const_val p))

/-- Pascal MGF: `∑_{s ≥ 0} (s + 1) * 2^(-(s + 2)) * t^(s + 2) = t^2 / (2 - t)^2` for `0 < t < 2`. -/
theorem pascal_mgf_split_eq (t : ℝ) (ht0 : 0 < t) (ht2 : t < 2) :
    HasSum (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * t ^ (s + 2))
      (t ^ 2 / (2 - t) ^ 2) := by
  have hr : 0 ≤ t / 2 := div_nonneg ht0.le (by norm_num)
  have hr1 : t / 2 < 1 := (div_lt_one (by norm_num)).mpr ht2
  have hbase := (hasSum_coe_add_one_mul_pow hr hr1).mul_left ((t / 2) ^ 2)
  have hfn : (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * t ^ (s + 2)) =
      fun s => (t / 2) ^ 2 * (((s + 1 : ℕ) : ℝ) * (t / 2) ^ s) := by
    ext s; push_cast; ring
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
    rw [hcon, geomPairExpect_mul_left]
    unfold geomPairExpect
    rw [(pascal_mgf_split_eq t ht0 ht2).tsum_eq, pow_succ]
    ring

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
      have hterm : ∀ s : ℕ,
          ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
            geomPairTupleExpect m (fun cs => if P ((s + 2) :: cs) then C else 0) ≤
          (t ^ 2 / (2 - t) ^ 2) ^ m *
            (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * t ^ (s + 2)) := by
        intro s
        calc ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
                geomPairTupleExpect m (fun cs => if P ((s + 2) :: cs) then C else 0)
            ≤ ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
                ((t ^ 2 / (2 - t) ^ 2) ^ m * t ^ (s + 2)) :=
              mul_le_mul_of_nonneg_left (hpt (s + 2) (by omega)) (by positivity)
          _ = (t ^ 2 / (2 - t) ^ 2) ^ m *
                (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * t ^ (s + 2)) := by ring
      have hsum_rhs : HasSum
          (fun s : ℕ => (t ^ 2 / (2 - t) ^ 2) ^ m *
            (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * t ^ (s + 2)))
          ((t ^ 2 / (2 - t) ^ 2) ^ (m + 1)) := by
        convert (pascal_mgf_split_eq t ht0 ht2).mul_left ((t ^ 2 / (2 - t) ^ 2) ^ m) using 1
        rw [pow_succ]
      have hsum_lhs : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
            geomPairTupleExpect m (fun cs => if P ((s + 2) :: cs) then C else 0)) :=
        Summable.of_nonneg_of_le (fun s => mul_nonneg (by positivity)
          (geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> linarith)) hterm hsum_rhs.summable
      unfold geomPairExpect
      exact ((hsum_lhs.tsum_le_tsum hterm hsum_rhs.summable).trans_eq hsum_rhs.tsum_eq).trans_eq
        (geomPairTupleExpect_exp_mul (m + 1) t ht0 ht2).symm
  exact hle.trans_eq (geomPairTupleExpect_exp_mul m t ht0 ht2)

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

theorem geomPairExpect_jump_gt_le (J : ℕ) :
    geomPairExpect (fun c => if J < c then (1 : ℝ) else 0) ≤ (4 : ℝ) * (4 / 5 : ℝ) ^ J := by
  have h1 := geomPairTupleExpect_markov_exp 1 (fun cs => J < cs.sum)
    (5 / 4) ((5 / 4 : ℝ) ^ J) (by norm_num) (by norm_num) (by positivity) fun _ _ _ hp =>
    pow_le_pow_right₀ (by norm_num) (by omega)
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
            geomPairTupleExpect s (fun cs => if ∃ x ∈ cs, J < x then (1 : ℝ) else 0) :=
          geomPairTupleExpect_congr_len s _ _ fun _ _ _ => by simp [List.mem_cons, hc]
        rw [hcon]
        exact ih
    let B : ℝ := 1 + (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J)
    have hmono :
        geomPairExpect (fun c => geomPairTupleExpect s (fun cs => if ∃ x ∈ (c :: cs), J < x then (1 : ℝ) else 0)) ≤
        geomPairExpect (fun c => (if J < c then (1 : ℝ) else 0) + (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J)) :=
      geomPairExpect_mono_of_bd B
        (fun _ _ => geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
        hpt
        (fun _ _ => by dsimp [B]; split_ifs <;> linarith [show (0 : ℝ) ≤ (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J) by positivity])
    refine le_trans hmono ?_
    rw [geomPairExpect_add_of_bd B
      (fun _ _ => ⟨by split_ifs <;> norm_num,
        by dsimp [B]; split_ifs <;> linarith [show (0 : ℝ) ≤ (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J) by positivity]⟩)
      (fun _ _ => ⟨by positivity, by dsimp [B]; linarith⟩)]
    rw [geomPairExpect_const_val]
    have hj := geomPairExpect_jump_gt_le J
    push_cast; linarith

end

end PostTaoBridge.OddCSection7PairCombinatorsBase

/- APAF Bioinformatics | OddCSection7PairCombinatorsBase.lean | Approved | 2026-12-26 -/
