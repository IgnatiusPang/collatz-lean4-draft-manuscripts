/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import CollatzAnalytic.SyracusePolyBoxDiscrepancyLock
import CollatzAnalytic.BidirectionalEntropyHeight
import CollatzAnalytic.DiscrepancyRepetitionPinchAndMultiDefectCycles

/-!
# Campaign 17 Stage 1 (Module 2): Linear Sturmian Defect Polynomial-Box Exclusion

Upgrades the Campaign 15 sublinear `k = o(√S)` multi-defect finiteness barrier to a full
**linear** defect fraction `k ≤ ⌊η * S⌋` for every polynomial-box positive cycle `[3, C₀ * S ^ d]`
satisfying `d * binEntropy (2 * η) < 1`:

1. **`hamming_ball_card_le_exp_binEntropy`:**
   Exact binary-entropy Hamming-ball upper bound: for all `0 < r` with `2 * r ≤ n`,
   `(∑ j ∈ Finset.range (r + 1), Nat.choose n j : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binEntropy (r / n))`.
2. **`sturmian_cyclic_factor_card_le`:**
   For any `1 ≤ S`, `A ≤ S`, `b`, and `n`, all `S` cyclic shifts of the mechanical word
   `mechModBit A S b` produce at most `n + 1` distinct length-`n` factors.
3. **`parametric_linear_sturmian_defect_poly_box_finiteness`:**
   For any `1 ≤ d`, `1 ≤ C₀`, and `η ∈ (0, 1 / 4]` with `(d : ℝ) * binEntropy (2 * η) < 1`,
   there exists `S₀ : ℕ` such that no primitive non-trivial positive cycle of period `S ≥ S₀`
   with states bounded strictly below `2 * (C₀ * S ^ d)` can differ from an equal-weight
   mechanical word `mechModBit A S b` (`b < S`) at `≤ ⌊η * S⌋` positions.
4. **`kappa13_and_subquadratic_linear_defect_corollaries`:**
   Proves `14 * binEntropy (1 / 120) < 1` (`d = 14`, `η = 1 / 240`, covering the `κ = 13`
   `O(S ^ 14)` box) and `2 * binEntropy (2 / 19) < 1` (`d = 2`, `η = 1 / 19`, covering
   subquadratic `O(S ^ 2)` boxes), instantiates Theorem 3 for both regimes, and certifies a
   non-vacuity witness at `S = 2 ^ 28 > 2 ^ 27`.
-/

namespace CollatzAnalytic.LinearDefectPolyBoxExclusion

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.DiscrepancyRepetitionPinch
open CollatzAnalytic.SyracusePolyBoxDiscrepancyLock

/-! ## 1. Binary Entropy Monotonicity & Hamming-Ball Cardinality Upper Bound -/

private lemma linDef_binEntropy_symm (p : ℝ) : binEntropy (1 - p) = binEntropy p := by
  unfold binEntropy
  have h1 : 1 - (1 - p) = p := by ring
  rw [h1]
  ring

private lemma linDef_binEntropy_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < binEntropy p := by
  unfold binEntropy
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine div_pos ?_ hlog2
  have h1 : 0 < -p * Real.log p := by
    have hl : Real.log p < 0 := Real.log_neg hp0 hp1
    nlinarith
  have h2 : 0 < -(1 - p) * Real.log (1 - p) := by
    have hl : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
    nlinarith
  linarith

private lemma linDef_binEntropy_mono_half {p q : ℝ}
    (hp0 : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1 / 2) :
    binEntropy p ≤ binEntropy q := by
  rw [← linDef_binEntropy_symm p, ← linDef_binEntropy_symm q]
  exact binEntropy_strictAntiOn.antitoneOn
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- **Principal Declaration 1 (`hamming_ball_card_le_exp_binEntropy`):**
For all natural numbers `n, r` with `0 < r` and `2 * r ≤ n`, the Hamming ball cardinality obeys
`(∑ j ∈ Finset.range (r + 1), Nat.choose n j : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binEntropy ((r : ℝ) / (n : ℝ)))`. -/
theorem hamming_ball_card_le_exp_binEntropy (n r : ℕ) (hr : 0 < r) (h2r : 2 * r ≤ n) :
    (∑ j ∈ Finset.range (r + 1), (Nat.choose n j : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) * binEntropy ((r : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set p : ℝ := (r : ℝ) / (n : ℝ)
  have hp_pos : 0 < p := div_pos (by exact_mod_cast hr) hn_pos
  have hp_le_half : p ≤ 1 / 2 := by
    dsimp only [p]
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have h2r_r : (2 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2r
    linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  have hratio_le1 : p / (1 - p) ≤ 1 := by
    rw [div_le_one h1mp_pos]
    linarith
  have hratio_nonneg : 0 ≤ p / (1 - p) := div_nonneg hp_pos.le h1mp_pos.le
  -- Step 1: Bound the truncated binomial sum by (p + (1 - p))^n = 1
  have hsum_le1 :
      (∑ j ∈ Finset.range (r + 1), (Nat.choose n j : ℝ)) * (p ^ r * (1 - p) ^ (n - r)) ≤ 1 := by
    rw [Finset.sum_mul]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        (Nat.choose n j : ℝ) * (p ^ r * (1 - p) ^ (n - r)) ≤
          (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjn : j ≤ n := by omega
      have hpow_le : (p / (1 - p)) ^ r ≤ (p / (1 - p)) ^ j :=
        pow_le_pow_of_le_one hratio_nonneg hratio_le1 hjr
      have h1mp_n : 0 ≤ (1 - p) ^ n := pow_nonneg h1mp_pos.le n
      have hchoose_nn : 0 ≤ (Nat.choose n j : ℝ) := by positivity
      have hpow_rewrite : ∀ k ≤ n, p ^ k * (1 - p) ^ (n - k) = (p / (1 - p)) ^ k * (1 - p) ^ n := by
        intro k hk
        conv_rhs => rw [div_pow]
        rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero k h1mp_pos.ne'), mul_assoc, ← pow_add,
          Nat.sub_add_cancel hk]
      rw [hpow_rewrite r (by omega), mul_assoc, hpow_rewrite j hjn]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le h1mp_n) hchoose_nn
    have hle_trunc :
        ∑ j ∈ Finset.range (r + 1), (Nat.choose n j : ℝ) * (p ^ r * (1 - p) ^ (n - r)) ≤
          ∑ j ∈ Finset.range (r + 1), (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) :=
      Finset.sum_le_sum hterm
    have hle_full :
        ∑ j ∈ Finset.range (r + 1), (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) ≤
          ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      · intro j _ _
        positivity
    have hbinom :
        ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) = 1 := by
      have h1 : (p + (1 - p)) ^ n = 1 := by ring_nf
      rw [add_pow] at h1
      convert h1 using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith
  -- Step 2: Identify p^r * (1 - p)^(n - r) = (2 ^ (n * binEntropy p))⁻¹
  have hwt_pos : 0 < p ^ r * (1 - p) ^ (n - r) :=
    mul_pos (pow_pos hp_pos r) (pow_pos h1mp_pos (n - r))
  have h2_pos : 0 < (2 : ℝ) ^ ((n : ℝ) * binEntropy p) := Real.rpow_pos_of_pos (by norm_num) _
  have hlog_eq : Real.log (p ^ r * (1 - p) ^ (n - r)) =
      -((n : ℝ) * binEntropy p * Real.log 2) := by
    rw [Real.log_mul (pow_ne_zero r hp_pos.ne') (pow_ne_zero (n - r) h1mp_pos.ne'),
      Real.log_pow, Real.log_pow]
    unfold binEntropy
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hnp : (n : ℝ) * p = (r : ℝ) := mul_div_cancel₀ (r : ℝ) hn_pos.ne'
    have hn1mp : (n : ℝ) * (1 - p) = ((n - r : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : r ≤ n)]
      linarith
    rw [mul_assoc, div_mul_cancel₀ _ hlog2_ne]
    calc (r : ℝ) * Real.log p + ((n - r : ℕ) : ℝ) * Real.log (1 - p)
        = (n : ℝ) * p * Real.log p + (n : ℝ) * (1 - p) * Real.log (1 - p) := by rw [hnp, hn1mp]
      _ = -((n : ℝ) * (-p * Real.log p - (1 - p) * Real.log (1 - p))) := by ring
  have hwt_inv : p ^ r * (1 - p) ^ (n - r) = ((2 : ℝ) ^ ((n : ℝ) * binEntropy p))⁻¹ := by
    have hexp := congrArg Real.exp hlog_eq
    rw [Real.exp_log hwt_pos] at hexp
    rw [hexp, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
    congr 1
    ring
  rw [hwt_inv, mul_inv_le_iff₀ h2_pos, one_mul] at hsum_le1
  exact hsum_le1

/-! ## 2. Global Sturmian Cyclic Factor Complexity (`≤ n + 1`) -/

/-- **Principal Declaration 2 (`sturmian_cyclic_factor_card_le`):**
For any `1 ≤ S`, `A ≤ S`, `b`, and `n`, all `S` cyclic shifts of the mechanical word
`mechModBit A S b` produce at most `n + 1` distinct length-`n` factors. -/
theorem sturmian_cyclic_factor_card_le (A S b n : ℕ) (hS : 1 ≤ S) (hAS : A ≤ S) :
    ((Finset.range S).image
      (fun t => (List.range n).map (fun j => mechModBit A S b ((t + j) % S)))).card ≤ n + 1 := by
  let jumpKey : ℕ → ℕ := fun u => ∑ j ∈ Finset.Icc 1 n, ((u + j * A) / S - (j * A) / S)
  let wordOf : ℕ → List Bool :=
    fun t => (List.range n).map (fun j => mechModBit A S b ((t + j) % S))
  let keyOf : ℕ → ℕ := fun t => jumpKey ((t * A + b) % S)
  have hdiv_step : ∀ M : ℕ, (M + A) / S = M / S + if S ≤ M % S + A then 1 else 0 := by
    intro M
    have hdm : M = M / S * S + M % S := by rw [mul_comm, Nat.div_add_mod]
    split_ifs with hge
    · have h1 : M + A = (M % S + A - S) + (M / S + 1) * S := by
        have h2 : M % S + A = (M % S + A - S) + S := by omega
        linarith
      rw [h1, Nat.add_mul_div_right _ _ hS,
        Nat.div_eq_of_lt (by have := Nat.mod_lt M hS; omega), zero_add]
    · have h1 : M + A = (M % S + A) + M / S * S := by linarith
      rw [h1, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt (by omega), zero_add, add_zero]
  have hbit_div : ∀ t j : ℕ,
      mechModBit A S b ((t + j) % S) =
        decide (((t * A + b) % S + (j + 1) * A) / S - ((t * A + b) % S + j * A) / S = 1) := by
    intro t j
    set u := (t * A + b) % S
    set q := (t * A + b) / S
    have hdm : q * S + u = t * A + b := by rw [mul_comm q S]; exact Nat.div_add_mod _ _
    have hmod_eq : ((t + j) % S * A + b) % S = (u + j * A) % S := by
      have h1 : ((t + j) % S * A + b) % S = ((t + j) * A + b) % S := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      have h2 : (t + j) * A + b = (u + j * A) + q * S := by nlinarith
      rw [h1, h2, Nat.add_mul_mod_self_right]
    have hst := hdiv_step (u + j * A)
    rw [show u + j * A + A = u + (j + 1) * A by ring] at hst
    unfold mechModBit
    rw [hmod_eq, hst]
    split_ifs with hge <;> simp [hge]
  have hkey_le : ∀ u < S, jumpKey u ≤ n := by
    intro u hu
    dsimp only [jumpKey]
    calc ∑ j ∈ Finset.Icc 1 n, ((u + j * A) / S - (j * A) / S)
        ≤ ∑ _j ∈ Finset.Icc 1 n, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 : (j * A + S) / S = (j * A) / S + 1 := Nat.add_div_right (j * A) hS
          have h2 := Nat.div_le_div_right (c := S) (by omega : u + j * A ≤ j * A + S)
          omega
      _ = n := by simp
  have hkey_det : ∀ t₁ t₂ : ℕ, keyOf t₁ = keyOf t₂ → wordOf t₁ = wordOf t₂ := by
    intro t₁ t₂ hkeq
    set u₁ := (t₁ * A + b) % S
    set u₂ := (t₂ * A + b) % S
    have hu1 : u₁ < S := Nat.mod_lt _ hS
    have hu2 : u₂ < S := Nat.mod_lt _ hS
    have hdiv_eq : ∀ j ≤ n, (u₁ + j * A) / S = (u₂ + j * A) / S := by
      intro j hj
      cases j with
      | zero => simp [Nat.div_eq_of_lt hu1, Nat.div_eq_of_lt hu2]
      | succ m =>
        have hm_mem : m + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hj⟩
        have hmono : ∀ a c, a ≤ c → ∀ i ∈ Finset.Icc 1 n,
            (a + i * A) / S - (i * A) / S ≤ (c + i * A) / S - (i * A) / S := by
          intro a c hac i _
          have hd := Nat.div_le_div_right (c := S) (by omega : a + i * A ≤ c + i * A)
          omega
        have hbase : ∀ u i, (i * A) / S ≤ (u + i * A) / S := fun u i =>
          Nat.div_le_div_right (c := S) (by omega)
        rcases le_total u₁ u₂ with h12 | h21
        · have hall := (Finset.sum_eq_sum_iff_of_le (hmono u₁ u₂ h12)).mp hkeq (m + 1) hm_mem
          have hb1 := hbase u₁ (m + 1); have hb2 := hbase u₂ (m + 1); omega
        · have hall := (Finset.sum_eq_sum_iff_of_le (hmono u₂ u₁ h21)).mp hkeq.symm (m + 1) hm_mem
          have hb1 := hbase u₁ (m + 1); have hb2 := hbase u₂ (m + 1); omega
    dsimp only [wordOf]
    refine List.map_congr_left fun j hj => ?_
    have hj_lt : j < n := List.mem_range.mp hj
    rw [hbit_div t₁ j, hbit_div t₂ j]
    change decide ((u₁ + (j + 1) * A) / S - (u₁ + j * A) / S = 1) =
      decide ((u₂ + (j + 1) * A) / S - (u₂ + j * A) / S = 1)
    rw [hdiv_eq (j + 1) (by omega), hdiv_eq j (by omega)]
  -- Bound card(image wordOf) by card(image keyOf) ≤ n + 1 via a section on the image of keyOf
  have hcard_le_key : ((Finset.range S).image wordOf).card ≤ ((Finset.range S).image keyOf).card := by
    refine Finset.card_le_card_of_surjOn
      (fun k => if h : ∃ t ∈ Finset.range S, keyOf t = k then wordOf (Classical.choose h) else []) ?_
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨t, ht, rfl⟩
    refine ⟨keyOf t, Finset.mem_image_of_mem keyOf ht, ?_⟩
    have hex : ∃ t' ∈ Finset.range S, keyOf t' = keyOf t := ⟨t, ht, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hkey_det (Classical.choose hex) t (Classical.choose_spec hex).2
  have hsub : (Finset.range S).image keyOf ⊆ Finset.range (n + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨t, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hkey_le _ (Nat.mod_lt _ hS)))
  exact le_trans hcard_le_key (le_trans (Finset.card_le_card hsub) (by simp))

/-! ## 3. Parametric Linear Sturmian Defect Polynomial-Box Finiteness -/

private lemma linDef_cyclic_shift_sum (S j : ℕ) (hS : 1 ≤ S) (f : ℕ → ℕ) :
    (∑ t ∈ Finset.range S, f ((t + j) % S)) = ∑ t ∈ Finset.range S, f t := by
  refine Finset.sum_bij (fun t _ => (t + j) % S)
    (fun t _ => Finset.mem_range.mpr (Nat.mod_lt _ hS))
    (fun t₁ ht1 t₂ ht2 heq => ?_)
    (fun u hu => ?_)
    (fun _ _ => rfl)
  · have ht1' := Finset.mem_range.mp ht1
    have ht2' := Finset.mem_range.mp ht2
    have hmod : (((t₁ + j : ℕ) : ℤ) % (S : ℤ)) = (((t₂ + j : ℕ) : ℤ) % (S : ℤ)) := by
      exact_mod_cast heq
    have hsub := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
    push_cast at hsub
    have hdiff : ((t₁ : ℤ) - (t₂ : ℤ)) % (S : ℤ) = 0 := by
      simpa [show (t₁ : ℤ) + j - ((t₂ : ℤ) + j) = (t₁ : ℤ) - t₂ by ring] using hsub
    rcases Int.dvd_of_emod_eq_zero hdiff with ⟨q, hq⟩
    rcases lt_trichotomy q 0 with hqn | rfl | hqp
    · have : (S : ℤ) * q ≤ -(S : ℤ) := by nlinarith
      omega
    · omega
    · have : (S : ℤ) ≤ (S : ℤ) * q := by nlinarith
      omega
  · have hu' := Finset.mem_range.mp hu
    refine ⟨(u + (S - j % S)) % S, Finset.mem_range.mpr (Nat.mod_lt _ hS), ?_⟩
    have hj_lt : j % S ≤ S := (Nat.mod_lt j hS).le
    calc ((u + (S - j % S)) % S + j) % S
        = ((u + (S - j % S)) + j) % S := Nat.mod_add_mod _ _ _
      _ = ((u + (S - j % S)) + j % S) % S := (Nat.add_mod_mod _ _ _).symm
      _ = (u + S) % S := by rw [Nat.add_assoc, Nat.sub_add_cancel hj_lt]
      _ = u % S := Nat.add_mod_right u S
      _ = u := Nat.mod_eq_of_lt hu'

private lemma linDef_powerset_card_le_sum (n r : ℕ) :
    ((Finset.range n).powerset.filter (fun E => E.card ≤ r)).card ≤
      ∑ j ∈ Finset.range (r + 1), Nat.choose n j := by
  have hsub : (Finset.range n).powerset.filter (fun E => E.card ≤ r) ⊆
      (Finset.range (r + 1)).biUnion (fun j => (Finset.range n).powersetCard j) := by
    intro E hE
    rcases Finset.mem_filter.mp hE with ⟨hpow, hle⟩
    refine Finset.mem_biUnion.mpr ⟨E.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hpow, rfl⟩
  calc ((Finset.range n).powerset.filter (fun E => E.card ≤ r)).card
      ≤ ((Finset.range (r + 1)).biUnion (fun j => (Finset.range n).powersetCard j)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (r + 1), ((Finset.range n).powersetCard j).card :=
        Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (r + 1), Nat.choose n j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.card_powersetCard, Finset.card_range]

private lemma linDef_markov_good_card_bound
    (S A b n₀ r₀ : ℕ) (w : List Bool) (hS : 1 ≤ S) (hw_len : w.length = S)
    (hAS : A ≤ S) (hcomp : cyclicFactorComplexity w n₀ = S)
    (hmarkov : S ≤ 2 * ((Finset.range S).filter (fun t =>
      ((Finset.range n₀).filter (fun j =>
        wordAt w ((t + j) % S) ≠ mechModBit A S b ((t + j) % S))).card ≤ r₀)).card) :
    S ≤ 2 * (n₀ + 1) * ∑ j ∈ Finset.range (r₀ + 1), Nat.choose n₀ j := by
  set G := (Finset.range S).filter (fun t =>
    ((Finset.range n₀).filter (fun j =>
      wordAt w ((t + j) % S) ≠ mechModBit A S b ((t + j) % S))).card ≤ r₀)
  set mechFactors := (Finset.range S).image
    (fun t => (List.range n₀).map (fun j => mechModBit A S b ((t + j) % S)))
  set diffSets := (Finset.range n₀).powerset.filter (fun E => E.card ≤ r₀)
  let phi : ℕ → List Bool × Finset ℕ := fun t =>
    ((List.range n₀).map (fun j => mechModBit A S b ((t + j) % S)),
     (Finset.range n₀).filter (fun j =>
       wordAt w ((t + j) % S) ≠ mechModBit A S b ((t + j) % S)))
  have hmaps : ∀ t ∈ G, phi t ∈ mechFactors ×ˢ diffSets := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htS, hle⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ htS, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hle⟩
  have hcyc_inj : Set.InjOn (fun t => cyclicSubword w t n₀) (Finset.range S : Set ℕ) := by
    unfold cyclicFactorComplexity at hcomp
    rw [hw_len] at hcomp
    exact Finset.card_image_iff.mp (by simpa using hcomp)
  have hphi_inj : Set.InjOn phi (G : Set ℕ) := by
    intro t₁ ht1 t₂ ht2 hpeq
    have ht1S : t₁ ∈ Finset.range S := (Finset.mem_filter.mp ht1).1
    have ht2S : t₂ ∈ Finset.range S := (Finset.mem_filter.mp ht2).1
    have hmeq : (phi t₁).1 = (phi t₂).1 := congrArg Prod.fst hpeq
    have hdeq : (phi t₁).2 = (phi t₂).2 := congrArg Prod.snd hpeq
    have hsub_eq : cyclicSubword w t₁ n₀ = cyclicSubword w t₂ n₀ := by
      unfold cyclicSubword
      rw [hw_len]
      refine List.map_congr_left fun j hj => ?_
      have hj_lt : j < n₀ := List.mem_range.mp hj
      have hj_mem : j ∈ Finset.range n₀ := Finset.mem_range.mpr hj_lt
      have hm_j : mechModBit A S b ((t₁ + j) % S) = mechModBit A S b ((t₂ + j) % S) := by
        have hget := congrArg (fun l : List Bool => l[j]?) hmeq
        simp only [phi, List.getElem?_map, List.getElem?_range hj_lt] at hget
        simpa using hget
      have hd_iff : (wordAt w ((t₁ + j) % S) ≠ mechModBit A S b ((t₁ + j) % S)) ↔
          (wordAt w ((t₂ + j) % S) ≠ mechModBit A S b ((t₂ + j) % S)) := by
        have hmem := congrArg (fun E : Finset ℕ => j ∈ E) hdeq
        simp only [phi, Finset.mem_filter, hj_mem, true_and] at hmem
        exact eq_iff_iff.mp hmem
      rw [hm_j] at hd_iff
      cases h1 : wordAt w ((t₁ + j) % S) <;>
        cases h2 : wordAt w ((t₂ + j) % S) <;>
        cases hm : mechModBit A S b ((t₂ + j) % S) <;>
        simp_all
    exact hcyc_inj ht1S ht2S hsub_eq
  have hG_le : G.card ≤ (mechFactors ×ˢ diffSets).card :=
    Finset.card_le_card_of_injOn phi hmaps hphi_inj
  rw [Finset.card_product] at hG_le
  have hmech_le : mechFactors.card ≤ n₀ + 1 := sturmian_cyclic_factor_card_le A S b n₀ hS hAS
  have hdiff_le : diffSets.card ≤ ∑ j ∈ Finset.range (r₀ + 1), Nat.choose n₀ j :=
    linDef_powerset_card_le_sum n₀ r₀
  have hprod_le : mechFactors.card * diffSets.card ≤
      (n₀ + 1) * ∑ j ∈ Finset.range (r₀ + 1), Nat.choose n₀ j :=
    Nat.mul_le_mul hmech_le hdiff_le
  have h2G : 2 * G.card ≤ 2 * ((n₀ + 1) * ∑ j ∈ Finset.range (r₀ + 1), Nat.choose n₀ j) :=
    Nat.mul_le_mul_left 2 (le_trans hG_le hprod_le)
  linarith

private lemma linDef_asymptotic_pinch (d C₀ : ℕ) (hd : 1 ≤ d) (hC0 : 1 ≤ C₀)
    (H : ℝ) (hH_pos : 0 < H) (hdH : (d : ℝ) * H < 1) :
    ∃ S₀ : ℕ, 2 ≤ S₀ ∧ ∀ S : ℕ, S₀ ≤ S →
      let n₀ := Nat.log 2 (2 * (C₀ * S ^ d)) + 1
      2 * ((n₀ : ℝ) + 1) * (2 : ℝ) ^ ((n₀ : ℝ) * H) < (S : ℝ) := by
  set gap : ℝ := 1 - (d : ℝ) * H
  have hgap_pos : 0 < gap := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- (Real.log x) = o(x ^ gap) as x → ∞
  have hlittle := isLittleO_log_rpow_atTop hgap_pos
  have hK_pos : 0 < (2 : ℝ) * ((4 * (C₀ : ℝ)) ^ H) * (((d : ℝ) / Real.log 2) + 1) := by
    positivity
  set ε : ℝ := 1 / (2 * ((4 * (C₀ : ℝ)) ^ H) * (((d : ℝ) / Real.log 2) + 1) * 2)
  have hε_pos : 0 < ε := by positivity
  have hev_log : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ ε * x ^ gap := by
    filter_upwards [hlittle.bound hε_pos, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hrpow_nn : 0 ≤ x ^ gap := Real.rpow_nonneg (by linarith) gap
    simpa [Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_nonneg hrpow_nn] using hx
  -- Also eventually (2 + Real.log (2 * C₀) / Real.log 2) ≤ Real.log x
  set c_add : ℝ := 2 + Real.log (2 * (C₀ : ℝ)) / Real.log 2
  have hev_add : ∀ᶠ x : ℝ in Filter.atTop, c_add ≤ Real.log x := by
    filter_upwards [Filter.eventually_ge_atTop (Real.exp (max c_add 1))] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    have hle := Real.log_le_log (Real.exp_pos _) hx
    rw [Real.log_exp] at hle
    exact le_trans (le_max_left c_add 1) hle
  have hev_both : ∀ᶠ x : ℝ in Filter.atTop,
      2 ≤ x ∧ Real.log x ≤ ε * x ^ gap ∧ c_add ≤ Real.log x := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), hev_log, hev_add] with x h2 h1 h3
    exact ⟨h2, h1, h3⟩
  rcases Filter.eventually_atTop.mp hev_both with ⟨X, hX⟩
  refine ⟨max 2 (Nat.ceil X), le_max_left _ _, fun S hS => ?_⟩
  dsimp only
  set n₀ := Nat.log 2 (2 * (C₀ * S ^ d)) + 1
  have hS_ge_X : X ≤ (S : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast le_trans (le_max_right _ _) hS)
  rcases hX (S : ℝ) hS_ge_X with ⟨hS2, hlog_le, hc_le⟩
  have hS_pos : 0 < (S : ℝ) := by linarith
  -- Bound 2 ^ n₀ ≤ 4 * C₀ * S ^ d
  have h2n0_nat : 2 ^ n₀ ≤ 4 * C₀ * S ^ d := by
    have hpos_arg : 2 * (C₀ * S ^ d) ≠ 0 := by
      have hS1 : 1 ≤ S := by exact_mod_cast (by linarith : (1 : ℝ) ≤ S)
      positivity
    have hle := Nat.pow_log_le_self 2 hpos_arg
    have hstep : 2 ^ n₀ = 2 * 2 ^ Nat.log 2 (2 * (C₀ * S ^ d)) := by
      dsimp only [n₀]; rw [pow_succ']
    linarith
  have h2n0_r : (2 : ℝ) ^ (n₀ : ℝ) ≤ 4 * (C₀ : ℝ) * (S : ℝ) ^ d := by
    rw [Real.rpow_natCast]
    exact_mod_cast h2n0_nat
  have h2n0H : (2 : ℝ) ^ ((n₀ : ℝ) * H) ≤ (4 * (C₀ : ℝ)) ^ H * (S : ℝ) ^ ((d : ℝ) * H) := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : ((2 : ℝ) ^ (n₀ : ℝ)) ^ H ≤ (4 * (C₀ : ℝ) * (S : ℝ) ^ d) ^ H :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h2n0_r hH_pos.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (S : ℝ) d,
      ← Real.rpow_mul hS_pos.le] at h1
    exact h1
  -- Bound (n₀ : ℝ) + 1 ≤ ((d / log 2) + 1) * log S
  have hn0_ub : (n₀ : ℝ) + 1 ≤ (((d : ℝ) / Real.log 2) + 1) * Real.log (S : ℝ) := by
    have hpos_arg : 2 * (C₀ * S ^ d) ≠ 0 := by
      have hS1 : 1 ≤ S := by exact_mod_cast (by linarith : (1 : ℝ) ≤ S)
      positivity
    have hpow_nat : (2 : ℝ) ^ (Nat.log 2 (2 * (C₀ * S ^ d))) ≤ 2 * (C₀ : ℝ) * (S : ℝ) ^ d := by
      have hle := Nat.pow_log_le_self 2 hpos_arg
      have hR : ((2 ^ Nat.log 2 (2 * (C₀ * S ^ d)) : ℕ) : ℝ) ≤ ((2 * (C₀ * S ^ d) : ℕ) : ℝ) := by
        exact_mod_cast hle
      simpa [Nat.cast_pow, Nat.cast_mul, mul_assoc] using hR
    have hlog_pow := Real.log_le_log (by positivity) hpow_nat
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_pow
    have hnat_log_le : (Nat.log 2 (2 * (C₀ * S ^ d)) : ℝ) ≤
        Real.log (2 * (C₀ : ℝ)) / Real.log 2 + ((d : ℝ) / Real.log 2) * Real.log (S : ℝ) := by
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hlog2_pos]
      linarith
    have hn0_cast : (n₀ : ℝ) + 1 = (Nat.log 2 (2 * (C₀ * S ^ d)) : ℝ) + 2 := by
      dsimp only [n₀]; push_cast; ring
    have hc_def : c_add = 2 + Real.log (2 * (C₀ : ℝ)) / Real.log 2 := rfl
    linarith
  have hprod : 2 * ((n₀ : ℝ) + 1) * (2 : ℝ) ^ ((n₀ : ℝ) * H) ≤
      2 * ((((d : ℝ) / Real.log 2) + 1) * (ε * (S : ℝ) ^ gap)) *
        ((4 * (C₀ : ℝ)) ^ H * (S : ℝ) ^ ((d : ℝ) * H)) := by
    have h1 : (n₀ : ℝ) + 1 ≤ (((d : ℝ) / Real.log 2) + 1) * (ε * (S : ℝ) ^ gap) :=
      le_trans hn0_ub (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    have hnn1 : 0 ≤ 2 * ((n₀ : ℝ) + 1) := by positivity
    have hnn2 : 0 ≤ (2 : ℝ) ^ ((n₀ : ℝ) * H) := Real.rpow_nonneg (by norm_num) _
    exact mul_le_mul (by linarith) h2n0H hnn2 (by positivity)
  have hsimp : 2 * ((((d : ℝ) / Real.log 2) + 1) * (ε * (S : ℝ) ^ gap)) *
      ((4 * (C₀ : ℝ)) ^ H * (S : ℝ) ^ ((d : ℝ) * H)) = (1 / 2 : ℝ) * (S : ℝ) := by
    have hpow_comb : (S : ℝ) ^ gap * (S : ℝ) ^ ((d : ℝ) * H) = (S : ℝ) := by
      rw [← Real.rpow_add hS_pos]
      have hadd : gap + (d : ℝ) * H = 1 := by dsimp only [gap]; ring
      rw [hadd, Real.rpow_one]
    have hcoef : 2 * (((d : ℝ) / Real.log 2) + 1) * ε * (4 * (C₀ : ℝ)) ^ H = 1 / 2 := by
      dsimp only [ε]
      field_simp
    calc 2 * ((((d : ℝ) / Real.log 2) + 1) * (ε * (S : ℝ) ^ gap)) *
          ((4 * (C₀ : ℝ)) ^ H * (S : ℝ) ^ ((d : ℝ) * H))
        = (2 * (((d : ℝ) / Real.log 2) + 1) * ε * (4 * (C₀ : ℝ)) ^ H) *
            ((S : ℝ) ^ gap * (S : ℝ) ^ ((d : ℝ) * H)) := by ring
      _ = (1 / 2 : ℝ) * (S : ℝ) := by rw [hcoef, hpow_comb]
  linarith

/-- **Principal Declaration 3 (`parametric_linear_sturmian_defect_poly_box_finiteness`):**
For any polynomial-box degree `d ≥ 1`, leading constant `C₀ ≥ 1`, and linear defect fraction
`η ∈ (0, 1 / 4]` obeying `(d : ℝ) * binEntropy (2 * η) < 1`, there exists `S₀ : ℕ` such that
no primitive non-trivial positive Collatz cycle `(S, x₀)` with `S ≥ S₀`, `3 ≤ x₀`, and all
shortcut states `< 2 * (C₀ * S ^ d)` can differ from an equal-weight mechanical word
`mechModBit (shortcutOnes (parityVec S x₀)) S b` (`b < S`) at `≤ Nat.floor (η * S)` positions. -/
theorem parametric_linear_sturmian_defect_poly_box_finiteness
    (d C₀ : ℕ) (hd : 1 ≤ d) (hC0 : 1 ≤ C₀)
    (η : ℝ) (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4)
    (hcrit : (d : ℝ) * binEntropy (2 * η) < 1) :
    ∃ S₀ : ℕ, ∀ (S x₀ b : ℕ), S₀ ≤ S → 3 ≤ x₀ → b < S →
      iterShortcut S x₀ = x₀ →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
      (∀ s < S, iterShortcut s x₀ < 2 * (C₀ * S ^ d)) →
      Nat.floor (η * (S : ℝ)) <
        ((Finset.range S).filter (fun i =>
          wordAt (parityVec S x₀) i ≠
            mechModBit (shortcutOnes (parityVec S x₀)) S b i)).card := by
  have hH_pos : 0 < binEntropy (2 * η) := linDef_binEntropy_pos (by linarith) (by linarith)
  rcases linDef_asymptotic_pinch d C₀ hd hC0 (binEntropy (2 * η)) hH_pos hcrit with ⟨S₀, hS0_ge2, hpinch⟩
  refine ⟨S₀, fun S x₀ b hS hx3 _hb hcyc hprim hbox => ?_⟩
  have hS1 : 1 ≤ S := by omega
  set w := parityVec S x₀
  set A := shortcutOnes w
  have hw_len : w.length = S := parityVec_length S x₀
  have hAS : A ≤ S := by simpa [hw_len] using shortcutOnes_le_length w
  set B := C₀ * S ^ d
  set n₀ := Nat.log 2 (2 * B) + 1
  have hn0_pos : 1 ≤ n₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hcomp : cyclicFactorComplexity w n₀ = S :=
    (poly_box_two_sided_log_discrepancy_and_no_repeat S x₀ B hS1 hx3 hcyc hprim hbox).2
  by_contra hnot
  have hdef_le : ((Finset.range S).filter (fun i =>
      wordAt w i ≠ mechModBit A S b i)).card ≤ Nat.floor (η * (S : ℝ)) := by omega
  set D := (Finset.range S).filter (fun i => wordAt w i ≠ mechModBit A S b i)
  have hD_real : (D.card : ℝ) ≤ η * (S : ℝ) :=
    le_trans (by exact_mod_cast hdef_le) (Nat.floor_le (by positivity))
  -- Cyclic window double-counting identity
  let badCount : ℕ → ℕ := fun t =>
    ((Finset.range n₀).filter (fun j => wordAt w ((t + j) % S) ≠ mechModBit A S b ((t + j) % S))).card
  have hdouble : ∑ t ∈ Finset.range S, badCount t = n₀ * D.card := by
    have h1 : ∀ t, badCount t =
        ∑ j ∈ Finset.range n₀,
          if wordAt w ((t + j) % S) ≠ mechModBit A S b ((t + j) % S) then 1 else 0 := by
      intro t; exact Finset.card_filter _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range n₀,
        (∑ t ∈ Finset.range S,
          if wordAt w ((t + j) % S) ≠ mechModBit A S b ((t + j) % S) then 1 else 0) = D.card := by
      intro j _
      rw [linDef_cyclic_shift_sum S j hS1
        (fun u => if wordAt w u ≠ mechModBit A S b u then 1 else 0),
        ← Finset.card_filter]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul]
  -- Markov averaging with threshold r₀ = ⌊2 * η * n₀⌋
  set r₀ := Nat.floor (2 * η * (n₀ : ℝ))
  set G := (Finset.range S).filter (fun t => badCount t ≤ r₀)
  set Bad := (Finset.range S).filter (fun t => r₀ < badCount t)
  have hpart : G.card + Bad.card = S := by
    have hdisj : Disjoint G Bad := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have h1 := (Finset.mem_filter.mp ht1).2
      have h2 := (Finset.mem_filter.mp ht2).2
      omega
    have hunion : G ∪ Bad = Finset.range S := by
      ext t
      simp only [G, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hle : badCount t ≤ r₀
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hmarkov : S ≤ 2 * G.card := by
    have hbad_sum : (Bad.card : ℝ) * (2 * η * (n₀ : ℝ)) ≤ (n₀ : ℝ) * (D.card : ℝ) := by
      have hterm : ∀ t ∈ Bad, 2 * η * (n₀ : ℝ) ≤ (badCount t : ℝ) := by
        intro t ht
        have hgt : r₀ < badCount t := (Finset.mem_filter.mp ht).2
        have hlt : 2 * η * (n₀ : ℝ) < (r₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hge : (r₀ : ℝ) + 1 ≤ (badCount t : ℝ) := by exact_mod_cast hgt
        linarith
      have h1 : (Bad.card : ℝ) * (2 * η * (n₀ : ℝ)) ≤ ∑ t ∈ Bad, (badCount t : ℝ) := by
        calc (Bad.card : ℝ) * (2 * η * (n₀ : ℝ))
            = ∑ _t ∈ Bad, (2 * η * (n₀ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ t ∈ Bad, (badCount t : ℝ) := Finset.sum_le_sum hterm
      have h2 : ∑ t ∈ Bad, (badCount t : ℝ) ≤ ∑ t ∈ Finset.range S, (badCount t : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      have h3 : ∑ t ∈ Finset.range S, (badCount t : ℝ) = (n₀ : ℝ) * (D.card : ℝ) := by
        exact_mod_cast hdouble
      linarith
    have h4 : (Bad.card : ℝ) * (2 * η * (n₀ : ℝ)) ≤ (n₀ : ℝ) * (η * (S : ℝ)) :=
      le_trans hbad_sum (mul_le_mul_of_nonneg_left hD_real (by positivity))
    have hηn_pos : 0 < η * (n₀ : ℝ) := mul_pos hη_pos (by exact_mod_cast hn0_pos)
    have h2Bad : (2 * Bad.card : ℝ) ≤ (S : ℝ) := by
      have hmul : (2 * (Bad.card : ℝ)) * (η * (n₀ : ℝ)) ≤ (S : ℝ) * (η * (n₀ : ℝ)) := by linarith
      exact le_of_mul_le_mul_right hmul hηn_pos
    have h2Bad_nat : 2 * Bad.card ≤ S := by exact_mod_cast h2Bad
    omega
  have hS_nat_ub : S ≤ 2 * (n₀ + 1) * ∑ j ∈ Finset.range (r₀ + 1), Nat.choose n₀ j :=
    linDef_markov_good_card_bound S A b n₀ r₀ w hS1 hw_len hAS hcomp hmarkov
  have hball_ub : (∑ j ∈ Finset.range (r₀ + 1), (Nat.choose n₀ j : ℝ)) ≤
      (2 : ℝ) ^ ((n₀ : ℝ) * binEntropy (2 * η)) := by
    by_cases hr0 : r₀ = 0
    · rw [hr0]
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
        Nat.cast_one]
      exact Real.one_le_rpow (by norm_num) (by positivity)
    · have hr0_pos : 0 < r₀ := Nat.pos_of_ne_zero hr0
      have hr0_le_real : (r₀ : ℝ) ≤ 2 * η * (n₀ : ℝ) := Nat.floor_le (by positivity)
      have h2r0_le : 2 * r₀ ≤ n₀ := by
        have hR : (2 * r₀ : ℝ) ≤ (n₀ : ℝ) := by
          have : (2 : ℝ) * (2 * η) ≤ 1 := by linarith
          nlinarith
        exact_mod_cast hR
      have hball := hamming_ball_card_le_exp_binEntropy n₀ r₀ hr0_pos h2r0_le
      have hratio_le : (r₀ : ℝ) / (n₀ : ℝ) ≤ 2 * η := by
        rw [div_le_iff₀ (by exact_mod_cast hn0_pos)]
        exact hr0_le_real
      have hH_le : binEntropy ((r₀ : ℝ) / (n₀ : ℝ)) ≤ binEntropy (2 * η) :=
        linDef_binEntropy_mono_half (div_pos (by exact_mod_cast hr0_pos) (by exact_mod_cast hn0_pos))
          hratio_le (by linarith)
      exact le_trans hball (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left hH_le (by positivity)))
  have hS_real_ub : (S : ℝ) ≤ 2 * ((n₀ : ℝ) + 1) * (2 : ℝ) ^ ((n₀ : ℝ) * binEntropy (2 * η)) := by
    have hcast : (S : ℝ) ≤
        2 * ((n₀ : ℝ) + 1) * (∑ j ∈ Finset.range (r₀ + 1), (Nat.choose n₀ j : ℝ)) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hS_nat_ub
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_one] using h
    exact le_trans hcast (mul_le_mul_of_nonneg_left hball_ub (by positivity))
  have hstrict := hpinch S hS
  linarith

/-! ## 4. Explicit `κ = 13` (`d = 14`, `η = 1 / 240`) & Subquadratic (`d = 2`, `η = 1 / 19`) Corollaries -/

private lemma linDef_fourteen_mul_binEntropy_lt_one :
    (14 : ℝ) * binEntropy (2 * (1 / 240 : ℝ)) < 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h2eta : 2 * (1 / 240 : ℝ) = 1 / 120 := by norm_num
  rw [h2eta]
  unfold binEntropy
  have hinv1 : -Real.log (1 / 120 : ℝ) = Real.log (120 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have hinv2 : -Real.log (1 - 1 / 120 : ℝ) = Real.log (120 / 119 : ℝ) := by
    rw [show (1 - 1 / 120 : ℝ) = 119 / 120 by norm_num, ← Real.log_inv]; norm_num
  have hlog120 : Real.log (120 : ℝ) < 7 * Real.log 2 := by
    have hlt : (120 : ℝ) < (2 : ℝ) ^ 7 := by norm_num
    have hl := Real.log_lt_log (by norm_num) hlt
    rwa [Real.log_pow] at hl
  have hlog_step : Real.log (120 / 119 : ℝ) ≤ 1 / 119 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 120 / 119)
    linarith
  have hnum : -(1 / 120 : ℝ) * Real.log (1 / 120 : ℝ) -
      (1 - 1 / 120 : ℝ) * Real.log (1 - 1 / 120 : ℝ) =
      (1 / 120 : ℝ) * Real.log 120 + (119 / 120 : ℝ) * Real.log (120 / 119 : ℝ) := by
    calc -(1 / 120 : ℝ) * Real.log (1 / 120 : ℝ) -
          (1 - 1 / 120 : ℝ) * Real.log (1 - 1 / 120 : ℝ)
        = (1 / 120 : ℝ) * (-Real.log (1 / 120 : ℝ)) +
            (119 / 120 : ℝ) * (-Real.log (1 - 1 / 120 : ℝ)) := by ring
      _ = (1 / 120 : ℝ) * Real.log 120 + (119 / 120 : ℝ) * Real.log (120 / 119 : ℝ) := by
          rw [hinv1, hinv2]
  rw [hnum, mul_div_assoc', div_lt_one hlog2_pos]
  nlinarith

private lemma linDef_two_mul_binEntropy_lt_one :
    (2 : ℝ) * binEntropy (2 * (1 / 19 : ℝ)) < 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2eta : 2 * (1 / 19 : ℝ) = 2 / 19 := by norm_num
  rw [h2eta]
  unfold binEntropy
  have hinv1 : -Real.log (2 / 19 : ℝ) = Real.log (19 / 2 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have hinv2 : -Real.log (1 - 2 / 19 : ℝ) = Real.log (19 / 17 : ℝ) := by
    rw [show (1 - 2 / 19 : ℝ) = 17 / 19 by norm_num, ← Real.log_inv]; norm_num
  have hlog19_2 : Real.log (19 / 2 : ℝ) < (13 / 4 : ℝ) * Real.log 2 := by
    have hlt : ((19 / 2 : ℝ) ^ 4) < (2 : ℝ) ^ 13 := by norm_num
    have hl := Real.log_lt_log (by positivity) hlt
    rw [Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    linarith
  have hlog19_17 : Real.log (19 / 17 : ℝ) < (1 / 6 : ℝ) * Real.log 2 := by
    have hlt : ((19 / 17 : ℝ) ^ 6) < (2 : ℝ) := by norm_num
    have hl := Real.log_lt_log (by positivity) hlt
    rw [Real.log_pow] at hl
    norm_num at hl
    linarith
  have hnum : -(2 / 19 : ℝ) * Real.log (2 / 19 : ℝ) -
      (1 - 2 / 19 : ℝ) * Real.log (1 - 2 / 19 : ℝ) =
      (2 / 19 : ℝ) * Real.log (19 / 2 : ℝ) + (17 / 19 : ℝ) * Real.log (19 / 17 : ℝ) := by
    calc -(2 / 19 : ℝ) * Real.log (2 / 19 : ℝ) -
          (1 - 2 / 19 : ℝ) * Real.log (1 - 2 / 19 : ℝ)
        = (2 / 19 : ℝ) * (-Real.log (2 / 19 : ℝ)) +
            (17 / 19 : ℝ) * (-Real.log (1 - 2 / 19 : ℝ)) := by ring
      _ = (2 / 19 : ℝ) * Real.log (19 / 2 : ℝ) + (17 / 19 : ℝ) * Real.log (19 / 17 : ℝ) := by
          rw [hinv1, hinv2]
  rw [hnum, mul_div_assoc', div_lt_one hlog2_pos]
  nlinarith

/-- **Principal Declaration 4 (`kappa13_and_subquadratic_linear_defect_corollaries`):**
1. **`κ = 13` (`O(S ^ 14)`) linear-defect exclusion:** `14 * binEntropy (1 / 120) < 1`, and
   for every `C₀ ≥ 1` there exists `S₀` such that every primitive non-trivial positive cycle
   of period `S ≥ S₀` in `[3, 2 * C₀ * S ^ 14)` differs from every equal-weight mechanical word
   at strictly more than `⌊(1 / 240) * S⌋` positions.
2. **Subquadratic (`O(S ^ 2)`) linear-defect exclusion:** `2 * binEntropy (2 / 19) < 1`, and
   for every `C₀ ≥ 1` there exists `S₀` such that every primitive non-trivial positive cycle
   of period `S ≥ S₀` in `[3, 2 * C₀ * S ^ 2)` differs from every equal-weight mechanical word
   at strictly more than `⌊(1 / 19) * S⌋` positions.
3. **Non-vacuity above `2 ^ 27`:** At `S = 2 ^ 28 > 2 ^ 27`, both linear defect budgets satisfy
   `10 ^ 6 < ⌊(1 / 240) * S⌋` and `10 ^ 7 < ⌊(1 / 19) * S⌋`. -/
theorem kappa13_and_subquadratic_linear_defect_corollaries :
    ((14 : ℝ) * binEntropy (1 / 120 : ℝ) < 1 ∧
      ∀ C₀ : ℕ, 1 ≤ C₀ →
        ∃ S₀ : ℕ, ∀ (S x₀ b : ℕ), S₀ ≤ S → 3 ≤ x₀ → b < S →
          iterShortcut S x₀ = x₀ →
          (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
          (∀ s < S, iterShortcut s x₀ < 2 * (C₀ * S ^ 14)) →
          Nat.floor ((1 / 240 : ℝ) * (S : ℝ)) <
            ((Finset.range S).filter (fun i =>
              wordAt (parityVec S x₀) i ≠
                mechModBit (shortcutOnes (parityVec S x₀)) S b i)).card) ∧
    ((2 : ℝ) * binEntropy (2 / 19 : ℝ) < 1 ∧
      ∀ C₀ : ℕ, 1 ≤ C₀ →
        ∃ S₀ : ℕ, ∀ (S x₀ b : ℕ), S₀ ≤ S → 3 ≤ x₀ → b < S →
          iterShortcut S x₀ = x₀ →
          (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
          (∀ s < S, iterShortcut s x₀ < 2 * (C₀ * S ^ 2)) →
          Nat.floor ((1 / 19 : ℝ) * (S : ℝ)) <
            ((Finset.range S).filter (fun i =>
              wordAt (parityVec S x₀) i ≠
                mechModBit (shortcutOnes (parityVec S x₀)) S b i)).card) ∧
    (2 ^ 27 < 2 ^ 28 ∧
      10 ^ 6 < Nat.floor ((1 / 240 : ℝ) * ((2 ^ 28 : ℕ) : ℝ)) ∧
      10 ^ 7 < Nat.floor ((1 / 19 : ℝ) * ((2 ^ 28 : ℕ) : ℝ))) := by
  have h14 := linDef_fourteen_mul_binEntropy_lt_one
  have h2 := linDef_two_mul_binEntropy_lt_one
  have h14_simp : (14 : ℝ) * binEntropy (1 / 120 : ℝ) < 1 := by
    rwa [show 2 * (1 / 240 : ℝ) = 1 / 120 by norm_num] at h14
  have h2_simp : (2 : ℝ) * binEntropy (2 / 19 : ℝ) < 1 := by
    rwa [show 2 * (1 / 19 : ℝ) = 2 / 19 by norm_num] at h2
  refine ⟨⟨h14_simp, fun C₀ hC0 => ?_⟩, ⟨h2_simp, fun C₀ hC0 => ?_⟩, ⟨by decide, ?_, ?_⟩⟩
  · exact parametric_linear_sturmian_defect_poly_box_finiteness 14 C₀ (by decide) hC0
      (1 / 240 : ℝ) (by norm_num) (by norm_num) (by exact_mod_cast h14)
  · exact parametric_linear_sturmian_defect_poly_box_finiteness 2 C₀ (by decide) hC0
      (1 / 19 : ℝ) (by norm_num) (by norm_num) (by exact_mod_cast h2)
  · have hle : 10 ^ 6 + 1 ≤ Nat.floor ((1 / 240 : ℝ) * ((2 ^ 28 : ℕ) : ℝ)) :=
      Nat.le_floor (by norm_num)
    omega
  · have hle : 10 ^ 7 + 1 ≤ Nat.floor ((1 / 19 : ℝ) * ((2 ^ 28 : ℕ) : ℝ)) :=
      Nat.le_floor (by norm_num)
    omega

end CollatzAnalytic.LinearDefectPolyBoxExclusion
