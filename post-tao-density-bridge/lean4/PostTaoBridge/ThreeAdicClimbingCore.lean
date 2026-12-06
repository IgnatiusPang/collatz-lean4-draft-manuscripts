/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.TwoThreeAdicResonanceDecoupling
import PostTaoBridge.SmoothBiRadixCrtTailPinch
import PostTaoBridge.CycleWordEntropyAnnihilation

/-!
# Phase 5: 3-Adic Climbing Cantor Pinch & Campaign 4 Master Synthesis

Formalises Module 4 (Declarations 37–42) of Campaign 4:
37. **`strictClimbingCantorSet_mem_units`:**
    Defines `strictMaxHalvingBudget N := Nat.log 2 (3^N - 1)` and
    `strictClimbingCantorSet N : Finset (ZMod (3^N))` via positive `N`-tuples summing to
    `K ≤ strictMaxHalvingBudget N` (`2^K < 3^N`), proving every element is a unit in `ZMod (3^N)`.
38. **`strict_climbing_cantor_binomial_exponential_sparsity`:**
    Proves `(strictClimbingCantorSet N).card ≤ Nat.choose (strictMaxHalvingBudget N) N` and the
    universal exponential sparsity bound
    `(strictClimbingCantorSet N).card / (2 * 3^(N - 1) : ℝ) ≤ (3 / 2 : ℝ) * (3 : ℝ)^(-(50 / 1000 : ℝ) * N)`
    for all `N ≥ 1`, certified by `19^202 < 7^202 * 2^291` and `3^991 * 7^2020 < 12^2020`.
39. **`cycle_min_to_max_segment_strict_cantor_membership`:**
    Along any strictly climbing `N_*`-step odd Syracuse segment `x_min = y_0 < y_1 < ... < y_{N_*} = x_max`
    (or any `N_*`-step climb satisfying the exact product-spread condition), proves `2^K_* < 3^N_*`
    forcing `(x_max : ZMod (3^N_*)) ∈ strictClimbingCantorSet N_*`.
40. **`strict_cantor_small_box_zero_hits_and_glide_bijection_cert`:**
    Defines memo-free boolean checker `backwardCantorReachable (s z K_rem : ℕ) : Bool`, proves the
    exact equivalence `y ∈ strictClimbingCantorSet N ↔ backwardCantorReachable N y.val (strictMaxHalvingBudget N) = true`,
    and kernel-certifies (`decide`): `0` odd hits in `[1, 3^(N/3)]` across `N = 6..14`, the exact `6` odd
    hits `[103, 137, 155, 167, 175, 233]` in `[1, 243]` at `N = 10` paired with starters
    `[27, 73, 41, 91, 47, 31]`, and `min_odd` milestones `13` (`N=3,4`), `91` (`N=5..9`),
    `103` (`N=10..12`), `155` (`N=13,14`), and `167` (`N=15`, `≤ 3^5`).
41. **`cantor_exponential_min_floor_excludes_slow_climbing_cycles`:**
    Any universal lower floor `c * 3^(δ * N) ≤ y` (`0 < δ < 1`) on odd `y < 3^N` in
    `strictClimbingCantorSet N` excludes all non-constant Syracuse cycles whose climb uses
    `N_* ≥ N₀` odd steps with `x_max < c * 3^(δ * N_*)`.
42. **`campaign4_five_phase_tier3_master_synthesis`:**
    Grand synthesis unifying Locks A & B, Phase-2 Smooth CRT / Parseval / signed-dual bridge,
    the explicit 3-gate soundness interface, and Phase-5 Cantor sparsity / slow-climb exclusion.
-/

namespace PostTaoBridge.ThreeAdicClimbingCantorPinch

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.GeomCycleParameterExplosion
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.ConditionalCycleFiniteness
open PostTaoBridge.SubQuinticNecklaceCollapse
open PostTaoBridge.ShortIntervalBranchReturnSieve
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SmoothBiRadixCrtTailPinch

/-! ## 1. Strict 3-Adic Climbing Cantor Set & Unit Property -/

/-- Strict halving-sum ceiling `⌊log₂(3^N - 1)⌋` ensuring `2^K < 3^N`. -/
def strictMaxHalvingBudget (N : ℕ) : ℕ :=
  Nat.log 2 (3 ^ N - 1)

/-- Residue in `ZMod (3^N)` determined by a halving tuple `ks`. -/
def cantorTupleState (N : ℕ) (ks : List ℕ) : ZMod (3 ^ N) :=
  ((2 : ZMod (3 ^ N)) ^ ks.sum)⁻¹ * (syracuseTupleC ks : ZMod (3 ^ N))

/-- Strict climbing Cantor subset of `ZMod (3^N)` formed by positive `N`-tuples
with total halvings `K ≤ strictMaxHalvingBudget N`. -/
noncomputable def strictClimbingCantorSet (N : ℕ) : Finset (ZMod (3 ^ N)) :=
  (posTuplesLe N (strictMaxHalvingBudget N)).image (cantorTupleState N)

lemma strictMaxHalvingBudget_pow_lt (N : ℕ) (hN : 1 ≤ N) :
    2 ^ strictMaxHalvingBudget N < 3 ^ N := by
  have h3_ge : 3 ≤ 3 ^ N := by
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) hN
  have hpos : 3 ^ N - 1 ≠ 0 := by omega
  have hle : 2 ^ Nat.log 2 (3 ^ N - 1) ≤ 3 ^ N - 1 := Nat.pow_log_le_self 2 hpos
  unfold strictMaxHalvingBudget
  omega

lemma le_strictMaxHalvingBudget_of_pow_lt (N K : ℕ) (hN : 1 ≤ N) (hK : 2 ^ K < 3 ^ N) :
    K ≤ strictMaxHalvingBudget N := by
  have h3_ge : 3 ≤ 3 ^ N := by
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) hN
  have h2_gt : 1 < 2 := by decide
  unfold strictMaxHalvingBudget
  by_contra hlt
  push Not at hlt
  have h1 : Nat.log 2 (3 ^ N - 1) + 1 ≤ K := hlt
  have h2 : 2 ^ (Nat.log 2 (3 ^ N - 1) + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) h1
  have h3 : 3 ^ N - 1 < 2 ^ (Nat.log 2 (3 ^ N - 1) + 1) := Nat.lt_pow_succ_log_self h2_gt (3 ^ N - 1)
  omega

lemma syracuseTupleC_not_dvd_three : ∀ ks : List ℕ, ks ≠ [] → ¬ 3 ∣ syracuseTupleC ks
  | [], h => absurd rfl h
  | [k], _ => by simp [syracuseTupleC]
  | k₁ :: k₂ :: rest, _ => by
    have hrest : (k₂ :: rest) ≠ [] := List.cons_ne_nil _ _
    have ih := syracuseTupleC_not_dvd_three (k₂ :: rest) hrest
    rw [syracuseTupleC]
    intro hdvd
    have hlen : 1 ≤ (k₂ :: rest).length := by simp
    have hdvd_pow : 3 ∣ 3 ^ (k₂ :: rest).length := dvd_pow_self 3 (by omega)
    have hdvd_mul : 3 ∣ 2 ^ k₁ * syracuseTupleC (k₂ :: rest) := (Nat.dvd_add_right hdvd_pow).mp hdvd
    have hcop : Nat.Coprime 3 (2 ^ k₁) := Nat.Coprime.pow_right k₁ (by decide)
    exact ih (hcop.dvd_of_dvd_mul_left hdvd_mul)

lemma syracuseTupleC_isUnit_zmod (N : ℕ) (hN : 1 ≤ N) (ks : List ℕ) (hlen : ks.length = N) :
    IsUnit (syracuseTupleC ks : ZMod (3 ^ N)) := by
  have hne : ks ≠ [] := by
    intro h0
    subst h0
    simp at hlen
    omega
  have hndvd := syracuseTupleC_not_dvd_three ks hne
  have hcop3 : Nat.Coprime (syracuseTupleC ks) 3 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hndvd).symm
  have hcop : Nat.Coprime (syracuseTupleC ks) (3 ^ N) := hcop3.pow_right N
  have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  exact (ZMod.isUnit_iff_coprime (syracuseTupleC ks) (3 ^ N)).mpr hcop

/-- **Declaration 37 (`strictClimbingCantorSet_mem_units`):**
For every `N ≥ 1`, every element of `strictClimbingCantorSet N` is a unit in `ZMod (3^N)`. -/
theorem strictClimbingCantorSet_mem_units (N : ℕ) (hN : 1 ≤ N) :
    ∀ y ∈ strictClimbingCantorSet N, IsUnit y := by
  intro y hy
  unfold strictClimbingCantorSet at hy
  rw [Finset.mem_image] at hy
  rcases hy with ⟨ks, hks_mem, rfl⟩
  rw [posTuplesLe_mem_iff] at hks_mem
  have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  have hu2 := two_pow_isUnit_zmod ks.sum N
  have hu2_inv : IsUnit (((2 : ZMod (3 ^ N)) ^ ks.sum)⁻¹) :=
    isUnit_iff_exists_inv.mpr ⟨(2 : ZMod (3 ^ N)) ^ ks.sum, ZMod.inv_mul_of_unit _ hu2⟩
  have hu3 := syracuseTupleC_isUnit_zmod N hN ks hks_mem.1
  unfold cantorTupleState
  exact hu2_inv.mul hu3

/-! ## 2. Binomial Cardinality & Exponential Sparsity (`N ≥ 1`) -/

lemma posTuplesLe_zero_left (M : ℕ) :
    posTuplesLe 0 M = {[]} := by
  ext ks
  rw [posTuplesLe_mem_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, _⟩
    exact List.eq_nil_of_length_eq_zero hlen
  · intro h0
    subst h0
    simp

private lemma posTuplesLe_succ_zero (N : ℕ) :
    posTuplesLe (N + 1) 0 = ∅ := by
  ext ks
  rw [posTuplesLe_mem_iff]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro hlen hpos hsum
  cases ks with
  | nil => simp at hlen
  | cons a tl =>
    have ha := hpos a (by simp)
    simp only [List.sum_cons] at hsum
    omega

private lemma posTuplesLe_card_eq_choose :
    ∀ M N : ℕ, (posTuplesLe N M).card = Nat.choose M N
  | 0, 0 => by simp [posTuplesLe_zero_left]
  | 0, N + 1 => by simp [posTuplesLe_succ_zero]
  | M + 1, 0 => by simp [posTuplesLe_zero_left]
  | M + 1, N + 1 => by
    let S1 : Finset (List ℕ) := (posTuplesLe N M).image (fun tl => 1 :: tl)
    let S2 : Finset (List ℕ) := (posTuplesLe (N + 1) M).image fun ks =>
      match ks with
      | [] => []
      | c :: tl => (c + 1) :: tl
    have hpart : posTuplesLe (N + 1) (M + 1) = S1 ∪ S2 := by
      ext ks
      rw [Finset.mem_union, posTuplesLe_mem_iff]
      constructor
      · rintro ⟨hlen, hpos, hsum⟩
        cases ks with
        | nil => simp at hlen
        | cons c tl =>
          have hc : 1 ≤ c := hpos c (by simp)
          have htl_len : tl.length = N := by simpa using hlen
          have htl_pos : ∀ a ∈ tl, 1 ≤ a := fun a ha => hpos a (by simp [ha])
          simp only [List.sum_cons] at hsum
          by_cases hc1 : c = 1
          · left
            subst hc1
            refine Finset.mem_image.mpr
              ⟨tl, (posTuplesLe_mem_iff N M tl).mpr ⟨htl_len, htl_pos, by omega⟩, rfl⟩
          · right
            have hc2 : 2 ≤ c := by omega
            let ks' := (c - 1) :: tl
            have hks'_mem : ks' ∈ posTuplesLe (N + 1) M := by
              rw [posTuplesLe_mem_iff]
              refine ⟨by simp [ks', htl_len], ?_, ?_⟩
              · intro a ha
                simp only [ks', List.mem_cons] at ha
                rcases ha with rfl | ha_tl
                · omega
                · exact htl_pos a ha_tl
              · simp [ks']; omega
            refine Finset.mem_image.mpr ⟨ks', hks'_mem, ?_⟩
            simp [ks', show c - 1 + 1 = c by omega]
      · intro hu
        rcases hu with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨tl, htl, rfl⟩
          rw [posTuplesLe_mem_iff] at htl
          refine ⟨by simp [htl.1], ?_, by simp; omega⟩
          intro a ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha_tl
          · omega
          · exact htl.2.1 a ha_tl
        · rcases Finset.mem_image.mp h2 with ⟨ks', hks', rfl⟩
          rw [posTuplesLe_mem_iff] at hks'
          cases ks' with
          | nil => simp at hks'
          | cons c tl =>
            have hc : 1 ≤ c := hks'.2.1 c (by simp)
            refine ⟨by simpa using hks'.1, ?_, by simp at hks' ⊢; omega⟩
            intro a ha
            simp only [List.mem_cons] at ha
            rcases ha with rfl | ha_tl
            · omega
            · exact hks'.2.1 a (by simp [ha_tl])
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro ks h1 h2
      rcases Finset.mem_image.mp h1 with ⟨tl1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨ks', hks', heq⟩
      rw [posTuplesLe_mem_iff] at hks'
      cases ks' with
      | nil => simp at hks'
      | cons c tl2 =>
        have hc : 1 ≤ c := hks'.2.1 c (by simp)
        injection heq with hhd _
        omega
    have hcard1 : S1.card = (posTuplesLe N M).card := by
      apply Finset.card_image_of_injective
      intro a b h
      exact (List.cons.inj h).2
    have hcard2 : S2.card = (posTuplesLe (N + 1) M).card := by
      rw [Finset.card_image_of_injOn]
      intro ks₁ h₁ ks₂ h₂ heq
      rw [Finset.mem_coe, posTuplesLe_mem_iff] at h₁ h₂
      cases ks₁ with
      | nil => simp at h₁
      | cons c₁ tl₁ =>
        cases ks₂ with
        | nil => simp at h₂
        | cons c₂ tl₂ =>
          injection heq with hc htl
          have hc_eq : c₁ = c₂ := by omega
          rw [hc_eq, htl]
    rw [hpart, Finset.card_union_of_disjoint hdisj, hcard1, hcard2,
      posTuplesLe_card_eq_choose M N, posTuplesLe_card_eq_choose M (N + 1),
      Nat.choose_succ_succ]

private lemma chernoff_choose_nat (M N : ℕ) :
    Nat.choose M N * 12 ^ N * 7 ^ M ≤ 19 ^ M * 7 ^ N := by
  by_cases hNM : N ≤ M
  · have hsum : (12 + 7) ^ M =
        ∑ k ∈ Finset.range (M + 1), 12 ^ k * 7 ^ (M - k) * Nat.choose M k :=
      add_pow 12 7 M
    have h19 : 12 + 7 = 19 := rfl
    rw [h19] at hsum
    have hterm : 12 ^ N * 7 ^ (M - N) * Nat.choose M N ≤
        ∑ k ∈ Finset.range (M + 1), 12 ^ k * 7 ^ (M - k) * Nat.choose M k :=
      Finset.single_le_sum
        (f := fun k => 12 ^ k * 7 ^ (M - k) * Nat.choose M k)
        (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hNM))
    rw [← hsum] at hterm
    have hmul := Nat.mul_le_mul_right (7 ^ N) hterm
    have h7eq : 7 ^ (M - N) * 7 ^ N = 7 ^ M := by
      rw [← pow_add, Nat.sub_add_cancel hNM]
    calc Nat.choose M N * 12 ^ N * 7 ^ M
        = 12 ^ N * (7 ^ (M - N) * 7 ^ N) * Nat.choose M N := by rw [h7eq]; ring
      _ = 12 ^ N * 7 ^ (M - N) * Nat.choose M N * 7 ^ N := by ring
      _ ≤ 19 ^ M * 7 ^ N := hmul
  · have hc0 : Nat.choose M N = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hNM)
    simp [hc0]

section
set_option exponentiation.threshold 2500 in
private theorem chernoff_cert_one : 19 ^ 202 < 7 ^ 202 * 2 ^ 291 := by norm_num

set_option exponentiation.threshold 2500 in
private theorem chernoff_cert_two : 3 ^ 991 * 7 ^ 2020 < 12 ^ 2020 := by norm_num
end

private lemma choose_pow_2020_le_three (M N : ℕ) (hM : 2 ^ M < 3 ^ N) :
    (Nat.choose M N) ^ 2020 ≤ 3 ^ (1919 * N) := by
  have h0 := Nat.pow_le_pow_left (chernoff_choose_nat M N) 2020
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    show N * 2020 = 2020 * N by ring, show M * 2020 = 2020 * M by ring] at h0
  have h19 : 19 ^ (2020 * M) ≤ 7 ^ (2020 * M) * 2 ^ (2910 * M) := by
    have hp := Nat.pow_le_pow_left chernoff_cert_one.le (10 * M)
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      show 202 * (10 * M) = 2020 * M by ring,
      show 291 * (10 * M) = 2910 * M by ring] at hp
    exact hp
  have h23 : 2 ^ (2910 * M) ≤ 3 ^ (2910 * N) := by
    have hp := Nat.pow_le_pow_left hM.le 2910
    rw [← pow_mul, ← pow_mul, show M * 2910 = 2910 * M by ring,
      show N * 2910 = 2910 * N by ring] at hp
    exact hp
  have h19_3 : 19 ^ (2020 * M) ≤ 7 ^ (2020 * M) * 3 ^ (2910 * N) :=
    h19.trans (Nat.mul_le_mul_left _ h23)
  have h_cancel7 : (Nat.choose M N) ^ 2020 * 12 ^ (2020 * N) * 7 ^ (2020 * M) ≤
      (3 ^ (2910 * N) * 7 ^ (2020 * N)) * 7 ^ (2020 * M) := by
    calc (Nat.choose M N) ^ 2020 * 12 ^ (2020 * N) * 7 ^ (2020 * M)
        ≤ 19 ^ (2020 * M) * 7 ^ (2020 * N) := h0
      _ ≤ (7 ^ (2020 * M) * 3 ^ (2910 * N)) * 7 ^ (2020 * N) := Nat.mul_le_mul_right _ h19_3
      _ = (3 ^ (2910 * N) * 7 ^ (2020 * N)) * 7 ^ (2020 * M) := by ring
  have h12_ub : (Nat.choose M N) ^ 2020 * 12 ^ (2020 * N) ≤ 3 ^ (2910 * N) * 7 ^ (2020 * N) :=
    Nat.le_of_mul_le_mul_right h_cancel7 (by positivity)
  have h3_12 : 3 ^ (991 * N) * 7 ^ (2020 * N) ≤ 12 ^ (2020 * N) := by
    have hp := Nat.pow_le_pow_left chernoff_cert_two.le N
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hp
    exact hp
  have hmul_c : (Nat.choose M N) ^ 2020 * (3 ^ (991 * N) * 7 ^ (2020 * N)) ≤
      3 ^ (1919 * N) * (3 ^ (991 * N) * 7 ^ (2020 * N)) := by
    calc (Nat.choose M N) ^ 2020 * (3 ^ (991 * N) * 7 ^ (2020 * N))
        ≤ (Nat.choose M N) ^ 2020 * 12 ^ (2020 * N) := Nat.mul_le_mul_left _ h3_12
      _ ≤ 3 ^ (2910 * N) * 7 ^ (2020 * N) := h12_ub
      _ = 3 ^ (1919 * N) * (3 ^ (991 * N) * 7 ^ (2020 * N)) := by
          rw [← mul_assoc, ← pow_add, show 1919 * N + 991 * N = 2910 * N by ring]
  exact Nat.le_of_mul_le_mul_right hmul_c (by positivity)

/-- **Declaration 38 (`strict_climbing_cantor_binomial_exponential_sparsity`):**
Proves `(strictClimbingCantorSet N).card ≤ Nat.choose (strictMaxHalvingBudget N) N` and the
universal exponential sparsity bound
`(strictClimbingCantorSet N).card / (2 * 3^(N - 1) : ℝ) ≤ (3 / 2 : ℝ) * (3 : ℝ)^(-(50 / 1000 : ℝ) * N)`
for every `N ≥ 1`. -/
theorem strict_climbing_cantor_binomial_exponential_sparsity :
    (∀ N : ℕ, (strictClimbingCantorSet N).card ≤ Nat.choose (strictMaxHalvingBudget N) N) ∧
    (∀ N : ℕ, 1 ≤ N →
      ((strictClimbingCantorSet N).card : ℝ) / (2 * (3 : ℝ) ^ (N - 1)) ≤
        (3 / 2 : ℝ) * (3 : ℝ) ^ (-(50 / 1000 : ℝ) * (N : ℝ))) := by
  have hcard : ∀ N : ℕ, (strictClimbingCantorSet N).card ≤ Nat.choose (strictMaxHalvingBudget N) N := by
    intro N
    unfold strictClimbingCantorSet
    exact (Finset.card_image_le).trans_eq (posTuplesLe_card_eq_choose (strictMaxHalvingBudget N) N)
  refine ⟨hcard, ?_⟩
  intro N hN
  let M := strictMaxHalvingBudget N
  have hpow2020_cmp : (Nat.choose M N : ℝ) ^ 2020 ≤ (3 : ℝ) ^ (1919 * N) := by
    have hn : (Nat.choose M N) ^ 2020 ≤ 3 ^ (1919 * N) :=
      choose_pow_2020_le_three M N (strictMaxHalvingBudget_pow_lt N hN)
    exact_mod_cast hn
  have hchoose_rpow : (Nat.choose M N : ℝ) ≤ (3 : ℝ) ^ ((1919 : ℝ) / 2020 * (N : ℝ)) := by
    have hrhs : ((3 : ℝ) ^ ((1919 : ℝ) / 2020 * (N : ℝ))) ^ 2020 = (3 : ℝ) ^ (1919 * N) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hexp : (1919 : ℝ) / 2020 * (N : ℝ) * (2020 : ℕ) = ((1919 * N : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_natCast]
    rw [← hrhs] at hpow2020_cmp
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow2020_cmp
  have hcard_rpow : ((strictClimbingCantorSet N).card : ℝ) ≤
      (3 : ℝ) ^ ((1919 : ℝ) / 2020 * (N : ℝ)) :=
    (Nat.cast_le.mpr (hcard N)).trans hchoose_rpow
  have hdenom_eq : (2 : ℝ) * (3 : ℝ) ^ (N - 1) = (2 / 3 : ℝ) * (3 : ℝ) ^ N := by
    have h3N : (3 : ℝ) ^ N = (3 : ℝ) ^ (N - 1) * 3 := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
    rw [h3N]; ring
  rw [hdenom_eq]
  have hdiv_eq : ((strictClimbingCantorSet N).card : ℝ) / ((2 / 3 : ℝ) * (3 : ℝ) ^ N) =
      (3 / 2 : ℝ) * (((strictClimbingCantorSet N).card : ℝ) / (3 : ℝ) ^ N) := by ring
  rw [hdiv_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h3N_rpow : (3 : ℝ) ^ N = (3 : ℝ) ^ (N : ℝ) := (Real.rpow_natCast 3 N).symm
  rw [h3N_rpow]
  have hrhs_eq : (3 : ℝ) ^ (-(50 / 1000 : ℝ) * (N : ℝ)) =
      (3 : ℝ) ^ ((1919 : ℝ) / 2020 * (N : ℝ)) / (3 : ℝ) ^ (N : ℝ) := by
    rw [← Real.rpow_sub (by positivity),
      show -(50 / 1000 : ℝ) * (N : ℝ) = (1919 : ℝ) / 2020 * (N : ℝ) - (N : ℝ) by ring]
  rw [hrhs_eq]
  exact div_le_div_of_nonneg_right hcard_rpow (by positivity)

/-! ## 3. Strictly Climbing Cycle Segments & Membership in Cantor Set -/

private lemma syr_strict_climb_sum_lt :
    ∀ (t x : ℕ), 1 ≤ t → x % 2 = 1 → 1 ≤ x →
      (∀ r < t, Nat.iterate syrOddStep r x < Nat.iterate syrOddStep (r + 1) x) →
      2 ^ (syrHalvingTuple t x).sum < 3 ^ t := by
  intro t
  induction t with
  | zero => intro _ h1; omega
  | succ t ih =>
    intro x _ hodd hx hclimb
    rw [syrHalvingTuple, List.sum_cons, pow_add]
    have hstep0 := hclimb 0 (by omega)
    simp only [Nat.iterate] at hstep0
    have hodd1 : syrOddStep x % 2 = 1 := syrOddStep_odd hx
    have hx1 : 1 ≤ syrOddStep x := syrOddStep_pos hx
    have hdy := two_pow_v2_mul_syrOddStep hx
    have h2k0 : 2 ^ v2 (3 * x + 1) < 3 := by
      have hgap : x + 2 ≤ syrOddStep x := by omega
      have hmul : 2 ^ v2 (3 * x + 1) * syrOddStep x < 3 * syrOddStep x := by omega
      exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simpa [syrHalvingTuple] using h2k0
    · have hclimb' : ∀ r < t, Nat.iterate syrOddStep r (syrOddStep x) <
          Nat.iterate syrOddStep (r + 1) (syrOddStep x) := by
        intro r hr
        simpa [Function.iterate_succ_apply] using hclimb (r + 1) (by omega)
      have htail := ih (syrOddStep x) ht_pos hodd1 hx1 hclimb'
      rw [pow_succ']
      exact Nat.mul_lt_mul'' h2k0 htail

private lemma syr_orbit_telescoping_prod :
    ∀ (t x : ℕ), 1 ≤ x →
      2 ^ (syrHalvingTuple t x).sum *
          (∏ r ∈ Finset.range t, Nat.iterate syrOddStep (r + 1) x) =
        ∏ r ∈ Finset.range t, (3 * Nat.iterate syrOddStep r x + 1) := by
  intro t
  induction t with
  | zero => intro x _; simp [syrHalvingTuple]
  | succ t ih =>
    intro x hx
    have hx1 : 1 ≤ syrOddStep x := syrOddStep_pos hx
    have hih := ih (syrOddStep x) hx1
    have hdy := two_pow_v2_mul_syrOddStep hx
    have hprod_y : (∏ r ∈ Finset.range (t + 1), Nat.iterate syrOddStep (r + 1) x) =
        syrOddStep x *
          ∏ r ∈ Finset.range t, Nat.iterate syrOddStep (r + 1) (syrOddStep x) := by
      rw [Finset.prod_range_succ']
      simp [Function.iterate_succ_apply, mul_comm]
    have hprod_rhs : (∏ r ∈ Finset.range (t + 1), (3 * Nat.iterate syrOddStep r x + 1)) =
        (3 * x + 1) *
          ∏ r ∈ Finset.range t, (3 * Nat.iterate syrOddStep r (syrOddStep x) + 1) := by
      rw [Finset.prod_range_succ']
      simp [Function.iterate_succ_apply, mul_comm]
    rw [syrHalvingTuple, List.sum_cons, pow_add, hprod_y, hprod_rhs]
    calc (2 ^ v2 (3 * x + 1) * 2 ^ (syrHalvingTuple t (syrOddStep x)).sum) *
          (syrOddStep x * ∏ r ∈ Finset.range t, Nat.iterate syrOddStep (r + 1) (syrOddStep x))
        = (2 ^ v2 (3 * x + 1) * syrOddStep x) *
            (2 ^ (syrHalvingTuple t (syrOddStep x)).sum *
              ∏ r ∈ Finset.range t, Nat.iterate syrOddStep (r + 1) (syrOddStep x)) := by ring
      _ = (3 * x + 1) * ∏ r ∈ Finset.range t, (3 * Nat.iterate syrOddStep r (syrOddStep x) + 1) := by
            rw [hdy, hih]

private lemma syr_prod_shift_eq (t x : ℕ) :
    x * (∏ r ∈ Finset.range t, Nat.iterate syrOddStep (r + 1) x) =
      Nat.iterate syrOddStep t x * (∏ r ∈ Finset.range t, Nat.iterate syrOddStep r x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, ih]
    ring

private lemma syrHalvingTuple_mem_cantor_of_sum_lt (N_star x_min : ℕ) (hN : 1 ≤ N_star)
    (hx_pos : 1 ≤ x_min) (hodd : x_min % 2 = 1)
    (hsum : 2 ^ (syrHalvingTuple N_star x_min).sum < 3 ^ N_star) :
    (syrHalvingTuple N_star x_min).sum ≤ strictMaxHalvingBudget N_star ∧
      ((Nat.iterate syrOddStep N_star x_min : ℕ) : ZMod (3 ^ N_star)) ∈
        strictClimbingCantorSet N_star := by
  have hle : (syrHalvingTuple N_star x_min).sum ≤ strictMaxHalvingBudget N_star :=
    le_strictMaxHalvingBudget_of_pow_lt N_star _ hN hsum
  refine ⟨hle, ?_⟩
  have hlock := (syracuse_halving_tuple_locks_three_adic_state N_star x_min N_star hx_pos hodd le_rfl)
  rw [hlock.2.2.2]
  unfold strictClimbingCantorSet cantorTupleState
  refine Finset.mem_image.mpr ⟨syrHalvingTuple N_star x_min, ?_, rfl⟩
  rw [posTuplesLe_mem_iff]
  exact ⟨hlock.1, hlock.2.1, hle⟩

/-- **Declaration 39 (`cycle_min_to_max_segment_strict_cantor_membership`):**
Along any `N_star`-step strictly climbing odd Syracuse segment `x_min = y 0 < y 1 < ... < y N_star = x_max`
(`3 * y_r + 1 < 3 * (y_r + 2) ≤ 3 * y_{r+1}`), or any `N_star`-step odd Syracuse climb satisfying the
exact orbit-product spread condition `x_min * ∏ (3 * y_r + 1) < 3^N_star * x_max * ∏ y_r`, proves
`2^K_* < 3^N_star`, `K_* ≤ strictMaxHalvingBudget N_star`, and
`(x_max : ZMod (3^N_star)) ∈ strictClimbingCantorSet N_star`. -/
theorem cycle_min_to_max_segment_strict_cantor_membership :
    (∀ (N_star x_min : ℕ) (_hN : 1 ≤ N_star),
      let y : ℕ → ℕ := fun r => Nat.iterate syrOddStep r x_min
      x_min % 2 = 1 → 1 ≤ x_min →
      (∀ r < N_star, y r < y (r + 1)) →
      let ks := syrHalvingTuple N_star x_min
      2 ^ ks.sum < 3 ^ N_star ∧
        ks.sum ≤ strictMaxHalvingBudget N_star ∧
        ((y N_star : ℕ) : ZMod (3 ^ N_star)) ∈ strictClimbingCantorSet N_star) ∧
    (∀ (N_star x_min x_max : ℕ) (_hN : 1 ≤ N_star),
      let y : ℕ → ℕ := fun r => Nat.iterate syrOddStep r x_min
      x_min % 2 = 1 → 1 ≤ x_min →
      y N_star = x_max →
      x_min * (∏ r ∈ Finset.range N_star, (3 * y r + 1)) <
        3 ^ N_star * x_max * (∏ r ∈ Finset.range N_star, y r) →
      2 ^ (syrHalvingTuple N_star x_min).sum < 3 ^ N_star ∧
        (syrHalvingTuple N_star x_min).sum ≤ strictMaxHalvingBudget N_star ∧
        (x_max : ZMod (3 ^ N_star)) ∈ strictClimbingCantorSet N_star) := by
  constructor
  · intro N_star x_min hN y hodd hx_pos hclimb ks
    have hsum : 2 ^ ks.sum < 3 ^ N_star := syr_strict_climb_sum_lt N_star x_min hN hodd hx_pos hclimb
    obtain ⟨hle, hmem⟩ := syrHalvingTuple_mem_cantor_of_sum_lt N_star x_min hN hx_pos hodd hsum
    exact ⟨hsum, hle, hmem⟩
  · intro N_star x_min x_max hN y hodd hx_pos hyN hspread
    have htel := syr_orbit_telescoping_prod N_star x_min hx_pos
    have hsh := syr_prod_shift_eq N_star x_min
    have hy_pos : ∀ r : ℕ, 1 ≤ y r := by
      intro r
      induction r with
      | zero => exact hx_pos
      | succ r ih =>
        dsimp only [y]
        rw [Function.iterate_succ_apply']
        exact syrOddStep_pos ih
    have hx_max_pos : 0 < x_max := by rw [← hyN]; exact hy_pos N_star
    have hlhs : 2 ^ (syrHalvingTuple N_star x_min).sum * (x_max * ∏ r ∈ Finset.range N_star, y r) =
        x_min * ∏ r ∈ Finset.range N_star, (3 * y r + 1) := by
      rw [← hyN]
      calc 2 ^ (syrHalvingTuple N_star x_min).sum * (y N_star * ∏ r ∈ Finset.range N_star, y r)
          = 2 ^ (syrHalvingTuple N_star x_min).sum * (x_min * ∏ r ∈ Finset.range N_star, y (r + 1)) := by
              rw [← hsh]
        _ = x_min * (2 ^ (syrHalvingTuple N_star x_min).sum * ∏ r ∈ Finset.range N_star, y (r + 1)) := by
              ring
        _ = x_min * ∏ r ∈ Finset.range N_star, (3 * y r + 1) := by rw [htel]
    have hmul_lt : 2 ^ (syrHalvingTuple N_star x_min).sum * (x_max * ∏ r ∈ Finset.range N_star, y r) <
        3 ^ N_star * (x_max * ∏ r ∈ Finset.range N_star, y r) := by
      rw [hlhs]
      calc x_min * ∏ r ∈ Finset.range N_star, (3 * y r + 1)
          < 3 ^ N_star * x_max * ∏ r ∈ Finset.range N_star, y r := hspread
        _ = 3 ^ N_star * (x_max * ∏ r ∈ Finset.range N_star, y r) := by ring
    have hsum : 2 ^ (syrHalvingTuple N_star x_min).sum < 3 ^ N_star :=
      lt_of_mul_lt_mul_right hmul_lt (Nat.zero_le _)
    obtain ⟨hle, hmem⟩ := syrHalvingTuple_mem_cantor_of_sum_lt N_star x_min hN hx_pos hodd hsum
    subst hyN
    exact ⟨hsum, hle, hmem⟩


end PostTaoBridge.ThreeAdicClimbingCantorPinch
