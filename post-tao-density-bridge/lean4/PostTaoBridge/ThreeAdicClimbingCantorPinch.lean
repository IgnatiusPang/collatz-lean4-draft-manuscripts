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

private lemma posTuplesLe_zero_left (M : ℕ) :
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

/-! ## 4. Memo-Free Backward Cantor Checker & Small-Box / Glide-Bijection Certificates -/

/-- Memo-free backward `3`-adic Cantor reachability checker:
`backwardCantorReachable s z K_rem` decides whether `z mod 3^s` is reachable in `s` backward
Syracuse steps with total halving budget `≤ K_rem`. -/
def backwardCantorReachable : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | s + 1, z, K_rem =>
    if K_rem < s + 1 then false
    else
      let mod3s := 3 ^ s
      (List.range (K_rem - s)).any fun j =>
        let k := j + 1
        let p := 2 ^ k * z
        (p % 3 == 1) && backwardCantorReachable s (((p - 1) / 3) % mod3s) (K_rem - k)

private lemma syracuseTupleC_append_singleton (front : List ℕ) (k : ℕ) :
    syracuseTupleC (front ++ [k]) = 3 * syracuseTupleC front + 2 ^ front.sum := by
  induction front with
  | nil => simp [syracuseTupleC]
  | cons a tl ih =>
    rw [List.cons_append, syracuseTupleC, syracuseTupleC, List.length_append, List.length_singleton,
      pow_succ', ih, List.sum_cons, pow_add]
    ring

private lemma list_sum_ge_length : ∀ (L : List ℕ), (∀ c ∈ L, 1 ≤ c) → L.length ≤ L.sum
  | [], _ => by simp
  | a :: tl, hpos => by
    have ha : 1 ≤ a := hpos a (by simp)
    have htl := list_sum_ge_length tl (fun c hc => hpos c (by simp [hc]))
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma posTuplesLe_succ_eq_biUnion (s K_rem : ℕ) :
    posTuplesLe (s + 1) K_rem =
      (Finset.Icc 1 (K_rem - s)).biUnion fun k =>
        (posTuplesLe s (K_rem - k)).image (· ++ [k]) := by
  ext ks
  rw [posTuplesLe_mem_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hlen, hpos, hsum⟩
    have hne : ks ≠ [] := List.ne_nil_of_length_eq_add_one hlen
    let front := ks.dropLast
    let k := ks.getLast hne
    have hsplit : front ++ [k] = ks := List.dropLast_concat_getLast hne
    have hfront_len : front.length = s := by
      have := congrArg List.length hsplit
      simp only [List.length_append, List.length_singleton, hlen] at this
      omega
    have hfront_pos : ∀ c ∈ front, 1 ≤ c := fun c hc => hpos c (by
      rw [← hsplit]; simp [hc])
    have hk_pos : 1 ≤ k := hpos k (by rw [← hsplit]; simp)
    have hsum_eq : front.sum + k = ks.sum := by
      have := congrArg List.sum hsplit
      simpa [List.sum_append] using this
    have hfront_sum_ge : s ≤ front.sum := by
      rw [← hfront_len]
      exact list_sum_ge_length front hfront_pos
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, by omega⟩, Finset.mem_image.mpr ⟨front, ?_, hsplit⟩⟩
    rw [posTuplesLe_mem_iff]
    exact ⟨hfront_len, hfront_pos, by omega⟩
  · rintro ⟨k, hk, hmem⟩
    rw [Finset.mem_Icc] at hk
    rcases Finset.mem_image.mp hmem with ⟨front, hfront, rfl⟩
    rw [posTuplesLe_mem_iff] at hfront
    refine ⟨by simp [hfront.1], ?_, by simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]; omega⟩
    intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hfront.2.1 c hc
    · exact hk.1

private lemma cantorTupleState_append_iff (s k : ℕ) (front : List ℕ) (_hlen : front.length = s)
    (y : ZMod (3 ^ (s + 1))) :
    cantorTupleState (s + 1) (front ++ [k]) = y ↔
      (2 ^ k * y.val) % 3 = 1 ∧
        cantorTupleState s front = (((2 ^ k * y.val - 1) / 3 : ℕ) : ZMod (3 ^ s)) := by
  have : NeZero (3 ^ (s + 1)) := ⟨pow_ne_zero (s + 1) (by decide)⟩
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  have hu_all := two_pow_isUnit_zmod (front.sum + k) (s + 1)
  have hu_front := two_pow_isUnit_zmod front.sum s
  have hcast_y : ((y.val : ℕ) : ZMod (3 ^ (s + 1))) = y := ZMod.natCast_zmod_val y
  have hmul_iff : cantorTupleState (s + 1) (front ++ [k]) = y ↔
      ((2 ^ (front.sum + k) * y.val : ℕ) : ZMod (3 ^ (s + 1))) =
        (syracuseTupleC (front ++ [k]) : ZMod (3 ^ (s + 1))) := by
    unfold cantorTupleState
    rw [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    constructor
    · intro h
      have hm := congrArg (fun z : ZMod (3 ^ (s + 1)) => (2 : ZMod (3 ^ (s + 1))) ^ (front.sum + k) * z) h
      change (2 : ZMod (3 ^ (s + 1))) ^ (front.sum + k) *
          (((2 : ZMod (3 ^ (s + 1))) ^ (front.sum + k))⁻¹ * (syracuseTupleC (front ++ [k]) : ZMod (3 ^ (s + 1)))) =
          (2 : ZMod (3 ^ (s + 1))) ^ (front.sum + k) * y at hm
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu_all, one_mul] at hm
      push_cast
      rw [hcast_y]
      exact hm.symm
    · intro h
      push_cast at h
      rw [hcast_y] at h
      have hm := congrArg (fun z : ZMod (3 ^ (s + 1)) => ((2 : ZMod (3 ^ (s + 1))) ^ (front.sum + k))⁻¹ * z) h
      change ((2 : ZMod (3 ^ (s + 1))) ^ (front.sum + k))⁻¹ *
          ((2 : ZMod (3 ^ (s + 1))) ^ (front.sum + k) * y) =
          ((2 : ZMod (3 ^ (s + 1))) ^ (front.sum + k))⁻¹ *
            (syracuseTupleC (front ++ [k]) : ZMod (3 ^ (s + 1))) at hm
      rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu_all, one_mul] at hm
      exact hm.symm
  rw [hmul_iff, syracuseTupleC_append_singleton]
  constructor
  · intro heq
    have hdvd3 : (3 : ℤ) ∣ ((2 ^ (front.sum + k) * y.val : ℕ) : ℤ) -
        ((3 * syracuseTupleC front + 2 ^ front.sum : ℕ) : ℤ) := by
      have hdvd_pow : ((3 ^ (s + 1) : ℕ) : ℤ) ∣ ((2 ^ (front.sum + k) * y.val : ℕ) : ℤ) -
          ((3 * syracuseTupleC front + 2 ^ front.sum : ℕ) : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact sub_eq_zero.mpr (by exact_mod_cast heq)
      have h3dvd : (3 : ℤ) ∣ ((3 ^ (s + 1) : ℕ) : ℤ) := by
        exact_mod_cast dvd_pow_self 3 (Nat.succ_ne_zero s)
      exact h3dvd.trans hdvd_pow
    have hsplit_Z : ((2 ^ (front.sum + k) * y.val : ℕ) : ℤ) -
        ((3 * syracuseTupleC front + 2 ^ front.sum : ℕ) : ℤ) =
        (2 ^ front.sum : ℤ) * ((2 ^ k * y.val : ℤ) - 1) - 3 * (syracuseTupleC front : ℤ) := by
      push_cast; rw [pow_add]; ring
    rw [hsplit_Z] at hdvd3
    have hdvd_u : (3 : ℤ) ∣ (2 ^ front.sum : ℤ) * ((2 ^ k * y.val : ℤ) - 1) := by
      have h3m : (3 : ℤ) ∣ 3 * (syracuseTupleC front : ℤ) := dvd_mul_right 3 _
      exact (dvd_sub_left h3m).mp hdvd3
    have hcop_u : IsCoprime (3 : ℤ) (2 ^ front.sum : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_right front.sum (by decide))
    have hdvd_k : (3 : ℤ) ∣ (2 ^ k * y.val : ℤ) - 1 := hcop_u.dvd_of_dvd_mul_left hdvd_u
    have hy_pos : 1 ≤ 2 ^ k * y.val := by
      by_contra h0
      have h0' : (2 ^ k * y.val : ℤ) = 0 := by exact_mod_cast (by omega : 2 ^ k * y.val = 0)
      rw [h0'] at hdvd_k
      norm_num at hdvd_k
    have hmod3 : (2 ^ k * y.val) % 3 = 1 := by
      have hsub_Z : ((2 ^ k * y.val - 1 : ℕ) : ℤ) = ((2 ^ k * y.val : ℕ) : ℤ) - 1 :=
        Int.ofNat_sub hy_pos
      push_cast at hsub_Z
      have hdvdN : 3 ∣ (2 ^ k * y.val - 1) := Int.ofNat_dvd.mp (hsub_Z ▸ hdvd_k)
      have hrem : (2 ^ k * y.val - 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvdN
      omega
    refine ⟨hmod3, ?_⟩
    let z' := (2 ^ k * y.val - 1) / 3
    have hz'_eq : 3 * z' + 1 = 2 ^ k * y.val := by omega
    have hpow_Z : ((3 ^ (s + 1) : ℕ) : ℤ) ∣ (3 : ℤ) * ((2 ^ front.sum * z' : ℤ) - (syracuseTupleC front : ℤ)) := by
      have hdvd_pow : ((3 ^ (s + 1) : ℕ) : ℤ) ∣ ((2 ^ (front.sum + k) * y.val : ℕ) : ℤ) -
          ((3 * syracuseTupleC front + 2 ^ front.sum : ℕ) : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact sub_eq_zero.mpr (by exact_mod_cast heq)
      have hrewrite : ((2 ^ (front.sum + k) * y.val : ℕ) : ℤ) -
          ((3 * syracuseTupleC front + 2 ^ front.sum : ℕ) : ℤ) =
          (3 : ℤ) * ((2 ^ front.sum * z' : ℤ) - (syracuseTupleC front : ℤ)) := by
        have hz'_Z : (2 ^ k * y.val : ℤ) = 3 * (z' : ℤ) + 1 := by exact_mod_cast hz'_eq.symm
        push_cast
        rw [pow_add, mul_assoc, hz'_Z]
        ring
      rwa [← hrewrite]
    have hdvd_s : ((3 ^ s : ℕ) : ℤ) ∣ (2 ^ front.sum * z' : ℤ) - (syracuseTupleC front : ℤ) := by
      have h3eq : ((3 ^ (s + 1) : ℕ) : ℤ) = (3 : ℤ) * ((3 ^ s : ℕ) : ℤ) := by
        rw [Nat.cast_pow, pow_succ']; push_cast; ring
      rw [h3eq] at hpow_Z
      exact Int.dvd_of_mul_dvd_mul_left (by norm_num) hpow_Z
    have hcong : ((2 ^ front.sum * z' : ℕ) : ZMod (3 ^ s)) = (syracuseTupleC front : ZMod (3 ^ s)) := by
      rw [← sub_eq_zero]
      have hz0 : (((2 ^ front.sum * z' : ℤ) - (syracuseTupleC front : ℤ) : ℤ) : ZMod (3 ^ s)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ s)).mpr hdvd_s
      push_cast at hz0 ⊢
      exact hz0
    have hm := congrArg (fun z : ZMod (3 ^ s) => ((2 : ZMod (3 ^ s)) ^ front.sum)⁻¹ * z) hcong
    change ((2 : ZMod (3 ^ s)) ^ front.sum)⁻¹ * ((2 ^ front.sum * z' : ℕ) : ZMod (3 ^ s)) =
        ((2 : ZMod (3 ^ s)) ^ front.sum)⁻¹ * (syracuseTupleC front : ZMod (3 ^ s)) at hm
    push_cast at hm
    rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu_front, one_mul] at hm
    unfold cantorTupleState
    exact hm.symm
  · rintro ⟨hmod3, hstate⟩
    let z' := (2 ^ k * y.val - 1) / 3
    have hz'_eq : 3 * z' + 1 = 2 ^ k * y.val := by omega
    have hcong : ((2 ^ front.sum * z' : ℕ) : ZMod (3 ^ s)) = (syracuseTupleC front : ZMod (3 ^ s)) := by
      unfold cantorTupleState at hstate
      have hm := congrArg (fun z : ZMod (3 ^ s) => (2 : ZMod (3 ^ s)) ^ front.sum * z) hstate
      change (2 : ZMod (3 ^ s)) ^ front.sum *
          (((2 : ZMod (3 ^ s)) ^ front.sum)⁻¹ * (syracuseTupleC front : ZMod (3 ^ s))) =
          (2 : ZMod (3 ^ s)) ^ front.sum * (((z' : ℕ) : ZMod (3 ^ s))) at hm
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu_front, one_mul] at hm
      push_cast
      exact hm.symm
    have hdvd_s : ((3 ^ s : ℕ) : ℤ) ∣ (2 ^ front.sum * z' : ℤ) - (syracuseTupleC front : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr (by exact_mod_cast hcong)
    have hdvd_s1 : ((3 ^ (s + 1) : ℕ) : ℤ) ∣ ((2 ^ (front.sum + k) * y.val : ℕ) : ℤ) -
        ((3 * syracuseTupleC front + 2 ^ front.sum : ℕ) : ℤ) := by
      have hmul : (3 : ℤ) * ((3 ^ s : ℕ) : ℤ) ∣ (3 : ℤ) * ((2 ^ front.sum * z' : ℤ) - (syracuseTupleC front : ℤ)) :=
        mul_dvd_mul_left 3 hdvd_s
      have hrewrite : ((2 ^ (front.sum + k) * y.val : ℕ) : ℤ) -
          ((3 * syracuseTupleC front + 2 ^ front.sum : ℕ) : ℤ) =
          (3 : ℤ) * ((2 ^ front.sum * z' : ℤ) - (syracuseTupleC front : ℤ)) := by
        have hz'_Z : (2 ^ k * y.val : ℤ) = 3 * (z' : ℤ) + 1 := by exact_mod_cast hz'_eq.symm
        push_cast
        rw [pow_add, mul_assoc, hz'_Z]
        ring
      have h3s1 : ((3 ^ (s + 1) : ℕ) : ℤ) = 3 * ((3 ^ s : ℕ) : ℤ) := by
        rw [Nat.cast_pow, pow_succ']; push_cast; ring
      rw [h3s1, hrewrite]
      exact hmul
    have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ (s + 1))).mpr hdvd_s1
    have hcast_eq : ((2 ^ (front.sum + k) * y.val : ℕ) : ZMod (3 ^ (s + 1))) =
        ((3 * syracuseTupleC front + 2 ^ front.sum : ℕ) : ZMod (3 ^ (s + 1))) := by
      rw [← sub_eq_zero]
      push_cast at hz0 ⊢
      exact hz0
    exact hcast_eq

private lemma mem_posTuplesLe_image_iff_backward (s : ℕ) :
    ∀ (K_rem : ℕ) (y : ZMod (3 ^ s)),
      y ∈ (posTuplesLe s K_rem).image (cantorTupleState s) ↔
        backwardCantorReachable s y.val K_rem = true := by
  induction s with
  | zero =>
    intro K_rem y
    have hy_val : y.val = 0 := by
      have hlt : y.val < 3 ^ 0 := ZMod.val_lt y
      have h1 : (3 ^ 0 : ℕ) = 1 := rfl
      have hlt1 : y.val < 1 := lt_of_lt_of_eq hlt h1
      omega
    have hy0 : y = 0 := by
      apply ZMod.val_injective (3 ^ 0)
      rw [hy_val, ZMod.val_zero]
    have hc0 : cantorTupleState 0 [] = 0 := by
      apply ZMod.val_injective (3 ^ 0)
      have hlt : (cantorTupleState 0 []).val < 3 ^ 0 := ZMod.val_lt _
      have h1 : (3 ^ 0 : ℕ) = 1 := rfl
      have hlt1 : (cantorTupleState 0 []).val < 1 := lt_of_lt_of_eq hlt h1
      rw [ZMod.val_zero]
      omega
    subst hy0
    rw [posTuplesLe_zero_left, Finset.image_singleton, Finset.mem_singleton, hc0]
    simp [backwardCantorReachable]
  | succ s ih =>
    intro K_rem y
    rw [posTuplesLe_succ_eq_biUnion, backwardCantorReachable]
    by_cases hK : K_rem < s + 1
    · simp only [hK, ↓reduceIte, Bool.false_eq_true, iff_false]
      have hIcc : Finset.Icc 1 (K_rem - s) = ∅ := by
        rw [Finset.Icc_eq_empty_iff]; omega
      rw [hIcc, Finset.biUnion_empty, Finset.image_empty]
      exact Finset.notMem_empty y
    · simp only [hK, ↓reduceIte, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      rw [Finset.mem_image]
      constructor
      · rintro ⟨ks, hks_mem, hks_eq⟩
        rw [Finset.mem_biUnion] at hks_mem
        rcases hks_mem with ⟨k, hk_Icc, hfront_img⟩
        rw [Finset.mem_Icc] at hk_Icc
        rcases Finset.mem_image.mp hfront_img with ⟨front, hfront_mem, rfl⟩
        have hlen := ((posTuplesLe_mem_iff s (K_rem - k) front).mp hfront_mem).1
        obtain ⟨hmod3, hstate⟩ := (cantorTupleState_append_iff s k front hlen y).mp hks_eq
        refine ⟨k - 1, by omega, ?_, ?_⟩
        · rwa [show k - 1 + 1 = k by omega]
        · rw [show k - 1 + 1 = k by omega]
          have hmem_s : (((((2 ^ k * y.val - 1) / 3 : ℕ) : ZMod (3 ^ s)))) ∈
              (posTuplesLe s (K_rem - k)).image (cantorTupleState s) :=
            Finset.mem_image.mpr ⟨front, hfront_mem, hstate⟩
          rw [ih (K_rem - k)] at hmem_s
          simpa [ZMod.val_natCast] using hmem_s
      · rintro ⟨j, hj_lt, hmod3, hrec⟩
        let k := j + 1
        have hk_Icc : k ∈ Finset.Icc 1 (K_rem - s) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hval_mod : ((((2 ^ k * y.val - 1) / 3 : ℕ) : ZMod (3 ^ s))).val =
            ((2 ^ k * y.val - 1) / 3) % (3 ^ s) := @ZMod.val_natCast (3 ^ s) _
        have hmem_s : (((((2 ^ k * y.val - 1) / 3 : ℕ) : ZMod (3 ^ s)))) ∈
            (posTuplesLe s (K_rem - k)).image (cantorTupleState s) := by
          rw [ih (K_rem - k), hval_mod]
          exact hrec
        rcases Finset.mem_image.mp hmem_s with ⟨front, hfront_mem, hstate⟩
        have hlen := ((posTuplesLe_mem_iff s (K_rem - k) front).mp hfront_mem).1
        have hks_eq := (cantorTupleState_append_iff s k front hlen y).mpr ⟨hmod3, hstate⟩
        refine ⟨front ++ [k], Finset.mem_biUnion.mpr ⟨k, hk_Icc, Finset.mem_image.mpr ⟨front, hfront_mem, rfl⟩⟩, hks_eq⟩

theorem mem_strictClimbingCantorSet_iff_backward (N : ℕ) (y : ZMod (3 ^ N)) :
    y ∈ strictClimbingCantorSet N ↔
      backwardCantorReachable N y.val (strictMaxHalvingBudget N) = true :=
  mem_posTuplesLe_image_iff_backward N (strictMaxHalvingBudget N) y

private def oddHitsInBox (N B : ℕ) : List ℕ :=
  ((List.range ((B + 1) / 2)).map (fun j => 2 * j + 1)).filter
    (fun y => backwardCantorReachable N y (strictMaxHalvingBudget N))

private def isMinOddCantor (N y₀ : ℕ) : Bool :=
  backwardCantorReachable N y₀ (strictMaxHalvingBudget N) &&
    (y₀ % 2 == 1) &&
    ((List.range (y₀ / 2)).all fun j => !backwardCantorReachable N (2 * j + 1) (strictMaxHalvingBudget N))

private theorem small_box_zero_hits_cert :
    ([6, 7, 8, 9, 10, 11, 12, 13, 14].all fun N =>
      (oddHitsInBox N (3 ^ (N / 3))).isEmpty) = true := by
  decide

private def syrChainCheck : List ℕ → ℕ → ℕ → Bool
  | [], cur, target => cur == target
  | k :: rest, cur, target =>
    (1 ≤ k) && ((3 * cur + 1) % 2 ^ k == 0) &&
      (((3 * cur + 1) / 2 ^ k) % 2 == 1) &&
      syrChainCheck rest ((3 * cur + 1) / 2 ^ k) target

private lemma syrChainCheck_sound : ∀ (ks : List ℕ) (x target : ℕ), 1 ≤ x →
    syrChainCheck ks x target = true →
    Nat.iterate syrOddStep ks.length x = target ∧ syrHalvingTuple ks.length x = ks
  | [], x, target, _hx, h => by
    simp only [syrChainCheck, beq_iff_eq] at h
    simp [syrHalvingTuple, h]
  | k :: rest, x, target, hx, h => by
    simp only [syrChainCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hk, hdvd⟩, hodd_next⟩, hrest⟩
    let next := (3 * x + 1) / 2 ^ k
    have hnext_mul : 2 ^ k * next = 3 * x + 1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd)
    have hnext_pos : 1 ≤ next := Nat.pos_of_ne_zero fun hn0 => by
      rw [hn0, mul_zero] at hnext_mul
      omega
    have hv2 : v2 (3 * x + 1) = k := by
      rw [← hnext_mul]
      exact v2_pow_two_mul_odd k next hodd_next
    have hsyr : syrOddStep x = next := by
      unfold syrOddStep
      simp [show x ≠ 0 by omega, hv2, next]
    have hih := syrChainCheck_sound rest next target hnext_pos hrest
    rw [List.length_cons, Function.iterate_succ_apply, syrHalvingTuple, hv2, hsyr]
    exact ⟨hih.1, congrArg (k :: ·) hih.2⟩

private def cantor10StarterWitnesses : List (ℕ × ℕ × List ℕ) :=
  [ (27, 103, [1, 2, 1, 1, 1, 1, 2, 2, 1, 2]),
    (73, 137, [2, 1, 1, 3, 1, 1, 1, 2, 2, 1]),
    (41, 155, [2, 1, 1, 1, 1, 2, 2, 1, 2, 1]),
    (91, 167, [1, 2, 1, 1, 2, 1, 1, 1, 2, 3]),
    (47, 175, [1, 1, 1, 2, 2, 1, 2, 1, 1, 2]),
    (31, 233, [1, 1, 1, 1, 2, 2, 1, 2, 1, 1]) ]

private theorem cantor10_hits_and_starters_cert :
    oddHitsInBox 10 243 = [103, 137, 155, 167, 175, 233] ∧
      (cantor10StarterWitnesses.all fun w =>
        (w.1 % 2 == 1) && (w.2.2.length == 10) &&
        syrChainCheck w.2.2 w.1 w.2.1 &&
        (w.2.2.sum ≤ strictMaxHalvingBudget 10)) = true := by
  decide

private theorem cantor_min_odd_milestones_cert :
    isMinOddCantor 3 13 = true ∧ isMinOddCantor 4 13 = true ∧
      isMinOddCantor 5 91 = true ∧ isMinOddCantor 6 91 = true ∧
      isMinOddCantor 7 91 = true ∧ isMinOddCantor 8 91 = true ∧
      isMinOddCantor 9 91 = true ∧
      isMinOddCantor 10 103 = true ∧ isMinOddCantor 11 103 = true ∧
      isMinOddCantor 12 103 = true ∧
      isMinOddCantor 13 155 = true ∧ isMinOddCantor 14 155 = true ∧
      isMinOddCantor 15 167 = true ∧ oddHitsInBox 15 243 = [167, 175, 233] := by
  decide

/-- **Declaration 40 (`strict_cantor_small_box_zero_hits_and_glide_bijection_cert`):**
Proves `y ∈ strictClimbingCantorSet N ↔ backwardCantorReachable N y.val (strictMaxHalvingBudget N) = true`,
and kernel-certifies (`decide`):
- Zero odd Cantor hits in `[1, 3^(N/3)]` across `N = 6..14`;
- The exact `6` odd Cantor hits `[103, 137, 155, 167, 175, 233]` in `[1, 243]` at `N = 10`, paired
  with the `6` odd starters `[27, 73, 41, 91, 47, 31]` (`10`-step `syrOddStep` glides inside the
  strict halving budget);
- The minimal odd Cantor hit milestones: `13` (`N = 3,4`), `91` (`N = 5..9`), `103` (`N = 10..12`),
  `155` (`N = 13,14`), and `167` (`N = 15`, `≤ 3^5`, with exact hits `[167, 175, 233]`). -/
theorem strict_cantor_small_box_zero_hits_and_glide_bijection_cert :
    (∀ (N : ℕ) (y : ZMod (3 ^ N)),
      y ∈ strictClimbingCantorSet N ↔
        backwardCantorReachable N y.val (strictMaxHalvingBudget N) = true) ∧
    (∀ N ∈ ([6, 7, 8, 9, 10, 11, 12, 13, 14] : List ℕ), ∀ y : ℕ,
      1 ≤ y → y ≤ 3 ^ (N / 3) → y % 2 = 1 →
      (y : ZMod (3 ^ N)) ∉ strictClimbingCantorSet N) ∧
    (oddHitsInBox 10 243 = [103, 137, 155, 167, 175, 233] ∧
      ∀ p ∈ ([(27, 103), (73, 137), (41, 155), (91, 167), (47, 175), (31, 233)] : List (ℕ × ℕ)),
        p.1 % 2 = 1 ∧ Nat.iterate syrOddStep 10 p.1 = p.2 ∧
          (syrHalvingTuple 10 p.1).sum ≤ strictMaxHalvingBudget 10 ∧
          (p.2 : ZMod (3 ^ 10)) ∈ strictClimbingCantorSet 10) ∧
    (isMinOddCantor 3 13 = true ∧ isMinOddCantor 4 13 = true ∧
      isMinOddCantor 5 91 = true ∧ isMinOddCantor 6 91 = true ∧
      isMinOddCantor 7 91 = true ∧ isMinOddCantor 8 91 = true ∧
      isMinOddCantor 9 91 = true ∧
      isMinOddCantor 10 103 = true ∧ isMinOddCantor 11 103 = true ∧
      isMinOddCantor 12 103 = true ∧
      isMinOddCantor 13 155 = true ∧ isMinOddCantor 14 155 = true ∧
      isMinOddCantor 15 167 = true ∧ oddHitsInBox 15 243 = [167, 175, 233]) := by
  refine ⟨mem_strictClimbingCantorSet_iff_backward, ?_, ?_, cantor_min_odd_milestones_cert⟩
  · intro N hN_mem y hy1 hyB hyodd
    have hall := List.all_eq_true.mp small_box_zero_hits_cert N hN_mem
    have hlt_pow : y < 3 ^ N := by
      have hle_div : N / 3 ≤ N := Nat.div_le_self N 3
      have hpow : 3 ^ (N / 3) ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) hle_div
      have hlt_3N : 3 ^ (N / 3) < 3 ^ N := by
        have hlt_exp : N / 3 < N := by
          have : 6 ≤ N := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hN_mem
            omega
          omega
        exact Nat.pow_lt_pow_right (by decide) hlt_exp
      omega
    have hnot : backwardCantorReachable N y (strictMaxHalvingBudget N) = false := by
      have hmem_box : y ∈ (List.range ((3 ^ (N / 3) + 1) / 2)).map (fun j => 2 * j + 1) := by
        rw [List.mem_map]
        refine ⟨(y - 1) / 2, List.mem_range.mpr (by omega), by omega⟩
      by_contra htrue
      have htrue' : backwardCantorReachable N y (strictMaxHalvingBudget N) = true := by
        cases h : backwardCantorReachable N y (strictMaxHalvingBudget N) <;> simp_all
      have hy_in : y ∈ oddHitsInBox N (3 ^ (N / 3)) :=
        List.mem_filter.mpr ⟨hmem_box, htrue'⟩
      cases hlist : oddHitsInBox N (3 ^ (N / 3)) with
      | nil => rw [hlist] at hy_in; simp at hy_in
      | cons a tl => rw [hlist] at hall; simp at hall
    rw [mem_strictClimbingCantorSet_iff_backward, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_pow]
    simp [hnot]
  · refine ⟨cantor10_hits_and_starters_cert.1, ?_⟩
    intro p hp
    have hfind : ∃ w ∈ cantor10StarterWitnesses, w.1 = p.1 ∧ w.2.1 = p.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(27, 103, [1, 2, 1, 1, 1, 1, 2, 2, 1, 2]), by decide, rfl, rfl⟩
      · exact ⟨(73, 137, [2, 1, 1, 3, 1, 1, 1, 2, 2, 1]), by decide, rfl, rfl⟩
      · exact ⟨(41, 155, [2, 1, 1, 1, 1, 2, 2, 1, 2, 1]), by decide, rfl, rfl⟩
      · exact ⟨(91, 167, [1, 2, 1, 1, 2, 1, 1, 1, 2, 3]), by decide, rfl, rfl⟩
      · exact ⟨(47, 175, [1, 1, 1, 2, 2, 1, 2, 1, 1, 2]), by decide, rfl, rfl⟩
      · exact ⟨(31, 233, [1, 1, 1, 1, 2, 2, 1, 2, 1, 1]), by decide, rfl, rfl⟩
    rcases hfind with ⟨w, hw_mem, hw1, hw2⟩
    have hall := List.all_eq_true.mp cantor10_hits_and_starters_cert.2 w hw_mem
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
    rcases hall with ⟨⟨⟨hodd, hlen⟩, hchain⟩, hsum⟩
    have hx_pos : 1 ≤ w.1 := by omega
    obtain ⟨hiter, hks⟩ := syrChainCheck_sound w.2.2 w.1 w.2.1 hx_pos hchain
    rw [hlen] at hiter hks
    rw [← hw1, ← hw2]
    have hsum' : (syrHalvingTuple 10 w.1).sum ≤ strictMaxHalvingBudget 10 := by
      rw [hks]; exact hsum
    refine ⟨hodd, hiter, hsum', ?_⟩
    have hlock := syracuse_halving_tuple_locks_three_adic_state 10 w.1 10 hx_pos hodd le_rfl
    rw [hiter] at hlock
    rw [hlock.2.2.2]
    unfold strictClimbingCantorSet cantorTupleState
    refine Finset.mem_image.mpr ⟨syrHalvingTuple 10 w.1, ?_, rfl⟩
    rw [posTuplesLe_mem_iff]
    exact ⟨hlock.1, hlock.2.1, hsum'⟩

/-! ## 5. Conditional Slow-Climb Exclusion & Master Campaign 4 Synthesis -/

private lemma iterate_syrOddStep_pos : ∀ (t x : ℕ), 1 ≤ x → 1 ≤ Nat.iterate syrOddStep t x
  | 0, x, hx => hx
  | t + 1, x, hx => by
    rw [Function.iterate_succ_apply']
    exact syrOddStep_pos (iterate_syrOddStep_pos t x hx)

/-- **Declaration 41 (`cantor_exponential_min_floor_excludes_slow_climbing_cycles`):**
Any universal exponential Cantor lower floor `c * 3^(δ * N) ≤ y` (`0 < c`, `0 < δ < 1`) on odd
`y < 3^N` in `strictClimbingCantorSet N` (`N ≥ N₀`) excludes every non-constant Syracuse cycle
segment `x_min → x_max` (`N_star ≥ max 1 N₀`) whose strict climb (or product-spread climb) lands at
`x_max < min (3^N_star) (c * 3^(δ * N_star))`. -/
theorem cantor_exponential_min_floor_excludes_slow_climbing_cycles
    (c δ : ℝ) (_hc : 0 < c) (_hδ0 : 0 < δ) (_hδ1 : δ < 1) (N₀ : ℕ)
    (hfloor : ∀ N : ℕ, N₀ ≤ N → ∀ y : ℕ, y % 2 = 1 → y < 3 ^ N →
      (y : ZMod (3 ^ N)) ∈ strictClimbingCantorSet N →
      c * (3 : ℝ) ^ (δ * (N : ℝ)) ≤ (y : ℝ)) :
    (∀ (N_star x_min x_max : ℕ), max 1 N₀ ≤ N_star →
      x_min % 2 = 1 → 1 ≤ x_min →
      Nat.iterate syrOddStep N_star x_min = x_max →
      (∀ r < N_star, Nat.iterate syrOddStep r x_min < Nat.iterate syrOddStep (r + 1) x_min) →
      x_max < 3 ^ N_star →
      ¬ ((x_max : ℝ) < c * (3 : ℝ) ^ (δ * (N_star : ℝ)))) ∧
    (∀ (N_star x_min x_max : ℕ), max 1 N₀ ≤ N_star →
      x_min % 2 = 1 → 1 ≤ x_min →
      Nat.iterate syrOddStep N_star x_min = x_max →
      x_min * (∏ r ∈ Finset.range N_star, (3 * Nat.iterate syrOddStep r x_min + 1)) <
        3 ^ N_star * x_max * (∏ r ∈ Finset.range N_star, Nat.iterate syrOddStep r x_min) →
      x_max < 3 ^ N_star →
      ¬ ((x_max : ℝ) < c * (3 : ℝ) ^ (δ * (N_star : ℝ)))) := by
  have hx_max_odd : ∀ t x : ℕ, x % 2 = 1 → 1 ≤ x →
      (Nat.iterate syrOddStep t x) % 2 = 1 := by
    intro t x hodd hx
    cases t with
    | zero => exact hodd
    | succ t =>
      rw [Function.iterate_succ_apply']
      exact syrOddStep_odd (iterate_syrOddStep_pos t x hx)
  constructor
  · intro N_star x_min x_max hN hodd hx_pos hyN hclimb hlt hsmall
    have hmem := (cycle_min_to_max_segment_strict_cantor_membership.1 N_star x_min (by omega)
      hodd hx_pos hclimb).2.2
    dsimp only at hmem
    rw [hyN] at hmem
    have hge := hfloor N_star (by omega) x_max (hyN ▸ hx_max_odd N_star x_min hodd hx_pos) hlt hmem
    linarith
  · intro N_star x_min x_max hN hodd hx_pos hyN hspread hlt hsmall
    have hmem := (cycle_min_to_max_segment_strict_cantor_membership.2 N_star x_min x_max (by omega)
      hodd hx_pos hyN hspread).2.2
    have hge := hfloor N_star (by omega) x_max (hyN ▸ hx_max_odd N_star x_min hodd hx_pos) hlt hmem
    linarith

/-- Explicit 3-Gate Soundness Interface for Campaign 4:
1. Lock A (unbounded GPF on `2^S - 3^m` + short-interval affine-branch cancellation on
   `[2^71, ⌊(C₅ / 3) * S^6⌋]`);
2. Lock B (super-dyadic `δ > 1` non-dropping shell decay `O(2^((1 - δ) k))`);
3. Phase 5 (universal Cantor lower floor `c * 3^(δ * N) ≤ y` on odd `y < 3^N` in
   `strictClimbingCantorSet N`). -/
structure Campaign4ThreeGateSoundnessHyp where
  C₅ : ℝ
  h5 : HasTwoLogMeasure 5 C₅
  hgpf :
    ∀ B : ℕ, ∃ S₀ : ℕ, ∀ S m : ℕ, S₀ ≤ S → 1 ≤ m → 3 ^ m < 2 ^ S →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ (2 ^ S - 3 ^ m) ∧ B < p
  hcancel :
    ∀ B : ℕ, ∃ S₁ : ℕ, ∀ S H m : ℕ, S₁ ≤ S → H ≤ S → 1 ≤ m → 3 ^ m < 2 ^ S →
      (∃ p : ℕ, Nat.Prime p ∧ p ∣ (2 ^ S - 3 ^ m) ∧ B < p) →
      ∀ r < 2 ^ H, ∀ u : ℕ,
        r + 2 ^ H * u ∈ Finset.Icc (2 ^ 71) (Nat.floor ((C₅ / 3) * (S : ℝ) ^ (6 : ℝ))) →
        wordOnes (shortcutItinerary S (r + 2 ^ H * u)) = m →
        Nat.iterate collatzShortcut (S - H)
          (Nat.iterate collatzShortcut H r + 3 ^ wordOnes (shortcutItinerary H r) * u) ≠
          r + 2 ^ H * u
  lockB_C : ℝ
  lockB_delta : ℝ
  lockB_k1 : ℕ
  hlockB_C : 0 < lockB_C
  hlockB_delta : 1 < lockB_delta
  hlockB_shell :
    ∀ k ≥ lockB_k1,
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card : ℝ) ≤
        lockB_C * (2 : ℝ) ^ ((1 - lockB_delta) * (k : ℝ))
  cantorMinFloor_c : ℝ
  cantorMinFloor_delta : ℝ
  cantorMinFloor_N0 : ℕ
  hc_pos : 0 < cantorMinFloor_c
  hdelta_pos : 0 < cantorMinFloor_delta
  hdelta_lt_one : cantorMinFloor_delta < 1
  cantorMinFloor :
    ∀ N : ℕ, cantorMinFloor_N0 ≤ N → ∀ y : ℕ, y % 2 = 1 → y < 3 ^ N →
      (y : ZMod (3 ^ N)) ∈ strictClimbingCantorSet N →
      cantorMinFloor_c * (3 : ℝ) ^ (cantorMinFloor_delta * (N : ℝ)) ≤ (y : ℝ)

/-- **Declaration 42 (`campaign4_five_phase_tier3_master_synthesis`):**
Grand Campaign 4 synthesis unifying:
1. Unconditional Phase 2 (`phase2_smooth_biradix_open_gap_tier3a_synthesis`);
2. Unconditional Phase 5 (`strictClimbingCantorSet_mem_units`,
   `strict_climbing_cantor_binomial_exponential_sparsity`,
   `cycle_min_to_max_segment_strict_cantor_membership`,
   `strict_cantor_small_box_zero_hits_and_glide_bijection_cert`);
3. Unconditional Lock B dichotomy (`lock_b_post_exhaustion_decay_dichotomy`);
4. Conditional 3-Gate closure (`Campaign4ThreeGateSoundnessHyp`): Lock A finite cycles above `2^71`,
   Lock B density-one non-dropping exclusion & bounded minimal period, and Phase 5 slow-climb
   exclusion below `c * 3^(δ * N_*)`. -/
theorem campaign4_five_phase_tier3_master_synthesis :
    (∀ q S m : ℕ, Nat.Prime q → 3 ^ m < 2 ^ S → q ∣ (2 ^ S - 3 ^ m) →
      ∀ C : ZMod q, (2 : ZMod q) ^ S = (3 : ZMod q) ^ m ∧
        ∀ z : ZMod q, ((2 : ZMod q) ^ S)⁻¹ * ((3 : ZMod q) ^ m * z + C) =
          z + ((2 : ZMod q) ^ S)⁻¹ * C) ∧
    (∀ N : ℕ, 1 ≤ N →
      ((strictClimbingCantorSet N).card : ℝ) / (2 * (3 : ℝ) ^ (N - 1)) ≤
        (3 / 2 : ℝ) * (3 : ℝ) ^ (-(50 / 1000 : ℝ) * (N : ℝ))) ∧
    (∀ (N : ℕ) (y : ZMod (3 ^ N)), 1 ≤ N → y ∈ strictClimbingCantorSet N → IsUnit y) ∧
    (oddHitsInBox 10 243 = [103, 137, 155, 167, 175, 233] ∧
      isMinOddCantor 15 167 = true ∧ oddHitsInBox 15 243 = [167, 175, 233]) ∧
    (∀ H : Campaign4ThreeGateSoundnessHyp,
      (∃ N_max S_max : ℕ,
        ∀ x₀ S : ℕ, 2 ^ 71 ≤ x₀ → 1 ≤ S →
          Nat.iterate collatzShortcut S x₀ = x₀ →
          1 ≤ wordOnes (shortcutItinerary S x₀) →
          3 ^ wordOnes (shortcutItinerary S x₀) < 2 ^ S →
          (∀ t : ℕ, x₀ ≤ Nat.iterate collatzShortcut t x₀) →
          x₀ ≤ N_max ∧ S ≤ S_max ∧
            (x₀ : ℝ) ≤ (H.C₅ / 3) * (S : ℝ) ^ (6 : ℝ)) ∧
      (HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)) ∧
        ∃ S_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
          Nat.iterate collatzShortcut S n = n →
          (∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n) →
          minimalShortcutPeriod n ≤ S_max) ∧
      (∀ (N_star x_min x_max : ℕ), max 1 H.cantorMinFloor_N0 ≤ N_star →
        x_min % 2 = 1 → 1 ≤ x_min →
        Nat.iterate syrOddStep N_star x_min = x_max →
        (∀ r < N_star, Nat.iterate syrOddStep r x_min < Nat.iterate syrOddStep (r + 1) x_min) →
        x_max < 3 ^ N_star →
        ¬ ((x_max : ℝ) < H.cantorMinFloor_c * (3 : ℝ) ^ (H.cantorMinFloor_delta * (N_star : ℝ))))) := by
  have hp2 := phase2_smooth_biradix_open_gap_tier3a_synthesis
  have hsp := strict_climbing_cantor_binomial_exponential_sparsity.2
  rcases cantor_min_odd_milestones_cert with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h15min, h15box⟩
  refine ⟨hp2.1, hsp, fun N y hN hy => strictClimbingCantorSet_mem_units N hN y hy,
    ⟨cantor10_hits_and_starters_cert.1, h15min, h15box⟩, ?_⟩
  intro H
  have hlockA := lock_a_branch_equidistribution_implies_tier3a H.C₅ H.h5 H.hgpf H.hcancel
  have hlockB := lock_b_post_exhaustion_decay_dichotomy.2 H.lockB_C H.lockB_delta H.lockB_k1
    H.hlockB_C H.hlockB_delta H.hlockB_shell
  have hphase5 := (cantor_exponential_min_floor_excludes_slow_climbing_cycles
    H.cantorMinFloor_c H.cantorMinFloor_delta H.hc_pos H.hdelta_pos H.hdelta_lt_one
    H.cantorMinFloor_N0 H.cantorMinFloor).1
  exact ⟨hlockA, hlockB.2, hphase5⟩

end PostTaoBridge.ThreeAdicClimbingCantorPinch

