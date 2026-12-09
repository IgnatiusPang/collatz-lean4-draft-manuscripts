/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.CycleWordFoundations
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.Tier3AFrontierProblem

/-!
# Tier-3C No-Skipping Strict-Valley Ladder & 2-Adic Carry-Quotient Identity

Establishes the structural reduction of **Tier 3C (`No Unbounded Orbits`)** and the
2-adic carry-quotient handoff law across dyadic shells `[2^K, 2^(K+1))`:

1. `full_collatz_iff_tier3a_and_tier3c`: Exact equivalence
   `FullCollatzShortcutConjecture ↔ (Tier3A_NoNontrivialPositiveCycles ∧ Tier3C_NoUnboundedOrbits)`.
2. `unbounded_orbit_tends_to_atTop_and_valley_mod4`: Deterministic non-repetition forces any
   unbounded shortcut orbit to tend to `+∞`, and any strict forever-valley `y` satisfies `3 ≤ y`,
   `y % 4 = 3`, and Mersenne trailing-ones divisibility `2^(r+1) ∣ (y + 1)` across `r`
   consecutive odd steps.
3. `unbounded_orbit_no_skipping_dyadic_valley_ladder`: Every unbounded shortcut orbit produces a
   strictly increasing ladder of odd unbounded strict-valley seeds `L k < L (k+1) ≤ (3*L k + 1)/2 < 2*L k`,
   hitting every dyadic shell `[2^K, 2^(K+1))` above `x₀`.
4. `infinitely_many_empty_unbounded_valley_shells_imply_tier3c`: Zero `IsUnboundedStrictValley`
   seeds along any infinite subsequence of dyadic shells implies `Tier3C_NoUnboundedOrbits`.
5. `bit_exhaustion_carry_quotient_two_adic_identity`: Closed-form carry-quotient and `ZMod (2^M)`
   upper-digit congruence at bit-exhaustion handoff `t = K`, accompanied by a `> 2^27` non-vacuity
   witness and the `5x + 1` shell-skipping contrast witness (`29 ↦ 73`).
-/

namespace CollatzAnalytic.Tier3CNoSkippingValleyLadder

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.Tier3AFrontierProblem

/-! ## 1. Core Definitions -/

/-- Classical Collatz shortcut conjecture for all positive integers `x₀ ≥ 1`. -/
def FullCollatzShortcutConjecture : Prop :=
  ∀ x₀ : ℕ, 1 ≤ x₀ → ∃ t : ℕ, iterShortcut t x₀ = 1

/-- Tier 3C (`No Unbounded Orbits`): every positive shortcut trajectory is bounded above. -/
def Tier3C_NoUnboundedOrbits : Prop :=
  ∀ x₀ : ℕ, 1 ≤ x₀ → ∃ B : ℕ, ∀ t : ℕ, iterShortcut t x₀ ≤ B

/-- Strict forever-valley seed: every strictly positive iterate exceeds `y`. -/
def IsStrictForeverValley (y : ℕ) : Prop :=
  ∀ u : ℕ, 1 ≤ u → y < iterShortcut u y

/-- Odd unbounded strict-valley seed, excluding bounded pre-periodic cycle ancestors. -/
def IsUnboundedStrictValley (y : ℕ) : Prop :=
  1 ≤ y ∧ Odd y ∧ IsStrictForeverValley y ∧ ∀ B : ℕ, ∃ u : ℕ, B < iterShortcut u y

/-! ## 2. Exact Equivalence: Full Collatz <-> Tier 3A ∧ Tier 3C -/

private lemma iterShortcut_one_eq_one_or_two :
    ∀ k : ℕ, iterShortcut k 1 = 1 ∨ iterShortcut k 1 = 2
  | 0 => Or.inl rfl
  | k + 1 => by
      rw [iterShortcut_succ_right]
      rcases iterShortcut_one_eq_one_or_two k with hk | hk <;>
        · rw [hk]; unfold shortcutStep; simp

private lemma iterShortcut_mul_period {S x₀ : ℕ} (hcyc : iterShortcut S x₀ = x₀) :
    ∀ q : ℕ, iterShortcut (q * S) x₀ = x₀
  | 0 => by simp [iterShortcut]
  | q + 1 => by
      rw [Nat.succ_mul, iterShortcut_periodic_add hcyc]
      exact iterShortcut_mul_period hcyc q

theorem full_collatz_iff_tier3a_and_tier3c :
    FullCollatzShortcutConjecture ↔
      (Tier3A_NoNontrivialPositiveCycles ∧ Tier3C_NoUnboundedOrbits) := by
  constructor
  · intro hfull
    refine ⟨?_, ?_⟩
    · intro S x₀ hS hx₀ hcyc
      rcases hfull x₀ hx₀ with ⟨t, ht⟩
      have hts : t ≤ (t + 1) * S := by
        calc t ≤ t + 1 := Nat.le_succ t
          _ = (t + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (t + 1) * S := Nat.mul_le_mul_left (t + 1) hS
      have hx_eq : x₀ = iterShortcut ((t + 1) * S - t) 1 := by
        calc x₀ = iterShortcut ((t + 1) * S) x₀ := (iterShortcut_mul_period hcyc (t + 1)).symm
          _ = iterShortcut (t + ((t + 1) * S - t)) x₀ := by rw [Nat.add_sub_of_le hts]
          _ = iterShortcut ((t + 1) * S - t) (iterShortcut t x₀) := iterShortcut_add _ _ _
          _ = iterShortcut ((t + 1) * S - t) 1 := by rw [ht]
      rw [hx_eq]
      exact iterShortcut_one_eq_one_or_two _
    · intro x₀ hx₀
      rcases hfull x₀ hx₀ with ⟨t₀, ht₀⟩
      refine ⟨(∑ s ∈ Finset.range (t₀ + 1), iterShortcut s x₀) + 2, ?_⟩
      intro t
      rcases le_or_gt t t₀ with ht | htgt
      · have hle : iterShortcut t x₀ ≤ ∑ s ∈ Finset.range (t₀ + 1), iterShortcut s x₀ :=
          Finset.single_le_sum (f := fun s => iterShortcut s x₀)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
        omega
      · have htail : iterShortcut t x₀ = iterShortcut (t - t₀) 1 := by
          calc iterShortcut t x₀ = iterShortcut (t₀ + (t - t₀)) x₀ := by
                rw [Nat.add_sub_of_le (le_of_lt htgt)]
            _ = iterShortcut (t - t₀) (iterShortcut t₀ x₀) := iterShortcut_add _ _ _
            _ = iterShortcut (t - t₀) 1 := by rw [ht₀]
        rcases iterShortcut_one_eq_one_or_two (t - t₀) with h1 | h2
        · rw [htail, h1]; omega
        · rw [htail, h2]; omega
  · rintro ⟨h3a, h3c⟩ x₀ hx₀
    rcases h3c x₀ hx₀ with ⟨B, hB⟩
    let f : Fin (B + 2) → Fin (B + 1) :=
      fun i => ⟨iterShortcut i.val x₀, Nat.lt_succ_of_le (hB i.val)⟩
    have hcard : Fintype.card (Fin (B + 1)) < Fintype.card (Fin (B + 2)) := by simp
    rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨i, j, hij_ne, hij_eq⟩
    have hval_ne : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
    have hfin_eq : iterShortcut i.val x₀ = iterShortcut j.val x₀ := congrArg Fin.val hij_eq
    rcases lt_or_gt_of_ne hval_ne with hij_lt | hji_lt
    · have hSpos : 1 ≤ j.val - i.val := by omega
      have hcyc : iterShortcut (j.val - i.val) (iterShortcut i.val x₀) = iterShortcut i.val x₀ := by
        rw [← iterShortcut_add, Nat.add_sub_of_le (Nat.le_of_lt hij_lt), ← hfin_eq]
      rcases h3a (j.val - i.val) (iterShortcut i.val x₀) hSpos (iterShortcut_pos hx₀ i.val) hcyc with h1 | h2
      · exact ⟨i.val, h1⟩
      · exact ⟨i.val + 1, by rw [iterShortcut_succ_right, h2]; rfl⟩
    · have hSpos : 1 ≤ i.val - j.val := by omega
      have hcyc : iterShortcut (i.val - j.val) (iterShortcut j.val x₀) = iterShortcut j.val x₀ := by
        rw [← iterShortcut_add, Nat.add_sub_of_le (Nat.le_of_lt hji_lt), hfin_eq]
      rcases h3a (i.val - j.val) (iterShortcut j.val x₀) hSpos (iterShortcut_pos hx₀ j.val) hcyc with h1 | h2
      · exact ⟨j.val, h1⟩
      · exact ⟨j.val + 1, by rw [iterShortcut_succ_right, h2]; rfl⟩

/-! ## 3. Divergence to `+∞`, `y ≡ 3 (mod 4)`, & Mersenne Trailing-Ones Cap -/

private lemma unbounded_orbit_tends_to_atTop {x₀ : ℕ}
    (hunb : ∀ B : ℕ, ∃ t : ℕ, B < iterShortcut t x₀) :
    ∀ M : ℕ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → M < iterShortcut t x₀ := by
  intro M
  by_contra hnot
  have hinf : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ iterShortcut t x₀ ≤ M := by
    intro T
    by_contra hno
    exact hnot ⟨T, fun t ht => lt_of_not_ge (fun hle => hno ⟨t, ht, hle⟩)⟩
  let τ : ℕ → ℕ := Nat.rec (Classical.choose (hinf 0))
    (fun _ prev => Classical.choose (hinf (prev + 1)))
  have hτ_le : ∀ k : ℕ, iterShortcut (τ k) x₀ ≤ M := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hinf 0)).2
    | succ k => exact (Classical.choose_spec (hinf (τ k + 1))).2
  have hτ_succ : ∀ k : ℕ, τ k < τ (k + 1) := by
    intro k
    have hge := (Classical.choose_spec (hinf (τ k + 1))).1
    change τ k + 1 ≤ τ (k + 1) at hge
    omega
  have hτ_strict : StrictMono τ := strictMono_nat_of_lt_succ hτ_succ
  let g : Fin (M + 2) → Fin (M + 1) :=
    fun i => ⟨iterShortcut (τ i.val) x₀, Nat.lt_succ_of_le (hτ_le i.val)⟩
  have hcard : Fintype.card (Fin (M + 1)) < Fintype.card (Fin (M + 2)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt g hcard with ⟨i, j, hij_ne, hij_eq⟩
  have hval_ne : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
  have hval_eq : iterShortcut (τ i.val) x₀ = iterShortcut (τ j.val) x₀ := congrArg Fin.val hij_eq
  let a : ℕ := min i.val j.val
  let b : ℕ := max i.val j.val
  have hab_lt : a < b := by omega
  have hτ_ab : τ a < τ b := hτ_strict hab_lt
  have hτ_eq : iterShortcut (τ a) x₀ = iterShortcut (τ b) x₀ := by
    rcases le_or_gt i.val j.val with hle | hgt
    · simp only [a, b, min_eq_left hle, max_eq_right hle]; exact hval_eq
    · simp only [a, b, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]; exact hval_eq.symm
  let t₁ : ℕ := τ a
  let S : ℕ := τ b - τ a
  have hSpos : 1 ≤ S := by omega
  have hcyc : iterShortcut S (iterShortcut t₁ x₀) = iterShortcut t₁ x₀ := by
    rw [← iterShortcut_add]
    have hsum : t₁ + S = τ b := Nat.add_sub_of_le (Nat.le_of_lt hτ_ab)
    rw [hsum, hτ_eq]
  let Bmax : ℕ :=
    (∑ s ∈ Finset.range (t₁ + 1), iterShortcut s x₀) +
      ∑ r ∈ Finset.range S, iterShortcut (t₁ + r) x₀
  rcases hunb Bmax with ⟨t, htgt⟩
  have hle_Bmax : iterShortcut t x₀ ≤ Bmax := by
    rcases le_or_gt t t₁ with ht | htgt
    · have hs : iterShortcut t x₀ ≤ ∑ s ∈ Finset.range (t₁ + 1), iterShortcut s x₀ :=
        Finset.single_le_sum (f := fun s => iterShortcut s x₀)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      omega
    · have ht1 : t₁ ≤ t := le_of_lt htgt
      have hper := iterShortcut_periodic_mod hcyc (t - t₁)
      have htail : iterShortcut t x₀ = iterShortcut (t₁ + (t - t₁) % S) x₀ := by
        calc iterShortcut t x₀ = iterShortcut (t₁ + (t - t₁)) x₀ := by rw [Nat.add_sub_of_le ht1]
          _ = iterShortcut (t - t₁) (iterShortcut t₁ x₀) := iterShortcut_add _ _ _
          _ = iterShortcut ((t - t₁) % S) (iterShortcut t₁ x₀) := hper
          _ = iterShortcut (t₁ + (t - t₁) % S) x₀ := (iterShortcut_add _ _ _).symm
      have hrem : (t - t₁) % S < S := Nat.mod_lt _ (by omega)
      have hr : iterShortcut (t₁ + (t - t₁) % S) x₀ ≤
          ∑ r ∈ Finset.range S, iterShortcut (t₁ + r) x₀ :=
        Finset.single_le_sum (f := fun r => iterShortcut (t₁ + r) x₀)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hrem)
      rw [htail]
      omega
  omega

private lemma strictValley_odd_ge_three_and_mod4 {y : ℕ} (hy : 1 ≤ y)
    (hval : IsStrictForeverValley y) : Odd y ∧ 3 ≤ y ∧ y % 4 = 3 := by
  have h1 : y < iterShortcut 1 y := hval 1 le_rfl
  have h2 : y < iterShortcut 2 y := hval 2 (by omega)
  have hodd : Odd y := by
    rw [Nat.odd_iff]
    by_contra he
    have he0 : y % 2 = 0 := by omega
    have hs1 : iterShortcut 1 y = y / 2 := by
      simp [iterShortcut, shortcutStep, he0]
    omega
  have hne1 : y ≠ 1 := by
    intro h
    subst h
    have hs2 : iterShortcut 2 1 = 1 := by decide
    omega
  have h3 : 3 ≤ y := by
    rw [Nat.odd_iff] at hodd
    omega
  have hmod4 : y % 4 = 3 := by
    by_contra hm
    have hy4 : y % 4 = 1 := by
      rw [Nat.odd_iff] at hodd
      omega
    have hs1 : iterShortcut 1 y = (3 * y + 1) / 2 := by
      simp [iterShortcut, shortcutStep, show y % 2 ≠ 0 by omega]
    have hstep1_even : ((3 * y + 1) / 2) % 2 = 0 := by omega
    have hs2 : iterShortcut 2 y = ((3 * y + 1) / 2) / 2 := by
      rw [iterShortcut_succ_right, hs1]
      simp [shortcutStep, hstep1_even]
    omega
  exact ⟨hodd, h3, hmod4⟩

private lemma shortcutStep_add_one_eq_of_odd {z : ℕ} (hz : Odd z) :
    2 * (shortcutStep z + 1) = 3 * (z + 1) := by
  rw [Nat.odd_iff] at hz
  unfold shortcutStep
  have hne : z % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  omega

private lemma mersenne_pow_dvd_three_pow_mul {y : ℕ} (hy : Odd y) :
    ∀ r : ℕ, (∀ j < r, Odd (iterShortcut (j + 1) y)) →
      2 ^ (r + 1) ∣ 3 ^ r * (y + 1)
  | 0, _ => by
      rw [Nat.odd_iff] at hy
      simp only [pow_zero, one_mul]
      exact ⟨(y + 1) / 2, by omega⟩
  | r + 1, hodd => by
      have ih := mersenne_pow_dvd_three_pow_mul hy r (fun j hj => hodd j (Nat.lt_succ_of_lt hj))
      have hrel : ∀ k : ℕ, (∀ j < k, Odd (iterShortcut (j + 1) y)) →
          2 ^ k * (iterShortcut k y + 1) = 3 ^ k * (y + 1) := by
        intro k hk
        induction k with
        | zero => simp [iterShortcut]
        | succ k ihk =>
            have hk_odd : Odd (iterShortcut k y) := by
              cases k with
              | zero => exact hy
              | succ m => exact hk m (by omega)
            have hstep := shortcutStep_add_one_eq_of_odd hk_odd
            rw [iterShortcut_succ_right]
            calc 2 ^ (k + 1) * (shortcutStep (iterShortcut k y) + 1)
                = 2 ^ k * (2 * (shortcutStep (iterShortcut k y) + 1)) := by rw [pow_succ]; ring
              _ = 2 ^ k * (3 * (iterShortcut k y + 1)) := by rw [hstep]
              _ = 3 * (2 ^ k * (iterShortcut k y + 1)) := by ring
              _ = 3 * (3 ^ k * (y + 1)) := by rw [ihk (fun j hj => hk j (Nat.lt_succ_of_lt hj))]
              _ = 3 ^ (k + 1) * (y + 1) := by rw [pow_succ]; ring
      have hlast_odd : Odd (iterShortcut (r + 1) y) := hodd r (Nat.lt_succ_self r)
      have h2last : 2 ∣ (iterShortcut (r + 1) y + 1) := by
        rw [Nat.odd_iff] at hlast_odd
        exact ⟨(iterShortcut (r + 1) y + 1) / 2, by omega⟩
      have heq := hrel (r + 1) hodd
      rcases h2last with ⟨q, hq⟩
      have hdvd : 2 ^ (r + 2) ∣ 2 ^ (r + 1) * (iterShortcut (r + 1) y + 1) := by
        refine ⟨q, ?_⟩
        rw [hq, pow_succ]
        ring
      rw [heq] at hdvd
      exact hdvd

theorem unbounded_orbit_tends_to_atTop_and_valley_mod4 :
    (∀ (x₀ : ℕ), (∀ B : ℕ, ∃ t : ℕ, B < iterShortcut t x₀) →
      ∀ M : ℕ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → M < iterShortcut t x₀) ∧
    (∀ (y : ℕ), 1 ≤ y → IsStrictForeverValley y →
      3 ≤ y ∧ y % 4 = 3 ∧
      ∀ r : ℕ, (∀ j < r, Odd (iterShortcut (j + 1) y)) → 2 ^ (r + 1) ∣ (y + 1)) := by
  refine ⟨fun x₀ hunb => unbounded_orbit_tends_to_atTop hunb, ?_⟩
  intro y hy hval
  rcases strictValley_odd_ge_three_and_mod4 hy hval with ⟨hodd, h3, hmod4⟩
  refine ⟨h3, hmod4, ?_⟩
  intro r hr
  have hdvd := mersenne_pow_dvd_three_pow_mul hodd r hr
  have hcop : Nat.Coprime (2 ^ (r + 1)) (3 ^ r) :=
    (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow (r + 1) r
  exact hcop.dvd_of_dvd_mul_left hdvd

/-! ## 4. No-Skipping Dyadic Strict-Valley Ladder & Shell-Emptiness Reduction -/

private lemma exists_last_global_min_unbounded_valley {z : ℕ} (hz : 1 ≤ z)
    (hunb : ∀ B : ℕ, ∃ t : ℕ, B < iterShortcut t z) :
    ∃ t_star : ℕ, iterShortcut t_star z ≤ z ∧ IsUnboundedStrictValley (iterShortcut t_star z) := by
  rcases unbounded_orbit_tends_to_atTop hunb z with ⟨T, hT⟩
  let T' : ℕ := max T 1
  let S_img : Finset ℕ := (Finset.range T').image (fun t => iterShortcut t z)
  have hS_ne : S_img.Nonempty := ⟨iterShortcut 0 z, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  let m : ℕ := S_img.min' hS_ne
  let A : Finset ℕ := (Finset.range T').filter (fun t => iterShortcut t z = m)
  have hm_mem : m ∈ S_img := Finset.min'_mem S_img hS_ne
  have hA_ne : A.Nonempty := by
    rcases Finset.mem_image.mp hm_mem with ⟨t₀, ht₀, htz⟩
    exact ⟨t₀, Finset.mem_filter.mpr ⟨ht₀, htz⟩⟩
  let t_star : ℕ := A.max' hA_ne
  have ht_mem := Finset.mem_filter.mp (A.max'_mem hA_ne)
  have ht_lt : t_star < T' := Finset.mem_range.mp ht_mem.1
  have ht_eq : iterShortcut t_star z = m := ht_mem.2
  have hm_le_z : m ≤ z := by
    have hz_mem : z ∈ S_img := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    exact Finset.min'_le S_img z hz_mem
  have hmin_ge_one : 1 ≤ iterShortcut t_star z := iterShortcut_pos hz t_star
  have hstrict : IsStrictForeverValley (iterShortcut t_star z) := by
    intro u hu
    rw [← iterShortcut_add]
    by_cases hsum : t_star + u < T'
    · have hsum_mem : iterShortcut (t_star + u) z ∈ S_img :=
        Finset.mem_image.mpr ⟨t_star + u, Finset.mem_range.mpr hsum, rfl⟩
      have hm_le : m ≤ iterShortcut (t_star + u) z := Finset.min'_le S_img _ hsum_mem
      have hne : iterShortcut (t_star + u) z ≠ m := by
        intro heq
        have hmemA : t_star + u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsum, heq⟩
        have hle_max : t_star + u ≤ t_star := Finset.le_max' A _ hmemA
        omega
      rw [ht_eq]
      exact lt_of_le_of_ne hm_le hne.symm
    · have hgeT : T ≤ t_star + u := by omega
      have hgtz : z < iterShortcut (t_star + u) z := hT (t_star + u) hgeT
      omega
  have hodd : Odd (iterShortcut t_star z) := (strictValley_odd_ge_three_and_mod4 hmin_ge_one hstrict).1
  have hunb_tail : ∀ B : ℕ, ∃ u : ℕ, B < iterShortcut u (iterShortcut t_star z) := by
    intro B
    rcases unbounded_orbit_tends_to_atTop hunb B with ⟨TB, hTB⟩
    let U : ℕ := TB
    refine ⟨U, ?_⟩
    rw [← iterShortcut_add]
    exact hTB (t_star + U) (by omega)
  exact ⟨t_star, by omega, hmin_ge_one, hodd, hstrict, hunb_tail⟩

private lemma exists_next_valley_rung {y : ℕ} (hy : IsUnboundedStrictValley y) :
    ∃ y' : ℕ, IsUnboundedStrictValley y' ∧
      (∃ u : ℕ, 1 ≤ u ∧ y' = iterShortcut u y) ∧
      y < y' ∧ y' ≤ (3 * y + 1) / 2 ∧ (3 * y + 1) / 2 < 2 * y := by
  rcases hy with ⟨hy_pos, hy_odd, hy_strict, hy_unb⟩
  have hy3 : 3 ≤ y := (strictValley_odd_ge_three_and_mod4 hy_pos hy_strict).1 |> fun _ =>
    (strictValley_odd_ge_three_and_mod4 hy_pos hy_strict).2.1
  let z' : ℕ := shortcutStep y
  have hz'_eq : z' = (3 * y + 1) / 2 := by
    rw [Nat.odd_iff] at hy_odd
    simp [z', shortcutStep, show y % 2 ≠ 0 by omega]
  have hz'_pos : 1 ≤ z' := by omega
  have hz'_unb : ∀ B : ℕ, ∃ t : ℕ, B < iterShortcut t z' := by
    intro B
    rcases hy_unb B with ⟨u, huB⟩
    cases u with
    | zero =>
        rcases hy_unb (max B z') with ⟨w, hw⟩
        cases w with
        | zero =>
            have h0 : iterShortcut 0 y = y := rfl
            omega
        | succ w =>
            exact ⟨w, lt_of_le_of_lt (le_max_left _ _) hw⟩
    | succ u => exact ⟨u, huB⟩
  rcases exists_last_global_min_unbounded_valley hz'_pos hz'_unb with ⟨t_star, ht_le, ht_val⟩
  have hstep_pos : 1 ≤ t_star + 1 := by omega
  have heq_y : iterShortcut t_star z' = iterShortcut (t_star + 1) y := rfl
  have hlt : y < iterShortcut t_star z' := by
    rw [heq_y]
    exact hy_strict (t_star + 1) hstep_pos
  refine ⟨iterShortcut t_star z', ht_val, ⟨t_star + 1, hstep_pos, heq_y.symm⟩, hlt, ?_, ?_⟩
  · omega
  · omega

private lemma dyadic_ladder_reaches_shell {L : ℕ → ℕ}
    (hinc : ∀ k : ℕ, L k < L (k + 1)) (hband : ∀ k : ℕ, L (k + 1) < 2 * L k)
    (K : ℕ) (hL0 : L 0 < 2 ^ (K + 1)) :
    ∃ k : ℕ, 2 ^ K ≤ L k ∧ L k < 2 ^ (K + 1) := by
  have hlin : ∀ k : ℕ, L 0 + k ≤ L k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hk := hinc k
        omega
  have hex : ∃ k : ℕ, 2 ^ K ≤ L k := ⟨2 ^ K, by have h := hlin (2 ^ K); omega⟩
  classical
  let k_star : ℕ := Nat.find hex
  have hk_spec : 2 ^ K ≤ L k_star := Nat.find_spec hex
  cases hk0 : k_star with
  | zero =>
      rw [hk0] at hk_spec
      exact ⟨0, hk_spec, hL0⟩
  | succ j =>
      have hj_lt : L j < 2 ^ K := by
        have hnot := Nat.find_min hex (show j < k_star by omega)
        omega
      have hj_step := hband j
      have hk_hi : L k_star < 2 ^ (K + 1) := by
        rw [hk0, pow_succ]
        omega
      exact ⟨k_star, hk_spec, hk_hi⟩

theorem unbounded_orbit_no_skipping_dyadic_valley_ladder {x₀ : ℕ} (hx₀ : 1 ≤ x₀)
    (hunb : ∀ B : ℕ, ∃ t : ℕ, B < iterShortcut t x₀) :
    (∃ L : ℕ → ℕ,
      (L 0) ≤ x₀ ∧
      (∀ k : ℕ, IsUnboundedStrictValley (L k) ∧
        (∃ t : ℕ, L k = iterShortcut t x₀) ∧
        L k < L (k + 1) ∧
        L (k + 1) ≤ (3 * L k + 1) / 2 ∧
        (3 * L k + 1) / 2 < 2 * L k)) ∧
    (∀ K : ℕ, x₀ < 2 ^ (K + 1) →
      ∃ y : ℕ, 2 ^ K ≤ y ∧ y < 2 ^ (K + 1) ∧
        IsUnboundedStrictValley y ∧ (∃ t : ℕ, y = iterShortcut t x₀)) := by
  classical
  let base_spec := exists_last_global_min_unbounded_valley hx₀ hunb
  let t₀ : ℕ := Classical.choose base_spec
  have ht₀ := Classical.choose_spec base_spec
  let Rung := { p : ℕ × ℕ //
    IsUnboundedStrictValley p.1 ∧ p.1 = iterShortcut p.2 x₀ }
  let nextRung : Rung → Rung := fun ⟨⟨y, ty⟩, hy, hty⟩ =>
    let ex := exists_next_valley_rung hy
    let y' := Classical.choose ex
    let hspec := Classical.choose_spec ex
    let u := Classical.choose hspec.2.1
    let hu := Classical.choose_spec hspec.2.1
    ⟨⟨y', ty + u⟩, hspec.1, by
      show y' = iterShortcut (ty + u) x₀
      have hy'_eq : y' = iterShortcut u y := hu.2
      rw [hy'_eq, show y = iterShortcut ty x₀ from hty, ← iterShortcut_add]⟩
  let r₀ : Rung := ⟨⟨iterShortcut t₀ x₀, t₀⟩, ht₀.2, rfl⟩
  let seq : ℕ → Rung := Nat.rec r₀ (fun _ cur => nextRung cur)
  let L : ℕ → ℕ := fun k => (seq k).val.1
  have hL_val : ∀ k : ℕ, IsUnboundedStrictValley (L k) ∧ (∃ t : ℕ, L k = iterShortcut t x₀) := by
    intro k
    exact ⟨(seq k).property.1, (seq k).val.2, (seq k).property.2⟩
  have hL_step : ∀ k : ℕ,
      L k < L (k + 1) ∧ L (k + 1) ≤ (3 * L k + 1) / 2 ∧ (3 * L k + 1) / 2 < 2 * L k := by
    intro k
    have hs := Classical.choose_spec (exists_next_valley_rung (seq k).property.1)
    exact hs.2.2
  refine ⟨⟨L, ht₀.1, fun k => ⟨(hL_val k).1, (hL_val k).2, hL_step k⟩⟩, ?_⟩
  intro K hx₀K
  have hL0K : L 0 < 2 ^ (K + 1) := lt_of_le_of_lt ht₀.1 hx₀K
  rcases dyadic_ladder_reaches_shell (fun k => (hL_step k).1)
      (fun k => lt_of_le_of_lt (hL_step k).2.1 (hL_step k).2.2) K hL0K with ⟨k, hk_lo, hk_hi⟩
  exact ⟨L k, hk_lo, hk_hi, (hL_val k).1, (hL_val k).2⟩

/-- Explicit falsifier contrast: changing multiplier `3` to `5` (`5x + 1`) skips the entire
dyadic shell `[2^5, 2^6)` in one odd shortcut step (`29 ↦ 73`). -/
theorem five_x_plus_one_skips_dyadic_shell_witness :
    2 ^ 4 ≤ 29 ∧ 29 < 2 ^ 5 ∧ Odd 29 ∧ Odd ((5 * 29 + 1) / 2) ∧ 2 ^ 6 ≤ (5 * 29 + 1) / 2 := by
  decide

theorem infinitely_many_empty_unbounded_valley_shells_imply_tier3c
    (hempty : ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧
      ¬ ∃ y : ℕ, 2 ^ K ≤ y ∧ y < 2 ^ (K + 1) ∧ IsUnboundedStrictValley y) :
    Tier3C_NoUnboundedOrbits := by
  intro x₀ hx₀
  by_contra hnot
  have hunb : ∀ B : ℕ, ∃ t : ℕ, B < iterShortcut t x₀ := by
    intro B
    by_contra hle
    exact hnot ⟨B, fun t => Nat.le_of_not_lt (fun hgt => hle ⟨t, hgt⟩)⟩
  let K₀ : ℕ := Nat.log 2 x₀ + 1
  rcases hempty K₀ with ⟨K, hKK₀, hno⟩
  have hxK0 : x₀ < 2 ^ K₀ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x₀
  have h2pow : 2 ^ K₀ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide : 0 < 2) hKK₀
  have h2pow1 : 2 ^ K < 2 ^ (K + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self K)
  have hxK : x₀ < 2 ^ (K + 1) := lt_trans hxK0 (lt_of_le_of_lt h2pow h2pow1)
  rcases (unbounded_orbit_no_skipping_dyadic_valley_ladder hx₀ hunb).2 K hxK with
    ⟨y, hy_lo, hy_hi, hy_val, _⟩
  exact hno ⟨y, hy_lo, hy_hi, hy_val⟩

/-- Corollary: absence of any odd strict forever-valley seed along an infinite subsequence of
dyadic shells also implies `Tier3C_NoUnboundedOrbits`. -/
theorem infinitely_many_empty_strict_valley_shells_imply_tier3c
    (hempty : ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧
      ¬ ∃ y : ℕ, 2 ^ K ≤ y ∧ y < 2 ^ (K + 1) ∧ Odd y ∧ IsStrictForeverValley y) :
    Tier3C_NoUnboundedOrbits := by
  apply infinitely_many_empty_unbounded_valley_shells_imply_tier3c
  intro K₀
  rcases hempty K₀ with ⟨K, hKK₀, hno⟩
  exact ⟨K, hKK₀, fun ⟨y, hlo, hhi, _, hodd, hstr, _⟩ => hno ⟨y, hlo, hhi, hodd, hstr⟩⟩

/-! ## 5. Bit-Exhaustion Carry-Quotient & 2-Adic Upper-Digit Congruence (`t = K`) -/

private lemma two_adic_linear_congr_unique {n a C u₁ u₂ : ℕ}
    (hu₁ : u₁ < 2 ^ n) (hu₂ : u₂ < 2 ^ n)
    (hdvd₁ : 2 ^ n ∣ 3 ^ a * u₁ + C) (hdvd₂ : 2 ^ n ∣ 3 ^ a * u₂ + C) :
    u₁ = u₂ := by
  wlog hle : u₁ ≤ u₂ generalizing u₁ u₂
  · exact (this hu₂ hu₁ hdvd₂ hdvd₁ (le_of_not_ge hle)).symm
  rcases hdvd₁ with ⟨q₁, hq₁⟩
  rcases hdvd₂ with ⟨q₂, hq₂⟩
  have hle_sum : 3 ^ a * u₁ + C ≤ 3 ^ a * u₂ + C :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) C
  have hq_le : q₁ ≤ q₂ := by
    have hpow : 0 < 2 ^ n := pow_pos (by decide) n
    nlinarith
  have hdiff : 3 ^ a * (u₂ - u₁) = 2 ^ n * (q₂ - q₁) := by
    have hmul : 3 ^ a * u₁ + 3 ^ a * (u₂ - u₁) = 3 ^ a * u₂ := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hle]
    have hqmul : 2 ^ n * q₁ + 2 ^ n * (q₂ - q₁) = 2 ^ n * q₂ := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hq_le]
    omega
  have hdvd_mul : 2 ^ n ∣ 3 ^ a * (u₂ - u₁) := ⟨q₂ - q₁, hdiff⟩
  have hcop : Nat.Coprime (2 ^ n) (3 ^ a) :=
    (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow n a
  have hdvd_sub : 2 ^ n ∣ (u₂ - u₁) := hcop.dvd_of_dvd_mul_left hdvd_mul
  have hzero : u₂ - u₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_sub (by omega)
  omega

private lemma two_adic_linear_congr_exists (n a C : ℕ) :
    ∃ u : ℕ, u < 2 ^ n ∧ 2 ^ n ∣ 3 ^ a * u + C := by
  let N : ℕ := 2 ^ n
  have hNpos : 0 < N := pow_pos (by decide : 0 < 2) n
  have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  have hcop : Nat.Coprime (3 ^ a) N :=
    ((Nat.coprime_two_left.mpr (by decide : Odd 3)).pow n a).symm
  have hunit : IsUnit ((3 ^ a : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime (3 ^ a) N).mpr hcop
  rcases hunit with ⟨u3, hu3⟩
  let uZ : ZMod N := -((u3⁻¹ : (ZMod N)ˣ) : ZMod N) * (C : ZMod N)
  refine ⟨uZ.val, ZMod.val_lt uZ, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff (3 ^ a * uZ.val + C) N]
  calc (((3 ^ a * uZ.val + C : ℕ) : ZMod N))
      = ((3 ^ a : ℕ) : ZMod N) * (uZ.val : ZMod N) + (C : ZMod N) := by push_cast; ring
    _ = (u3 : ZMod N) * uZ + (C : ZMod N) := by rw [← hu3, ZMod.natCast_zmod_val uZ]
    _ = -((u3 : ZMod N) * ((u3⁻¹ : (ZMod N)ˣ) : ZMod N)) * (C : ZMod N) + (C : ZMod N) := by
          dsimp [uZ]; ring
    _ = -1 * (C : ZMod N) + (C : ZMod N) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    _ = 0 := by ring

private lemma carry_quotient_core_bridge (K M a C u tk : ℕ)
    (hu : u < 2 ^ K) (hdvdK : 2 ^ K ∣ 3 ^ a * u + C)
    (htk : tk = 3 ^ a + (3 ^ a * u + C) / 2 ^ K) :
    ∃! u_tilde : ℕ, u_tilde < 2 ^ (K + M) ∧ 2 ^ (K + M) ∣ (3 ^ a * u_tilde + C) ∧
      u_tilde % 2 ^ K = u ∧
      ((tk : ℕ) : ZMod (2 ^ M)) =
        (3 : ZMod (2 ^ M)) ^ a * (1 - ((u_tilde / 2 ^ K : ℕ) : ZMod (2 ^ M))) := by
  rcases two_adic_linear_congr_exists (K + M) a C with ⟨u_tilde, hu_lt, hdvdKM⟩
  have hmodK : u_tilde % 2 ^ K = u := by
    have hK_dvd_KM : 2 ^ K ∣ 2 ^ (K + M) := Nat.pow_dvd_pow 2 (Nat.le_add_right K M)
    have hK_dvd_ut : 2 ^ K ∣ 3 ^ a * u_tilde + C := dvd_trans hK_dvd_KM hdvdKM
    have hsplit : 3 ^ a * u_tilde + C =
        2 ^ K * (3 ^ a * (u_tilde / 2 ^ K)) + (3 ^ a * (u_tilde % 2 ^ K) + C) := by
      calc 3 ^ a * u_tilde + C
          = 3 ^ a * (2 ^ K * (u_tilde / 2 ^ K) + u_tilde % 2 ^ K) + C := by
              rw [Nat.div_add_mod]
        _ = 2 ^ K * (3 ^ a * (u_tilde / 2 ^ K)) + (3 ^ a * (u_tilde % 2 ^ K) + C) := by ring
    have hK_dvd_rem : 2 ^ K ∣ 3 ^ a * (u_tilde % 2 ^ K) + C :=
      (Nat.dvd_add_right ⟨3 ^ a * (u_tilde / 2 ^ K), rfl⟩).mp (hsplit ▸ hK_dvd_ut)
    exact two_adic_linear_congr_unique (Nat.mod_lt _ (pow_pos (by decide) K)) hu hK_dvd_rem hdvdK
  have hzmod : ((tk : ℕ) : ZMod (2 ^ M)) =
      (3 : ZMod (2 ^ M)) ^ a * (1 - ((u_tilde / 2 ^ K : ℕ) : ZMod (2 ^ M))) := by
    have hdivK_eq : 2 ^ K * ((3 ^ a * u + C) / 2 ^ K) = 3 ^ a * u + C :=
      Nat.mul_div_cancel' hdvdK
    have hut_eq : u_tilde = 2 ^ K * (u_tilde / 2 ^ K) + u := by
      have hdm := Nat.div_add_mod u_tilde (2 ^ K)
      rw [hmodK] at hdm
      exact hdm.symm
    have hsum_eq : 3 ^ a * u_tilde + C =
        2 ^ K * ((3 ^ a * u + C) / 2 ^ K + 3 ^ a * (u_tilde / 2 ^ K)) := by
      calc 3 ^ a * u_tilde + C
          = 3 ^ a * (2 ^ K * (u_tilde / 2 ^ K) + u) + C := by rw [← hut_eq]
        _ = (3 ^ a * u + C) + 2 ^ K * (3 ^ a * (u_tilde / 2 ^ K)) := by ring
        _ = 2 ^ K * ((3 ^ a * u + C) / 2 ^ K) + 2 ^ K * (3 ^ a * (u_tilde / 2 ^ K)) := by
              rw [hdivK_eq]
        _ = 2 ^ K * ((3 ^ a * u + C) / 2 ^ K + 3 ^ a * (u_tilde / 2 ^ K)) := by ring
    rw [pow_add, hsum_eq] at hdvdKM
    have hdvdM : 2 ^ M ∣ (3 ^ a * u + C) / 2 ^ K + 3 ^ a * (u_tilde / 2 ^ K) :=
      Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0 < 2) K) hdvdKM
    have hcast0 : ((((3 ^ a * u + C) / 2 ^ K + 3 ^ a * (u_tilde / 2 ^ K) : ℕ)) : ZMod (2 ^ M)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ (2 ^ M)).mpr hdvdM
    push_cast at hcast0
    have htk_cast : ((tk : ℕ) : ZMod (2 ^ M)) =
        (3 : ZMod (2 ^ M)) ^ a + (((3 ^ a * u + C) / 2 ^ K : ℕ) : ZMod (2 ^ M)) := by
      rw [htk]
      push_cast
      ring
    rw [htk_cast]
    linear_combination hcast0
  refine ⟨u_tilde, ⟨hu_lt, hdvdKM, hmodK, hzmod⟩, ?_⟩
  intro v ⟨hv_lt, hv_dvd, _⟩
  exact two_adic_linear_congr_unique hv_lt hu_lt hv_dvd hdvdKM

theorem bit_exhaustion_carry_quotient_two_adic_identity (K M y₀ : ℕ)
    (hlo : 2 ^ K ≤ y₀) (hhi : y₀ < 2 ^ (K + 1)) :
    let w : ℕ → Bool := fun k => (iterShortcut k y₀ % 2 == 1)
    let a : ℕ := onesTotal K w
    let C : ℕ := wordC K w
    let u : ℕ := y₀ - 2 ^ K
    2 ^ K ∣ (3 ^ a * u + C) ∧
    iterShortcut K y₀ = 3 ^ a + (3 ^ a * u + C) / 2 ^ K ∧
    ∃! u_tilde : ℕ, u_tilde < 2 ^ (K + M) ∧ 2 ^ (K + M) ∣ (3 ^ a * u_tilde + C) ∧
      u_tilde % 2 ^ K = u ∧
      ((iterShortcut K y₀ : ℕ) : ZMod (2 ^ M)) =
        (3 : ZMod (2 ^ M)) ^ a * (1 - ((u_tilde / 2 ^ K : ℕ) : ZMod (2 ^ M))) := by
  intro w a C u
  have hsteps : ∀ k < K, IsCollatzStep (w k) (iterShortcut k y₀) (iterShortcut (k + 1) y₀) := by
    intro k _
    rw [iterShortcut_succ_right]
    exact isCollatzStep_shortcutStep (iterShortcut k y₀)
  have hblock := collatz_block_eq_wordC K w (fun k => iterShortcut k y₀) hsteps
  change 2 ^ K * iterShortcut K y₀ = 3 ^ a * y₀ + C at hblock
  have hu_lt : u < 2 ^ K := by
    have h2 : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [pow_succ]; ring
    omega
  have hy_decomp : y₀ = 2 ^ K + u := (Nat.add_sub_of_le hlo).symm
  have hmul : 2 ^ K * iterShortcut K y₀ = 2 ^ K * 3 ^ a + (3 ^ a * u + C) := by
    calc 2 ^ K * iterShortcut K y₀ = 3 ^ a * (2 ^ K + u) + C := by rw [← hy_decomp]; exact hblock
      _ = 2 ^ K * 3 ^ a + (3 ^ a * u + C) := by ring
  have hdvdK : 2 ^ K ∣ (3 ^ a * u + C) := by
    have hK_dvd_lhs : 2 ^ K ∣ 2 ^ K * iterShortcut K y₀ := ⟨iterShortcut K y₀, rfl⟩
    rw [hmul] at hK_dvd_lhs
    exact (Nat.dvd_add_right ⟨3 ^ a, rfl⟩).mp hK_dvd_lhs
  have htk : iterShortcut K y₀ = 3 ^ a + (3 ^ a * u + C) / 2 ^ K := by
    have hdivK : 2 ^ K * ((3 ^ a * u + C) / 2 ^ K) = 3 ^ a * u + C :=
      Nat.mul_div_cancel' hdvdK
    have hmul2 : 2 ^ K * iterShortcut K y₀ = 2 ^ K * (3 ^ a + (3 ^ a * u + C) / 2 ^ K) := by
      calc 2 ^ K * iterShortcut K y₀ = 2 ^ K * 3 ^ a + (3 ^ a * u + C) := hmul
        _ = 2 ^ K * 3 ^ a + 2 ^ K * ((3 ^ a * u + C) / 2 ^ K) := by rw [hdivK]
        _ = 2 ^ K * (3 ^ a + (3 ^ a * u + C) / 2 ^ K) := by ring
    exact Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) K) hmul2
  exact ⟨hdvdK, htk, carry_quotient_core_bridge K M a C u (iterShortcut K y₀) hu_lt hdvdK htk⟩

/-- Explicit `> 2^27` non-vacuity witness for shell `[2^28, 2^29)`. -/
theorem carry_quotient_nonvacuity_gt_two_pow_27 :
    ∃ y₀ > 2 ^ 27, 2 ^ 28 ≤ y₀ ∧ y₀ < 2 ^ 29 ∧ Odd y₀ :=
  ⟨2 ^ 28 + 3, by decide, by decide, by decide, by decide⟩

end CollatzAnalytic.Tier3CNoSkippingValleyLadder
