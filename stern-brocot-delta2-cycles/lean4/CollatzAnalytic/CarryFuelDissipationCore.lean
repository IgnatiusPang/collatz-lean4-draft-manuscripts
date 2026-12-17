/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CarryRippleFiltrationCore

/-!
# Carry-Fuel Dissipation Core (`#558`–`#559`)

Connects the exact algebraic carry-splitting identity
`shortcutStep x = carryFreeShortcutStep x + exactCarry x` (`#552`) to global Collatz
bit-length bounds along forward-minimum and divergent orbits:

1. **Fibbinary Bit-Length Ceiling & Power-of-Two Exclusion:**
   Any odd fibbinary number (`(x &&& (x / 2)) = 0`) below `2 ^ B` satisfies `shortcutStep x ≤ 2 ^ B`,
   while no forward minimum `x₀ ≥ 2` (`∀ t, x₀ ≤ iterShortcut t x₀`) can hit a power of `2`.
2. **Bit-Length Gain Bounded by Carry-Active Steps (`#558`):**
   Along any forward-minimum orbit `x₀ ≥ 2`, every increase in binary bit length `Nat.log 2`
   must be paid for by an odd carry-active step (`IsCarryActive`, i.e., `3 ≤ exactCarry`):
   `Nat.log 2 (iterShortcut L x₀) ≤ Nat.log 2 x₀ + #{t < L | IsCarryActive (iterShortcut t x₀)}`.
3. **Infinite Carry-Active Cascade on Divergent Orbits (`#559`):**
   Every divergent `iterShortcut` trajectory visits infinitely many carry-active steps with
   `3 ≤ exactCarry (iterShortcut t x)`.
-/

namespace CollatzAnalytic.CarryFuelDissipationCore

open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.CarryRippleFiltrationCore

/-! ## 1. Carry-Active Steps and Fibbinary Bit-Length Ceiling -/

/-- An odd state is carry-active when its `(x, ⌊x/2⌋)` addition triggers at least one adjacent
`11` bit carry above bit `0`. -/
def IsCarryActive (x : ℕ) : Prop :=
  x % 2 = 1 ∧ (x &&& (x / 2)) ≠ 0

instance : DecidablePred IsCarryActive := fun x =>
  inferInstanceAs (Decidable (x % 2 = 1 ∧ (x &&& (x / 2)) ≠ 0))

/-- Any carry-active step injects `exactCarry x ≥ 3`. -/
theorem exactCarry_ge_three_of_isCarryActive {x : ℕ} (h : IsCarryActive x) :
    3 ≤ exactCarry x := by
  unfold exactCarry
  simp only [h.1, ↓reduceIte]
  have hand : (x &&& (x / 2)) ≠ 0 := h.2
  omega

/-- An odd fibbinary number (`(x &&& (x / 2)) = 0`) below `2 ^ B` satisfies
`shortcutStep x ≤ 2 ^ B`, hitting equality only at exact powers of `2`. -/
theorem fibbinary_odd_shortcutStep_le_two_pow {x B : ℕ} (hx : x < 2 ^ B)
    (hodd : x % 2 = 1) (hfib : (x &&& (x / 2)) = 0) :
    shortcutStep x ≤ 2 ^ B := by
  have hcf : carryFreeShortcutStep x < 2 ^ B := carryFreeShortcutStep_lt_two_pow hx
  have hce : exactCarry x = 1 := by
    unfold exactCarry
    simp only [hodd, hfib, ↓reduceIte]
  rw [shortcutStep_eq_carryFree_add_exactCarry, hce]
  omega

/-- Every power of `2` contracts directly to `1` in `m` shortcut steps. -/
theorem iterShortcut_power_of_two_reaches_one (m : ℕ) :
    iterShortcut m (2 ^ m) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change iterShortcut m (shortcutStep (2 ^ (m + 1))) = 1
    have hev : (2 ^ (m + 1)) % 2 = 0 := by
      rw [pow_succ']
      omega
    have hstep : shortcutStep (2 ^ (m + 1)) = 2 ^ m := by
      unfold shortcutStep
      simp only [hev]
      norm_num
      rw [pow_succ']
      omega
    rw [hstep]
    exact ih

/-- No forward-minimum orbit `x₀ ≥ 2` ever lands on a power of `2`. -/
theorem forward_min_no_power_of_two {x₀ : ℕ} (hx₀ : 2 ≤ x₀)
    (hmin : ∀ t : ℕ, x₀ ≤ iterShortcut t x₀) (t m : ℕ) :
    iterShortcut t x₀ ≠ 2 ^ m := by
  intro heq
  have hhit : iterShortcut (t + m) x₀ = 1 := by
    rw [iterShortcut_add, heq, iterShortcut_power_of_two_reaches_one]
  have hge := hmin (t + m)
  omega

/-! ## 2. Single-Step Bit-Length Bound & Global Carry-Fuel Inequality (`#558`) -/

/-- Any shortcut step from `x ≥ 2` increases `Nat.log 2` by at most `1`. -/
theorem shortcutStep_bitLength_le_succ {x : ℕ} (hx : 2 ≤ x) :
    Nat.log 2 (shortcutStep x) ≤ Nat.log 2 x + 1 := by
  have hlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by decide) x
  have hstep_lt : shortcutStep x < 2 * x := by
    unfold shortcutStep
    split_ifs <;> omega
  have hpow_lt : shortcutStep x < 2 ^ (Nat.log 2 x + 2) := by
    have h2 : 2 * x < 2 ^ (Nat.log 2 x + 2) := by
      calc
        2 * x < 2 * 2 ^ (Nat.log 2 x + 1) := by omega
        _ = 2 ^ (Nat.log 2 x + 2) := by rw [pow_succ']; ring
    exact lt_trans hstep_lt h2
  have hstep_ne : shortcutStep x ≠ 0 := by
    unfold shortcutStep
    split_ifs <;> omega
  have hlog : Nat.log 2 (shortcutStep x) < Nat.log 2 x + 2 :=
    Nat.log_lt_of_lt_pow hstep_ne hpow_lt
  omega

/-- Along any forward-minimum orbit `x₀ ≥ 2`, non-carry-active steps (even or odd fibbinary)
never increase `Nat.log 2`. -/
theorem forward_min_bitLength_step_le_of_not_carryActive {x₀ : ℕ} (hx₀ : 2 ≤ x₀)
    (hmin : ∀ t : ℕ, x₀ ≤ iterShortcut t x₀) (t : ℕ)
    (hnc : ¬ IsCarryActive (iterShortcut t x₀)) :
    Nat.log 2 (iterShortcut (t + 1) x₀) ≤ Nat.log 2 (iterShortcut t x₀) := by
  rw [iterShortcut_succ_right]
  set y := iterShortcut t x₀
  by_cases hodd : y % 2 = 1
  · have hfib : (y &&& (y / 2)) = 0 := by
      by_contra hne
      exact hnc ⟨hodd, hne⟩
    have hlt : y < 2 ^ (Nat.log 2 y + 1) := Nat.lt_pow_succ_log_self (by decide) y
    have hle : shortcutStep y ≤ 2 ^ (Nat.log 2 y + 1) :=
      fibbinary_odd_shortcutStep_le_two_pow hlt hodd hfib
    have hne_pow : shortcutStep y ≠ 2 ^ (Nat.log 2 y + 1) := by
      simpa [y, iterShortcut_succ_right] using
        forward_min_no_power_of_two hx₀ hmin (t + 1) (Nat.log 2 y + 1)
    have hstrict : shortcutStep y < 2 ^ (Nat.log 2 y + 1) := lt_of_le_of_ne hle hne_pow
    have hstep_ne : shortcutStep y ≠ 0 := by
      unfold shortcutStep
      split_ifs <;> omega
    have hlog : Nat.log 2 (shortcutStep y) < Nat.log 2 y + 1 :=
      Nat.log_lt_of_lt_pow hstep_ne hstrict
    omega
  · have hhalf : shortcutStep y = y / 2 := by
      unfold shortcutStep
      split_ifs <;> omega
    rw [hhalf]
    exact Nat.log_mono_right (Nat.div_le_self y 2)

/-- Principal Declaration `#558`: For every forward-minimum orbit `x₀ ≥ 2` and every horizon
`L : ℕ`, binary bit-length growth above `x₀` is bounded by the count of carry-active steps. -/
theorem forward_min_bitLength_gain_le_carryActive_card {x₀ : ℕ} (hx₀ : 2 ≤ x₀)
    (hmin : ∀ t : ℕ, x₀ ≤ iterShortcut t x₀) (L : ℕ) :
    Nat.log 2 (iterShortcut L x₀) ≤
      Nat.log 2 x₀ +
        ((Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀))).card := by
  induction L with
  | zero => simp [iterShortcut]
  | succ L ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hact : IsCarryActive (iterShortcut L x₀)
    · have hy2 : 2 ≤ iterShortcut L x₀ := le_trans hx₀ (hmin L)
      have hstep : Nat.log 2 (iterShortcut (L + 1) x₀) ≤ Nat.log 2 (iterShortcut L x₀) + 1 := by
        rw [iterShortcut_succ_right]
        exact shortcutStep_bitLength_le_succ hy2
      have hnot_mem : L ∉ (Finset.range L).filter (fun t => IsCarryActive (iterShortcut t x₀)) := by
        simp
      simp only [hact, ↓reduceIte, Finset.card_insert_of_notMem hnot_mem]
      omega
    · have hstep := forward_min_bitLength_step_le_of_not_carryActive hx₀ hmin L hact
      simp only [hact, ↓reduceIte]
      omega

/-! ## 3. Divergent Orbits Require Infinitely Many Carry-Active Steps (`#559`) -/

/-- Extract a tail forward minimum along any trajectory whose tail stays `≥ 2`. -/
theorem exists_tail_forward_min {x T : ℕ}
    (htail : ∀ t : ℕ, T ≤ t → 2 ≤ iterShortcut t x) :
    ∃ s₀ : ℕ, 2 ≤ iterShortcut (T + s₀) x ∧
      ∀ s : ℕ, iterShortcut (T + s₀) x ≤ iterShortcut s (iterShortcut (T + s₀) x) := by
  let S : Set ℕ := Set.range (fun s : ℕ => iterShortcut (T + s) x)
  have hne : S.Nonempty := ⟨iterShortcut (T + 0) x, 0, rfl⟩
  have hmem : WellFounded.min wellFounded_lt S hne ∈ S := WellFounded.min_mem wellFounded_lt S hne
  rcases hmem with ⟨s₀, hs₀⟩
  refine ⟨s₀, htail (T + s₀) (by omega), fun s => ?_⟩
  have hadd : iterShortcut s (iterShortcut (T + s₀) x) = iterShortcut (T + (s₀ + s)) x := by
    rw [← iterShortcut_add, Nat.add_assoc]
  rw [hadd]
  have hmin_le : WellFounded.min wellFounded_lt S hne ≤ iterShortcut (T + (s₀ + s)) x :=
    not_lt.mp (WellFounded.not_lt_min wellFounded_lt S (⟨s₀ + s, rfl⟩ : iterShortcut (T + (s₀ + s)) x ∈ S))
  simpa [hs₀] using hmin_le

/-- Principal Declaration `#559`: Any divergent `iterShortcut` trajectory visits infinitely many
carry-active steps (`IsCarryActive`, with `3 ≤ exactCarry (iterShortcut t x)`). -/
theorem divergent_orbit_infinitely_many_carryActive_steps {x : ℕ}
    (hdiv : Filter.Tendsto (fun t : ℕ => iterShortcut t x) Filter.atTop Filter.atTop) :
    ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ IsCarryActive (iterShortcut t x) ∧ 3 ≤ exactCarry (iterShortcut t x) := by
  intro T
  rw [Filter.tendsto_atTop_atTop] at hdiv
  obtain ⟨N, hN⟩ := hdiv 2
  let T₁ := max T N
  have htail : ∀ t : ℕ, T₁ ≤ t → 2 ≤ iterShortcut t x := fun t ht =>
    hN t (le_trans (le_max_right T N) ht)
  obtain ⟨s₀, hy₀_ge2, hy₀_min⟩ := exists_tail_forward_min htail
  set y₀ := iterShortcut (T₁ + s₀) x
  obtain ⟨M, hM⟩ := hdiv (2 ^ (Nat.log 2 y₀ + 1))
  let L := M + 1
  have hbig : 2 ^ (Nat.log 2 y₀ + 1) ≤ iterShortcut L y₀ := by
    have hadd : iterShortcut L y₀ = iterShortcut (T₁ + s₀ + L) x := by
      rw [← iterShortcut_add]
    rw [hadd]
    apply hM
    omega
  have hlog_ge : Nat.log 2 y₀ + 1 ≤ Nat.log 2 (iterShortcut L y₀) := by
    have hlog_pow : Nat.log 2 (2 ^ (Nat.log 2 y₀ + 1)) ≤ Nat.log 2 (iterShortcut L y₀) :=
      Nat.log_mono_right hbig
    have hpow_log : Nat.log 2 (2 ^ (Nat.log 2 y₀ + 1)) = Nat.log 2 y₀ + 1 :=
      Nat.log_pow (by decide : 1 < 2) _
    omega
  have hbound := forward_min_bitLength_gain_le_carryActive_card hy₀_ge2 hy₀_min L
  have hcard_pos : 0 < ((Finset.range L).filter (fun s => IsCarryActive (iterShortcut s y₀))).card := by
    omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hcard_pos
  simp only [Finset.mem_filter, Finset.mem_range] at hs
  have hs_act : IsCarryActive (iterShortcut s y₀) := hs.2
  refine ⟨T₁ + s₀ + s, le_trans (le_max_left T N) (by omega), ?_, ?_⟩
  · simpa [y₀, iterShortcut_add] using hs_act
  · have hce := exactCarry_ge_three_of_isCarryActive hs_act
    simpa [y₀, iterShortcut_add] using hce

end CollatzAnalytic.CarryFuelDissipationCore

/- APAF Bioinformatics | CarryFuelDissipationCore.lean | Approved | 2026-12-17 -/
