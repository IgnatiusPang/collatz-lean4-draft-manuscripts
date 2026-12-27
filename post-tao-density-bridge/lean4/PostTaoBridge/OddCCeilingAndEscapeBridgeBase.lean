/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.TwoThreeAdicResonanceDecoupling
import PostTaoBridge.OddCFixedFloorCheckpointCore
import PostTaoBridge.OddCHalvingTupleTransferBase
import PostTaoBridge.OddCLocalDescentAndCriticalExponentBase

/-!
# Odd-`c` Ceiling, Syracuse Minimums, & Octave Bottoms (`PT #307` Base)

Clean-room Lean `v4.36.0` arithmetic foundations adapting `Ceiling.lean` and `Runs.lean`
(`banthia2026-density-local`, Apache-2.0) to arbitrary odd `c ≥ 1` (`collatzShortcutC c` and
`syrOddStepC c`), with zero Fourier dependencies:

1. `oddPartC`, `LandsBelowC`, `IsSyrBottomC`, and `SyrReachesAsMinC`.
2. Exact correspondence `syrOddStepC_eq_shortcut_iter`, `syr_iterate_in_shortcut_orbit`,
   and `shortcut_oddPartC_in_syr_orbit`.
3. `stays_above_of_syr_min` and `syrReachesAsMinC_unique` (disjoint minimum basins).
4. `exists_future_bottom_of_odd` and exact odd-`c` `thin_minimum`
   (`exists_bottom_in_octave_of_nonrepeating`): every non-repeating odd orbit attains a
   Syracuse bottom inside `(M, 2 * M]` for every `M ≥ max x c`.

Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero `PT #298`
or legacy hub imports.
-/

namespace PostTaoBridge.OddCCeilingAndEscapeBridgeBase

open scoped BigOperators Classical
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCHalvingTupleTransferBase

/-! ## 1. Core Definitions & `oddPartC` Lemmas -/

/-- Odd part `n / 2 ^ v₂(n)` of a natural number. -/
def oddPartC (n : ℕ) : ℕ :=
  n / 2 ^ v2 n

/-- Trajectory under `collatzShortcutC c` starting at `x` eventually drops strictly below `M`. -/
def LandsBelowC (c M x : ℕ) : Prop :=
  ∃ t : ℕ, Nat.iterate (collatzShortcutC c) t x < M

/-- `b` is a Syracuse forward global minimum (odd, positive, never drops below itself). -/
def IsSyrBottomC (c b : ℕ) : Prop :=
  b % 2 = 1 ∧ 1 ≤ b ∧ ∀ j : ℕ, b ≤ Nat.iterate (syrOddStepC c) j b

/-- The Syracuse orbit of `y` hits `b` and stays at or above `b` forever. -/
def SyrReachesAsMinC (c b y : ℕ) : Prop :=
  (∃ j : ℕ, Nat.iterate (syrOddStepC c) j y = b) ∧
    ∀ j : ℕ, b ≤ Nat.iterate (syrOddStepC c) j y

lemma oddPartC_le (n : ℕ) : oddPartC n ≤ n :=
  Nat.div_le_self n _

lemma oddPartC_of_odd {n : ℕ} (hn_odd : n % 2 = 1) : oddPartC n = n := by
  unfold oddPartC
  have hv : v2 n = 0 := by
    by_contra hne
    have h2 : 2 ∣ 2 ^ v2 n := dvd_pow_self 2 hne
    have hd : 2 ^ v2 n ∣ n := two_pow_v2_dvd (by omega)
    have h2n : 2 ∣ n := dvd_trans h2 hd
    omega
  rw [hv, pow_zero, Nat.div_one]

lemma oddPartC_two_mul {u : ℕ} (hu : 1 ≤ u) : oddPartC (2 * u) = oddPartC u := by
  unfold oddPartC
  rw [v2_two_mul (by omega : 0 < u), pow_add, pow_one,
    Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]

lemma oddPartC_pow2_mul_odd {a u : ℕ} (hu_odd : u % 2 = 1) (hu : 1 ≤ u) :
    oddPartC (2 ^ a * u) = u := by
  induction a with
  | zero => simpa using oddPartC_of_odd hu_odd
  | succ a ih =>
    rw [pow_succ', mul_assoc, oddPartC_two_mul (Nat.mul_pos (Nat.two_pow_pos a) (by omega)), ih]

lemma syrOddStepC_iterate_pos {c x : ℕ} (hx : 1 ≤ x) (j : ℕ) :
    1 ≤ Nat.iterate (syrOddStepC c) j x := by
  induction j with
  | zero => simpa using hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact syrOddStepC_pos ih

lemma syrOddStepC_iterate_odd {c x : ℕ} (hx_odd : x % 2 = 1) (hx : 1 ≤ x) (j : ℕ) :
    Nat.iterate (syrOddStepC c) j x % 2 = 1 := by
  induction j with
  | zero => simpa using hx_odd
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact syrOddStepC_odd (syrOddStepC_iterate_pos hx j)

/-! ## 2. Exact Syracuse-to-Shortcut Orbit Correspondence -/

lemma collatzShortcutC_odd_eq_pow2_mul_syr {c x : ℕ} (hc_odd : c % 2 = 1)
    (hx_odd : x % 2 = 1) (hx : 1 ≤ x) :
    collatzShortcutC c x = 2 ^ (v2 (3 * x + c) - 1) * syrOddStepC c x := by
  have hv1 : 1 ≤ v2 (3 * x + c) := v2_three_mul_add_odd_pos hc_odd hx_odd
  have hmul : 2 ^ v2 (3 * x + c) * syrOddStepC c x = 3 * x + c := two_pow_v2_mul_syrOddStepC hx
  have heq : 2 * ((3 * x + c) / 2) = 3 * x + c :=
    Nat.mul_div_cancel' (by omega : 2 ∣ 3 * x + c)
  have hpow : 2 ^ v2 (3 * x + c) = 2 * 2 ^ (v2 (3 * x + c) - 1) := by
    conv_lhs => rw [show v2 (3 * x + c) = (v2 (3 * x + c) - 1) + 1 by omega, pow_succ']
  unfold collatzShortcutC
  have hne : x % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  conv_lhs => rw [heq, ← hmul, hpow]
  ring

/-- For odd `x ≥ 1`, one Syracuse step equals `v₂(3 * x + c)` odd-`c` shortcut steps. -/
theorem syrOddStepC_eq_shortcut_iter {c x : ℕ} (hc_odd : c % 2 = 1)
    (hx_odd : x % 2 = 1) (hx : 1 ≤ x) :
    Nat.iterate (collatzShortcutC c) (v2 (3 * x + c)) x = syrOddStepC c x := by
  have hv1 : 1 ≤ v2 (3 * x + c) := v2_three_mul_add_odd_pos hc_odd hx_odd
  conv_lhs => rw [show v2 (3 * x + c) = (v2 (3 * x + c) - 1) + 1 by omega]
  rw [Function.iterate_succ_apply, collatzShortcutC_odd_eq_pow2_mul_syr hc_odd hx_odd hx,
    iterate_collatzShortcutC_pow2_mul]

/-- Every Syracuse iterate appears along the forward `collatzShortcutC c` orbit. -/
theorem syr_iterate_in_shortcut_orbit {c x : ℕ} (hc_odd : c % 2 = 1)
    (hx_odd : x % 2 = 1) (hx : 1 ≤ x) (j : ℕ) :
    ∃ t : ℕ, Nat.iterate (collatzShortcutC c) t x = Nat.iterate (syrOddStepC c) j x := by
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    let z := Nat.iterate (syrOddStepC c) j x
    have hz_odd : z % 2 = 1 := syrOddStepC_iterate_odd hx_odd hx j
    have hz_pos : 1 ≤ z := syrOddStepC_iterate_pos hx j
    refine ⟨v2 (3 * z + c) + t, ?_⟩
    rw [Function.iterate_add_apply, ht, syrOddStepC_eq_shortcut_iter hc_odd hz_odd hz_pos]
    exact (Function.iterate_succ_apply' (syrOddStepC c) j x).symm

/-- Every shortcut iterate's odd part appears along the forward `syrOddStepC c` orbit. -/
theorem shortcut_oddPartC_in_syr_orbit {c x : ℕ} (hc_odd : c % 2 = 1)
    (hx_odd : x % 2 = 1) (hx : 1 ≤ x) (t : ℕ) :
    ∃ j : ℕ, oddPartC (Nat.iterate (collatzShortcutC c) t x) = Nat.iterate (syrOddStepC c) j x := by
  induction t with
  | zero => exact ⟨0, oddPartC_of_odd hx_odd⟩
  | succ t ih =>
    obtain ⟨j, hj⟩ := ih
    let z := Nat.iterate (collatzShortcutC c) t x
    have hz_pos : 1 ≤ z := collatzShortcutC_iterate_pos c t hx
    rw [Function.iterate_succ_apply']
    change ∃ j' : ℕ, oddPartC (collatzShortcutC c z) = Nat.iterate (syrOddStepC c) j' x
    by_cases hev : z % 2 = 0
    · refine ⟨j, ?_⟩
      have hdz : 2 * (z / 2) = z := by have := Nat.div_add_mod z 2; omega
      have hstep : collatzShortcutC c z = z / 2 := by unfold collatzShortcutC; simp [hev]
      rw [hstep, ← oddPartC_two_mul (by omega : 1 ≤ z / 2), hdz, hj]
    · have hz_odd : z % 2 = 1 := by omega
      refine ⟨j + 1, ?_⟩
      rw [collatzShortcutC_odd_eq_pow2_mul_syr hc_odd hz_odd hz_pos,
        oddPartC_pow2_mul_odd (syrOddStepC_odd hz_pos) (syrOddStepC_pos hz_pos),
        Function.iterate_succ_apply', ← hj, oddPartC_of_odd hz_odd]

/-! ## 3. Minimum Basins, Uniqueness, & Octave Bottoms (`thin_minimum`) -/

/-- If an odd orbit reaches `b ≥ M` as its Syracuse minimum, it never drops below `M`. -/
theorem stays_above_of_syr_min {c b y M : ℕ} (hc_odd : c % 2 = 1)
    (hy_odd : y % 2 = 1) (hy : 1 ≤ y) (hmin : SyrReachesAsMinC c b y) (hMb : M ≤ b) :
    (∀ t : ℕ, M ≤ Nat.iterate (collatzShortcutC c) t y) ∧ ¬ LandsBelowC c M y := by
  have hall : ∀ t : ℕ, M ≤ Nat.iterate (collatzShortcutC c) t y := by
    intro t
    obtain ⟨j, hj⟩ := shortcut_oddPartC_in_syr_orbit hc_odd hy_odd hy t
    calc M ≤ b := hMb
      _ ≤ Nat.iterate (syrOddStepC c) j y := hmin.2 j
      _ = oddPartC (Nat.iterate (collatzShortcutC c) t y) := hj.symm
      _ ≤ Nat.iterate (collatzShortcutC c) t y := oddPartC_le _
  exact ⟨hall, fun ⟨t, ht⟩ => (not_lt_of_ge (hall t)) ht⟩

/-- Each odd orbit has at most one Syracuse global minimum value. -/
theorem syrReachesAsMinC_unique {c b₁ b₂ y : ℕ}
    (h1 : SyrReachesAsMinC c b₁ y) (h2 : SyrReachesAsMinC c b₂ y) : b₁ = b₂ := by
  obtain ⟨j₁, hj₁⟩ := h1.1
  obtain ⟨j₂, hj₂⟩ := h2.1
  exact le_antisymm (hj₂ ▸ h1.2 j₂) (hj₁ ▸ h2.2 j₁)

/-- Every odd positive integer attains an `IsSyrBottomC c b` along its forward Syracuse orbit. -/
theorem exists_future_bottom_of_odd {c x : ℕ} (hx_odd : x % 2 = 1) (hx : 1 ≤ x) :
    ∃ b, b ≤ x ∧ IsSyrBottomC c b ∧ SyrReachesAsMinC c b x := by
  let S : Set ℕ := Set.range (fun j : ℕ => Nat.iterate (syrOddStepC c) j x)
  have hne : S.Nonempty := ⟨x, 0, rfl⟩
  let b := sInf S
  have hb_mem : b ∈ S := Nat.sInf_mem hne
  obtain ⟨j₀, hj₀⟩ := hb_mem
  dsimp only at hj₀
  have hb_le_all : ∀ j : ℕ, b ≤ Nat.iterate (syrOddStepC c) j x :=
    fun j => Nat.sInf_le ⟨j, rfl⟩
  have hb_le_x : b ≤ x := by simpa using hb_le_all 0
  have hb_odd : b % 2 = 1 := hj₀ ▸ syrOddStepC_iterate_odd hx_odd hx j₀
  have hb_pos : 1 ≤ b := hj₀ ▸ syrOddStepC_iterate_pos hx j₀
  have hb_bot : ∀ j : ℕ, b ≤ Nat.iterate (syrOddStepC c) j b := by
    intro j
    have h := hb_le_all (j + j₀)
    rw [Function.iterate_add_apply, hj₀] at h
    exact h
  exact ⟨b, hb_le_x, ⟨hb_odd, hb_pos, hb_bot⟩, ⟨⟨j₀, hj₀⟩, hb_le_all⟩⟩

/-- **Exact odd-`c` `thin_minimum`:** every non-repeating odd Syracuse orbit visits a bottom
    `b ∈ (M, 2 * M]` for every threshold `M ≥ max x c`. -/
theorem exists_bottom_in_octave_of_nonrepeating {c x M : ℕ} (hc_odd : c % 2 = 1)
    (hx_odd : x % 2 = 1) (hx : 1 ≤ x)
    (hinj : ∀ i j : ℕ, Nat.iterate (syrOddStepC c) i x = Nat.iterate (syrOddStepC c) j x → i = j)
    (hM : max x c ≤ M) :
    ∃ b, M < b ∧ b ≤ 2 * M ∧ IsSyrBottomC c b ∧
      ∃ j : ℕ, Nat.iterate (syrOddStepC c) j x = b := by
  let y : ℕ → ℕ := fun j => Nat.iterate (syrOddStepC c) j x
  let low : Set ℕ := {j : ℕ | y j ≤ M}
  have hlow_fin : low.Finite := by
    have hsub : y '' low ⊆ Set.Iic M := by rintro _ ⟨j, hj, rfl⟩; exact hj
    exact Set.Finite.of_finite_image (Set.finite_Iic M |>.subset hsub)
      (fun i _ j _ h => hinj i j h)
  let lowF : Finset ℕ := hlow_fin.toFinset
  have h0_mem : 0 ∈ lowF := hlow_fin.mem_toFinset.mpr (by
    change x ≤ M; exact le_trans (le_max_left x c) hM)
  let jlast := lowF.max' ⟨0, h0_mem⟩
  have hjlast_le : y jlast ≤ M := hlow_fin.mem_toFinset.mp (Finset.max'_mem lowF ⟨0, h0_mem⟩)
  have hafter : ∀ j : ℕ, jlast + 1 ≤ j → M < y j := by
    intro j hj
    by_contra hnot
    have hleM : y j ≤ M := Nat.le_of_not_lt hnot
    have hmem : j ∈ lowF := hlow_fin.mem_toFinset.mpr hleM
    have hle_last := Finset.le_max' lowF j hmem
    omega
  -- Step from `y jlast ≤ M` into `y (jlast + 1) ≤ 2 * M` using `c ≤ M` and `v₂ ≥ 1`
  have hjump : y (jlast + 1) ≤ 2 * M := by
    have hz_odd : y jlast % 2 = 1 := syrOddStepC_iterate_odd hx_odd hx jlast
    have hz_pos : 1 ≤ y jlast := syrOddStepC_iterate_pos hx jlast
    have hv1 : 1 ≤ v2 (3 * y jlast + c) := v2_three_mul_add_odd_pos hc_odd hz_odd
    have hmul : 2 ^ v2 (3 * y jlast + c) * syrOddStepC c (y jlast) = 3 * y jlast + c :=
      two_pow_v2_mul_syrOddStepC hz_pos
    have h2pow : 2 ≤ 2 ^ v2 (3 * y jlast + c) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ v2 (3 * y jlast + c) := Nat.pow_le_pow_right (by decide) hv1
    have hc_le : c ≤ M := le_trans (le_max_right x c) hM
    have hsucc : y (jlast + 1) = syrOddStepC c (y jlast) :=
      Function.iterate_succ_apply' (syrOddStepC c) jlast x
    rw [hsucc]
    nlinarith
  obtain ⟨b, hb_le, hb_bot, ⟨⟨jrel, hjrel⟩, _⟩⟩ :=
    exists_future_bottom_of_odd
      (syrOddStepC_iterate_odd hx_odd hx (jlast + 1))
      (syrOddStepC_iterate_pos hx (jlast + 1))
  have hhit : y (jrel + (jlast + 1)) = b := by
    dsimp [y]; rw [Function.iterate_add_apply]; exact hjrel
  have hM_lt_b : M < b := by
    rw [← hhit]; exact hafter (jrel + (jlast + 1)) (by omega)
  exact ⟨b, hM_lt_b, hb_le.trans hjump, hb_bot, jrel + (jlast + 1), hhit⟩

end PostTaoBridge.OddCCeilingAndEscapeBridgeBase

/- APAF Bioinformatics | OddCCeilingAndEscapeBridgeBase.lean | Approved | 2026-12-28 -/
