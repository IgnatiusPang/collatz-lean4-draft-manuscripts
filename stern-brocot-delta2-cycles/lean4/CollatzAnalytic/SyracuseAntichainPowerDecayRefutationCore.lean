/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore

/-!
# Syracuse Antichain Power-Decay Log-Density Refutation `0 ≤ β ≤ 3 / 5` (`DE-0110`, `Track 44B`)

Strengthens `DE-0109` (`not_uniform_lower_log_density_every_live_tree`, `β = 0`) across the entire
sub-linear exponent interval `0 ≤ β ≤ 3 / 5`:

1. **`PowerDecayLowerLogDensity β`:**
   States `∃ c₀ > 0, ∀ live odd w ≥ 1, liminf logHarmonicSum (ReachesSeed w) X / log X ≥ c₀ / w^β`.
   Recovers `UniformLowerLogDensityEveryLiveTree` at `β = 0` and is monotone in `β`.
2. **Exact Pairwise-Disjoint Syracuse Level Sets (`syrLevelFive d`):**
   Every `w ∈ syrLevelFive d` satisfies `5 ≤ w`, `w % 2 = 1`, `w % 3 ≠ 0`, unique parent recovery
   `syrStep c = w`, `syrStep^[d] w = 5`, and strict pairwise disjointness of `{ReachesSeed w}` across
   each level `d`.
3. **Certified `6`-State `mod 9` Weight Expansion & `DE-0110` Refutation:**
   Using integer weights `[1090, 1650, 820, 720, 470, 1250]` on live residues `mod 9` and exact
   `5`th-power rational lower bounds (`q_a^5 * 2^(3a) ≤ 27 * 10000^5`, `a ∈ 1..18`) across all
   `18` live lifts `mod 27`, proves uniform `101 / 100` level-by-level amplification of
   `∑_{w ∈ syrLevelFive d} wMod9(w % 9) / w^(3/5)`, refuting `PowerDecayLowerLogDensity β`
   for EVERY `0 ≤ β ≤ 3 / 5` (`not_power_decay_lower_log_density_le_three_fifths`).
-/

namespace CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore

/-! ## 1. Inverse-Power Lower Log-Density Hypothesis (`β ≥ 0`) -/

/-- Inverse-power lower logarithmic density floor across all live (`3 ∤ w`) odd trees. -/
def PowerDecayLowerLogDensity (β : ℝ) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ w : ℕ, 1 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (c₀ / (w : ℝ) ^ β) * Real.log (X : ℝ) ≤ logHarmonicSum (ReachesSeed w) X

/-- `PowerDecayLowerLogDensity 0` coincides with `UniformLowerLogDensityEveryLiveTree`. -/
theorem power_decay_zero_iff_uniform :
    PowerDecayLowerLogDensity 0 ↔ UniformLowerLogDensityEveryLiveTree := by
  simp [PowerDecayLowerLogDensity, UniformLowerLogDensityEveryLiveTree]

/-- Monotonicity: if `0 ≤ β₁ ≤ β₂`, `PowerDecayLowerLogDensity β₁ → PowerDecayLowerLogDensity β₂`. -/
theorem power_decay_mono {β₁ β₂ : ℝ} (_h0 : 0 ≤ β₁) (hle : β₁ ≤ β₂)
    (hp : PowerDecayLowerLogDensity β₁) : PowerDecayLowerLogDensity β₂ := by
  rcases hp with ⟨c₀, hc0_pos, htree⟩
  refine ⟨c₀, hc0_pos, fun w hw1 hw2 hw3 => ?_⟩
  obtain ⟨X₀, hX0⟩ := htree w hw1 hw2 hw3
  refine ⟨max X₀ 1, fun X hX => ?_⟩
  have hX_log : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast le_trans (le_max_right X₀ 1) hX)
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
  have hpow_le : (w : ℝ) ^ β₁ ≤ (w : ℝ) ^ β₂ := Real.rpow_le_rpow_of_exponent_le hw_ge1 hle
  have hpow_pos1 : 0 < (w : ℝ) ^ β₁ := by positivity
  have hdiv_le : c₀ / (w : ℝ) ^ β₂ ≤ c₀ / (w : ℝ) ^ β₁ :=
    div_le_div_of_nonneg_left hc0_pos.le hpow_pos1 hpow_le
  exact (mul_le_mul_of_nonneg_right hdiv_le hX_log).trans (hX0 X (le_trans (le_max_left X₀ 1) hX))

/-! ## 2. Syracuse Step & Pairwise-Disjoint Level Sets (`syrLevelFive d`) -/

/-- Exact compressed odd Syracuse map `(3n + 1) / 2^(v₂(3n + 1))`. -/
noncomputable def syrStepNat (n : ℕ) : ℕ :=
  (3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)

private lemma sap_syrStepNat_spec {n : ℕ} (hn : 1 ≤ n) :
    2 ^ padicValNat 2 (3 * n + 1) * syrStepNat n = 3 * n + 1 ∧
    1 ≤ syrStepNat n ∧ syrStepNat n % 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hne : 3 * n + 1 ≠ 0 := by omega
  have hdvd : 2 ^ padicValNat 2 (3 * n + 1) ∣ 3 * n + 1 := by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 _
  have hmul : 2 ^ padicValNat 2 (3 * n + 1) * syrStepNat n = 3 * n + 1 :=
    Nat.mul_div_cancel' hdvd
  have hpos : 1 ≤ syrStepNat n := by
    by_contra h0
    have hz : syrStepNat n = 0 := by omega
    rw [hz, mul_zero] at hmul; omega
  have hodd : syrStepNat n % 2 = 1 := by
    by_contra hev
    have hd2 : 2 ∣ syrStepNat n := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hd2 with ⟨q, hq⟩
    have hsucc : 2 ^ (padicValNat 2 (3 * n + 1) + 1) ∣ 3 * n + 1 := ⟨q, by
      calc 3 * n + 1 = 2 ^ padicValNat 2 (3 * n + 1) * syrStepNat n := hmul.symm
        _ = 2 ^ padicValNat 2 (3 * n + 1) * (2 * q) := by rw [hq]
        _ = 2 ^ (padicValNat 2 (3 * n + 1) + 1) * q := by rw [pow_succ]; ring⟩
    have hle : padicValNat 2 (3 * n + 1) + 1 ≤ padicValNat 2 (3 * n + 1) := by
      rw [Nat.padicValNat_def] at hsucc ⊢; exact (multiplicity_dvd_iff_le hne).mp hsucc
    omega
  exact ⟨hmul, hpos, hodd⟩

private lemma sap_syrStepNat_unique {c w a : ℕ} (_hw1 : 1 ≤ w) (hw_odd : w % 2 = 1)
    (heq : 3 * c + 1 = 2 ^ a * w) : syrStepNat c = w ∧ padicValNat 2 (3 * c + 1) = a := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hne : 3 * c + 1 ≠ 0 := by omega
  have hge : a ≤ padicValNat 2 (3 * c + 1) := by
    rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le hne).mp ⟨w, heq⟩
  have hle : padicValNat 2 (3 * c + 1) ≤ a := by
    by_contra hgt
    rw [Nat.padicValNat_def] at hgt
    rcases (multiplicity_dvd_iff_le hne).mpr (by omega : a + 1 ≤ multiplicity 2 (3 * c + 1)) with ⟨q, hq⟩
    rw [pow_succ, mul_assoc] at hq
    have hmul : w = 2 * q := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) a) (heq.symm.trans hq)
    omega
  have hval : padicValNat 2 (3 * c + 1) = a := le_antisymm hle hge
  have hstep : syrStepNat c = w := by
    unfold syrStepNat; rw [hval, heq, Nat.mul_div_cancel_left _ (pow_pos (by decide) a)]
  exact ⟨hstep, hval⟩

private lemma sap_syrStepNat_one : syrStepNat 1 = 1 := by
  have h := (sap_syrStepNat_unique (c := 1) (w := 1) (a := 2) (by decide) (by decide) (by decide)).1
  exact h

private lemma sap_syrStepNat_five : syrStepNat 5 = 1 := by
  have h := (sap_syrStepNat_unique (c := 5) (w := 1) (a := 4) (by decide) (by decide) (by decide)).1
  exact h

private lemma sap_syrStepNat_iter_one : ∀ k : ℕ, syrStepNat^[k] 1 = 1
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', sap_syrStepNat_iter_one k, sap_syrStepNat_one]

private lemma sap_syrStepNat_iter_five {k : ℕ} (hk : 1 ≤ k) : syrStepNat^[k] 5 = 1 := by
  rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply, sap_syrStepNat_five]
  exact sap_syrStepNat_iter_one (k - 1)

private lemma sap_syrStepNat_iter_spec {x : ℕ} (hx1 : 1 ≤ x) (hx_odd : x % 2 = 1) :
    ∀ k : ℕ, 1 ≤ syrStepNat^[k] x ∧ syrStepNat^[k] x % 2 = 1
  | 0 => ⟨hx1, hx_odd⟩
  | k + 1 => by
      have ih := sap_syrStepNat_iter_spec hx1 hx_odd k
      rw [Function.iterate_succ_apply']
      exact ⟨(sap_syrStepNat_spec ih.1).2.1, (sap_syrStepNat_spec ih.1).2.2⟩

private lemma sap_iterShortcut_two_pow_syr {x : ℕ} (hx1 : 1 ≤ x) (hx_odd : x % 2 = 1) :
    ∀ k r e : ℕ, ∃ r' e' : ℕ,
      iterShortcut k (2 ^ e * syrStepNat^[r] x) = 2 ^ e' * syrStepNat^[r'] x
  | 0, r, e => ⟨r, e, rfl⟩
  | k + 1, r, 0 => by
      rw [pow_zero, one_mul, iterShortcut]
      have hz := sap_syrStepNat_iter_spec hx1 hx_odd r
      have hs := sap_syrStepNat_spec hz.1
      let v := padicValNat 2 (3 * syrStepNat^[r] x + 1)
      have hv1 : 1 ≤ v := by
        have : Fact (Nat.Prime 2) := ⟨by decide⟩
        have hev : 2 ∣ 3 * syrStepNat^[r] x + 1 := Nat.dvd_of_mod_eq_zero (by omega)
        dsimp [v]
        rw [Nat.padicValNat_def]
        exact (multiplicity_dvd_iff_le (by omega)).mp (by simpa using hev)
      have hsc : shortcutStep (syrStepNat^[r] x) = 2 ^ (v - 1) * syrStepNat^[r + 1] x := by
        unfold shortcutStep
        simp only [show syrStepNat^[r] x % 2 ≠ 0 by omega, ↓reduceIte]
        have hpow : 2 ^ v = 2 * 2 ^ (v - 1) := by rw [← pow_succ', Nat.sub_add_cancel hv1]
        have hmul : 3 * syrStepNat^[r] x + 1 = 2 * (2 ^ (v - 1) * syrStepNat (syrStepNat^[r] x)) := by
          calc 3 * syrStepNat^[r] x + 1 = 2 ^ v * syrStepNat (syrStepNat^[r] x) := hs.1.symm
            _ = 2 * (2 ^ (v - 1) * syrStepNat (syrStepNat^[r] x)) := by rw [hpow, mul_assoc]
        rw [Function.iterate_succ_apply']
        omega
      rw [hsc]
      exact sap_iterShortcut_two_pow_syr hx1 hx_odd k (r + 1) (v - 1)
  | k + 1, r, e + 1 => by
      rw [iterShortcut]
      have hsc : shortcutStep (2 ^ (e + 1) * syrStepNat^[r] x) = 2 ^ e * syrStepNat^[r] x := by
        unfold shortcutStep
        have hpow : 2 ^ (e + 1) * syrStepNat^[r] x = 2 * (2 ^ e * syrStepNat^[r] x) := by
          rw [pow_succ']; ring
        have hev : (2 ^ (e + 1) * syrStepNat^[r] x) % 2 = 0 := by rw [hpow]; omega
        simp only [hev, ↓reduceIte]
        rw [hpow, Nat.mul_div_right _ (by decide)]
      rw [hsc]
      exact sap_iterShortcut_two_pow_syr hx1 hx_odd k r e

/-- Bounded live odd Syracuse backward children of `w` (`1 ≤ a ≤ 18`, `3 ∤ c`). -/
def syrLiveChildren18 (w : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 18).filter (fun a => (2 ^ a * w - 1) % 3 = 0 ∧ ((2 ^ a * w - 1) / 3) % 3 ≠ 0)).image
    (fun a => (2 ^ a * w - 1) / 3)

/-- Pairwise-disjoint Syracuse antichain level `d` rooted at `5`. -/
def syrLevelFive : ℕ → Finset ℕ
  | 0 => {5}
  | d + 1 => (syrLevelFive d).biUnion syrLiveChildren18

private lemma sap_child_spec {w c : ℕ} (hw5 : 5 ≤ w) (hw_odd : w % 2 = 1) (hw3 : w % 3 ≠ 0)
    (hc : c ∈ syrLiveChildren18 w) :
    5 ≤ c ∧ c % 2 = 1 ∧ c % 3 ≠ 0 ∧ syrStepNat c = w ∧
    ∃ a ∈ Finset.Icc 1 18, 3 * c + 1 = 2 ^ a * w ∧ c < 2 ^ a * w / 3 + 1 := by
  unfold syrLiveChildren18 at hc
  rw [Finset.mem_image] at hc
  rcases hc with ⟨a, ha_mem, rfl⟩
  rw [Finset.mem_filter, Finset.mem_Icc] at ha_mem
  have ha1 : 1 ≤ a := ha_mem.1.1
  have ha_mod : (2 ^ a * w - 1) % 3 = 0 := ha_mem.2.1
  have hc3 : ((2 ^ a * w - 1) / 3) % 3 ≠ 0 := ha_mem.2.2
  have h1_pow : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
  have heq : 3 * ((2 ^ a * w - 1) / 3) + 1 = 2 ^ a * w := by
    have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha_mod)
    omega
  have hc_odd : ((2 ^ a * w - 1) / 3) % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨k, hk⟩
    have hev : (2 ^ a * w) % 2 = 0 := by rw [hk, mul_assoc]; omega
    omega
  have hc5 : 5 ≤ (2 ^ a * w - 1) / 3 := by
    rcases eq_or_lt_of_le ha1 with rfl | ha2
    · rw [pow_one] at heq hc3
      have hw_gt : 7 < w := by
        by_contra hle
        have : w = 5 ∨ w = 7 := by omega
        rcases this with rfl | rfl <;> omega
      omega
    · have h4_le : 4 ≤ 2 ^ a := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha2)
      have h20 : 20 ≤ 2 ^ a * w := by nlinarith only [h4_le, hw5]
      omega
  have hsyr := (sap_syrStepNat_unique (by omega) hw_odd heq).1
  refine ⟨hc5, hc_odd, hc3, hsyr, a, Finset.mem_Icc.mpr ha_mem.1, heq, ?_⟩
  omega

private lemma sap_syrLevelFive_spec : ∀ d : ℕ, ∀ w ∈ syrLevelFive d,
    5 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧ syrStepNat^[d] w = 5
  | 0, w, hw => by
      simp only [syrLevelFive, Finset.mem_singleton] at hw
      subst hw; refine ⟨by decide, by decide, by decide, rfl⟩
  | d + 1, c, hc => by
      rw [syrLevelFive, Finset.mem_biUnion] at hc
      rcases hc with ⟨w, hw_mem, hc_mem⟩
      obtain ⟨hw5, hw_odd, hw3, hsd⟩ := sap_syrLevelFive_spec d w hw_mem
      obtain ⟨hc5, hc_odd, hc3, hsc, _⟩ := sap_child_spec hw5 hw_odd hw3 hc_mem
      refine ⟨hc5, hc_odd, hc3, ?_⟩
      rw [Function.iterate_succ_apply, hsc, hsd]

private lemma sap_syrChildren_pairwiseDisjoint (d : ℕ) :
    (syrLevelFive d : Set ℕ).PairwiseDisjoint syrLiveChildren18 := by
  intro w₁ hw1 w₂ hw2 hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro c hc1 hc2
  obtain ⟨hw1_5, hw1_odd, hw1_3, _⟩ := sap_syrLevelFive_spec d w₁ hw1
  obtain ⟨hw2_5, hw2_odd, hw2_3, _⟩ := sap_syrLevelFive_spec d w₂ hw2
  have hs1 := (sap_child_spec hw1_5 hw1_odd hw1_3 hc1).2.2.2.1
  have hs2 := (sap_child_spec hw2_5 hw2_odd hw2_3 hc2).2.2.2.1
  exact hne (hs1.symm.trans hs2)

private lemma sap_syrLevelFive_disjoint_le {d w₁ w₂ t₁ t₂ n : ℕ}
    (hw1 : w₁ ∈ syrLevelFive d) (hw2 : w₂ ∈ syrLevelFive d) (hne : w₁ ≠ w₂)
    (ht1 : iterShortcut t₁ n = w₁) (ht2 : iterShortcut t₂ n = w₂) (hle : t₁ ≤ t₂) : False := by
  have hiter : iterShortcut (t₂ - t₁) w₁ = w₂ := by
    rw [← ht1, ← iterShortcut_add, Nat.add_sub_cancel' hle, ht2]
  obtain ⟨hw1_5, hw1_odd, _, hsd1⟩ := sap_syrLevelFive_spec d w₁ hw1
  obtain ⟨hw2_5, hw2_odd, _, hsd2⟩ := sap_syrLevelFive_spec d w₂ hw2
  have hpow0 : 2 ^ 0 * syrStepNat^[0] w₁ = w₁ := by simp
  obtain ⟨r, e, heq⟩ := sap_iterShortcut_two_pow_syr (by omega) hw1_odd (t₂ - t₁) 0 0
  rw [hpow0, hiter] at heq
  have hs_odd : (syrStepNat^[r] w₁) % 2 = 1 := (sap_syrStepNat_iter_spec (by omega) hw1_odd r).2
  have he0 : e = 0 := by
    by_contra he_ne
    have h2d : 2 ∣ 2 ^ e := dvd_pow_self 2 he_ne
    rcases h2d with ⟨m, hm⟩
    rw [hm, mul_assoc] at heq
    omega
  rw [he0, pow_zero, one_mul] at heq
  cases r with
  | zero => simp at heq; exact hne heq.symm
  | succ r' =>
      have hr1 : 1 ≤ r' + 1 := Nat.succ_pos r'
      by_cases hrd : r' + 1 ≤ d
      · have hrem : syrStepNat^[d - (r' + 1)] w₂ = 5 := by
          rw [heq, ← Function.iterate_add_apply, Nat.sub_add_cancel hrd, hsd1]
        have h5_eq : 5 = syrStepNat^[r' + 1] 5 := by
          calc 5 = syrStepNat^[d] w₂ := hsd2.symm
            _ = syrStepNat^[r' + 1 + (d - (r' + 1))] w₂ := by rw [Nat.add_sub_cancel' hrd]
            _ = syrStepNat^[r' + 1] (syrStepNat^[d - (r' + 1)] w₂) := Function.iterate_add_apply _ _ _ _
            _ = syrStepNat^[r' + 1] 5 := by rw [hrem]
        rw [sap_syrStepNat_iter_five hr1] at h5_eq
        omega
      · have hd_lt : d < r' + 1 := Nat.lt_of_not_ge hrd
        have hw2_eq : w₂ = syrStepNat^[r' + 1 - d] 5 := by
          rw [heq, ← hsd1, ← Function.iterate_add_apply, Nat.sub_add_cancel hd_lt.le]
        rw [sap_syrStepNat_iter_five (by omega)] at hw2_eq
        omega

private lemma sap_syrLevelFive_trees_disjoint {d w₁ w₂ : ℕ}
    (hw1 : w₁ ∈ syrLevelFive d) (hw2 : w₂ ∈ syrLevelFive d) (hne : w₁ ≠ w₂) :
    ∀ n : ℕ, ¬ (ReachesSeed w₁ n ∧ ReachesSeed w₂ n) := by
  intro n ⟨⟨t₁, ht1⟩, ⟨t₂, ht2⟩⟩
  rcases le_total t₁ t₂ with hle | hle
  · exact sap_syrLevelFive_disjoint_le hw1 hw2 hne ht1 ht2 hle
  · exact sap_syrLevelFive_disjoint_le hw2 hw1 hne.symm ht2 ht1 hle

/-! ## 3. Certified `6`-Weight `mod 9` Expansion & `DE-0110` Refutation (`β ≤ 3 / 5`) -/

private def sapW9 : ℕ → ℕ
  | 1 => 1090
  | 2 => 1650
  | 4 => 820
  | 5 => 720
  | 7 => 470
  | 8 => 1250
  | _ => 0

private def sapQ : ℕ → ℕ
  | 1 => 12754 | 2 => 8414 | 3 => 5551 | 4 => 3662 | 5 => 2416 | 6 => 1594
  | 7 => 1051  | 8 => 693  | 9 => 457  | 10 => 302 | 11 => 199 | 12 => 131
  | 13 => 86   | 14 => 57  | 15 => 37  | 16 => 24  | 17 => 16  | 18 => 10
  | _ => 0

private lemma sapW9_le_1650 : ∀ n : ℕ, sapW9 n ≤ 1650
  | 1 => by decide
  | 2 => by decide
  | 4 => by decide
  | 5 => by decide
  | 7 => by decide
  | 8 => by decide
  | 0 => by decide
  | 3 => by decide
  | 6 => by decide
  | _ + 9 => by simp [sapW9]

private lemma sapQ_pow5_cert :
    ∀ a ∈ Finset.Icc 1 18, (sapQ a) ^ 5 * 2 ^ (3 * a) ≤ 27 * 10000 ^ 5 := by
  decide

private lemma sapW9_step_cert :
    ∀ r ∈ (Finset.Icc 1 26).filter (fun t => t % 3 ≠ 0),
      101 * 100 * sapW9 (r % 9) ≤
        ∑ a ∈ (Finset.Icc 1 18).filter (fun a => (2 ^ a * r - 1) % 3 = 0 ∧ ((2 ^ a * r - 1) / 3) % 3 ≠ 0),
          sapW9 (((2 ^ a * r - 1) / 3) % 9) * sapQ a := by
  decide

private lemma sap_rpow_three_fifths_lower {w c a : ℕ} (hc1 : 1 ≤ c) (ha : a ∈ Finset.Icc 1 18)
    (heq : 3 * c + 1 = 2 ^ a * w) :
    ((sapQ a : ℝ) / 10000) / (w : ℝ) ^ ((3 : ℝ) / 5) ≤ 1 / (c : ℝ) ^ ((3 : ℝ) / 5) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by
    have : 1 ≤ 2 ^ a * w := by omega
    exact_mod_cast Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at heq; omega
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have hq_pow5 : ((sapQ a : ℝ) / 10000) ^ 5 ≤ ((3 : ℝ) / (2 : ℝ) ^ a) ^ 3 := by
    have hnat : ((sapQ a) ^ 5 * 2 ^ (3 * a) : ℝ) ≤ (27 * 10000 ^ 5 : ℝ) := by
      exact_mod_cast sapQ_pow5_cert a ha
    rw [show (27 : ℝ) = (3 : ℝ) ^ 3 by norm_num, mul_comm 3 a, pow_mul] at hnat
    have hpow_le : ((sapQ a : ℝ) / 10000) ^ 5 ≤ (3 : ℝ) ^ 3 / ((2 : ℝ) ^ a) ^ 3 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hnat]
    rwa [← div_pow] at hpow_le
  have h3c_lt : (3 : ℝ) / (2 : ℝ) ^ a ≤ (w : ℝ) / (c : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hc_pos]
    have h3c_nat : 3 * c ≤ w * 2 ^ a := by rw [mul_comm w]; omega
    exact_mod_cast h3c_nat
  have hratio_pow : ((sapQ a : ℝ) / 10000) ^ 5 ≤ ((w : ℝ) / (c : ℝ)) ^ 3 :=
    hq_pow5.trans (pow_le_pow_left₀ (by positivity) h3c_lt 3)
  have hfrac_le : (sapQ a : ℝ) / 10000 ≤ ((w : ℝ) / (c : ℝ)) ^ ((3 : ℝ) / 5) := by
    have hrhs_eq : (((w : ℝ) / (c : ℝ)) ^ ((3 : ℝ) / 5)) ^ (5 : ℕ) = ((w : ℝ) / (c : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [← hrhs_eq] at hratio_pow
    exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity) hratio_pow
  have hsplit : ((w : ℝ) / (c : ℝ)) ^ ((3 : ℝ) / 5) = (w : ℝ) ^ ((3 : ℝ) / 5) / (c : ℝ) ^ ((3 : ℝ) / 5) :=
    Real.div_rpow hw_pos.le hc_pos.le _
  rw [hsplit] at hfrac_le
  have hmul_le : (sapQ a : ℝ) / 10000 * (c : ℝ) ^ ((3 : ℝ) / 5) ≤ (w : ℝ) ^ ((3 : ℝ) / 5) :=
    (le_div_iff₀ (by positivity)).mp hfrac_le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hmul_le]

private lemma sap_mod27_child_mod_eq {w a : ℕ} (_ha1 : 1 ≤ a) (hr0 : w % 27 ≠ 0) :
    let r := w % 27
    ((2 ^ a * w - 1) % 3 = 0 ∧ ((2 ^ a * w - 1) / 3) % 3 ≠ 0 ↔
      (2 ^ a * r - 1) % 3 = 0 ∧ ((2 ^ a * r - 1) / 3) % 3 ≠ 0) ∧
    ((2 ^ a * r - 1) % 3 = 0 → ((2 ^ a * w - 1) / 3) % 9 = ((2 ^ a * r - 1) / 3) % 9) := by
  intro r
  have hdiv27 : w = 27 * (w / 27) + r := (Nat.div_add_mod w 27).symm
  have h12 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
  have hpos_r : 1 ≤ 2 ^ a * r := Nat.mul_pos h12 (Nat.pos_of_ne_zero hr0)
  have hsplit : 2 ^ a * w - 1 = 3 * (9 * (2 ^ a * (w / 27))) + (2 ^ a * r - 1) := by
    conv_lhs => rw [hdiv27, mul_add, Nat.add_sub_assoc hpos_r,
      show 2 ^ a * (27 * (w / 27)) = 3 * (9 * (2 ^ a * (w / 27))) by ring]
  have hm3 : (2 ^ a * w - 1) % 3 = (2 ^ a * r - 1) % 3 := by
    rw [hsplit]; omega
  have hq_eq : (2 ^ a * w - 1) / 3 = 9 * (2 ^ a * (w / 27)) + (2 ^ a * r - 1) / 3 := by
    rw [hsplit, Nat.mul_add_div (by decide : 0 < 3)]
  have hm9 : ((2 ^ a * w - 1) / 3) % 9 = ((2 ^ a * r - 1) / 3) % 9 := by
    rw [hq_eq]; omega
  have hm3_div : ((2 ^ a * w - 1) / 3) % 3 = ((2 ^ a * r - 1) / 3) % 3 := by
    rw [hq_eq, show 9 * (2 ^ a * (w / 27)) = 3 * (3 * (2 ^ a * (w / 27))) by ring]; omega
  exact ⟨by rw [hm3, hm3_div], fun _ => hm9⟩

private lemma sap_child_sum_step {w : ℕ} (hw5 : 5 ≤ w) (hw_odd : w % 2 = 1) (hw3 : w % 3 ≠ 0) :
    (101 / 100 : ℝ) * ((sapW9 (w % 9) : ℝ) / (w : ℝ) ^ ((3 : ℝ) / 5)) ≤
      ∑ c ∈ syrLiveChildren18 w, (sapW9 (c % 9) : ℝ) / (c : ℝ) ^ ((3 : ℝ) / 5) := by
  let S_a := (Finset.Icc 1 18).filter (fun a => (2 ^ a * w - 1) % 3 = 0 ∧ ((2 ^ a * w - 1) / 3) % 3 ≠ 0)
  have hinj : ∀ a₁ ∈ S_a, ∀ a₂ ∈ S_a, (2 ^ a₁ * w - 1) / 3 = (2 ^ a₂ * w - 1) / 3 → a₁ = a₂ := by
    intro a₁ ha1 a₂ ha2 heq
    rw [Finset.mem_filter, Finset.mem_Icc] at ha1 ha2
    have hmul1 : 3 * ((2 ^ a₁ * w - 1) / 3) + 1 = 2 ^ a₁ * w := by
      have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha1.2.1); omega
    have hmul2 : 3 * ((2 ^ a₂ * w - 1) / 3) + 1 = 2 ^ a₂ * w := by
      have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha2.2.1); omega
    have hpow_eq : 2 ^ a₁ * w = 2 ^ a₂ * w := by linarith only [hmul1, hmul2, heq]
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) (Nat.eq_of_mul_eq_mul_right (by omega) hpow_eq)
  have hsum_img : ∑ c ∈ syrLiveChildren18 w, (sapW9 (c % 9) : ℝ) / (c : ℝ) ^ ((3 : ℝ) / 5) =
      ∑ a ∈ S_a, (sapW9 (((2 ^ a * w - 1) / 3) % 9) : ℝ) / (((2 ^ a * w - 1) / 3 : ℕ) : ℝ) ^ ((3 : ℝ) / 5) := by
    unfold syrLiveChildren18
    exact Finset.sum_image hinj
  rw [hsum_img]
  have hterm : ∀ a ∈ S_a,
      (sapW9 (((2 ^ a * w - 1) / 3) % 9) : ℝ) * ((sapQ a : ℝ) / 10000) / (w : ℝ) ^ ((3 : ℝ) / 5) ≤
        (sapW9 (((2 ^ a * w - 1) / 3) % 9) : ℝ) / (((2 ^ a * w - 1) / 3 : ℕ) : ℝ) ^ ((3 : ℝ) / 5) := by
    intro a ha_mem
    have ha_f := Finset.mem_filter.mp ha_mem
    have ha1 := (Finset.mem_Icc.mp ha_f.1).1
    have h12 : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
    have h3c : 3 * ((2 ^ a * w - 1) / 3) + 1 = 2 ^ a * w := by
      have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha_f.2.1); omega
    have hc1 : 1 ≤ (2 ^ a * w - 1) / 3 := by nlinarith only [h12, hw5, h3c]
    have hlow := sap_rpow_three_fifths_lower hc1 ha_f.1 h3c
    have hmul := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (sapW9 (((2 ^ a * w - 1) / 3) % 9)))
    calc (sapW9 (((2 ^ a * w - 1) / 3) % 9) : ℝ) * ((sapQ a : ℝ) / 10000) / (w : ℝ) ^ ((3 : ℝ) / 5)
        = (sapW9 (((2 ^ a * w - 1) / 3) % 9) : ℝ) * (((sapQ a : ℝ) / 10000) / (w : ℝ) ^ ((3 : ℝ) / 5)) := by ring
      _ ≤ (sapW9 (((2 ^ a * w - 1) / 3) % 9) : ℝ) * (1 / (((2 ^ a * w - 1) / 3 : ℕ) : ℝ) ^ ((3 : ℝ) / 5)) := hmul
      _ = (sapW9 (((2 ^ a * w - 1) / 3) % 9) : ℝ) / (((2 ^ a * w - 1) / 3 : ℕ) : ℝ) ^ ((3 : ℝ) / 5) := by ring
  have hsum1 := Finset.sum_le_sum hterm
  let r := w % 27
  have hr3 : r % 3 ≠ 0 := by
    intro hd; apply hw3
    have hdiv27 : w = 27 * (w / 27) + r := (Nat.div_add_mod w 27).symm
    rw [hdiv27, show 27 * (w / 27) = 3 * (9 * (w / 27)) by ring]; omega
  have hr_ne0 : r ≠ 0 := fun h0 => by rw [h0] at hr3; simp at hr3
  have hr_mem : r ∈ (Finset.Icc 1 26).filter (fun t => t % 3 ≠ 0) := by
    have hr_lt : r < 27 := Nat.mod_lt w (by decide)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr_ne0, by omega⟩, hr3⟩
  let S_r := (Finset.Icc 1 18).filter (fun a => (2 ^ a * r - 1) % 3 = 0 ∧ ((2 ^ a * r - 1) / 3) % 3 ≠ 0)
  have hS_eq : S_a = S_r := by
    ext a
    simp only [S_a, S_r, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨ha, hcond⟩
      exact ⟨ha, (sap_mod27_child_mod_eq ha.1 hr_ne0).1.mp hcond⟩
    · rintro ⟨ha, hcond⟩
      exact ⟨ha, (sap_mod27_child_mod_eq ha.1 hr_ne0).1.mpr hcond⟩
  have hcert := sapW9_step_cert r hr_mem
  have hmod9_w : w % 9 = r % 9 := by
    have hdiv27 : w = 27 * (w / 27) + r := (Nat.div_add_mod w 27).symm
    conv_lhs => rw [hdiv27, show 27 * (w / 27) = 9 * (3 * (w / 27)) by ring]
    omega
  have hsum_nat_eq : ∑ a ∈ S_a, sapW9 (((2 ^ a * w - 1) / 3) % 9) * sapQ a =
      ∑ a ∈ S_r, sapW9 (((2 ^ a * r - 1) / 3) % 9) * sapQ a := by
    rw [hS_eq]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_f := Finset.mem_filter.mp ha
    have hm := (sap_mod27_child_mod_eq (Finset.mem_Icc.mp ha_f.1).1 hr_ne0).2 ha_f.2.1
    rw [hm]
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hcert_R : (101 / 100 : ℝ) * ((sapW9 (w % 9) : ℝ) / (w : ℝ) ^ ((3 : ℝ) / 5)) ≤
      ∑ a ∈ S_a, (sapW9 (((2 ^ a * w - 1) / 3) % 9) : ℝ) * ((sapQ a : ℝ) / 10000) / (w : ℝ) ^ ((3 : ℝ) / 5) := by
    have hc_R : (101 * 100 * (sapW9 (w % 9) : ℝ)) ≤
        ((∑ a ∈ S_a, sapW9 (((2 ^ a * w - 1) / 3) % 9) * sapQ a : ℕ) : ℝ) := by
      rw [hmod9_w, hsum_nat_eq]
      exact_mod_cast hcert
    have hc_sum : (∑ a ∈ S_a, (sapW9 (((2 ^ a * w - 1) / 3) % 9) : ℝ) * ((sapQ a : ℝ) / 10000)) =
        ((∑ a ∈ S_a, sapW9 (((2 ^ a * w - 1) / 3) % 9) * sapQ a : ℕ) : ℝ) / 10000 := by
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [← Finset.sum_div, hc_sum, div_div]
    have hdiv_100 : (101 / 100 : ℝ) * ((sapW9 (w % 9) : ℝ) / (w : ℝ) ^ ((3 : ℝ) / 5)) ≤
        ((∑ a ∈ S_a, sapW9 (((2 ^ a * w - 1) / 3) % 9) * sapQ a : ℕ) : ℝ) / (10000 * (w : ℝ) ^ ((3 : ℝ) / 5)) := by
      rw [show (101 / 100 : ℝ) * ((sapW9 (w % 9) : ℝ) / (w : ℝ) ^ ((3 : ℝ) / 5)) =
        (101 * 100 * (sapW9 (w % 9) : ℝ)) / (10000 * (w : ℝ) ^ ((3 : ℝ) / 5)) by ring]
      exact div_le_div_of_nonneg_right hc_R (by positivity)
    exact hdiv_100
  exact hcert_R.trans hsum1

private lemma sap_level_sum_lower_bound : ∀ d : ℕ,
    (101 / 100 : ℝ) ^ d * (720 / (5 : ℝ) ^ ((3 : ℝ) / 5)) ≤
      ∑ w ∈ syrLevelFive d, (sapW9 (w % 9) : ℝ) / (w : ℝ) ^ ((3 : ℝ) / 5)
  | 0 => by simp [syrLevelFive, sapW9]
  | d + 1 => by
      have ih := sap_level_sum_lower_bound d
      rw [syrLevelFive, Finset.sum_biUnion (sap_syrChildren_pairwiseDisjoint d)]
      have hstep : ∑ w ∈ syrLevelFive d,
          (101 / 100 : ℝ) * ((sapW9 (w % 9) : ℝ) / (w : ℝ) ^ ((3 : ℝ) / 5)) ≤
          ∑ w ∈ syrLevelFive d,
            ∑ c ∈ syrLiveChildren18 w, (sapW9 (c % 9) : ℝ) / (c : ℝ) ^ ((3 : ℝ) / 5) :=
        Finset.sum_le_sum fun w hw => by
          obtain ⟨hw5, hw_odd, hw3, _⟩ := sap_syrLevelFive_spec d w hw
          exact sap_child_sum_step hw5 hw_odd hw3
      rw [← Finset.mul_sum] at hstep
      have hmul := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 101 / 100)
      calc (101 / 100 : ℝ) ^ (d + 1) * (720 / (5 : ℝ) ^ ((3 : ℝ) / 5))
          = (101 / 100 : ℝ) * ((101 / 100 : ℝ) ^ d * (720 / (5 : ℝ) ^ ((3 : ℝ) / 5))) := by
              rw [pow_succ']; ring
        _ ≤ (101 / 100 : ℝ) * ∑ w ∈ syrLevelFive d, (sapW9 (w % 9) : ℝ) / (w : ℝ) ^ ((3 : ℝ) / 5) := hmul
        _ ≤ _ := hstep

private lemma sap_harmonic_le_one_add_log : ∀ X : ℕ, 1 ≤ X →
    ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (X : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | X + 2, _ => by
      have ih := sap_harmonic_le_one_add_log (X + 1) (by omega)
      have hIcc : Finset.Icc 1 (X + 2) = insert (X + 2) (Finset.Icc 1 (X + 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hX1_pos : (0 : ℝ) < ((X + 1 : ℕ) : ℝ) := by positivity
      have hX2_pos : (0 : ℝ) < ((X + 2 : ℕ) : ℝ) := by positivity
      have hlog_sub := Real.log_le_sub_one_of_pos (div_pos hX1_pos hX2_pos)
      rw [Real.log_div hX1_pos.ne' hX2_pos.ne'] at hlog_sub
      have hone_sub : 1 - ((X + 1 : ℕ) : ℝ) / ((X + 2 : ℕ) : ℝ) = (1 : ℝ) / ((X + 2 : ℕ) : ℝ) := by
        push_cast; field_simp [hX2_pos.ne']; ring
      linarith only [ih, hlog_sub, hone_sub]

/-- **Unconditional Refutation of `PowerDecayLowerLogDensity β` for All `0 ≤ β ≤ 3 / 5` (`DE-0110`, `Track 44B`):**
The pairwise-disjoint Syracuse level sets `syrLevelFive d` drive `∑ 1/w^(3/5) → +∞`, refuting every
`PowerDecayLowerLogDensity β` up to `β = 3 / 5` against `∑_{n=1}^X 1/n ≤ 1 + Real.log X`. -/
theorem not_power_decay_lower_log_density_le_three_fifths :
    ∀ β : ℝ, 0 ≤ β → β ≤ 3 / 5 → ¬ PowerDecayLowerLogDensity β := by
  intro β h0 hle hp
  have h35 : PowerDecayLowerLogDensity (3 / 5) := power_decay_mono h0 hle hp
  rcases h35 with ⟨c₀, hc0_pos, htree⟩
  let A : ℝ := c₀ * (720 / (5 : ℝ) ^ ((3 : ℝ) / 5)) / 1650
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hpow_gt : ∃ d : ℕ, 2 / A ≤ (101 / 100 : ℝ) ^ d := by
    have hpow := pow_unbounded_of_one_lt (2 / A) (by norm_num : (1 : ℝ) < 101 / 100)
    rcases hpow with ⟨d, hd⟩
    exact ⟨d, hd.le⟩
  rcases hpow_gt with ⟨d, hd⟩
  have hsum_d_raw : (2 : ℝ) / c₀ ≤ ∑ w ∈ syrLevelFive d, 1 / (w : ℝ) ^ ((3 : ℝ) / 5) := by
    have h1 := sap_level_sum_lower_bound d
    have h2 : ∑ w ∈ syrLevelFive d, (sapW9 (w % 9) : ℝ) / (w : ℝ) ^ ((3 : ℝ) / 5) ≤
        1650 * ∑ w ∈ syrLevelFive d, 1 / (w : ℝ) ^ ((3 : ℝ) / 5) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      have hw9 : (sapW9 (w % 9) : ℝ) ≤ 1650 := by exact_mod_cast sapW9_le_1650 (w % 9)
      have hdiv_nn : 0 ≤ (1 : ℝ) / (w : ℝ) ^ ((3 : ℝ) / 5) := by positivity
      calc (sapW9 (w % 9) : ℝ) / (w : ℝ) ^ ((3 : ℝ) / 5)
          = (sapW9 (w % 9) : ℝ) * (1 / (w : ℝ) ^ ((3 : ℝ) / 5)) := by ring
        _ ≤ 1650 * (1 / (w : ℝ) ^ ((3 : ℝ) / 5)) := mul_le_mul_of_nonneg_right hw9 hdiv_nn
    have h3 : (101 / 100 : ℝ) ^ d * (720 / (5 : ℝ) ^ ((3 : ℝ) / 5)) ≤
        1650 * ∑ w ∈ syrLevelFive d, 1 / (w : ℝ) ^ ((3 : ℝ) / 5) := h1.trans h2
    have h4 : (2 / A) * (720 / (5 : ℝ) ^ ((3 : ℝ) / 5)) ≤
        1650 * ∑ w ∈ syrLevelFive d, 1 / (w : ℝ) ^ ((3 : ℝ) / 5) :=
      (mul_le_mul_of_nonneg_right hd (by positivity)).trans h3
    have hid : (2 / A) * (720 / (5 : ℝ) ^ ((3 : ℝ) / 5)) / 1650 = 2 / c₀ := by
      dsimp [A]; field_simp [hc0_pos.ne']
    linarith only [h4, hid]
  have hroots : ∀ w ∈ syrLevelFive d, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (c₀ / (w : ℝ) ^ ((3 : ℝ) / 5)) * Real.log (X : ℝ) ≤ logHarmonicSum (ReachesSeed w) X :=
    fun w hw => by
      obtain ⟨hw5, hw_odd, hw3, _⟩ := sap_syrLevelFive_spec d w hw
      exact htree w (by omega) hw_odd hw3
  choose X0 hX0 using fun w : {x // x ∈ syrLevelFive d} => hroots w.1 w.2
  let X : ℕ := max 4 ((syrLevelFive d).attach.sup X0)
  have hX4 : 4 ≤ X := le_max_left _ _
  have hsum_lb : 2 * Real.log (X : ℝ) ≤ ∑ w ∈ syrLevelFive d, logHarmonicSum (ReachesSeed w) X := by
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have hterm : ∀ w ∈ syrLevelFive d, (c₀ / (w : ℝ) ^ ((3 : ℝ) / 5)) * Real.log (X : ℝ) ≤
        logHarmonicSum (ReachesSeed w) X := fun w hw => by
      have hX_ge : X0 ⟨w, hw⟩ ≤ X := le_trans (Finset.le_sup (Finset.mem_attach _ ⟨w, hw⟩)) (le_max_right _ _)
      exact hX0 ⟨w, hw⟩ X hX_ge
    calc 2 * Real.log (X : ℝ) = (c₀ * (2 / c₀)) * Real.log (X : ℝ) := by field_simp [hc0_pos.ne']
      _ ≤ (c₀ * ∑ w ∈ syrLevelFive d, 1 / (w : ℝ) ^ ((3 : ℝ) / 5)) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_d_raw hc0_pos.le) hlog_nn
      _ = ∑ w ∈ syrLevelFive d, (c₀ / (w : ℝ) ^ ((3 : ℝ) / 5)) * Real.log (X : ℝ) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => by ring
      _ ≤ ∑ w ∈ syrLevelFive d, logHarmonicSum (ReachesSeed w) X := Finset.sum_le_sum hterm
  have hdisj : (syrLevelFive d : Set ℕ).PairwiseDisjoint fun w => (Finset.Icc 1 X).filter (ReachesSeed w) := by
    intro w₁ hw1 w₂ hw2 hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hni hnj
    rw [Finset.mem_filter] at hni hnj
    exact sap_syrLevelFive_trees_disjoint hw1 hw2 hne n ⟨hni.2, hnj.2⟩
  have hbi_sub : (syrLevelFive d).biUnion (fun w => (Finset.Icc 1 X).filter (ReachesSeed w)) ⊆
      Finset.Icc 1 X := Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
  have hsum_ub : ∑ w ∈ syrLevelFive d, logHarmonicSum (ReachesSeed w) X ≤
      ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by
    unfold logHarmonicSum
    rw [← Finset.sum_biUnion (fun w₁ hw1 w₂ hw2 hne => hdisj hw1 hw2 hne)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hbi_sub (fun _ _ _ => by positivity)
  have hharm := sap_harmonic_le_one_add_log X (by omega)
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have hexp_lt : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
    have h1lt : 1 < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt
    exact h1lt.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hX4))
  linarith only [hsum_lb, hsum_ub, hharm, hlogX_gt1]

end CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore

-- APAF Bioinformatics | SyracuseAntichainPowerDecayRefutationCore.lean | Approved | 2026-12-13
