/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SeedInvariantKrasikovCert
import CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore

/-!
# Forward-Invariant Boundary Antichain & Sub-`0.81` Refutation (`DE-0111`, `Track 45B` Part 1)

Establishes the universal Forward-Invariant Boundary Antichain Principle and applies it to
the bounded-stay reach-one set `B_M` (`BoundedStayReachOne M`):

1. **Universal Boundary Antichain (`forward_invariant_boundary_antichain`):**
   Every finite `syrStepNat`-forward-invariant set `F` of odd integers admits an injective map
   `x ↦ extLiveChild M x ∈ (M, 64 * M]` on its live subset `F_live = {x ∈ F | 3 ∤ x}` (`M = max 5 (F.sup id)`)
   producing pairwise-disjoint backward trees `{ReachesSeed (extLiveChild M x) | x ∈ F_live}` and
   forcing `(F_live.card : ℝ) / (64 * M : ℝ)^β ≤ ∑ w ∈ extChildren, 1 / w^β`.
2. **Bounded-Stay Reach-One Transfer Theorem (`bounded_stay_reach_one_exponent_refutes_power_decay`):**
   Any asymptotic lower bound `c * M^α / (Nat.log 2 M + 1) ≤ |B_M ∩ liveOdd|` with `0 < α ≤ 1`
   automatically refutes `PowerDecayLowerLogDensity β` for every `0 ≤ β < α`.
3. **Unconditional `DE-0111` Refutation (`not_power_decay_lower_log_density_lt_81_100`):**
   Instantiating `seed_invariant_count_k9_coprime3_lower_bound_bounded` (`α = 81 / 100`) on `B_M`
   unconditionally refutes `PowerDecayLowerLogDensity β` for all `0 ≤ β < 81 / 100`.
-/

namespace CollatzAnalytic.ForwardInvariantBoundaryAntichainCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore

/-! ## 1. Elementary Syracuse & Shortcut Trajectory Bridge -/

lemma fiba_syrStepNat_spec {n : ℕ} (hn : 1 ≤ n) :
    2 ^ padicValNat 2 (3 * n + 1) * syrStepNat n = 3 * n + 1 ∧
    1 ≤ syrStepNat n ∧ syrStepNat n % 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hne : 3 * n + 1 ≠ 0 := by omega
  have hdvd : 2 ^ padicValNat 2 (3 * n + 1) ∣ 3 * n + 1 := by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 _
  have hmul : 2 ^ padicValNat 2 (3 * n + 1) * syrStepNat n = 3 * n + 1 := Nat.mul_div_cancel' hdvd
  have hpos : 1 ≤ syrStepNat n :=
    Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hmul; omega
  have hodd : syrStepNat n % 2 = 1 := by
    by_contra hev
    rcases Nat.dvd_of_mod_eq_zero (by omega : syrStepNat n % 2 = 0) with ⟨q, hq⟩
    have hsucc : 2 ^ (padicValNat 2 (3 * n + 1) + 1) ∣ 3 * n + 1 := ⟨q, by
      calc 3 * n + 1 = 2 ^ padicValNat 2 (3 * n + 1) * syrStepNat n := hmul.symm
        _ = 2 ^ padicValNat 2 (3 * n + 1) * (2 * q) := by rw [hq]
        _ = 2 ^ (padicValNat 2 (3 * n + 1) + 1) * q := by rw [pow_succ]; ring⟩
    have hle : padicValNat 2 (3 * n + 1) + 1 ≤ padicValNat 2 (3 * n + 1) := by
      rw [Nat.padicValNat_def] at hsucc ⊢; exact (multiplicity_dvd_iff_le hne).mp hsucc
    omega
  exact ⟨hmul, hpos, hodd⟩

private lemma fiba_syrStepNat_unique {c w a : ℕ} (_hw1 : 1 ≤ w) (hw_odd : w % 2 = 1)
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
  exact ⟨by unfold syrStepNat; rw [hval, heq, Nat.mul_div_cancel_left _ (pow_pos (by decide) a)], hval⟩

lemma fiba_syrStepNat_iter_spec {x : ℕ} (hx1 : 1 ≤ x) (hx_odd : x % 2 = 1) :
    ∀ k : ℕ, 1 ≤ syrStepNat^[k] x ∧ syrStepNat^[k] x % 2 = 1
  | 0 => ⟨hx1, hx_odd⟩
  | k + 1 => by
      have ih := fiba_syrStepNat_iter_spec hx1 hx_odd k
      rw [Function.iterate_succ_apply']
      exact ⟨(fiba_syrStepNat_spec ih.1).2.1, (fiba_syrStepNat_spec ih.1).2.2⟩

lemma fiba_iterShortcut_two_pow_syr {x : ℕ} (hx1 : 1 ≤ x) (hx_odd : x % 2 = 1) :
    ∀ k r e : ℕ, ∃ r' e' : ℕ,
      iterShortcut k (2 ^ e * syrStepNat^[r] x) = 2 ^ e' * syrStepNat^[r'] x
  | 0, r, e => ⟨r, e, rfl⟩
  | k + 1, r, 0 => by
      rw [pow_zero, one_mul, iterShortcut]
      have hz := fiba_syrStepNat_iter_spec hx1 hx_odd r
      have hs := fiba_syrStepNat_spec hz.1
      let v := padicValNat 2 (3 * syrStepNat^[r] x + 1)
      have hv1 : 1 ≤ v := by
        have : Fact (Nat.Prime 2) := ⟨by decide⟩
        have hev : 2 ∣ 3 * syrStepNat^[r] x + 1 := Nat.dvd_of_mod_eq_zero (by omega)
        dsimp [v]; rw [Nat.padicValNat_def]
        exact (multiplicity_dvd_iff_le (by omega)).mp (by simpa using hev)
      have hsc : shortcutStep (syrStepNat^[r] x) = 2 ^ (v - 1) * syrStepNat^[r + 1] x := by
        unfold shortcutStep
        simp only [show syrStepNat^[r] x % 2 ≠ 0 by omega, ↓reduceIte]
        have hpow : 2 ^ v = 2 * 2 ^ (v - 1) := by rw [← pow_succ', Nat.sub_add_cancel hv1]
        have hmul : 3 * syrStepNat^[r] x + 1 = 2 * (2 ^ (v - 1) * syrStepNat (syrStepNat^[r] x)) := by
          calc 3 * syrStepNat^[r] x + 1 = 2 ^ v * syrStepNat (syrStepNat^[r] x) := hs.1.symm
            _ = 2 * (2 ^ (v - 1) * syrStepNat (syrStepNat^[r] x)) := by rw [hpow, mul_assoc]
        rw [Function.iterate_succ_apply']; omega
      rw [hsc]
      exact fiba_iterShortcut_two_pow_syr hx1 hx_odd k (r + 1) (v - 1)
  | k + 1, r, e + 1 => by
      rw [iterShortcut]
      have hsc : shortcutStep (2 ^ (e + 1) * syrStepNat^[r] x) = 2 ^ e * syrStepNat^[r] x := by
        unfold shortcutStep
        have hpow : 2 ^ (e + 1) * syrStepNat^[r] x = 2 * (2 ^ e * syrStepNat^[r] x) := by rw [pow_succ']; ring
        have hev : (2 ^ (e + 1) * syrStepNat^[r] x) % 2 = 0 := by rw [hpow]; omega
        simp only [hev, ↓reduceIte]; rw [hpow, Nat.mul_div_right _ (by decide)]
      rw [hsc]
      exact fiba_iterShortcut_two_pow_syr hx1 hx_odd k r e

private lemma fiba_iterShortcut_even_halve {u : ℕ} :
    ∀ e : ℕ, iterShortcut e (2 ^ e * u) = u
  | 0 => by simp [iterShortcut]
  | e + 1 => by
      have hpow : 2 ^ (e + 1) * u = 2 * (2 ^ e * u) := by rw [pow_succ']; ring
      have hstep : shortcutStep (2 ^ (e + 1) * u) = 2 ^ e * u := by
        unfold shortcutStep
        have hev : (2 ^ (e + 1) * u) % 2 = 0 := by rw [hpow]; omega
        simp only [hev, ↓reduceIte]; rw [hpow, Nat.mul_div_right _ (by decide)]
      rw [iterShortcut, hstep]; exact fiba_iterShortcut_even_halve e

private lemma fiba_reachesSeed_le_det {w₁ w₂ n : ℕ} (h1 : ReachesSeed w₁ n) (h2 : ReachesSeed w₂ n) :
    (∃ k : ℕ, iterShortcut k w₁ = w₂) ∨ (∃ k : ℕ, iterShortcut k w₂ = w₁) := by
  rcases h1 with ⟨t₁, ht1⟩; rcases h2 with ⟨t₂, ht2⟩
  rcases le_total t₁ t₂ with hle | hle
  · left; exact ⟨t₂ - t₁, by rw [← ht1, ← iterShortcut_add, show t₁ + (t₂ - t₁) = t₂ by omega, ht2]⟩
  · right; exact ⟨t₁ - t₂, by rw [← ht2, ← iterShortcut_add, show t₂ + (t₁ - t₂) = t₁ by omega, ht1]⟩

lemma fiba_harmonic_le_one_add_log : ∀ X : ℕ, 1 ≤ X →
    ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (X : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | X + 2, _ => by
      have ih := fiba_harmonic_le_one_add_log (X + 1) (by omega)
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

/-! ## 2. Canonical External Live Child & Forward-Invariant Boundary Antichain Principle -/

private def extThresholdExps (M x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.log 2 (3 * M + 2) + 2)).filter (fun k => 3 * M + 2 ≤ 2 ^ k * x)

private lemma fiba_extThresholdExps_nonempty {M x : ℕ} (hx1 : 1 ≤ x) :
    (extThresholdExps M x).Nonempty := by
  let k_top := Nat.log 2 (3 * M + 2) + 1
  have hk_gt : 3 * M + 2 ≤ 2 ^ k_top := (Nat.lt_pow_succ_log_self (by decide) (3 * M + 2)).le
  refine ⟨k_top, ?_⟩
  unfold extThresholdExps
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by dsimp [k_top]; omega, by dsimp [k_top]; omega⟩, hk_gt.trans (Nat.le_mul_of_pos_right _ hx1)⟩

private def extMinThresholdExp (M x : ℕ) : ℕ :=
  if h : (extThresholdExps M x).Nonempty then (extThresholdExps M x).min' h else 1

private lemma fiba_extMinThresholdExp_spec {M x : ℕ} (hx1 : 1 ≤ x) (hxM : x ≤ M) :
    let k₀ := extMinThresholdExp M x
    1 ≤ k₀ ∧ 3 * M + 2 ≤ 2 ^ k₀ * x ∧ 2 ^ k₀ * x ≤ 6 * M + 2 := by
  have hne := fiba_extThresholdExps_nonempty (M := M) hx1
  let k₀ := (extThresholdExps M x).min' hne
  have hk_eq : extMinThresholdExp M x = k₀ := by unfold extMinThresholdExp; simp [hne, k₀]
  rw [hk_eq]
  have hk_mem : k₀ ∈ extThresholdExps M x := Finset.min'_mem _ hne
  unfold extThresholdExps at hk_mem
  rw [Finset.mem_filter, Finset.mem_Icc] at hk_mem
  refine ⟨hk_mem.1.1, hk_mem.2, ?_⟩
  rcases eq_or_lt_of_le hk_mem.1.1 with hk1 | hk2
  · rw [← hk1, pow_one]; omega
  · have hnot : k₀ - 1 ∉ extThresholdExps M x := fun hm => by
      have := Finset.min'_le _ _ hm
      dsimp [k₀] at this; omega
    have hlt_pow : 2 ^ (k₀ - 1) * x < 3 * M + 2 := by
      unfold extThresholdExps at hnot
      rw [Finset.mem_filter, Finset.mem_Icc] at hnot
      by_contra hge
      exact hnot ⟨⟨by omega, by omega⟩, not_lt.mp hge⟩
    have hpow2 : 2 ^ k₀ * x = 2 * (2 ^ (k₀ - 1) * x) := by
      conv_lhs => rw [show k₀ = (k₀ - 1) + 1 by omega, pow_succ', mul_assoc]
    omega

private def extCandExps (M x : ℕ) : Finset ℕ :=
  let k₀ := extMinThresholdExp M x
  (Finset.Icc k₀ (k₀ + 3)).filter
    (fun a => (2 ^ a * x - 1) % 3 = 0 ∧ ((2 ^ a * x - 1) / 3) % 3 ≠ 0)

private lemma fiba_extCandExps_nonempty {M x : ℕ} (hx1 : 1 ≤ x) (hx3 : x % 3 ≠ 0) :
    (extCandExps M x).Nonempty := by
  let k₀ := extMinThresholdExp M x
  have h2k_mod : 2 ^ k₀ * x % 3 = 1 ∨ 2 ^ k₀ * x % 3 = 2 := by
    have h2_m : 2 ^ k₀ % 3 = 1 ∨ 2 ^ k₀ % 3 = 2 := by
      have h3dvd : ¬ (3 ∣ 2 ^ k₀) := fun h => by
        have hcop : Nat.Coprime 3 (2 ^ k₀) := (by decide : Nat.Coprime 3 2).pow_right k₀
        have : 3 = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h)
        omega
      have h2m3 : 2 ^ k₀ % 3 ≠ 0 := fun h0 => h3dvd (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hxm : x % 3 = 1 ∨ x % 3 = 2 := by omega
    rw [Nat.mul_mod]
    rcases h2_m with h21 | h22 <;> rcases hxm with hx1_m | hx2_m <;> simp [*]
  have hpair : ∀ a : ℕ, k₀ ≤ a → a ≤ k₀ + 1 → (2 ^ a * x - 1) % 3 = 0 →
      (a ∈ extCandExps M x ∨ a + 2 ∈ extCandExps M x) := fun a ha1 ha2 hmod3 => by
    have ha_pos : 1 ≤ a := by
      have h1 : 1 ≤ k₀ := by
        have hne := fiba_extThresholdExps_nonempty (M := M) hx1
        have hk_mem := Finset.min'_mem _ hne
        unfold extThresholdExps at hk_mem
        rw [Finset.mem_filter, Finset.mem_Icc] at hk_mem
        have hk_eq : k₀ = (extThresholdExps M x).min' hne := by
          dsimp [k₀]; unfold extMinThresholdExp; simp [hne]
        rw [hk_eq]; exact hk_mem.1.1
      omega
    by_cases hc3 : ((2 ^ a * x - 1) / 3) % 3 ≠ 0
    · left; unfold extCandExps; rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨ha1, by omega⟩, hmod3, hc3⟩
    · right; unfold extCandExps; rw [Finset.mem_filter, Finset.mem_Icc]
      have h2a2 : 2 ^ (a + 2) * x = 4 * (2 ^ a * x) := by rw [pow_add]; ring
      have h2ax1 : 1 ≤ 2 ^ a * x := Nat.mul_pos (pow_pos (by decide) a) hx1
      have hdvd9 : 9 ∣ 2 ^ a * x - 1 := by omega
      rcases hdvd9 with ⟨q, hq⟩
      have h4_eq : 2 ^ (a + 2) * x - 1 = 36 * q + 3 := by omega
      have hnot3 : ((2 ^ (a + 2) * x - 1) / 3) % 3 ≠ 0 := by omega
      exact ⟨⟨by omega, by omega⟩, by omega, hnot3⟩
  rcases h2k_mod with hm1 | hm2
  · rcases hpair k₀ le_rfl (by omega) (by omega) with ha | hb
    · exact ⟨k₀, ha⟩
    · exact ⟨k₀ + 2, hb⟩
  · have hm1' : (2 ^ (k₀ + 1) * x - 1) % 3 = 0 := by
      have hpow : 2 ^ (k₀ + 1) * x = 2 * (2 ^ k₀ * x) := by rw [pow_succ']; ring
      omega
    rcases hpair (k₀ + 1) (by omega) le_rfl hm1' with ha | hb
    · exact ⟨k₀ + 1, ha⟩
    · exact ⟨k₀ + 3, hb⟩

/-- Canonical external live Syracuse child of `x` strictly inside `(M, 64 * M]`. -/
def extLiveChild (M x : ℕ) : ℕ :=
  let a := if h : (extCandExps M x).Nonempty then (extCandExps M x).min' h else 1
  (2 ^ a * x - 1) / 3

private lemma fiba_extLiveChild_spec {M x : ℕ} (hM5 : 5 ≤ M) (hx1 : 1 ≤ x)
    (hx_odd : x % 2 = 1) (hx3 : x % 3 ≠ 0) (hxM : x ≤ M) :
    let c := extLiveChild M x
    M < c ∧ c ≤ 64 * M ∧ 5 ≤ c ∧ c % 2 = 1 ∧ c % 3 ≠ 0 ∧ syrStepNat c = x := by
  have hne := fiba_extCandExps_nonempty (M := M) hx1 hx3
  let a := (extCandExps M x).min' hne
  have hc_eq : extLiveChild M x = (2 ^ a * x - 1) / 3 := by unfold extLiveChild; simp [hne, a]
  rw [hc_eq]
  have ha_mem : a ∈ extCandExps M x := Finset.min'_mem _ hne
  unfold extCandExps at ha_mem
  rw [Finset.mem_filter, Finset.mem_Icc] at ha_mem
  obtain ⟨hk1, hk_lo, hk_hi⟩ := fiba_extMinThresholdExp_spec hx1 hxM
  let k₀ := extMinThresholdExp M x
  have h2a_ge : 2 ^ k₀ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha_mem.1.1
  have h2a_gt : 3 * M + 2 ≤ 2 ^ a * x :=
    hk_lo.trans (Nat.mul_le_mul_right x h2a_ge)
  have heq3 : 3 * ((2 ^ a * x - 1) / 3) + 1 = 2 ^ a * x := by
    have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha_mem.2.1)
    omega
  have hc_gt : M < (2 ^ a * x - 1) / 3 := by omega
  have ha_pos : 1 ≤ a := le_trans hk1 ha_mem.1.1
  have hc_odd : ((2 ^ a * x - 1) / 3) % 2 = 1 := by
    rcases dvd_pow_self 2 (by omega : a ≠ 0) with ⟨k, hk⟩
    have hev : (2 ^ a * x) % 2 = 0 := by rw [hk, mul_assoc]; omega
    omega
  have h2a_le : 2 ^ a * x ≤ 8 * (6 * M + 2) := by
    have hpow : 2 ^ a ≤ 8 * 2 ^ k₀ := by
      calc 2 ^ a ≤ 2 ^ (k₀ + 3) := Nat.pow_le_pow_right (by decide) ha_mem.1.2
        _ = 8 * 2 ^ k₀ := by rw [pow_add]; ring
    nlinarith only [Nat.mul_le_mul_right x hpow, hk_hi]
  have hc_ub : (2 ^ a * x - 1) / 3 ≤ 64 * M := by omega
  have hsyr := (fiba_syrStepNat_unique hx1 hx_odd heq3).1
  exact ⟨hc_gt, hc_ub, by omega, hc_odd, ha_mem.2.2, hsyr⟩

/-- **Universal Forward-Invariant Boundary Antichain Principle (`Track 45B`):**
For any finite `syrStepNat`-forward-invariant set `F` of odd positive integers, its external
live boundary `F_live.image (extLiveChild M)` (`M = max 5 (F.sup id)`) consists of distinct
live odd integers in `(M, 64 * M]` generating pairwise-disjoint backward trees and forcing
`(F_live.card : ℝ) / (64 * M : ℝ)^β ≤ ∑ w ∈ extChildren, 1 / w^β` (`0 ≤ β`). -/
theorem forward_invariant_boundary_antichain (F : Finset ℕ)
    (hF_odd : ∀ x ∈ F, 1 ≤ x ∧ x % 2 = 1)
    (hF_inv : ∀ x ∈ F, syrStepNat x ∈ F) :
    let M := max 5 (F.sup id)
    let F_live := F.filter (fun x => x % 3 ≠ 0)
    let B_ext := F_live.image (extLiveChild M)
    (∀ w ∈ B_ext, M < w ∧ w ≤ 64 * M ∧ 5 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0) ∧
    (F_live.card = B_ext.card) ∧
    (B_ext : Set ℕ).PairwiseDisjoint (fun w => {n : ℕ | ReachesSeed w n}) ∧
    ∀ β : ℝ, 0 ≤ β →
      (F_live.card : ℝ) / ((64 * M : ℕ) : ℝ) ^ β ≤ ∑ w ∈ B_ext, (1 : ℝ) / (w : ℝ) ^ β := by
  intro M F_live B_ext
  have hM5 : 5 ≤ M := le_max_left _ _
  have hmem_spec : ∀ x ∈ F_live,
      let w := extLiveChild M x
      M < w ∧ w ≤ 64 * M ∧ 5 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧ syrStepNat w = x := fun x hx => by
    have hxF : x ∈ F := (Finset.mem_filter.mp hx).1
    have hx3 : x % 3 ≠ 0 := (Finset.mem_filter.mp hx).2
    have hxo := hF_odd x hxF
    have hxM : x ≤ M := le_trans (Finset.le_sup (f := id) hxF) (le_max_right _ _)
    exact fiba_extLiveChild_spec hM5 hxo.1 hxo.2 hx3 hxM
  have hinj : Set.InjOn (extLiveChild M) F_live := fun x₁ hx1 x₂ hx2 heq => by
    have hs1 := (hmem_spec x₁ hx1).2.2.2.2.2
    have hs2 := (hmem_spec x₂ hx2).2.2.2.2.2
    rw [← hs1, ← hs2, heq]
  have hB_spec : ∀ w ∈ B_ext, M < w ∧ w ≤ 64 * M ∧ 5 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 := by
    intro w hw; rw [Finset.mem_image] at hw; rcases hw with ⟨x, hx, rfl⟩
    have hs := hmem_spec x hx
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
  have hcard_eq : F_live.card = B_ext.card := (Finset.card_image_of_injOn hinj).symm
  have hdisj : (B_ext : Set ℕ).PairwiseDisjoint (fun w => {n : ℕ | ReachesSeed w n}) := by
    intro w₁ hw1 w₂ hw2 hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro n hn1 hn2
    have hstep_stay : ∀ w₁ w₂ : ℕ, w₁ ∈ B_ext → w₂ ∈ B_ext → w₁ ≠ w₂ →
        (∃ k : ℕ, iterShortcut k w₁ = w₂) → False := fun u₁ u₂ hu1 hu2 hu_ne ⟨k, hk⟩ => by
      rcases Finset.mem_image.mp hu1 with ⟨x₁, hx1, rfl⟩
      have hx1F : x₁ ∈ F := (Finset.mem_filter.mp hx1).1
      have hxo := hF_odd x₁ hx1F
      have hu1_spec := hmem_spec x₁ hx1
      have hu2_spec := hB_spec u₂ hu2
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact hu_ne hk
      · obtain ⟨v, hv1, hsyr1⟩ : ∃ v : ℕ, 1 ≤ v ∧ iterShortcut 1 (extLiveChild M x₁) = 2 ^ (v - 1) * x₁ := by
          have hs := fiba_syrStepNat_spec (by omega : 1 ≤ extLiveChild M x₁)
          let v := padicValNat 2 (3 * extLiveChild M x₁ + 1)
          have hv1 : 1 ≤ v := by
            have : Fact (Nat.Prime 2) := ⟨by decide⟩
            have hev : 2 ∣ 3 * extLiveChild M x₁ + 1 := Nat.dvd_of_mod_eq_zero (by omega)
            dsimp [v]; rw [Nat.padicValNat_def]
            exact (multiplicity_dvd_iff_le (by omega)).mp (by simpa using hev)
          refine ⟨v, hv1, ?_⟩
          rw [iterShortcut]; unfold shortcutStep
          simp only [show extLiveChild M x₁ % 2 ≠ 0 by omega, ↓reduceIte, iterShortcut]
          have hpow : 2 ^ v = 2 * 2 ^ (v - 1) := by rw [← pow_succ', Nat.sub_add_cancel hv1]
          have hmul : 3 * extLiveChild M x₁ + 1 = 2 * (2 ^ (v - 1) * x₁) := by
            calc 3 * extLiveChild M x₁ + 1 = 2 ^ v * syrStepNat (extLiveChild M x₁) := hs.1.symm
              _ = 2 ^ v * x₁ := by rw [hu1_spec.2.2.2.2.2]
              _ = 2 * (2 ^ (v - 1) * x₁) := by rw [hpow, mul_assoc]
          omega
        have hk_split : iterShortcut k (extLiveChild M x₁) =
            iterShortcut (k - 1) (2 ^ (v - 1) * x₁) := by
          calc iterShortcut k (extLiveChild M x₁)
              = iterShortcut (1 + (k - 1)) (extLiveChild M x₁) := by congr 1; omega
            _ = iterShortcut (k - 1) (iterShortcut 1 (extLiveChild M x₁)) := iterShortcut_add 1 (k - 1) _
            _ = iterShortcut (k - 1) (2 ^ (v - 1) * x₁) := by rw [hsyr1]
        obtain ⟨r', e', hform⟩ := fiba_iterShortcut_two_pow_syr hxo.1 hxo.2 (k - 1) 0 (v - 1)
        simp only [Function.iterate_zero_apply] at hform
        have hu2_eq : u₂ = 2 ^ e' * syrStepNat^[r'] x₁ := hk.symm.trans (hk_split.trans hform)
        have hr'_mem : syrStepNat^[r'] x₁ ∈ F := by
          clear hk_split hk hu_ne hu2_spec hform hu2_eq
          induction r' with
          | zero => exact hx1F
          | succ r' ihr => rw [Function.iterate_succ_apply']; exact hF_inv _ ihr
        have he0 : e' = 0 := by
          by_contra he_pos
          have h2e : 2 ∣ 2 ^ e' := dvd_pow_self 2 he_pos
          rcases h2e with ⟨m, hm⟩
          have : u₂ % 2 = 0 := by rw [hu2_eq, hm, mul_assoc]; omega
          omega
        rw [he0, pow_zero, one_mul] at hu2_eq
        have hu2_le_M : u₂ ≤ M := by
          rw [hu2_eq]; exact le_trans (Finset.le_sup (f := id) hr'_mem) (le_max_right _ _)
        omega
    rcases fiba_reachesSeed_le_det hn1 hn2 with h12 | h21
    · exact hstep_stay w₁ w₂ hw1 hw2 hne h12
    · exact hstep_stay w₂ w₁ hw2 hw1 hne.symm h21
  refine ⟨hB_spec, hcard_eq, hdisj, fun β hβ => ?_⟩
  have hterm : ∀ w ∈ B_ext, (1 : ℝ) / ((64 * M : ℕ) : ℝ) ^ β ≤ (1 : ℝ) / (w : ℝ) ^ β := fun w hw => by
    have hw_spec := hB_spec w hw
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hw_le : (w : ℝ) ≤ ((64 * M : ℕ) : ℝ) := by exact_mod_cast hw_spec.2.1
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hw_pos β) (Real.rpow_le_rpow hw_pos.le hw_le hβ)
  calc (F_live.card : ℝ) / ((64 * M : ℕ) : ℝ) ^ β
      = (B_ext.card : ℝ) * ((1 : ℝ) / ((64 * M : ℕ) : ℝ) ^ β) := by rw [hcard_eq]; ring
    _ = ∑ _w ∈ B_ext, (1 : ℝ) / ((64 * M : ℕ) : ℝ) ^ β := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ B_ext, (1 : ℝ) / (w : ℝ) ^ β := Finset.sum_le_sum hterm

/-! ## 3. Bounded-Stay Reach-One Set `B_M` & General `DE-0111` Transfer Theorem -/

/-- Bounded-stay reach-one predicate: `n`'s shortcut Collatz orbit reaches `1` without exceeding `M`. -/
def BoundedStayReachOne (M n : ℕ) : Prop :=
  ∃ t : ℕ, iterShortcut t n = 1 ∧ ∀ j ≤ t, iterShortcut j n ≤ M

lemma boundedStayReachOne_isBoundedBackwardClosed (M : ℕ) :
    IsBoundedBackwardClosed M (BoundedStayReachOne M) := by
  refine ⟨?_, ?_⟩
  · intro n _ h2n ⟨t, ht1, htM⟩
    refine ⟨t + 1, ?_, fun j hj => ?_⟩
    · have hs : shortcutStep (2 * n) = n := by unfold shortcutStep; simp
      simpa [iterShortcut, hs] using ht1
    · rcases Nat.eq_zero_or_pos j with rfl | hj1
      · simpa [iterShortcut] using h2n
      · have hs : shortcutStep (2 * n) = n := by unfold shortcutStep; simp
        rw [show j = 1 + (j - 1) by omega, iterShortcut_add]
        simpa [iterShortcut, hs] using htM (j - 1) (by omega)
  · intro m _ hmM ⟨t, ht1, htM⟩ hm3
    refine ⟨t + 1, ?_, fun j hj => ?_⟩
    · have hs : shortcutStep ((2 * m - 1) / 3) = m := by
        unfold shortcutStep
        have hodd : ((2 * m - 1) / 3) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte]; omega
      simpa [iterShortcut, hs] using ht1
    · rcases Nat.eq_zero_or_pos j with rfl | hj1
      · change (2 * m - 1) / 3 ≤ M; omega
      · have hs : shortcutStep ((2 * m - 1) / 3) = m := by
          unfold shortcutStep
          have hodd : ((2 * m - 1) / 3) % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceIte]; omega
        rw [show j = 1 + (j - 1) by omega, iterShortcut_add]
        simpa [iterShortcut, hs] using htM (j - 1) (by omega)

lemma boundedStayReachOne_syrStep_invariant {M x : ℕ} (hx1 : 1 ≤ x) (hx_odd : x % 2 = 1)
    (hxB : BoundedStayReachOne M x) : BoundedStayReachOne M (syrStepNat x) := by
  rcases hxB with ⟨t, ht1, htM⟩
  rcases eq_or_lt_of_le hx1 with rfl | hx_gt1
  · have h1 : syrStepNat 1 = 1 := (fiba_syrStepNat_unique (a := 2) (by decide) (by decide) (by decide)).1
    rw [h1]; exact ⟨0, rfl, fun j hj => by rw [Nat.le_zero.mp hj]; exact le_trans hx1 (htM 0 (Nat.zero_le t))⟩
  · have ht_pos : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0] at ht1; unfold iterShortcut at ht1; omega
    have hs := fiba_syrStepNat_spec hx1
    let v := padicValNat 2 (3 * x + 1)
    have hv1 : 1 ≤ v := by
      have : Fact (Nat.Prime 2) := ⟨by decide⟩
      have hev : 2 ∣ 3 * x + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      dsimp [v]; rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff_le (by omega)).mp (by simpa using hev)
    have hstep_k : ∀ j : ℕ, 1 ≤ j → j ≤ v →
        iterShortcut j x = 2 ^ (v - j) * syrStepNat x := fun j hj1 hjv => by
      have hs1 : iterShortcut 1 x = 2 ^ (v - 1) * syrStepNat x := by
        rw [iterShortcut]; unfold shortcutStep
        simp only [show x % 2 ≠ 0 by omega, ↓reduceIte, iterShortcut]
        have hpow : 2 ^ v = 2 * 2 ^ (v - 1) := by rw [← pow_succ', Nat.sub_add_cancel hv1]
        have hmul : 3 * x + 1 = 2 * (2 ^ (v - 1) * syrStepNat x) := by
          calc 3 * x + 1 = 2 ^ v * syrStepNat x := hs.1.symm
            _ = 2 * (2 ^ (v - 1) * syrStepNat x) := by rw [hpow, mul_assoc]
        omega
      rw [show j = 1 + (j - 1) by omega, iterShortcut_add, hs1]
      have hpow : 2 ^ (v - 1) * syrStepNat x = 2 ^ (j - 1) * (2 ^ (v - j) * syrStepNat x) := by
        rw [← mul_assoc, ← pow_add, show j - 1 + (v - j) = v - 1 by omega]
      rw [hpow, fiba_iterShortcut_even_halve (j - 1), show 1 + (j - 1) = j by omega]
    have hv_le_t : v ≤ t := by
      by_contra hlt
      have ht_lt : t < v := Nat.lt_of_not_le hlt
      have heq := hstep_k t ht_pos ht_lt.le
      rw [ht1] at heq
      have h2d : 2 ∣ 2 ^ (v - t) := dvd_pow_self 2 (by omega)
      rcases h2d with ⟨q, hq⟩
      rw [hq, mul_assoc] at heq; omega
    refine ⟨t - v, ?_, fun j hj => ?_⟩
    · have hv_eq := hstep_k v hv1 le_rfl
      rw [Nat.sub_self, pow_zero, one_mul] at hv_eq
      rw [← hv_eq, ← iterShortcut_add, show v + (t - v) = t by omega, ht1]
    · have hv_eq := hstep_k v hv1 le_rfl
      rw [Nat.sub_self, pow_zero, one_mul] at hv_eq
      rw [← hv_eq, ← iterShortcut_add, add_comm v j]
      exact htM (j + v) (by omega)

/-- **Forward-Invariant Live Family Antichain Transfer (`Track 46B`):**
Any forward-invariant family `F_fn M ⊆ [1, M]` of odd integers coprime to `3` satisfying a power
lower bound `c * M^α / (Nat.log 2 M + 1) ≤ (F_fn M).card` (`0 < α`) refutes
`PowerDecayLowerLogDensity β` for every `0 ≤ β < α`. -/
theorem forward_invariant_live_family_refutes_power_decay {α : ℝ} (_hα0 : 0 < α)
    (F_fn : ℕ → Finset ℕ) (M₀ : ℕ) (hM5 : 5 ≤ M₀)
    (hsub : ∀ M : ℕ, M₀ ≤ M → ∀ x ∈ F_fn M, 1 ≤ x ∧ x ≤ M ∧ x % 2 = 1 ∧ x % 3 ≠ 0)
    (hinv : ∀ M : ℕ, M₀ ≤ M → ∀ x ∈ F_fn M, syrStepNat x ∈ F_fn M)
    (hlb : ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, M₀ ≤ M →
      c * (M : ℝ) ^ α / ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ ((F_fn M).card : ℝ)) :
    ∀ β : ℝ, 0 ≤ β → β < α → ¬ PowerDecayLowerLogDensity β := by
  intro β hβ0 hβα hp
  rcases hlb with ⟨c, hc_pos, hM_lb⟩
  rcases hp with ⟨c₀, hc0_pos, htree⟩
  let δ : ℝ := α - β
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith only [hβα]
  let A : ℝ := c₀ * c / (64 : ℝ) ^ β
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let r_exp : ℝ := (2 : ℝ) ^ δ - 1
  have h2d_gt1 : (1 : ℝ) < (2 : ℝ) ^ δ := by
    rw [← Real.rpow_zero (2 : ℝ)]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hδ_pos
  have hr_pos : 0 < r_exp := by dsimp [r_exp]; linarith only [h2d_gt1]
  let m₀ : ℕ := Nat.ceil (6 / (A * r_exp ^ 2) + 4) + Nat.ceil (Real.logb 2 (M₀ : ℝ)) + 10
  let K : ℕ := 2 * m₀
  let M : ℕ := 2 ^ K
  have hM₀_le : M₀ ≤ M := by
    have hm10 : M₀ ≤ 2 ^ K := by
      have hm_le : (M₀ : ℝ) ≤ (2 : ℝ) ^ K := by
        have h1 : Real.logb 2 (M₀ : ℝ) ≤ (K : ℝ) := by
          have hc := Nat.le_ceil (Real.logb 2 (M₀ : ℝ))
          have hK_ge : (Nat.ceil (Real.logb 2 (M₀ : ℝ)) : ℝ) ≤ (K : ℝ) := by
            exact_mod_cast (by dsimp [K, m₀]; omega : Nat.ceil (Real.logb 2 (M₀ : ℝ)) ≤ K)
          linarith only [hc, hK_ge]
        have h2 : (M₀ : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 (M₀ : ℝ) := by
          have hMpos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
          rw [Real.rpow_logb (by norm_num) (by norm_num) hMpos]
        exact (h2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1)).trans_eq
          (Real.rpow_natCast 2 K)
      exact_mod_cast hm_le
    exact hm10
  have hM_ge5 : 5 ≤ M := le_trans hM5 hM₀_le
  have hlogM : Nat.log 2 M = K := Nat.log_pow (by decide) K
  let F : Finset ℕ := F_fn M
  have hF_odd : ∀ x ∈ F, 1 ≤ x ∧ x % 2 = 1 := fun x hx =>
    ⟨(hsub M hM₀_le x hx).1, (hsub M hM₀_le x hx).2.2.1⟩
  have hF_inv : ∀ x ∈ F, syrStepNat x ∈ F := hinv M hM₀_le
  have hanti := forward_invariant_boundary_antichain F hF_odd hF_inv
  let M_F := max 5 (F.sup id)
  let F_live := F.filter (fun x => x % 3 ≠ 0)
  let B_ext := F_live.image (extLiveChild M_F)
  have hMF_le_M : M_F ≤ M :=
    max_le hM_ge5 (Finset.sup_le fun x hx => (hsub M hM₀_le x hx).2.1)
  have hFlive_eq : F_live = F := by
    ext x; simp only [F_live, Finset.mem_filter]
    exact ⟨fun h => h.1, fun hx => ⟨hx, (hsub M hM₀_le x hx).2.2.2⟩⟩
  have hsum_lb_raw : c₀ * ((F.card : ℝ) / ((64 * M : ℕ) : ℝ) ^ β) ≤
      ∑ w ∈ B_ext, c₀ / (w : ℝ) ^ β := by
    have h1 := hanti.2.2.2 β hβ0
    have hMF_le : ((64 * M_F : ℕ) : ℝ) ^ β ≤ ((64 * M : ℕ) : ℝ) ^ β := by
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 64 hMF_le_M) hβ0
    have hF_div : (F.card : ℝ) / ((64 * M : ℕ) : ℝ) ^ β ≤ (F_live.card : ℝ) / ((64 * M_F : ℕ) : ℝ) ^ β := by
      rw [hFlive_eq]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hMF_le
    calc c₀ * ((F.card : ℝ) / ((64 * M : ℕ) : ℝ) ^ β)
        ≤ c₀ * ((F_live.card : ℝ) / ((64 * M_F : ℕ) : ℝ) ^ β) := mul_le_mul_of_nonneg_left hF_div hc0_pos.le
      _ ≤ c₀ * ∑ w ∈ B_ext, (1 : ℝ) / (w : ℝ) ^ β := mul_le_mul_of_nonneg_left h1 hc0_pos.le
      _ = ∑ w ∈ B_ext, c₀ / (w : ℝ) ^ β := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
  have htwo_le_sum : (2 : ℝ) ≤ ∑ w ∈ B_ext, c₀ / (w : ℝ) ^ β := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have h64M : ((64 * M : ℕ) : ℝ) ^ β = (64 : ℝ) ^ β * (M : ℝ) ^ β := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hM_pos.le]
    have hF_c := hM_lb M hM₀_le
    rw [hlogM] at hF_c
    have hratio : A * ((M : ℝ) ^ δ / ((K + 1 : ℕ) : ℝ)) ≤ c₀ * ((F.card : ℝ) / ((64 * M : ℕ) : ℝ) ^ β) := by
      rw [h64M]
      have hdiv_pow : (M : ℝ) ^ δ = (M : ℝ) ^ α / (M : ℝ) ^ β := by
        dsimp [δ]; rw [Real.rpow_sub hM_pos]
      have h1 : A * ((M : ℝ) ^ δ / ((K + 1 : ℕ) : ℝ)) =
          (c₀ / (64 : ℝ) ^ β) * (c * (M : ℝ) ^ α / ((K + 1 : ℕ) : ℝ)) / (M : ℝ) ^ β := by
        dsimp [A]; rw [hdiv_pow]; ring
      have h2 : c₀ * ((F.card : ℝ) / ((64 : ℝ) ^ β * (M : ℝ) ^ β)) =
          (c₀ / (64 : ℝ) ^ β) * (F.card : ℝ) / (M : ℝ) ^ β := by ring
      rw [h1, h2]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF_c (by positivity)) (by positivity)
    have h2K_ge : (2 : ℝ) ≤ A * ((M : ℝ) ^ δ / ((K + 1 : ℕ) : ℝ)) := by
      have hm_pow : (M : ℝ) ^ δ = ((2 : ℝ) ^ δ) ^ K := by
        dsimp [M]; push_cast; rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      have hbernoulli : ((m₀ : ℝ) * r_exp) ^ 2 ≤ ((2 : ℝ) ^ δ) ^ K := by
        have hm1 : 1 + (m₀ : ℝ) * r_exp ≤ ((2 : ℝ) ^ δ) ^ m₀ := by
          rw [show (2 : ℝ) ^ δ = 1 + r_exp by dsimp [r_exp]; ring]
          exact one_add_mul_le_pow (by linarith only [hr_pos]) m₀
        have hm2 : ((m₀ : ℝ) * r_exp) ^ 2 ≤ (((2 : ℝ) ^ δ) ^ m₀) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hm1]) 2
        simpa [K, mul_comm 2 m₀, pow_mul] using hm2
      have hm_ge6 : 6 / (A * r_exp ^ 2) ≤ (m₀ : ℝ) := by
        have hc := Nat.le_ceil (6 / (A * r_exp ^ 2) + 4)
        have hle_m : (Nat.ceil (6 / (A * r_exp ^ 2) + 4) : ℝ) ≤ (m₀ : ℝ) := by
          exact_mod_cast (by dsimp [m₀]; omega : Nat.ceil (6 / (A * r_exp ^ 2) + 4) ≤ m₀)
        linarith only [hc, hle_m]
      have hK_le4m : ((K + 1 : ℕ) : ℝ) ≤ 3 * (m₀ : ℝ) := by exact_mod_cast (by dsimp [K]; omega : K + 1 ≤ 3 * m₀)
      have hm_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
      have hquad_ge : 2 * ((K + 1 : ℕ) : ℝ) ≤ A * (((m₀ : ℝ) * r_exp) ^ 2) := by
        have h1 : 6 ≤ A * (m₀ : ℝ) * r_exp ^ 2 := by
          have hm6' : 6 ≤ (m₀ : ℝ) * (A * r_exp ^ 2) :=
            (div_le_iff₀ (by positivity : 0 < A * r_exp ^ 2)).mp hm_ge6
          linarith only [hm6']
        have h2 : 2 * ((K + 1 : ℕ) : ℝ) ≤ 6 * (m₀ : ℝ) := by linarith only [hK_le4m]
        have h3 : 6 * (m₀ : ℝ) ≤ A * ((m₀ : ℝ) * r_exp) ^ 2 := by
          calc 6 * (m₀ : ℝ) ≤ (A * (m₀ : ℝ) * r_exp ^ 2) * (m₀ : ℝ) := mul_le_mul_of_nonneg_right h1 hm_pos.le
            _ = A * ((m₀ : ℝ) * r_exp) ^ 2 := by ring
        linarith only [h2, h3]
      have hquad2 : 2 * ((K + 1 : ℕ) : ℝ) ≤ A * (M : ℝ) ^ δ :=
        hquad_ge.trans (mul_le_mul_of_nonneg_left (hm_pow ▸ hbernoulli) hA_pos.le)
      have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      calc (2 : ℝ) = (2 * ((K + 1 : ℕ) : ℝ)) / ((K + 1 : ℕ) : ℝ) := by field_simp [hK1_pos.ne']
        _ ≤ (A * (M : ℝ) ^ δ) / ((K + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hquad2 hK1_pos.le
        _ = A * ((M : ℝ) ^ δ / ((K + 1 : ℕ) : ℝ)) := by ring
    exact h2K_ge.trans (hratio.trans hsum_lb_raw)
  have hroots : ∀ w ∈ B_ext, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (c₀ / (w : ℝ) ^ β) * Real.log (X : ℝ) ≤ logHarmonicSum (ReachesSeed w) X := fun w hw => by
    have hs := hanti.1 w hw
    exact htree w (by omega) hs.2.2.2.1 hs.2.2.2.2
  choose X0 hX0 using fun w : {x // x ∈ B_ext} => hroots w.1 w.2
  let X : ℕ := max 4 (B_ext.attach.sup X0)
  have hX4 : 4 ≤ X := le_max_left _ _
  have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hsum_lb : 2 * Real.log (X : ℝ) ≤ ∑ w ∈ B_ext, logHarmonicSum (ReachesSeed w) X := by
    calc 2 * Real.log (X : ℝ)
        ≤ (∑ w ∈ B_ext, c₀ / (w : ℝ) ^ β) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right htwo_le_sum hlog_nn
      _ = ∑ w ∈ B_ext, (c₀ / (w : ℝ) ^ β) * Real.log (X : ℝ) := Finset.sum_mul _ _ _
      _ ≤ ∑ w ∈ B_ext, logHarmonicSum (ReachesSeed w) X := Finset.sum_le_sum fun w hw =>
          hX0 ⟨w, hw⟩ X (le_trans (Finset.le_sup (Finset.mem_attach _ ⟨w, hw⟩)) (le_max_right _ _))
  have hdisj_fin : (B_ext : Set ℕ).PairwiseDisjoint fun w => (Finset.Icc 1 X).filter (ReachesSeed w) := by
    intro w₁ hw1 w₂ hw2 hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    exact (Set.disjoint_left.mp (hanti.2.2.1 hw1 hw2 hne)) hn1.2 hn2.2
  have hbi_sub : B_ext.biUnion (fun w => (Finset.Icc 1 X).filter (ReachesSeed w)) ⊆ Finset.Icc 1 X :=
    Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
  have hsum_ub : ∑ w ∈ B_ext, logHarmonicSum (ReachesSeed w) X ≤ ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by
    unfold logHarmonicSum
    rw [← Finset.sum_biUnion (fun w₁ hw1 w₂ hw2 hne => hdisj_fin hw1 hw2 hne)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hbi_sub (fun _ _ _ => by positivity)
  have hharm := fiba_harmonic_le_one_add_log X (by omega)
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have h1lt : 1 < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith only [Real.exp_one_lt_d9])
    exact h1lt.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hX4))
  linarith only [hsum_lb, hsum_ub, hharm, hlogX_gt1]

/-- **General `B_M` Exponent Transfer Theorem (`Track 45B`):**
Any lower bound `c * M^α / (Nat.log 2 M + 1) ≤ |B_M ∩ liveOdd|` (`0 < α ≤ 1`) automatically
refutes `PowerDecayLowerLogDensity β` for every `0 ≤ β < α`. -/
theorem bounded_stay_reach_one_exponent_refutes_power_decay {α : ℝ} (_hα0 : 0 < α)
    (hbm : ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 5 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      c * (M : ℝ) ^ α / ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 M).filter (fun n => n % 2 = 1 ∧ n % 3 ≠ 0 ∧ BoundedStayReachOne M n)).card : ℝ)) :
    ∀ β : ℝ, 0 ≤ β → β < α → ¬ PowerDecayLowerLogDensity β := by
  rcases hbm with ⟨c, hc_pos, M₀, hM5, hM_lb⟩
  let F_fn : ℕ → Finset ℕ := fun M =>
    (Finset.Icc 1 M).filter (fun n => n % 2 = 1 ∧ n % 3 ≠ 0 ∧ BoundedStayReachOne M n)
  refine forward_invariant_live_family_refutes_power_decay _hα0 F_fn M₀ hM5 ?_ ?_ ⟨c, hc_pos, hM_lb⟩
  · intro M _ x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2.1⟩
  · intro M _ x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    have hs := fiba_syrStepNat_spec hx.1.1
    have hb := boundedStayReachOne_syrStep_invariant hx.1.1 hx.2.1 hx.2.2.2
    have hmod3 : syrStepNat x % 3 ≠ 0 := fun hd => by
      have h3dvd : 3 ∣ syrStepNat x := Nat.dvd_of_mod_eq_zero hd
      have h3rhs : 3 ∣ 3 * x + 1 := hs.1 ▸ dvd_mul_of_dvd_right h3dvd _
      omega
    have hle_M : syrStepNat x ≤ M := by
      rcases hb with ⟨t, _, htM⟩; exact htM 0 (Nat.zero_le t)
    exact ⟨⟨hs.2.1, hle_M⟩, hs.2.2, hmod3, hb⟩

private lemma fiba_odd_decomp {n : ℕ} (hn : 1 ≤ n) :
    2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n ∧
    1 ≤ n / 2 ^ padicValNat 2 n ∧ (n / 2 ^ padicValNat 2 n) % 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hne : n ≠ 0 := by omega
  have hdvd : 2 ^ padicValNat 2 n ∣ n := by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 n
  have hmul : 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n := Nat.mul_div_cancel' hdvd
  have hpos : 1 ≤ n / 2 ^ padicValNat 2 n :=
    Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hmul; omega
  have hodd : (n / 2 ^ padicValNat 2 n) % 2 = 1 := by
    by_contra hev
    rcases Nat.dvd_of_mod_eq_zero (by omega : (n / 2 ^ padicValNat 2 n) % 2 = 0) with ⟨q, hq⟩
    have hsucc : 2 ^ (padicValNat 2 n + 1) ∣ n := ⟨q, by
      calc n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) := hmul.symm
        _ = 2 ^ padicValNat 2 n * (2 * q) := by rw [hq]
        _ = 2 ^ (padicValNat 2 n + 1) * q := by rw [pow_succ]; ring⟩
    have hle : padicValNat 2 n + 1 ≤ padicValNat 2 n := by
      rw [Nat.padicValNat_def] at hsucc ⊢; exact (multiplicity_dvd_iff_le hne).mp hsucc
    omega
  exact ⟨hmul, hpos, hodd⟩

/-- **Unconditional `DE-0111` Refutation of `PowerDecayLowerLogDensity β` for `0 ≤ β < 81 / 100` (`Track 45B`):**
Using `seed_invariant_count_k9_coprime3_lower_bound_bounded` (`α = 81 / 100`, `x₀ = 1`) on `B_M`
and the Forward-Invariant Boundary Antichain Principle, unconditionally refutes
`PowerDecayLowerLogDensity β` across `[0, 81 / 100)`. -/
theorem not_power_decay_lower_log_density_lt_81_100 :
    ∀ β : ℝ, 0 ≤ β → β < (81 : ℝ) / 100 → ¬ PowerDecayLowerLogDensity β := by
  refine bounded_stay_reach_one_exponent_refutes_power_decay (α := (81 : ℝ) / 100) (by norm_num) ?_
  let c : ℝ := (1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ))
  refine ⟨c, by positivity, 5, le_rfl, fun M hM5 => ?_⟩
  have hB1 : BoundedStayReachOne M 1 := ⟨0, rfl, fun j hj => by rw [Nat.le_zero.mp hj]; exact le_trans (by decide : 1 ≤ 5) hM5⟩
  have hk9 := seed_invariant_count_k9_coprime3_lower_bound_bounded (boundedStayReachOne_isBoundedBackwardClosed M)
    (by decide) (by decide) hB1 (by omega : 1 ≤ M)
  rw [Nat.cast_one, Real.one_rpow, mul_one] at hk9
  let F := (Finset.Icc 1 M).filter (fun n => n % 2 = 1 ∧ n % 3 ≠ 0 ∧ BoundedStayReachOne M n)
  let G := (Finset.Icc 1 M).filter (fun n => n % 3 ≠ 0 ∧ BoundedStayReachOne M n)
  have hG_sub : G.image (fun n => (padicValNat 2 n, n / 2 ^ padicValNat 2 n)) ⊆
      (Finset.Icc 0 (Nat.log 2 M)) ×ˢ F := by
    intro p hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨n, hnG, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hnG
    rcases hnG with ⟨⟨hn1, hnM⟩, hn3, ⟨t, ht1, htM⟩⟩
    obtain ⟨hmul, hu1, hu_odd⟩ := fiba_odd_decomp hn1
    let e := padicValNat 2 n
    let u := n / 2 ^ e
    have h2e_le : 2 ^ e ≤ M := by
      have : 2 ^ e ≤ n := by rw [← hmul]; exact Nat.le_mul_of_pos_right _ hu1
      exact this.trans hnM
    have he_log : e ≤ Nat.log 2 M := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h2e_le
    have huM : u ≤ M := (Nat.div_le_self n _).trans hnM
    have hu3 : u % 3 ≠ 0 := fun hd => by
      have h3u : 3 ∣ u := Nat.dvd_of_mod_eq_zero hd
      have h3n : 3 ∣ n := hmul ▸ dvd_mul_of_dvd_right h3u _
      omega
    have he_le_t : e ≤ t := by
      by_contra hlt
      have ht_lt : t < e := Nat.lt_of_not_le hlt
      have hpow : 2 ^ e * u = 2 ^ t * (2 ^ (e - t) * u) := by
        rw [← mul_assoc, ← pow_add, show t + (e - t) = e by omega]
      have hev := fiba_iterShortcut_even_halve (u := 2 ^ (e - t) * u) t
      rw [← hpow, hmul, ht1] at hev
      have h2d : 2 ∣ 2 ^ (e - t) := dvd_pow_self 2 (by omega)
      rcases h2d with ⟨q, hq⟩; rw [hq, mul_assoc] at hev; omega
    have hBu : BoundedStayReachOne M u := by
      refine ⟨t - e, ?_, fun j hj => ?_⟩
      · have hev := fiba_iterShortcut_even_halve (u := u) e
        rw [hmul] at hev
        rw [← hev, ← iterShortcut_add, show e + (t - e) = t by omega, ht1]
      · have hev := fiba_iterShortcut_even_halve (u := u) e
        rw [hmul] at hev
        rw [← hev, ← iterShortcut_add, add_comm e j]
        exact htM (j + e) (by omega)
    rw [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨Nat.zero_le _, he_log⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, huM⟩, hu_odd, hu3, hBu⟩⟩
  have hinj_G : Set.InjOn (fun n => (padicValNat 2 n, n / 2 ^ padicValNat 2 n)) G := fun n₁ hn1 n₂ hn2 heq => by
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
    have h1 := (fiba_odd_decomp hn1.1.1).1
    have h2 := (fiba_odd_decomp hn2.1.1).1
    rcases Prod.ext_iff.mp heq with ⟨heq1, heq2⟩
    dsimp only at heq1 heq2
    calc n₁ = 2 ^ padicValNat 2 n₁ * (n₁ / 2 ^ padicValNat 2 n₁) := h1.symm
      _ = 2 ^ padicValNat 2 n₂ * (n₂ / 2 ^ padicValNat 2 n₂) := by rw [heq2, heq1]
      _ = n₂ := h2
  have hcount_le : seedReachCountCoprime3 (BoundedStayReachOne M) M ≤ (Nat.log 2 M + 1) * F.card := by
    have hcard_eq : G.card = (G.image (fun n => (padicValNat 2 n, n / 2 ^ padicValNat 2 n))).card :=
      (Finset.card_image_of_injOn hinj_G).symm
    have hcard_prod := (hcard_eq ▸ Finset.card_le_card hG_sub).trans_eq (Finset.card_product _ _)
    have hIcc_card : (Finset.Icc 0 (Nat.log 2 M)).card = Nat.log 2 M + 1 := by simp
    change G.card ≤ (Nat.log 2 M + 1) * F.card
    rwa [hIcc_card] at hcard_prod
  have hk9_R : c * (M : ℝ) ^ ((81 : ℝ) / 100) ≤ ((Nat.log 2 M + 1 : ℕ) : ℝ) * (F.card : ℝ) :=
    hk9.trans (by exact_mod_cast hcount_le)
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < ((Nat.log 2 M + 1 : ℕ) : ℝ))).mpr (by linarith only [hk9_R])

end CollatzAnalytic.ForwardInvariantBoundaryAntichainCore

-- APAF Bioinformatics | ForwardInvariantBoundaryAntichainCore.lean | Approved | 2026-12-13
