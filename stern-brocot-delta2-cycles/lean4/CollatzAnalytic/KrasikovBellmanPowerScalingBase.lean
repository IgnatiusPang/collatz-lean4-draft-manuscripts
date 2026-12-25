/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovBellmanStageOneReachesSeedCore
import CollatzAnalytic.KrasikovProfiniteContinuityBase

/-!
# Bellman Spectral Radius Power-Scaling Base (`#653` Base)

Unconditional (`0`-axiom, zero `maxHeartbeats`) pointwise and spectral power-scaling
inequalities for `dualCP`, `klCycleSum`, and `klBellmanRadius` across all odd primes
`p ≥ 3`, `p ∤ c`, `B ≥ 1`, and `0 < α₁ ≤ α₂`.
-/

namespace CollatzAnalytic.KrasikovBellmanPowerScalingBase

open scoped BigOperators
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovBellmanStageOneReachesSeedCore
open CollatzAnalytic.KrasikovProfiniteContinuityBase

/-! ## 1. Subadditivity of `rpow` Over Finite Sums (`0 < t ≤ 1`) -/

private lemma rpow_finset_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, g i) ^ t ≤ ∑ i ∈ s, (g i) ^ t := by
  induction s using Finset.induction_on with
  | empty =>
      simp [Real.zero_rpow ht0.ne']
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha_nn : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
      have hs_nn : ∀ i ∈ s, 0 ≤ g i := fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have hsum_nn : 0 ≤ ∑ i ∈ s, g i := Finset.sum_nonneg hs_nn
      calc
        (g a + ∑ i ∈ s, g i) ^ t
            ≤ (g a) ^ t + (∑ i ∈ s, g i) ^ t :=
              Real.rpow_add_le_add_rpow ha_nn hsum_nn ht0.le ht1
        _ ≤ (g a) ^ t + ∑ i ∈ s, (g i) ^ t :=
              by linarith [ih hs_nn]

/-! ## 2. Exact `rpow` Preservation Through `dualCP` via `oddChildModP` Injectivity -/

theorem dualCP_rpow {p : ℕ} {c : ℤ} {k : ℕ} {t : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k) (ht : 0 < t)
    (_hf : ∀ u ∈ coprimeModP p (k - 1), 0 ≤ f u) (s : ℕ) :
    dualCP p c k (fun u => (f u) ^ t) s = (dualCP p c k f s) ^ t := by
  unfold dualCP
  by_cases hex : ∃ u ∈ coprimeModP p (k - 1), oddChildModP p c k u = s
  · rcases hex with ⟨u₀, hu₀, hch⟩
    have hL :
        (∑ r₀ ∈ coprimeModP p (k - 1), if oddChildModP p c k r₀ = s then (f r₀) ^ t else 0) =
          (f u₀) ^ t := by
      rw [Finset.sum_eq_single u₀]
      · simp [hch]
      · intro r₀ hr₀ hne
        have hnc : oddChildModP p c k r₀ ≠ s := fun heq =>
          hne (oddChildModP_injOn_coprime hp hp_odd hk hr₀ hu₀ (heq.trans hch.symm))
        simp [hnc]
      · intro habs; exact absurd hu₀ habs
    have hR :
        (∑ r₀ ∈ coprimeModP p (k - 1), if oddChildModP p c k r₀ = s then f r₀ else 0) =
          f u₀ := by
      rw [Finset.sum_eq_single u₀]
      · simp [hch]
      · intro r₀ hr₀ hne
        have hnc : oddChildModP p c k r₀ ≠ s := fun heq =>
          hne (oddChildModP_injOn_coprime hp hp_odd hk hr₀ hu₀ (heq.trans hch.symm))
        simp [hnc]
      · intro habs; exact absurd hu₀ habs
    rw [hL, hR]
  · have hzero : ∀ g : ℕ → ℝ,
        (∑ r₀ ∈ coprimeModP p (k - 1), if oddChildModP p c k r₀ = s then g r₀ else 0) = 0 :=
      fun g => Finset.sum_eq_zero fun r₀ hr₀ => by
        have hnc : oddChildModP p c k r₀ ≠ s := fun heq => hex ⟨r₀, hr₀, heq⟩
        simp [hnc]
    rw [hzero, hzero, Real.zero_rpow ht.ne']

/-! ## 3. Pointwise `klCycleSum` Power-Scaling Inequality (`0 < α₁ ≤ α₂`) -/

private lemma geom_inv_ge_one {D : ℕ} {α : ℝ} (hD : 1 ≤ D) (hα : 0 < α) :
    1 ≤ (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ := by
  have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hpos : 0 < (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := Real.rpow_pos_of_pos (by norm_num) _
  have hlt1 : (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by nlinarith)
  exact (one_le_inv₀ (by linarith)).mpr (by linarith)

private lemma klTerm_rpow_eq {p : ℕ} {c : ℤ} {k j : ℕ} {α₁ α₂ : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hf : ∀ u ∈ coprimeModP p (k - 1), 0 ≤ f u) (r : ℕ) :
    ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α₂) * ((p : ℝ) / 2) ^ α₂ *
        dualCP p c k f (mul2PowP p k j r)) ^ (α₁ / α₂) =
      (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α₁) * ((p : ℝ) / 2) ^ α₁ *
        dualCP p c k (fun u => (f u) ^ (α₁ / α₂)) (mul2PowP p k j r) := by
  set t : ℝ := α₁ / α₂
  have ht : 0 < t := div_pos hα₁ hα₂
  have hp_div_nn : 0 ≤ (p : ℝ) / 2 := by positivity
  have hd_nn : 0 ≤ dualCP p c k f (mul2PowP p k j r) := dualCP_nonneg hf _
  have hmul1 :
      ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α₂) * ((p : ℝ) / 2) ^ α₂ *
          dualCP p c k f (mul2PowP p k j r)) ^ t =
        ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α₂)) ^ t * (((p : ℝ) / 2) ^ α₂) ^ t *
          (dualCP p c k f (mul2PowP p k j r)) ^ t := by
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_nonneg hp_div_nn _)) hd_nn,
        Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hp_div_nn _)]
  rw [hmul1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hp_div_nn,
      ← dualCP_rpow hp hp_odd hk ht hf]
  have he1 : -((j : ℕ) : ℝ) * α₂ * t = -((j : ℕ) : ℝ) * α₁ := by
    dsimp only [t]; field_simp [hα₂.ne']
  have he2 : α₂ * t = α₁ := by
    dsimp only [t]; field_simp [hα₂.ne']
  rw [he1, he2]

theorem klCycleSum_rpow_le {p : ℕ} {c : ℤ} {k : ℕ} {α₁ α₂ : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k)
    (hα₁ : 0 < α₁) (h12 : α₁ ≤ α₂)
    (hf : ∀ u ∈ coprimeModP p (k - 1), 0 ≤ f u) (r : ℕ) :
    (klCycleSum p c k α₂ f r) ^ (α₁ / α₂) ≤
      klCycleSum p c k α₁ (fun u => (f u) ^ (α₁ / α₂)) r := by
  have hα₂ : 0 < α₂ := lt_of_lt_of_le hα₁ h12
  set t : ℝ := α₁ / α₂
  have ht0 : 0 < t := div_pos hα₁ hα₂
  have ht1 : t ≤ 1 := (div_le_one hα₂).mpr h12
  set D : ℕ := Nat.totient (p ^ k)
  have hD : 1 ≤ D := Nat.totient_pos.mpr (pow_pos hp.pos k)
  set g₂ : ℝ := (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α₂))⁻¹
  set g₁ : ℝ := (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α₁))⁻¹
  have hg₂_ge1 : 1 ≤ g₂ := geom_inv_ge_one hD hα₂
  have hg_le : g₂ ^ t ≤ g₁ := by
    calc
      g₂ ^ t ≤ g₂ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hg₂_ge1 ht1
      _ = g₂ := Real.rpow_one g₂
      _ ≤ g₁ := geom_inv_le_of_le hD hα₁ h12
  let term₂ : ℕ → ℝ := fun j =>
    (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α₂) * ((p : ℝ) / 2) ^ α₂ *
      dualCP p c k f (mul2PowP p k j r)
  let term₁ : ℕ → ℝ := fun j =>
    (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α₁) * ((p : ℝ) / 2) ^ α₁ *
      dualCP p c k (fun u => (f u) ^ t) (mul2PowP p k j r)
  have hterm₂_nn : ∀ j ∈ Finset.range D, 0 ≤ term₂ j := fun j _ =>
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
      (dualCP_nonneg hf _)
  have hS₂_nn : 0 ≤ ∑ j ∈ Finset.range D, term₂ j := Finset.sum_nonneg hterm₂_nn
  have hsum_le : (∑ j ∈ Finset.range D, term₂ j) ^ t ≤ ∑ j ∈ Finset.range D, term₁ j := by
    calc
      (∑ j ∈ Finset.range D, term₂ j) ^ t
          ≤ ∑ j ∈ Finset.range D, (term₂ j) ^ t :=
            rpow_finset_sum_le (Finset.range D) term₂ ht0 ht1 hterm₂_nn
      _ = ∑ j ∈ Finset.range D, term₁ j :=
            Finset.sum_congr rfl fun j _ => klTerm_rpow_eq hp hp_odd hk hα₁ hα₂ hf r
  change (g₂ * ∑ j ∈ Finset.range D, term₂ j) ^ t ≤ g₁ * ∑ j ∈ Finset.range D, term₁ j
  rw [Real.mul_rpow (by linarith) hS₂_nn]
  exact mul_le_mul hg_le hsum_le (Real.rpow_nonneg hS₂_nn _)
    (by linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ g₂) t, hg_le])

/-! ## 4. Bellman Spectral Radius Power Scaling (`klBellmanRadius_rpow_le`) -/

lemma klBellmanAdmissible_rpow_mem {p : ℕ} {c : ℤ} {B : ℕ} {α₁ α₂ ρ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 1 ≤ B)
    (hα₁ : 0 < α₁) (h12 : α₁ ≤ α₂) (hρ : 0 < ρ)
    (hmem : ρ ∈ klBellmanAdmissible p c B α₂) :
    ρ ^ (α₁ / α₂) ∈ klBellmanAdmissible p c B α₁ := by
  rcases hmem with ⟨v, hv_pos, hsub⟩
  set t : ℝ := α₁ / α₂
  have ht0 : 0 < t := div_pos hα₁ (lt_of_lt_of_le hα₁ h12)
  refine ⟨fun u => (v u) ^ t, fun u hu => Real.rpow_pos_of_pos (hv_pos u hu) t, fun r hr => ?_⟩
  have hr_mod : r % p ^ B ∈ coprimeModP p B := by
    have hrm := coprimeModP_mem_iff.mp hr
    refine coprimeModP_mem_iff.mpr ⟨Nat.mod_lt r (pow_pos hp.pos B), ?_⟩
    have hd : p ∣ p ^ B := dvd_pow_self p (by omega : B ≠ 0)
    rw [Nat.mod_mod_of_dvd r hd]; exact hrm.2
  have hv_nn : ∀ u ∈ coprimeModP p (B + 1 - 1), 0 ≤ v u := fun u hu =>
    (hv_pos u (by simpa [show B + 1 - 1 = B by omega] using hu)).le
  calc
    ρ ^ t * (v (r % p ^ B)) ^ t
        = (ρ * v (r % p ^ B)) ^ t := (Real.mul_rpow hρ.le (hv_pos _ hr_mod).le).symm
    _ ≤ (klCycleSum p c (B + 1) α₂ v r) ^ t :=
          Real.rpow_le_rpow (mul_nonneg hρ.le (hv_pos _ hr_mod).le) (hsub r hr) ht0.le
    _ ≤ klCycleSum p c (B + 1) α₁ (fun u => (v u) ^ t) r :=
          klCycleSum_rpow_le hp hp_odd (by omega : 2 ≤ B + 1) hα₁ h12 hv_nn r

theorem klBellmanRadius_rpow_le {p : ℕ} {c : ℤ} {B : ℕ} {α₁ α₂ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B)
    (hα₁ : 0 < α₁) (h12 : α₁ ≤ α₂) :
    (klBellmanRadius p c B α₂) ^ (α₁ / α₂) ≤ klBellmanRadius p c B α₁ := by
  have hα₂ : 0 < α₂ := lt_of_lt_of_le hα₁ h12
  set t : ℝ := α₁ / α₂
  set s : ℝ := α₂ / α₁
  have ht0 : 0 < t := div_pos hα₁ hα₂
  have hs0 : 0 < s := div_pos hα₂ hα₁
  have hts : t * s = 1 := by dsimp only [t, s]; field_simp [hα₁.ne', hα₂.ne']
  have hst : s * t = 1 := by rw [mul_comm, hts]
  have hR₁_nn : 0 ≤ klBellmanRadius p c B α₁ := klBellmanRadius_nonneg hp hp_odd hc hB hα₁
  have hR₂_nn : 0 ≤ klBellmanRadius p c B α₂ := klBellmanRadius_nonneg hp hp_odd hc hB hα₂
  have hR₂_le : klBellmanRadius p c B α₂ ≤ (klBellmanRadius p c B α₁) ^ s := by
    refine csSup_le ⟨0, klBellmanAdmissible_zero_mem hp hα₂⟩ fun ρ hρ_mem => ?_
    by_cases hρ_pos : 0 < ρ
    · have hpow_le : ρ ^ t ≤ klBellmanRadius p c B α₁ :=
        le_csSup (klBellmanAdmissible_bddAbove hp hp_odd hc hB hα₁)
          (klBellmanAdmissible_rpow_mem hp hp_odd hB hα₁ h12 hρ_pos hρ_mem)
      have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hρ_pos.le t) hpow_le hs0.le
      rwa [← Real.rpow_mul hρ_pos.le, hts, Real.rpow_one] at hraise
    · push Not at hρ_pos
      exact hρ_pos.trans (Real.rpow_nonneg hR₁_nn s)
  have hfin := Real.rpow_le_rpow hR₂_nn hR₂_le ht0.le
  rwa [← Real.rpow_mul hR₁_nn, hst, Real.rpow_one] at hfin

end CollatzAnalytic.KrasikovBellmanPowerScalingBase

/- APAF Bioinformatics | KrasikovBellmanPowerScalingBase.lean | Approved | 2026-12-25 -/
