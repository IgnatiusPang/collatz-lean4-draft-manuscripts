/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovFiniteLevelStrictGapBase
import CollatzAnalytic.KrasikovTwoMapWordBridgeAndPrimitiveRootCore
import CollatzAnalytic.KrasikovBellmanSpectralEquivBase

/-!
# Strict Finite-Level Bellman Power Scaling & `B → ∞` Transfer (`#655` Core)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) theorems upgrading `#653`'s non-strict
`klBellmanRadius_rpow_le` and isolating the exact finite-`B` transfer criterion:

1. `klCycleSum_rpow_strict_le`: quantitative `(1 - rpowDefectPhi t c_min)` contraction of
   `(klCycleSum p c (B+1) α₂ v r) ^ (α₁ / α₂)` under any uniform child-ratio floor `c_min > 0`.
2. `klBellmanRadius_rpow_lt`: **unconditional strict finite-`B` inequality**
   `(klBellmanRadius p c B α₂) ^ (α₁ / α₂) < klBellmanRadius p c B α₁` for every odd prime `p`
   with `orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`, `p ∤ c`, `B ≥ 1`, and `0 < α₁ < α₂`.
3. `fekete_strict_power_scaling_of_finite_gap_floor` &
   `p3_rho_one_strict_stage_one_of_finite_gap_floor`: exact `B → ∞` passage via `#643`
   (`klBellmanRadius_iSup_and_tendsto_fekete`).
4. Principal declaration `krasikov_finite_level_strict_gap_and_policy_defect_core` (`#655`).
-/

namespace CollatzAnalytic.KrasikovFiniteLevelStrictGapCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovBellmanPowerScalingBase
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovFiniteLevelStrictGapBase

/-! ## 1. Quantitative `klCycleSum` Strict `rpow` Contraction -/

private lemma mul2PowP_zero_core {p k r : ℕ} (hr : r ∈ coprimeModP p k) :
    mul2PowP p k 0 r = r := by
  unfold mul2PowP
  rw [pow_zero, one_mul, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr).1]

private lemma mul2PowP_step_core {p k j r : ℕ} :
    mul2PowP p k 1 (mul2PowP p k j r) = mul2PowP p k (j + 1) r := by
  unfold mul2PowP
  rw [pow_one, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, ← pow_succ']

private lemma mul2PowP_totient_core {p k r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hr : r ∈ coprimeModP p k) : mul2PowP p k (Nat.totient (p ^ k)) r = r := by
  have h := congrArg (mul2PowP p k (Nat.totient (p ^ k))) (div2PowP_totient hp hp_odd hr)
  rw [mul2PowP_div2PowP hp hp_odd hr] at h
  exact h.symm

/-- **Quantitative Strict `rpow` Contraction of `klCycleSum` (`0` Axioms):**
Unrolls `h(r)^t ≤ 2^{-α₁} h(2r)^t + (1 - ψ_t(c_min)) (p/2)^{α₁} dualCP(v^t)(r)` around the
`2`-cycle of length `D = φ(p^{B+1})`. -/
theorem klCycleSum_rpow_strict_le {p B : ℕ} {c : ℤ} {α₁ α₂ c_min : ℝ} {v : ℕ → ℝ} {r : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα₁ : 0 < α₁) (h12 : α₁ < α₂) (hcmin : 0 < c_min)
    (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u)
    (hfloor : ∀ u ∈ coprimeModP p B,
      c_min ≤ klCycleSum p c (B + 1) α₂ v (mul2PowP p (B + 1) 1 (oddChildModP p c (B + 1) u)) /
        ((p : ℝ) ^ α₂ * v u))
    (hr : r ∈ coprimeModP p (B + 1)) :
    (klCycleSum p c (B + 1) α₂ v r) ^ (α₁ / α₂) ≤
      (1 - rpowDefectPhi (α₁ / α₂) c_min) *
        klCycleSum p c (B + 1) α₁ (fun u => (v u) ^ (α₁ / α₂)) r := by
  have hα₂ : 0 < α₂ := hα₁.trans h12
  set t : ℝ := α₁ / α₂
  have ht0 : 0 < t := div_pos hα₁ hα₂
  have ht1 : t < 1 := (div_lt_one hα₂).mpr h12
  set k : ℕ := B + 1
  have hk1 : 1 ≤ k := by omega
  set δ : ℝ := rpowDefectPhi t c_min
  set h : ℕ → ℝ := klCycleSum p c k α₂ v
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpd_pos : (0 : ℝ) < (p : ℝ) / 2 := by linarith
  have hwo2_pos : (0 : ℝ) < ((p : ℝ) / 2) ^ α₂ := Real.rpow_pos_of_pos hpd_pos α₂
  -- One-step inequality valid at every `s ∈ coprimeModP p k`.
  have hstep : ∀ s ∈ coprimeModP p k,
      (h s) ^ t - (2 : ℝ) ^ (-α₁) * (h (mul2PowP p k 1 s)) ^ t ≤
        (1 - δ) * (((p : ℝ) / 2) ^ α₁ * dualCP p c k (fun u => (v u) ^ t) s) := fun s hs => by
    have hrec := klCycleSum_two_map_recurrence (c := c) (f := v) hp hp_odd hk1 hα₂ hs
    have hh_nn : 0 ≤ h (mul2PowP p k 1 s) :=
      klCycleSum_nonneg hp hα₂ (fun u hu => (hv_pos u (by simpa [k] using hu)).le) _
    have hmul_a : ((2 : ℝ) ^ (-α₂) * h (mul2PowP p k 1 s)) ^ t =
        (2 : ℝ) ^ (-α₁) * (h (mul2PowP p k 1 s)) ^ t := by
      rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hh_nn, ← Real.rpow_mul (by norm_num)]
      congr 2; dsimp [t]; field_simp [hα₂.ne']
    by_cases hmem : s ∈ oddChildLevel2Shell p c B
    · rw [← (oddChildModP_image_eq_level2_shell hp hp_odd hc hB).1] at hmem
      rcases Finset.mem_image.mp hmem with ⟨u, hu, rfl⟩
      have hdu : dualCP p c k v (oddChildModP p c k u) = v u := by
        unfold dualCP; rw [show k - 1 = B by omega, Finset.sum_eq_single u]
        · simp
        · intro u' hu' hne
          have hnc : oddChildModP p c k u' ≠ oddChildModP p c k u :=
            fun heq => hne (oddChildModP_injOn hp hp_odd hB hu' hu heq)
          simp [hnc]
        · intro hn; exact absurd hu hn
      have hdt : dualCP p c k (fun w => (v w) ^ t) (oddChildModP p c k u) = (v u) ^ t := by
        rw [dualCP_rpow hp hp_odd (by omega : 2 ≤ k) ht0 (fun w hw => (hv_pos w (by simpa [k] using hw)).le), hdu]
      rw [hdu] at hrec; rw [hdt]
      have ha_nn : 0 ≤ (2 : ℝ) ^ (-α₂) * h (mul2PowP p k 1 (oddChildModP p c k u)) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) hh_nn
      have hb_pos : 0 < ((p : ℝ) / 2) ^ α₂ * v u := mul_pos hwo2_pos (hv_pos u hu)
      have hdef := rpowDefect_eq_mul_phi (t := t) ha_nn hb_pos
      unfold rpowDefect at hdef
      have hbt : (((p : ℝ) / 2) ^ α₂ * v u) ^ t = ((p : ℝ) / 2) ^ α₁ * (v u) ^ t := by
        rw [Real.mul_rpow hwo2_pos.le (hv_pos u hu).le, ← Real.rpow_mul hpd_pos.le]
        congr 2; dsimp [t]; field_simp [hα₂.ne']
      have hrat : (2 : ℝ) ^ (-α₂) * h (mul2PowP p k 1 (oddChildModP p c k u)) /
            (((p : ℝ) / 2) ^ α₂ * v u) =
          h (mul2PowP p k 1 (oddChildModP p c k u)) / ((p : ℝ) ^ α₂ * v u) := by
        have h2n : (2 : ℝ) ^ (-α₂) = ((2 : ℝ) ^ α₂)⁻¹ := Real.rpow_neg (by norm_num) α₂
        have hdiv : ((p : ℝ) / 2) ^ α₂ = (p : ℝ) ^ α₂ / (2 : ℝ) ^ α₂ :=
          Real.div_rpow hp_pos.le (by norm_num) α₂
        have h2p : (2 : ℝ) ^ α₂ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α₂).ne'
        have hpp : (p : ℝ) ^ α₂ ≠ 0 := (Real.rpow_pos_of_pos hp_pos α₂).ne'
        rw [h2n, hdiv]; field_simp [h2p, hpp, (hv_pos u hu).ne']
      have hψ_le : δ ≤ rpowDefectPhi t
          (h (mul2PowP p k 1 (oddChildModP p c k u)) / ((p : ℝ) ^ α₂ * v u)) :=
        (rpowDefectPhi_strictMonoOn ht0 ht1).monotoneOn
          (Set.mem_Ici.mpr hcmin.le) (Set.mem_Ici.mpr (hcmin.le.trans (hfloor u hu))) (hfloor u hu)
      have hrec' : (2 : ℝ) ^ (-α₂) * h (mul2PowP p k 1 (oddChildModP p c k u)) +
          ((p : ℝ) / 2) ^ α₂ * v u = h (oddChildModP p c k u) := hrec.symm
      rw [hrec', hbt, hrat] at hdef
      have hprod_le : ((p : ℝ) / 2) ^ α₁ * (v u) ^ t * δ ≤
          ((p : ℝ) / 2) ^ α₁ * (v u) ^ t * rpowDefectPhi t
            (h (mul2PowP p k 1 (oddChildModP p c k u)) / ((p : ℝ) ^ α₂ * v u)) :=
        mul_le_mul_of_nonneg_left hψ_le (mul_nonneg (Real.rpow_nonneg hpd_pos.le _) (Real.rpow_nonneg (hv_pos u hu).le _))
      linarith [hdef, hmul_a, hprod_le]
    · have hdz : dualCP p c k v s = 0 := by
        unfold dualCP; rw [show k - 1 = B by omega]
        refine Finset.sum_eq_zero fun u hu => ?_
        have hnc : oddChildModP p c k u ≠ s := fun heq => by
          apply hmem; rw [← heq, ← (oddChildModP_image_eq_level2_shell hp hp_odd hc hB).1]
          exact Finset.mem_image_of_mem _ hu
        simp [hnc]
      have hdtz : dualCP p c k (fun u => (v u) ^ t) s = 0 := by
        rw [dualCP_rpow hp hp_odd (by omega : 2 ≤ k) ht0 (fun u hu => (hv_pos u (by simpa [k] using hu)).le),
            hdz, Real.zero_rpow ht0.ne']
      rw [hdz, mul_zero, add_zero] at hrec; rw [hdtz, mul_zero, mul_zero]
      have hd : (h s) ^ t = (2 : ℝ) ^ (-α₁) * (h (mul2PowP p k 1 s)) ^ t := by
        dsimp [h] at hrec ⊢; rw [hrec, hmul_a]
      linarith
  -- Telescope around the `2`-cycle of length `D = φ(p^k)`.
  set D : ℕ := Nat.totient (p ^ k)
  have hD : 1 ≤ D := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α₁) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by nlinarith : -((D : ℕ) : ℝ) * α₁ < 0)]
  let a_seq : ℕ → ℝ := fun j => (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α₁) * (h (mul2PowP p k j r)) ^ t
  have hterm_le : ∀ j ∈ Finset.range D,
      a_seq j - a_seq (j + 1) ≤
        (1 - δ) * ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α₁) * ((p : ℝ) / 2) ^ α₁ *
          dualCP p c k (fun u => (v u) ^ t) (mul2PowP p k j r)) := fun j _ => by
    have hs := hstep (mul2PowP p k j r) (mul2PowP_mem hp hp_odd hk1 hr)
    rw [mul2PowP_step_core] at hs
    have hpow : (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α₁) * (2 : ℝ) ^ (-α₁) =
        (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ)) * α₁) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
    have hm := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((j : ℕ) : ℝ) * α₁))
    dsimp [a_seq]
    calc (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α₁) * (h (mul2PowP p k j r)) ^ t -
            (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ)) * α₁) * (h (mul2PowP p k (j + 1) r)) ^ t
        = (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α₁) *
            ((h (mul2PowP p k j r)) ^ t - (2 : ℝ) ^ (-α₁) * (h (mul2PowP p k (j + 1) r)) ^ t) := by
              rw [mul_sub, ← mul_assoc, hpow]
      _ ≤ _ := by linarith [hm]
  have hsum_le := Finset.sum_le_sum hterm_le
  have htel : ∑ j ∈ Finset.range D, (a_seq j - a_seq (j + 1)) = a_seq 0 - a_seq D := by
    have h1 := Finset.sum_range_succ' a_seq (D - 1)
    have h2 := Finset.sum_range_succ (fun j => a_seq (j + 1)) (D - 1)
    rw [show D - 1 + 1 = D by omega] at h1 h2
    rw [Finset.sum_sub_distrib, h1, h2]; ring
  rw [htel, ← Finset.mul_sum] at hsum_le
  have htel_eq : a_seq 0 - a_seq D = (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α₁)) * (h r) ^ t := by
    dsimp [a_seq]
    rw [mul2PowP_zero_core hr, mul2PowP_totient_core hp hp_odd hr]
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, one_mul]; ring
  rw [htel_eq] at hsum_le
  have hinv := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hden_pos.le)
  have hL : (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α₁))⁻¹ *
      ((1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α₁)) * (h r) ^ t) = (h r) ^ t := by
    rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul]
  rw [hL] at hinv
  change (h r) ^ t ≤ (1 - δ) * ((1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α₁))⁻¹ *
    ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α₁) * ((p : ℝ) / 2) ^ α₁ *
      dualCP p c k (fun u => (v u) ^ t) (mul2PowP p k j r))
  linarith [hinv]

/-! ## 2. Unconditional Strict Finite-`B` Bellman Power Scaling -/

private lemma klBellmanRadius_rpow_lt_of_coeff_lb {p B : ℕ} {c : ℤ} {α₁ α₂ C₀ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα₁ : 0 < α₁) (h12 : α₁ < α₂) (hC₀_pos : 0 < C₀)
    (hC₀_le : ∀ r ∈ coprimeModP p (B + 1), ∀ u ∈ coprimeModP p B,
      C₀ ≤ klMatrixCoeff p c (B + 1) α₂ r u) :
    (klBellmanRadius p c B α₂) ^ (α₁ / α₂) < klBellmanRadius p c B α₁ := by
  have hα₂ : 0 < α₂ := hα₁.trans h12
  set t : ℝ := α₁ / α₂
  have ht0 : 0 < t := div_pos hα₁ hα₂
  have ht1 : t < 1 := (div_lt_one hα₂).mpr h12
  set k : ℕ := B + 1
  have hne_B : (coprimeModP p B).Nonempty := coprimeModP_nonempty hp hB
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set c_min : ℝ := C₀ / (p : ℝ) ^ α₂
  have hcmin_pos : 0 < c_min := div_pos hC₀_pos (Real.rpow_pos_of_pos hp_pos α₂)
  set δ : ℝ := rpowDefectPhi t c_min
  have hδ_pos : 0 < δ := rpowDefectPhi_pos ht0 ht1 hcmin_pos
  have hδ_lt1 : δ < 1 := rpowDefectPhi_lt_one ht0 hcmin_pos.le
  have hR₁_nn : 0 ≤ klBellmanRadius p c B α₁ := klBellmanRadius_nonneg hp hp_odd hc hB hα₁
  have hR₂_pos : 0 < klBellmanRadius p c B α₂ := by
    have hmem : C₀ ∈ klBellmanAdmissible p c B α₂ := by
      refine ⟨fun _ => 1, fun _ _ => one_pos, fun r hr => ?_⟩
      rw [klCycleSum_eq_sum_klMatrixCoeff, show k - 1 = B by omega]
      obtain ⟨u₀, hu₀⟩ := hne_B
      calc C₀ * 1 = C₀ := mul_one C₀
        _ ≤ klMatrixCoeff p c k α₂ r u₀ * 1 := by rw [mul_one]; exact hC₀_le r hr u₀ hu₀
        _ ≤ ∑ u ∈ coprimeModP p B, klMatrixCoeff p c k α₂ r u * 1 :=
              Finset.single_le_sum (fun u hu => mul_nonneg (hC₀_pos.le.trans (hC₀_le r hr u hu)) zero_le_one) hu₀
    exact lt_of_lt_of_le hC₀_pos (le_csSup (klBellmanAdmissible_bddAbove hp hp_odd hc hB hα₂) hmem)
  have hR₂_le : klBellmanRadius p c B α₂ ≤ ((1 - δ) * klBellmanRadius p c B α₁) ^ (α₂ / α₁) := by
    refine csSup_le ⟨0, klBellmanAdmissible_zero_mem hp hα₂⟩ fun ρ hρ => ?_
    by_cases hρ_pos : 0 < ρ
    · rcases hρ with ⟨v, hv_pos, hv_sub⟩
      set Mv : ℝ := (coprimeModP p B).sup' hne_B v
      have hMv_pos : 0 < Mv := by
        obtain ⟨u₀, hu₀⟩ := hne_B
        exact lt_of_lt_of_le (hv_pos u₀ hu₀) (Finset.le_sup' v hu₀)
      obtain ⟨u_max, hu_max, hu_eq⟩ := Finset.exists_mem_eq_sup' hne_B v
      let w : ℕ → ℝ := fun u => v u / Mv
      have hw_pos : ∀ u ∈ coprimeModP p B, 0 < w u := fun u hu => div_pos (hv_pos u hu) hMv_pos
      have hw_le1 : ∀ u ∈ coprimeModP p B, w u ≤ 1 := fun u hu =>
        (div_le_one hMv_pos).mpr (Finset.le_sup' v hu)
      have hw_max : w u_max = 1 := by dsimp [w]; rw [← hu_eq, div_self hMv_pos.ne']
      have hw_floor : ∀ u ∈ coprimeModP p B,
          c_min ≤ klCycleSum p c k α₂ w (mul2PowP p k 1 (oddChildModP p c k u)) /
            ((p : ℝ) ^ α₂ * w u) := fun u hu => by
        set s := mul2PowP p k 1 (oddChildModP p c k u)
        have hs : s ∈ coprimeModP p k := mul2PowP_mem hp hp_odd (by omega) (oddChildModP_mem_loc hp hp_odd hc (by omega))
        have hsum_ge : C₀ ≤ klCycleSum p c k α₂ w s := by
          rw [klCycleSum_eq_sum_klMatrixCoeff, show k - 1 = B by omega]
          calc C₀ = C₀ * w u_max := by rw [hw_max, mul_one]
            _ ≤ klMatrixCoeff p c k α₂ s u_max * w u_max :=
                  mul_le_mul_of_nonneg_right (hC₀_le s hs u_max hu_max) (hw_pos u_max hu_max).le
            _ ≤ ∑ u' ∈ coprimeModP p B, klMatrixCoeff p c k α₂ s u' * w u' :=
                  Finset.single_le_sum (fun u' hu' => mul_nonneg (hC₀_pos.le.trans (hC₀_le s hs u' hu')) (hw_pos u' hu').le) hu_max
        have hden_le : (p : ℝ) ^ α₂ * w u ≤ (p : ℝ) ^ α₂ := by
          have := mul_le_mul_of_nonneg_left (hw_le1 u hu) (Real.rpow_nonneg hp_pos.le α₂)
          linarith
        exact (div_le_div_of_nonneg_left hC₀_pos.le (mul_pos (Real.rpow_pos_of_pos hp_pos α₂) (hw_pos u hu)) hden_le).trans
          (div_le_div_of_nonneg_right hsum_ge (mul_pos (Real.rpow_pos_of_pos hp_pos α₂) (hw_pos u hu)).le)
      have hw_sub : ∀ r ∈ coprimeModP p k, ρ * w (r % p ^ B) ≤ klCycleSum p c k α₂ w r := fun r hr => by
        have hlin : klCycleSum p c k α₂ w r = (klCycleSum p c k α₂ v r) / Mv := by
          rw [klCycleSum_eq_sum_klMatrixCoeff, klCycleSum_eq_sum_klMatrixCoeff, Finset.sum_div]
          exact Finset.sum_congr rfl fun u _ => by dsimp [w]; ring
        rw [hlin]; dsimp [w]; rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hv_sub r hr) hMv_pos.le
      have hadm : ρ ^ t / (1 - δ) ∈ klBellmanAdmissible p c B α₁ := by
        refine ⟨fun u => (w u) ^ t, fun u hu => Real.rpow_pos_of_pos (hw_pos u hu) t, fun r hr => ?_⟩
        have hrm : r % p ^ B ∈ coprimeModP p B := by
          refine coprimeModP_mem_iff.mpr ⟨Nat.mod_lt r (pow_pos hp.pos B), ?_⟩
          rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega : B ≠ 0))]; exact (coprimeModP_mem_iff.mp hr).2
        have hct := klCycleSum_rpow_strict_le hp hp_odd hc hB hα₁ h12 hcmin_pos hw_pos hw_floor hr
        have hl : ρ ^ t * (w (r % p ^ B)) ^ t ≤ (klCycleSum p c k α₂ w r) ^ t := by
          rw [← Real.mul_rpow hρ_pos.le (hw_pos _ hrm).le]
          exact Real.rpow_le_rpow (mul_nonneg hρ_pos.le (hw_pos _ hrm).le) (hw_sub r hr) ht0.le
        have h1d : 0 < 1 - δ := by linarith
        have hcomb : ρ ^ t * (w (r % p ^ B)) ^ t ≤
            (1 - δ) * klCycleSum p c k α₁ (fun u => (w u) ^ t) r := hl.trans hct
        calc (ρ ^ t / (1 - δ)) * (w (r % p ^ B)) ^ t
            = (ρ ^ t * (w (r % p ^ B)) ^ t) / (1 - δ) := by ring
          _ ≤ ((1 - δ) * klCycleSum p c k α₁ (fun u => (w u) ^ t) r) / (1 - δ) :=
                div_le_div_of_nonneg_right hcomb h1d.le
          _ = klCycleSum p c k α₁ (fun u => (w u) ^ t) r := mul_div_cancel_left₀ _ h1d.ne'
      have hsup : ρ ^ t / (1 - δ) ≤ klBellmanRadius p c B α₁ :=
        le_csSup (klBellmanAdmissible_bddAbove hp hp_odd hc hB hα₁) hadm
      have hpow_le : ρ ^ t ≤ (1 - δ) * klBellmanRadius p c B α₁ :=
        (div_le_iff₀ (by linarith : 0 < 1 - δ)).mp hsup |>.trans_eq (mul_comm _ _)
      have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hρ_pos.le t) hpow_le (div_pos hα₂ hα₁).le
      rwa [← Real.rpow_mul hρ_pos.le, show t * (α₂ / α₁) = 1 by dsimp [t]; field_simp [hα₁.ne', hα₂.ne'],
           Real.rpow_one] at hraise
    · push Not at hρ_pos
      exact hρ_pos.trans (Real.rpow_nonneg (mul_nonneg (by linarith) hR₁_nn) _)
  have hfin := Real.rpow_le_rpow hR₂_pos.le hR₂_le ht0.le
  rw [← Real.rpow_mul (mul_nonneg (by linarith) hR₁_nn),
      show (α₂ / α₁) * t = 1 by dsimp [t]; field_simp [hα₁.ne', hα₂.ne'], Real.rpow_one] at hfin
  have hR₁_pos : 0 < klBellmanRadius p c B α₁ := by
    have h1 := Real.rpow_pos_of_pos hR₂_pos t
    nlinarith [hfin, hδ_lt1]
  nlinarith [hfin, hδ_pos, hR₁_pos]

/-- **Unconditional Strict Finite-`B` Bellman Power Scaling (`0` Axioms):**
Upgrades `#653`'s `klBellmanRadius_rpow_le` to strict `<` for every odd prime `p` with
`orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`, `p ∤ c`, `B ≥ 1`, and `0 < α₁ < α₂`. -/
theorem klBellmanRadius_rpow_lt {p B : ℕ} {c : ℤ} {α₁ α₂ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hB : 1 ≤ B) (hα₁ : 0 < α₁) (h12 : α₁ < α₂) :
    (klBellmanRadius p c B α₂) ^ (α₁ / α₂) < klBellmanRadius p c B α₁ := by
  have hα₂ : 0 < α₂ := hα₁.trans h12
  have hord_k : orderOf (2 : ZMod (p ^ (B + 1))) = Nat.totient (p ^ (B + 1)) :=
    orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2 (B + 1) (by omega)
  let S : Finset (ℕ × ℕ) := coprimeModP p (B + 1) ×ˢ coprimeModP p B
  have hne_p : S.Nonempty := (coprimeModP_nonempty hp (by omega)).product (coprimeModP_nonempty hp hB)
  let f : ℕ × ℕ → ℝ := fun q => klMatrixCoeff p c (B + 1) α₂ q.1 q.2
  have hC₀_ex : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ q ∈ S, C₀ ≤ f q := by
    obtain ⟨q₀, hq₀, heq⟩ := S.exists_mem_eq_inf' hne_p f
    refine ⟨f q₀, ?_, fun q hq => by rw [← heq]; exact S.inf'_le f hq⟩
    rcases Finset.mem_product.mp hq₀ with ⟨hr, hu⟩
    exact klMatrixCoeff_pos_of_orderOf_eq_totient hp hp_odd hc (by omega) hα₂ hord_k hr (by simpa using hu)
  rcases hC₀_ex with ⟨C₀, hC₀_pos, hC₀_le⟩
  exact klBellmanRadius_rpow_lt_of_coeff_lb hp hp_odd hc hB hα₁ h12 hC₀_pos
    (fun r hr u hu => hC₀_le (r, u) (Finset.mem_product.mpr ⟨hr, hu⟩))

/-! ## 3. Exact `B → ∞` Transfer to `feketeKrasikovFloor` -/

theorem fekete_strict_power_scaling_of_finite_gap_floor
    {p : ℕ} {c : ℤ} {α₁ α₂ ε : ℝ} {B₀ : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα₁ : 0 < α₁) (h12 : α₁ < α₂)
    (hgap : ∀ B : ℕ, B₀ ≤ B →
      (klBellmanRadius p c B α₂) ^ (α₁ / α₂) ≤ (1 - ε) * klBellmanRadius p c B α₁) :
    (feketeKrasikovFloor p α₂ * kirchhoffLamP p α₂) ^ (α₁ / α₂) ≤
      (1 - ε) * (feketeKrasikovFloor p α₁ * kirchhoffLamP p α₁) := by
  have hα₂ : 0 < α₂ := hα₁.trans h12
  have ht1 := (klBellmanRadius_iSup_and_tendsto_fekete hp hp_odd hc hα₁).2
  have ht2 := (klBellmanRadius_iSup_and_tendsto_fekete hp hp_odd hc hα₂).2
  have htL : Tendsto (fun B : ℕ => (klBellmanRadius p c B α₂) ^ (α₁ / α₂)) atTop
      (𝓝 ((feketeKrasikovFloor p α₂ * kirchhoffLamP p α₂) ^ (α₁ / α₂))) :=
    ht2.rpow_const (Or.inr (div_pos hα₁ hα₂).le)
  exact le_of_tendsto_of_tendsto htL (ht1.const_mul (1 - ε)) (Filter.eventually_atTop.mpr ⟨B₀, hgap⟩)

theorem p3_rho_one_strict_stage_one_of_finite_gap_floor
    {α₁ ε : ℝ} {B₀ : ℕ}
    (hα₁ : 0 < α₁) (hα1_lt : α₁ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hgap : ∀ B : ℕ, B₀ ≤ B →
      (klBellmanRadius 3 1 B 1) ^ α₁ ≤ (1 - ε) * klBellmanRadius 3 1 B α₁)
    (hrho : feketeKrasikovFloor 3 1 = 1) :
    1 < feketeKrasikovFloor 3 α₁ * kirchhoffLamP 3 α₁ := by
  have hsc := fekete_strict_power_scaling_of_finite_gap_floor (p := 3) (c := 1) (α₂ := 1)
    (by decide) (by decide) (by decide) hα₁ hα1_lt (by simpa [div_one] using hgap)
  have hlam1 : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
  rw [hrho, hlam1, one_mul, div_one, Real.one_rpow] at hsc
  have hF_pos : 0 < feketeKrasikovFloor 3 α₁ * kirchhoffLamP 3 α₁ := by
    have : 0 < 1 - ε := by linarith
    nlinarith [hsc]
  nlinarith [hsc, hε0, hF_pos]

/-! ## 4. Principal Declaration `#655` -/

/-- **Principal Declaration `#655` (`krasikov_finite_level_strict_gap_and_policy_defect_core`):**
Unconditional (`0` axioms; zero `maxHeartbeats`; `collatz_conjecture_closed = false`) bundle:
(1) exact finite-`B` policy + subadditivity defect conservation identity (`=`),
(2) exact finite-`B` Farkas sub-eigenmeasure inequality (`≤`),
(3) unconditional strict finite-`B` Bellman power scaling
    `(klBellmanRadius p c B α₂) ^ (α₁ / α₂) < klBellmanRadius p c B α₁` for all odd primes `p`
    with `orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`, and
(4) exact `B → ∞` Fekete strict-scaling transfer criterion. -/
theorem krasikov_finite_level_strict_gap_and_policy_defect_core :
    (∀ {p B : ℕ} {c : ℤ} {α₁ α₂ μ₁ μ₂ : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α₁ → α₁ < α₂ →
      (∀ u ∈ coprimeModP p B, 0 < v u) →
      (∀ u ∈ coprimeModP p B,
        ∑ r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u), ν (B + 1) r = ν B u) →
      (∀ u ∈ coprimeModP p B,
        ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u = μ₁ * ν B u) →
      (μ₁ - μ₂ ^ (α₁ / α₂)) * finiteLevelWeightSum p B (α₁ / α₂) ν v =
        finiteLevelPolicyGap p c B α₂ (α₁ / α₂) μ₂ ν v +
          μ₁ * finiteLevelDefectGap p c B α₂ (α₁ / α₂) ν v) ∧
    (∀ {p B : ℕ} {c : ℤ} {α₁ α₂ μ₁ μ₂ : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α₁ → α₁ < α₂ →
      (∀ u ∈ coprimeModP p B, 0 < v u) →
      (∀ u ∈ coprimeModP p B,
        ∑ r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u), ν (B + 1) r = ν B u) →
      (∀ u ∈ coprimeModP p B,
        ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u ≤ μ₁ * ν B u) →
      finiteLevelPolicyGap p c B α₂ (α₁ / α₂) μ₂ ν v +
          μ₁ * finiteLevelDefectGap p c B α₂ (α₁ / α₂) ν v ≤
        (μ₁ - μ₂ ^ (α₁ / α₂)) * finiteLevelWeightSum p B (α₁ / α₂) ν v) ∧
    (∀ {p B : ℕ} {c : ℤ} {α₁ α₂ : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) → 1 ≤ B → 0 < α₁ → α₁ < α₂ →
      (klBellmanRadius p c B α₂) ^ (α₁ / α₂) < klBellmanRadius p c B α₁) ∧
    (∀ {p : ℕ} {c : ℤ} {α₁ α₂ ε : ℝ} {B₀ : ℕ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α₁ → α₁ < α₂ →
      (∀ B : ℕ, B₀ ≤ B →
        (klBellmanRadius p c B α₂) ^ (α₁ / α₂) ≤ (1 - ε) * klBellmanRadius p c B α₁) →
      (feketeKrasikovFloor p α₂ * kirchhoffLamP p α₂) ^ (α₁ / α₂) ≤
        (1 - ε) * (feketeKrasikovFloor p α₁ * kirchhoffLamP p α₁)) :=
  ⟨fun hp ho hc hB hα₁ h12 hv hpr heq =>
     finite_level_primal_policy_defect_identity hp ho hc hB hα₁ h12 hv hpr heq,
   fun hp ho hc hB hα₁ h12 hv hpr hsub =>
     finite_level_subeigen_policy_defect_le hp ho hc hB hα₁ h12 hv hpr hsub,
   fun hp ho hc hord hB hα₁ h12 =>
     klBellmanRadius_rpow_lt hp ho hc hord hB hα₁ h12,
   fun hp ho hc hα₁ h12 hgap =>
     fekete_strict_power_scaling_of_finite_gap_floor hp ho hc hα₁ h12 hgap⟩

end

end CollatzAnalytic.KrasikovFiniteLevelStrictGapCore

/- APAF Bioinformatics | KrasikovFiniteLevelStrictGapCore.lean | Approved | 2026-12-25 -/
