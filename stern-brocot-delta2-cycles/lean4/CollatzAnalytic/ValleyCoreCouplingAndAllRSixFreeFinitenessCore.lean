/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore

/-!
# Valley-to-Valley `{2, 3}`-Free Core Coupling & All-`r` `{2, 3}`-Free Finiteness (`Track 42C`)

Generalises Campaign 41's `u_v = 1` extinction across ALL valley counts `r ≥ 1` and ALL
odd lengths `m ≥ 1` for scale-matched primitive Collatz (`c = 1`) cycles:

1. **`exact_valley_to_valley_coupling_and_dual_harmonic_pinch`:**
   On every scale-matched primitive affine `3x + c` cycle (`∀ t, c < x t`), derives
   the exact valley-to-valley Diophantine equation
   `2^(d v + h (nextV v)) * u (nextV v) = 3^(h v) * u v + c * (2^(d v) - 1)`
   together with exact `2`-adic valuation `padicValNat 2 (...) = d v + h (nextV v)` and
   the two-sided dual harmonic pinch `(c/2) * ∑ (2^(d v) - 1) / (3^(h v) * u v) < δ < c * ∑ ...`.
2. **`rising_same_sixFree_valley_core_wu_cap`:**
   Factoring `u v = 3^(v₃(u v)) * threeFreeNat (u v)` (`gcd(threeFreeNat(u v), 6) = 1`),
   uses `TwoLogWuPadeKappa9` unconditionally at `c = 1` to prove an explicit universal ceiling
   `X_Wu` (`1 ≤ X_Wu`, independent of `m`, `r`, and `W`) on every rising valley step
   `x v ≤ x (nextV v)` preserving `threeFreeNat (u v) = threeFreeNat (u (nextV v))`.
3. **`all_r_same_sixFree_core_and_3smooth_valley_finiteness` &
   `constant_cofactor_mod4_order2_rigidity_and_foil_contrast`:**
   Deduces unconditional all-`r` effective finiteness (`x_v ≤ X_Wu`, `r ≤ X_Wu`, `m ≤ M_Wu`)
   for EVERY scale-matched primitive Collatz cycle whose valleys share a constant `{2, 3}`-free
   core (covering ALL `3`-smooth-valley cycles `x_v + 1 = 2^h * 3^k` and ALL constant-cofactor
   cycles `u_v = U`), proves `U ∣ 2^(d v) - 1`, `2 ≤ d v`, and uniform `h_v` parity by `U mod 4`,
   contrasted with `Foil F1` (`[5, 7]`) and `Foil F2` (`3x + 5`, `[19, 31, 49]`).
-/

namespace CollatzAnalytic.ValleyCoreCouplingAndAllRSixFreeFinitenessCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.ModSixHarmonicLogSteinerAndRisingExcursionCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore
open CollatzAnalytic.UniversalRCircuitCascadeAndLogValleyGrowthCore
open CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore

/-! ## 1. Exact Valley-to-Valley Coupling & Two-Sided Dual Harmonic Pinch -/

private lemma vcc_valley_to_valley_nat {c d h_v h_nv u_v u_nv x_nv : ℕ}
    (hxnv : x_nv + c = 2 ^ h_nv * u_nv) (hstep : 2 ^ d * x_nv + c = 3 ^ h_v * u_v) :
    2 ^ (d + h_nv) * u_nv = 3 ^ h_v * u_v + c * (2 ^ d - 1) := by
  have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have heq : 2 ^ d * (x_nv + c) = (2 ^ d * x_nv + c) + c * (2 ^ d - 1) := by
    zify [h1d]; ring
  calc 2 ^ (d + h_nv) * u_nv = 2 ^ d * (2 ^ h_nv * u_nv) := by rw [pow_add, mul_assoc]
    _ = 2 ^ d * (x_nv + c) := by rw [hxnv]
    _ = (2 ^ d * x_nv + c) + c * (2 ^ d - 1) := heq
    _ = 3 ^ h_v * u_v + c * (2 ^ d - 1) := by rw [hstep]

/-- **Exact Valley-to-Valley Coupling & Dual Harmonic Pinch (`Track 42C`):** -/
theorem exact_valley_to_valley_coupling_and_dual_harmonic_pinch {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
    ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
      Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
      V.Nonempty ∧
      (∑ v ∈ V, h v = m) ∧
      (∑ v ∈ V, (h v + d v) = P) ∧
      (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
        x v + c = 2 ^ h v * u v ∧
        2 ^ d v * x (nextV v) + c = 3 ^ h v * u v ∧
        c ≤ 3 ^ h v * u v ∧
        2 ^ d v * x (nextV v) = 3 ^ h v * u v - c ∧
        2 ^ (d v + h (nextV v)) * u (nextV v) = 3 ^ h v * u v + c * (2 ^ d v - 1) ∧
        padicValNat 2 (3 ^ h v * u v + c * (2 ^ d v - 1)) = d v + h (nextV v)) ∧
      ((2 : ℝ) ^ P / (3 : ℝ) ^ m =
        ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)))) ∧
      ((c : ℝ) / 2 * ∑ v ∈ V, ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)) < δ) ∧
      (δ < (c : ℝ) * ∑ v ∈ V, ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := by
  intro hm V P δ
  have hc1 := hp.1
  rcases exact_valley_two_adic_factorisation_and_peak_coupling x a hp hgt with
    ⟨h, d, u, nextV, hbij, hneV, hsum_h, hsum_hd, hv_all, _, _, _⟩
  have hv_coupl : ∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + c = 2 ^ h v * u v ∧
      2 ^ d v * x (nextV v) + c = 3 ^ h v * u v ∧
      c ≤ 3 ^ h v * u v ∧
      2 ^ d v * x (nextV v) = 3 ^ h v * u v - c ∧
      2 ^ (d v + h (nextV v)) * u (nextV v) = 3 ^ h v * u v + c * (2 ^ d v - 1) ∧
      padicValNat 2 (3 ^ h v * u v + c * (2 ^ d v - 1)) = d v + h (nextV v) := fun v hv => by
    have hs := hv_all v hv
    have hvn := hv_all (nextV v) (hbij.1 hv)
    have hvv := vcc_valley_to_valley_nat hvn.2.2.2.2.2.1 hs.2.2.2.2.2.2.1
    have hval : padicValNat 2 (3 ^ h v * u v + c * (2 ^ d v - 1)) = d v + h (nextV v) := by
      rw [← hvv]
      exact edrv_padicValNat_two_pow_mul hvn.2.2.1 hvn.2.2.2.1 (d v + h (nextV v))
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      by omega, by omega, hvv, hval⟩
  have hfac_dual : ∀ v ∈ V, (2 : ℝ) ^ (h v + d v) * ((x (nextV v) + c : ℕ) : ℝ) =
      (3 : ℝ) ^ h v * ((x v + c : ℕ) : ℝ) *
        (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := fun v hv => by
    have hs := hv_coupl v hv
    have hvn := hv_coupl (nextV v) (hbij.1 hv)
    have hu_pos : (0 : ℝ) < (u v : ℝ) := by exact_mod_cast hs.2.2.1
    have h3_ne : (3 : ℝ) ^ h v ≠ 0 := by positivity
    have hxvc : ((x v + c : ℕ) : ℝ) = (2 : ℝ) ^ h v * (u v : ℝ) := by exact_mod_cast hs.2.2.2.2.1
    have hlin : 2 ^ (h v + d v) * (x (nextV v) + c) =
        3 ^ h v * (x v + c) + 2 ^ h v * c * (2 ^ d v - 1) := by
      have hvv := hs.2.2.2.2.2.2.2.2.1
      calc 2 ^ (h v + d v) * (x (nextV v) + c)
          = 2 ^ h v * (2 ^ (d v + h (nextV v)) * u (nextV v)) := by
              rw [hvn.2.2.2.2.1, add_comm (h v), pow_add, pow_add]; ring
        _ = 2 ^ h v * (3 ^ h v * u v + c * (2 ^ d v - 1)) := by rw [hvv]
        _ = 3 ^ h v * (2 ^ h v * u v) + 2 ^ h v * c * (2 ^ d v - 1) := by ring
        _ = 3 ^ h v * (x v + c) + 2 ^ h v * c * (2 ^ d v - 1) := by rw [← hs.2.2.2.2.1]
    have h1d : 1 ≤ 2 ^ d v := Nat.one_le_pow _ 2 (by decide)
    have hlinR : (2 : ℝ) ^ (h v + d v) * ((x (nextV v) + c : ℕ) : ℝ) =
        (3 : ℝ) ^ h v * ((x v + c : ℕ) : ℝ) + (2 : ℝ) ^ h v * (c : ℝ) * ((2 : ℝ) ^ d v - 1) := by
      have hc := congrArg (Nat.cast (R := ℝ)) hlin
      push_cast [Nat.cast_sub h1d] at hc
      simpa only [Nat.cast_add] using hc
    rw [hlinR, hxvc]
    field_simp [hu_pos.ne', h3_ne]
  have hprod_xc_pos : 0 < ∏ v ∈ V, ((x v + c : ℕ) : ℝ) :=
    Finset.prod_pos fun v _ => by exact_mod_cast (by omega : 1 ≤ x v + c)
  have hprod_xc_eq : ∏ v ∈ V, ((x (nextV v) + c : ℕ) : ℝ) = ∏ v ∈ V, ((x v + c : ℕ) : ℝ) :=
    Finset.prod_bij (fun v _ => nextV v) (fun _ hv => hbij.1 hv)
      (fun _ hv1 _ hv2 heq => hbij.2.1 hv1 hv2 heq)
      (fun y hy => by rcases hbij.2.2 hy with ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩)
      (fun _ _ => rfl)
  have hdual_prod : (2 : ℝ) ^ P / (3 : ℝ) ^ m =
      ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := by
    have hmul_eq : (2 : ℝ) ^ P * ∏ v ∈ V, ((x v + c : ℕ) : ℝ) =
        ((3 : ℝ) ^ m * ∏ v ∈ V, ((x v + c : ℕ) : ℝ)) *
          ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := calc
      (2 : ℝ) ^ P * ∏ v ∈ V, ((x v + c : ℕ) : ℝ)
          = (2 : ℝ) ^ (∑ v ∈ V, (h v + d v)) * ∏ v ∈ V, ((x (nextV v) + c : ℕ) : ℝ) := by
              rw [hsum_hd, hprod_xc_eq]
      _ = (∏ v ∈ V, (2 : ℝ) ^ (h v + d v)) * ∏ v ∈ V, ((x (nextV v) + c : ℕ) : ℝ) := by
            rw [Finset.prod_pow_eq_pow_sum]
      _ = ∏ v ∈ V, ((2 : ℝ) ^ (h v + d v) * ((x (nextV v) + c : ℕ) : ℝ)) := by
            rw [Finset.prod_mul_distrib]
      _ = ∏ v ∈ V, ((3 : ℝ) ^ h v * ((x v + c : ℕ) : ℝ) *
            (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)))) :=
            Finset.prod_congr rfl hfac_dual
      _ = (∏ v ∈ V, ((3 : ℝ) ^ h v * ((x v + c : ℕ) : ℝ))) *
            ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) :=
            Finset.prod_mul_distrib
      _ = ((3 : ℝ) ^ m * ∏ v ∈ V, ((x v + c : ℕ) : ℝ)) *
            ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_h]
    rw [div_eq_iff (pow_ne_zero m (by norm_num))]
    exact mul_right_cancel₀ hprod_xc_pos.ne' (by linarith only [hmul_eq])
  have hy_bounds : ∀ v ∈ V,
      let z := (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))
      0 < z ∧ z / 2 < Real.log (1 + z) ∧ Real.log (1 + z) < z := fun v hv => by
    have hs := hv_coupl v hv
    have hd1 : 1 ≤ d v := hs.2.1
    have h2d_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ d v := by
      exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hd1)
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
    have hu_pos : (0 : ℝ) < (u v : ℝ) := by exact_mod_cast hs.2.2.1
    have hx_gt : (c : ℝ) < (x (nextV v) : ℝ) := by exact_mod_cast hgt (nextV v)
    let z := (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))
    have hz_pos : 0 < z := by dsimp [z]; exact div_pos (mul_pos hc_pos (by linarith)) (by positivity)
    have hz_lt1 : z < 1 := by
      dsimp [z]
      rw [div_lt_one (by positivity)]
      have hstR : (2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ) = (3 : ℝ) ^ h v * (u v : ℝ) :=
        by exact_mod_cast hs.2.2.2.2.2.1
      have hmul : (2 : ℝ) ^ d v * (c : ℝ) < (2 : ℝ) ^ d v * (x (nextV v) : ℝ) :=
        mul_lt_mul_of_pos_left hx_gt (by positivity)
      linarith only [hmul, hstR]
    have hlog_ub : Real.log (1 + z) < z :=
      (Real.log_lt_iff_lt_exp (by linarith)).mpr (by linarith [Real.add_one_lt_exp hz_pos.ne'])
    have hlog_lb : z / 2 < Real.log (1 + z) := by
      have hge := edrv_log_one_add_ge_div hz_pos.le
      have hhalf : z / 2 < z / (1 + z) := by
        rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
        nlinarith only [hz_pos, hz_lt1]
      exact hhalf.trans_le hge
    exact ⟨hz_pos, hlog_lb, hlog_ub⟩
  have hδ_eq : δ = ∑ v ∈ V, Real.log (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) := by
    have hlog := congrArg Real.log hdual_prod
    have hfac_pos : ∀ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) ≠ 0 :=
      fun v hv => by linarith [(hy_bounds v hv).1]
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_prod hfac_pos] at hlog
    exact hlog
  have hlo : (c : ℝ) / 2 * ∑ v ∈ V, ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)) < δ := by
    rw [hδ_eq, Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty hneV fun v hv => ?_
    have h1 := (hy_bounds v hv).2.1
    rwa [show (c : ℝ) / 2 * (((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) =
        (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)) / 2 by ring]
  have hhi : δ < (c : ℝ) * ∑ v ∈ V, ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)) := by
    rw [hδ_eq, Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty hneV fun v hv => ?_
    have h1 := (hy_bounds v hv).2.2
    rwa [show (c : ℝ) * (((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) =
        (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)) by ring]
  exact ⟨h, d, u, nextV, hbij, hneV, hsum_h, hsum_hd, hv_coupl, hdual_prod, hlo, hhi⟩

/-! ## 2. `{2, 3}`-Free Valley Core Decomposition & Unconditional `TwoLogWuPadeKappa9` Ceiling -/

/-- `{2, 3}`-free odd core of an odd integer `u`: `u / 3^(v₃(u))`. -/
def threeFreeNat (u : ℕ) : ℕ :=
  u / 3 ^ padicValNat 3 u

lemma threeFreeNat_spec {u : ℕ} (hu : 1 ≤ u) :
    3 ^ padicValNat 3 u * threeFreeNat u = u ∧
    1 ≤ threeFreeNat u ∧
    threeFreeNat u % 3 ≠ 0 ∧
    (u % 2 = 1 → threeFreeNat u % 2 = 1) := by
  have hne : u ≠ 0 := by omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdvd : 3 ^ padicValNat 3 u ∣ u := by
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd 3 u
  have hmul : 3 ^ padicValNat 3 u * threeFreeNat u = u := Nat.mul_div_cancel' hdvd
  have hge1 : 1 ≤ threeFreeNat u := by
    by_contra h0
    have hz : threeFreeNat u = 0 := by omega
    rw [hz, mul_zero] at hmul; omega
  have hmod3 : threeFreeNat u % 3 ≠ 0 := by
    intro hdiv3
    rcases Nat.dvd_of_mod_eq_zero hdiv3 with ⟨q, hq⟩
    have hdvd1 : 3 ^ (padicValNat 3 u + 1) ∣ u := ⟨q, by
      calc u = 3 ^ padicValNat 3 u * threeFreeNat u := hmul.symm
        _ = 3 ^ padicValNat 3 u * (3 * q) := by rw [hq]
        _ = 3 ^ (padicValNat 3 u + 1) * q := by rw [pow_succ]; ring⟩
    have hle : padicValNat 3 u + 1 ≤ padicValNat 3 u := by
      rw [Nat.padicValNat_def] at hdvd1 ⊢
      exact (multiplicity_dvd_iff_le hne).mp hdvd1
    omega
  have hodd : u % 2 = 1 → threeFreeNat u % 2 = 1 := fun huodd => by
    have h3p : 3 ^ padicValNat 3 u % 2 = 1 := by
      induction padicValNat 3 u with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    rw [← hmul, Nat.mul_mod, h3p] at huodd
    omega
  exact ⟨hmul, hge1, hmod3, hodd⟩

lemma vcc_two_k_add_three_pow_10_le : ∀ k : ℕ, 73 ≤ k → (2 * k + 3) ^ 10 ≤ 2 ^ k
  | 0, h => by omega
  | k + 1, hk => by
      rcases eq_or_lt_of_le hk with h73 | hgt
      · obtain rfl : k = 72 := by omega
        norm_num
      · have ih := vcc_two_k_add_three_pow_10_le k (by omega)
        have hstep : (2 * (k + 1) + 3) ^ 10 ≤ 2 * (2 * k + 3) ^ 10 := by
          have hk73 : (73 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 73 ≤ k)
          have hpos : (0 : ℝ) < (2 * (k : ℝ) + 3) := by positivity
          have hfrac : (2 * (k : ℝ) + 5) / (2 * (k : ℝ) + 3) ≤ 151 / 149 := by
            rw [div_le_div_iff₀ hpos (by norm_num)]
            linarith only [hk73]
          have hpow : ((2 * (k : ℝ) + 5) / (2 * (k : ℝ) + 3)) ^ 10 ≤ (151 / 149 : ℝ) ^ 10 :=
            pow_le_pow_left₀ (by positivity) hfrac 10
          have hnum : (151 / 149 : ℝ) ^ 10 ≤ 2 := by norm_num
          rw [div_pow, div_le_iff₀ (by positivity)] at hpow
          have hpowR : (2 * (k : ℝ) + 5) ^ 10 ≤ 2 * (2 * (k : ℝ) + 3) ^ 10 :=
            hpow.trans (mul_le_mul_of_nonneg_right hnum (by positivity))
          exact_mod_cast hpowR
        calc (2 * (k + 1) + 3) ^ 10 ≤ 2 * (2 * k + 3) ^ 10 := hstep
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma vcc_pow3_le_sq_x_add_one {h k W x : ℕ} (hW : 1 ≤ W) (hx : x + 1 = 2 ^ h * (3 ^ k * W)) :
    3 ^ (h + k) ≤ (x + 1) ^ 2 := by
  have h1 : 3 ^ h ≤ (2 ^ h) ^ 2 := by
    rw [← pow_mul, mul_comm h 2, pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) h
  have h2 : 3 ^ k ≤ (3 ^ k) ^ 2 := by
    have hp : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    nlinarith only [hp]
  have h3 : 2 ^ h * 3 ^ k ≤ x + 1 := by
    have hmul := Nat.mul_le_mul_left (2 ^ h * 3 ^ k) hW
    linarith only [hmul, hx]
  calc 3 ^ (h + k) = 3 ^ h * 3 ^ k := pow_add 3 h k
    _ ≤ (2 ^ h) ^ 2 * (3 ^ k) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (2 ^ h * 3 ^ k) ^ 2 := by ring
    _ ≤ (x + 1) ^ 2 := Nat.pow_le_pow_left h3 2

/-- **Unconditional All-`r` `{2, 3}`-Free-Core-Preserving Rising Valley Cap (`Track 42C`):**
Using `linear_form_two_log_kappa9_unconditional`, proves an explicit universal ceiling
`X_Wu` (`1 ≤ X_Wu`, independent of `m`, `r`, and `{2, 3}`-free core `W`) capping
`x (nextV v) ≤ X_Wu` at EVERY rising (`x v ≤ x (nextV v)`) Collatz (`c = 1`) valley
transition with `threeFreeNat (u v) = threeFreeNat (u (nextV v))`. -/
theorem rising_same_sixFree_valley_core_wu_cap :
    ∃ X_Wu : ℕ, 1 ≤ X_Wu ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
        (hgt : ∀ t : Fin m, 1 < x t),
        let hm := hp.2.2.2.1
        let V := cycleValleys hm a
        ∀ (h d u : Fin m → ℕ) (nextV : Fin m → Fin m),
          Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) →
          (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
            x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v) →
          ∀ v ∈ V, threeFreeNat (u v) = threeFreeNat (u (nextV v)) → x v ≤ x (nextV v) →
            x (nextV v) ≤ X_Wu := by
  obtain ⟨C₉, hκ, hC₉_pos, hmeasure⟩ := linear_form_two_log_kappa9_unconditional
  let k₀ := max 73 (Nat.ceil C₉ + 2)
  let X_Wu := 2 ^ k₀
  refine ⟨X_Wu, Nat.one_le_pow k₀ 2 (by decide), fun {m} x a hp hgt h d u nextV hbij hcoup v hv hW hle => ?_⟩
  let hm := hp.2.2.2.1
  let V := cycleValleys hm a
  have hvn := hbij.1 hv
  have hsv := hcoup v hv
  have hsn := hcoup (nextV v) hvn
  have hxnv_gt1 : 1 < x (nextV v) := hgt (nextV v)
  have hvv := vcc_valley_to_valley_nat hsn.2.2.2.2.1 hsv.2.2.2.2.2
  have htf_v := threeFreeNat_spec hsv.2.2.1
  have htf_nv := threeFreeNat_spec hsn.2.2.1
  let W := threeFreeNat (u v)
  let kv := padicValNat 3 (u v)
  let knv := padicValNat 3 (u (nextV v))
  have hk_lt : knv < h v + kv := by
    by_contra hge
    have hpow3 : 3 ^ (h v + kv) ≤ 3 ^ knv := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
    have h4 : 4 ≤ 2 ^ (d v + h (nextV v)) :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ d v + h (nextV v)))
    have h2d1 : 2 ^ d v - 1 < 2 ^ d v := Nat.sub_lt (pow_pos (by decide) _) zero_lt_one
    have h2dv_le : 2 * 2 ^ d v ≤ 2 ^ (d v + h (nextV v)) := by
      have h21 : 2 ≤ 2 ^ h (nextV v) := le_trans (by decide : 2 ≤ 2 ^ 1)
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hsn.1)
      rw [pow_add]
      calc 2 * 2 ^ d v = 2 ^ d v * 2 := mul_comm _ _
        _ ≤ 2 ^ d v * 2 ^ h (nextV v) := Nat.mul_le_mul_left _ h21
    have h3knv1 : 1 ≤ 3 ^ knv := Nat.one_le_pow knv 3 (by decide)
    have hLHS_ge_2d : 2 * 2 ^ d v ≤ 2 ^ (d v + h (nextV v)) * u (nextV v) := calc
      2 * 2 ^ d v ≤ 2 ^ (d v + h (nextV v)) := h2dv_le
      _ ≤ 2 ^ (d v + h (nextV v)) * u (nextV v) := Nat.le_mul_of_pos_right _ hsn.2.2.1
    have h3u_le : 4 * (3 ^ h v * u v) ≤ 2 ^ (d v + h (nextV v)) * u (nextV v) := by
      have hu_v_eq : u v = 3 ^ kv * W := htf_v.1.symm
      have hu_nv_eq : u (nextV v) = 3 ^ knv * W := by rw [← htf_nv.1, ← hW]
      rw [hu_v_eq, hu_nv_eq]
      have hmul3 : 3 ^ (h v + kv) * W ≤ 3 ^ knv * W := Nat.mul_le_mul_right W hpow3
      have h3_eq : 3 ^ h v * (3 ^ kv * W) = 3 ^ (h v + kv) * W := by rw [pow_add]; ring
      rw [h3_eq]
      have h1 : 4 * (3 ^ (h v + kv) * W) ≤ 4 * (3 ^ knv * W) := Nat.mul_le_mul_left 4 hmul3
      have h2 : 4 * (3 ^ knv * W) ≤ 2 ^ (d v + h (nextV v)) * (3 ^ knv * W) :=
        Nat.mul_le_mul_right (3 ^ knv * W) h4
      exact h1.trans h2
    omega
  let A := d v + h (nextV v)
  let B := h v + kv - knv
  have hB1 : 1 ≤ B := by omega
  have hA2 : 2 ≤ A := by omega
  have hAB_eq : 2 ^ A * u (nextV v) = 3 ^ B * u (nextV v) + (2 ^ d v - 1) := by
    have h3eq : 3 ^ h v * u v = 3 ^ B * u (nextV v) := by
      have hv_e : u v = 3 ^ kv * W := htf_v.1.symm
      have hnv_e : u (nextV v) = 3 ^ knv * W := by rw [← htf_nv.1, ← hW]
      rw [hv_e, hnv_e]
      calc 3 ^ h v * (3 ^ kv * W) = 3 ^ (h v + kv) * W := by rw [pow_add]; ring
        _ = 3 ^ (B + knv) * W := by rw [Nat.sub_add_cancel hk_lt.le]
        _ = 3 ^ B * (3 ^ knv * W) := by rw [pow_add]; ring
    simpa [A, h3eq, one_mul] using hvv
  have h3B_lt_2A : 3 ^ B < 2 ^ A := by
    have h2d2 : 2 ≤ 2 ^ d v := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hsv.2.1)
    by_contra hle
    have hpow_le : 2 ^ A ≤ 3 ^ B := by omega
    have hmul_le : 2 ^ A * u (nextV v) ≤ 3 ^ B * u (nextV v) := Nat.mul_le_mul_right _ hpow_le
    omega
  have hB_le_A : B ≤ A := by
    by_contra hgt_AB
    have h1 : 2 ^ A < 3 ^ A := Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
    have h2 : 3 ^ A ≤ 3 ^ B := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
    omega
  have hx_lt_wu : (x (nextV v) : ℝ) < C₉ * (A : ℝ) ^ 9 := by
    have hlin_diff : |(A : ℝ) * Real.log 2 - (B : ℝ) * Real.log 3| < 1 / (x (nextV v) : ℝ) := by
      have h1d : 1 ≤ 2 ^ d v := Nat.one_le_pow _ 2 (by decide)
      have hAB_R : (2 : ℝ) ^ A * (u (nextV v) : ℝ) = (3 : ℝ) ^ B * (u (nextV v) : ℝ) + ((2 : ℝ) ^ d v - 1) := by
        have := congrArg (Nat.cast (R := ℝ)) hAB_eq
        push_cast [Nat.cast_sub h1d] at this
        exact this
      have hunv_pos : (0 : ℝ) < (u (nextV v) : ℝ) := by exact_mod_cast hsn.2.2.1
      let z : ℝ := ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ B * (u (nextV v) : ℝ))
      have hdiv_eq : (2 : ℝ) ^ A / (3 : ℝ) ^ B = 1 + z := by
        dsimp [z]
        field_simp [hunv_pos.ne', (by positivity : (3 : ℝ) ^ B ≠ 0)]
        linarith only [hAB_R]
      have hz_pos : 0 < z := by
        have h2d2 : (2 : ℝ) ≤ (2 : ℝ) ^ d v := by
          exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hsv.2.1)
        dsimp [z]; exact div_pos (by linarith) (by positivity)
      have hlog_eq : (A : ℝ) * Real.log 2 - (B : ℝ) * Real.log 3 = Real.log (1 + z) := by
        rw [← hdiv_eq, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have hlog_pos : 0 < (A : ℝ) * Real.log 2 - (B : ℝ) * Real.log 3 := by
        rw [hlog_eq]; exact Real.log_pos (by linarith)
      have hlog_lt_z : Real.log (1 + z) < z :=
        (Real.log_lt_iff_lt_exp (by linarith)).mpr (by linarith [Real.add_one_lt_exp hz_pos.ne'])
      have hden_eq : (3 : ℝ) ^ B * (u (nextV v) : ℝ) = (2 : ℝ) ^ d v * (x (nextV v) : ℝ) + 1 := by
        have h3eq : 3 ^ B * u (nextV v) = 3 ^ h v * u v := by
          have hv_e : u v = 3 ^ kv * W := htf_v.1.symm
          have hnv_e : u (nextV v) = 3 ^ knv * W := by rw [← htf_nv.1, ← hW]
          rw [hv_e, hnv_e]
          calc 3 ^ B * (3 ^ knv * W) = 3 ^ (B + knv) * W := by rw [pow_add]; ring
            _ = 3 ^ (h v + kv) * W := by rw [Nat.sub_add_cancel hk_lt.le]
            _ = 3 ^ h v * (3 ^ kv * W) := by rw [pow_add]; ring
        have hst : 3 ^ B * u (nextV v) = 2 ^ d v * x (nextV v) + 1 := h3eq.trans hsv.2.2.2.2.2.symm
        exact_mod_cast hst
      have hz_lt_invx : z < 1 / (x (nextV v) : ℝ) := by
        have hx_pos : (0 : ℝ) < (x (nextV v) : ℝ) := by exact_mod_cast (by omega : 0 < x (nextV v))
        dsimp [z]
        rw [hden_eq, div_lt_div_iff₀ (by positivity) hx_pos]
        nlinarith only [hx_pos]
      rw [abs_of_pos hlog_pos, hlog_eq]
      exact hlog_lt_z.trans hz_lt_invx
    have hm := hmeasure A B (by omega) hB_le_A
    rw [show (A : ℝ) ^ (9 : ℝ) = (A : ℝ) ^ (9 : ℕ) by norm_cast] at hm
    have hx_pos : (0 : ℝ) < (x (nextV v) : ℝ) := by exact_mod_cast (by omega : 0 < x (nextV v))
    have hmul : (1 : ℝ) < (1 / (x (nextV v) : ℝ)) * (C₉ * (A : ℝ) ^ 9) := by
      have hm_lt : |(A : ℝ) * Real.log 2 - (B : ℝ) * Real.log 3| * (C₉ * (A : ℝ) ^ 9) <
          (1 / (x (nextV v) : ℝ)) * (C₉ * (A : ℝ) ^ 9) :=
        mul_lt_mul_of_pos_right hlin_diff (mul_pos hC₉_pos (pow_pos (by exact_mod_cast (by omega : 0 < A)) 9))
      exact hm.trans_lt hm_lt
    rw [one_div_mul_eq_div, one_lt_div hx_pos] at hmul
    exact hmul
  have h2A_lt : 2 ^ A < 2 * (x (nextV v) + 1) ^ 2 := by
    have h2d_ub : 2 ^ d v - 1 < 3 ^ B * u (nextV v) := by
      have h3eq : 3 ^ B * u (nextV v) = 2 ^ d v * x (nextV v) + 1 := by
        have hv_e : u v = 3 ^ kv * W := htf_v.1.symm
        have hnv_e : u (nextV v) = 3 ^ knv * W := by rw [← htf_nv.1, ← hW]
        have h1 : 3 ^ B * u (nextV v) = 3 ^ h v * u v := by
          rw [hv_e, hnv_e]
          calc 3 ^ B * (3 ^ knv * W) = 3 ^ (B + knv) * W := by rw [pow_add]; ring
            _ = 3 ^ (h v + kv) * W := by rw [Nat.sub_add_cancel hk_lt.le]
            _ = 3 ^ h v * (3 ^ kv * W) := by rw [pow_add]; ring
        exact h1.trans hsv.2.2.2.2.2.symm
      have h2pos : 1 ≤ 2 ^ d v := Nat.one_le_pow _ 2 (by decide)
      have h2dx : 2 ^ d v ≤ 2 ^ d v * x (nextV v) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h2A_3B : 2 ^ A < 2 * 3 ^ B := by
      have hmul : 2 ^ A * u (nextV v) < (2 * 3 ^ B) * u (nextV v) := by
        have : 2 * 3 ^ B * u (nextV v) = 3 ^ B * u (nextV v) + 3 ^ B * u (nextV v) := by ring
        omega
      exact (Nat.mul_lt_mul_right hsn.2.2.1).mp hmul
    have h3B_le : 3 ^ B ≤ (x v + 1) ^ 2 := by
      have hle1 : 3 ^ B ≤ 3 ^ (h v + kv) := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
      have hv_e : x v + 1 = 2 ^ h v * (3 ^ kv * W) := by
        rw [hsv.2.2.2.2.1, htf_v.1]
      exact hle1.trans (vcc_pow3_le_sq_x_add_one htf_v.2.1 hv_e)
    have hxv_sq : (x v + 1) ^ 2 ≤ (x (nextV v) + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega
  let k := Nat.log 2 (x (nextV v) + 1)
  have hA_lt_2k3 : A < 2 * k + 3 := by
    have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x (nextV v) + 1)
    have h2pow : 2 ^ A < 2 ^ (2 * k + 3) := calc
      2 ^ A < 2 * (x (nextV v) + 1) ^ 2 := h2A_lt
      _ < 2 * (2 ^ (k + 1)) ^ 2 := (Nat.mul_lt_mul_left (by decide : 0 < 2)).mpr (Nat.pow_lt_pow_left hlog (by decide))
      _ = 2 ^ (2 * k + 3) := by rw [← pow_mul, ← pow_succ']; congr 1; omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2pow
  have hk_lt_k0 : k < k₀ := by
    by_contra hk_ge
    have hk73 : 73 ≤ k := le_trans (le_max_left _ _) (not_lt.mp hk_ge)
    have hkC : Nat.ceil C₉ + 2 ≤ k := le_trans (le_max_right _ _) (not_lt.mp hk_ge)
    have h10 := vcc_two_k_add_three_pow_10_le k hk73
    have hmul : (Nat.ceil C₉ + 2) * (2 * k + 3) ^ 9 ≤ 2 ^ k := by
      calc (Nat.ceil C₉ + 2) * (2 * k + 3) ^ 9 ≤ (2 * k + 3) * (2 * k + 3) ^ 9 :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (2 * k + 3) ^ 10 := by rw [← pow_succ']
        _ ≤ 2 ^ k := h10
    have hpow2_le : 2 ^ k ≤ x (nextV v) + 1 := Nat.pow_log_le_self 2 (by omega)
    have h1_le_pow9 : 1 ≤ (2 * k + 3) ^ 9 := Nat.one_le_pow 9 _ (by omega)
    have h_nat_le : (Nat.ceil C₉ + 1) * (2 * k + 3) ^ 9 ≤ x (nextV v) := by
      have hexp : (Nat.ceil C₉ + 2) * (2 * k + 3) ^ 9 =
          (Nat.ceil C₉ + 1) * (2 * k + 3) ^ 9 + (2 * k + 3) ^ 9 := by ring
      omega
    have hCR : C₉ ≤ ((Nat.ceil C₉ + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil C₉; push_cast; linarith
    have hAR : (A : ℝ) ≤ (2 * k + 3 : ℕ) := by exact_mod_cast hA_lt_2k3.le
    have h_contra : C₉ * (A : ℝ) ^ 9 ≤ (x (nextV v) : ℝ) := calc
      C₉ * (A : ℝ) ^ 9 ≤ ((Nat.ceil C₉ + 1 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ) ^ 9 :=
          mul_le_mul hCR (pow_le_pow_left₀ (by positivity) hAR 9) (by positivity) (by positivity)
      _ ≤ (x (nextV v) : ℝ) := by exact_mod_cast h_nat_le
    linarith only [hx_lt_wu, h_contra]
  have h2k_lt : x (nextV v) + 1 < 2 ^ (k + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x (nextV v) + 1)
  have hpow_le : 2 ^ (k + 1) ≤ X_Wu := Nat.pow_le_pow_right (by decide) hk_lt_k0
  omega

/-! ## 3. All-`r` `{2, 3}`-Free-Core Finiteness & Constant-Cofactor Rigidity -/

/-- **Unconditional All-`r` Constant `{2, 3}`-Free-Core & `3`-Smooth Valley Finiteness (`Track 42C`):**
For EVERY valley count `r ≥ 1` and EVERY odd length `m ≥ 1`, there exist explicit universal bounds
`X_Wu, M_Wu` such that NO scale-matched primitive Collatz (`c = 1`) cycle has all valleys sharing
a common `{2, 3}`-free core `threeFreeNat (u v) = W` (including ALL `3`-smooth-valley cycles `W = 1`
and ALL constant-cofactor cycles `u v = U`) above `X_Wu` (`x v ≤ X_Wu`, `r ≤ X_Wu`, `m ≤ M_Wu`). -/
theorem all_r_same_sixFree_core_and_3smooth_valley_finiteness :
    ∃ X_Wu M_Wu : ℕ, 1 ≤ X_Wu ∧ 1 ≤ M_Wu ∧
      ∀ {m W : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
        (_hgt : ∀ t : Fin m, 1 < x t),
        let hm := hp.2.2.2.1
        let V := cycleValleys hm a
        ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
          (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
            x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v) ∧
          ((∀ v ∈ V, threeFreeNat (u v) = W) →
            (∀ v ∈ V, x v ≤ X_Wu) ∧ V.card ≤ X_Wu ∧ m ≤ M_Wu) := by
  obtain ⟨X_Wu, hX1, hcap⟩ := rising_same_sixFree_valley_core_wu_cap
  let M_Wu := X_Wu * (Nat.log 2 (X_Wu + 1) + 1)
  refine ⟨X_Wu, M_Wu, hX1, Nat.mul_pos hX1 (Nat.succ_pos _), fun {m W} x a hp hgt => ?_⟩
  let hm := hp.2.2.2.1
  let V := cycleValleys hm a
  rcases exact_valley_two_adic_factorisation_and_peak_coupling x a hp hgt with
    ⟨h, d, u, nextV, hbij, hneV, _, _, hv_all, _, _, ⟨v_max, hvmax_mem, hvmax_le, hm_log⟩⟩
  have hcoup : ∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v := fun v hv => by
    have hs := hv_all v hv
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩
  refine ⟨h, d, u, nextV, hcoup, fun hW => ?_⟩
  rcases hbij.2.2 hvmax_mem with ⟨v₀, hv₀_mem, hv₀_next⟩
  have hle_max : x v₀ ≤ x (nextV v₀) := by rw [hv₀_next]; exact hvmax_le v₀ hv₀_mem
  have hW_step : threeFreeNat (u v₀) = threeFreeNat (u (nextV v₀)) := by
    rw [hW v₀ hv₀_mem, hW (nextV v₀) (hbij.1 hv₀_mem)]
  have hxmax_le : x v_max ≤ X_Wu := by
    rw [← hv₀_next]
    exact hcap x a hp hgt h d u nextV hbij hcoup v₀ hv₀_mem hW_step hle_max
  have hv_le : ∀ v ∈ V, x v ≤ X_Wu := fun v hv => (hvmax_le v hv).trans hxmax_le
  have hcard_le : V.card ≤ X_Wu := by
    have himg : V.image x ⊆ Finset.Icc 1 X_Wu := fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      exact Finset.mem_Icc.mpr ⟨(by have := hgt v; omega : 1 ≤ x v), hv_le v hv⟩
    have hcard_eq : (V.image x).card = V.card :=
      Finset.card_image_of_injOn fun v₁ _ v₂ _ heq => hp.2.2.2.2.1 heq
    calc V.card = (V.image x).card := hcard_eq.symm
      _ ≤ (Finset.Icc 1 X_Wu).card := Finset.card_le_card himg
      _ = X_Wu := by simp [Nat.card_Icc]
  have hm_le : m ≤ M_Wu := by
    have hlt2 : x v_max + 1 < 2 ^ (Nat.log 2 (X_Wu + 1) + 1) :=
      lt_of_le_of_lt (Nat.add_le_add_right hxmax_le 1) (Nat.lt_pow_succ_log_self (by decide) (X_Wu + 1))
    have hlog_le : Real.logb 2 ((x v_max + 1 : ℕ) : ℝ) ≤ (Nat.log 2 (X_Wu + 1) + 1 : ℕ) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2R : ((x v_max + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log 2 (X_Wu + 1) + 1) := by exact_mod_cast hlt2
      have hl := Real.log_lt_log (by positivity) h2R
      rw [Real.log_pow] at hl
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      exact hl.le
    have hmr_le : (m : ℝ) ≤ (V.card : ℝ) * ((Nat.log 2 (X_Wu + 1) + 1 : ℕ) : ℝ) :=
      hm_log.trans (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _))
    have hMWu_le : (V.card : ℝ) * ((Nat.log 2 (X_Wu + 1) + 1 : ℕ) : ℝ) ≤ (M_Wu : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right (Nat.log 2 (X_Wu + 1) + 1) hcard_le
    exact_mod_cast hmr_le.trans hMWu_le
  exact ⟨hv_le, hcard_le, hm_le⟩

/-- **Constant-Cofactor `mod 4` & `ord_2` Rigidity + `Foil F1` / `Foil F2` Contrast (`Track 42C`):**
On any scale-matched primitive Collatz (`c = 1`) cycle whose valleys share a constant odd
cofactor `U ≥ 3`:
1. `U ∣ 2^(d v) - 1`, `2 ≤ d v`, `(U % 4 = 1 → h v % 2 = 0)`, and `(U % 4 = 3 → h v % 2 = 1)` at EVERY valley;
2. Contrasted with `Foil F1` (`3x - 1`, `[5, 7]`, `r = 1, u₀ = 1`) and `Foil F2` (`3x + 5`,
   `[19, 31, 49]`, `r = 1, 19 + 5 = 2^3 * 3`, `threeFreeNat 3 = 1`). -/
theorem constant_cofactor_mod4_order2_rigidity_and_foil_contrast :
    (∀ {m U : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
      (_hgt : ∀ t : Fin m, 1 < x t), 3 ≤ U →
      let hm := hp.2.2.2.1
      let V := cycleValleys hm a
      ∀ h d u : Fin m → ℕ, ∀ nextV : Fin m → Fin m,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) →
        (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
          x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v) →
        (∀ v ∈ V, u v = U) →
        ∀ v ∈ V, U ∣ 2 ^ d v - 1 ∧ 2 ≤ d v ∧
          (U % 4 = 1 → h v % 2 = 0) ∧ (U % 4 = 3 → h v % 2 = 1)) ∧
    ((∃ x a : Fin 2 → ℕ, x = ![5, 7] ∧ a = ![1, 2] ∧
        (∀ t : Fin 2, 1 < x t ∧ x t % 2 = 1 ∧ 1 ≤ a t ∧
          2 ^ (a t) * x ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ = 3 * x t - 1) ∧
        x 0 - 1 = 2 ^ 2 * 1) ∧
     (IsPrimitiveAffineSyracuseCycle 5 3 ![19, 31, 49] ![1, 1, 3] ∧
       (cycleValleys (by decide : 1 ≤ 3) ![1, 1, 3]).card = 1 ∧
       (![19, 31, 49] : Fin 3 → ℕ) 0 + 5 = 2 ^ 3 * 3 ∧
       threeFreeNat 3 = 1)) := by
  refine ⟨?_, ⟨collatz_all_r_pure_mersenne_valley_extinction_and_f1_contrast.2,
    ⟨collatz_one_circuit_effective_finiteness_and_f2_contrast.2.1,
     collatz_one_circuit_effective_finiteness_and_f2_contrast.2.2.2, by decide,
     by
       have htf3 := threeFreeNat_spec (u := 3) (by decide)
       have hdiv : threeFreeNat 3 ≤ 3 :=
         Nat.le_of_dvd (by decide) ⟨3 ^ padicValNat 3 3, by linarith only [htf3.1, mul_comm (3 ^ padicValNat 3 3) (threeFreeNat 3)]⟩
       have hne2 : threeFreeNat 3 ≠ 2 := fun h2 => by
         have hmul := htf3.1
         rw [h2] at hmul
         omega
       omega⟩⟩⟩
  intro m U x a hp _hgt hU3 hm V h d u nextV hbij hcoup hU v hv
  have hsv := hcoup v hv
  have hsn := hcoup (nextV v) (hbij.1 hv)
  have hvv := vcc_valley_to_valley_nat hsn.2.2.2.2.1 hsv.2.2.2.2.2
  rw [hU v hv, hU (nextV v) (hbij.1 hv)] at hvv
  simp only [one_mul] at hvv
  have h3_lt : 3 ^ h v < 2 ^ (d v + h (nextV v)) := by
    have h2d1 : 1 ≤ 2 ^ d v - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega : d v ≠ 0) (by decide))
    nlinarith only [hvv, h2d1, hU3]
  have hdvd : U ∣ 2 ^ d v - 1 := ⟨2 ^ (d v + h (nextV v)) - 3 ^ h v, by
    rw [Nat.mul_sub_left_distrib, mul_comm U (2 ^ (d v + h (nextV v))), hvv, mul_comm U (3 ^ h v),
      Nat.add_sub_cancel_left]⟩
  have hd2 : 2 ≤ d v := by
    by_contra hlt2
    have hd1 : d v = 1 := by have := hsv.2.1; omega
    rw [hd1] at hdvd
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have h2d_mod4 : 2 ^ d v % 4 = 0 := by
    have : 2 ^ d v = 4 * 2 ^ (d v - 2) := by
      rw [show d v = 2 + (d v - 2) by omega, pow_add]; norm_num
    omega
  have h2A_mod4 : 2 ^ (d v + h (nextV v)) % 4 = 0 := by
    rw [pow_add, Nat.mul_mod, h2d_mod4]; norm_num
  have h3pow_mod4 : ∀ k : ℕ, (k % 2 = 0 → 3 ^ k % 4 = 1) ∧ (k % 2 = 1 → 3 ^ k % 4 = 3) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        constructor <;> intro hk <;> rw [pow_succ, Nat.mul_mod]
        · have := ih.2 (by omega); omega
        · have := ih.1 (by omega); omega
  have hcong : (3 ^ h v * U + (2 ^ d v - 1)) % 4 = 0 := by
    rw [← hvv, Nat.mul_mod, h2A_mod4]; norm_num
  have h2d1_pos : 1 ≤ 2 ^ d v := Nat.one_le_pow _ 2 (by decide)
  have h2d1_mod4 : (2 ^ d v - 1) % 4 = 3 := by omega
  have hU_mul_mod4 : (3 ^ h v * U) % 4 = 1 := by omega
  constructor
  · exact hdvd
  · constructor
    · exact hd2
    · constructor
      · intro hU1
        by_contra hodd
        have h3_3 := (h3pow_mod4 (h v)).2 (by omega)
        rw [Nat.mul_mod, h3_3, hU1] at hU_mul_mod4
        omega
      · intro hU3m
        by_contra hev
        have h3_1 := (h3pow_mod4 (h v)).1 (by omega)
        rw [Nat.mul_mod, h3_1, hU3m] at hU_mul_mod4
        omega

end CollatzAnalytic.ValleyCoreCouplingAndAllRSixFreeFinitenessCore

-- APAF Bioinformatics | ValleyCoreCouplingAndAllRSixFreeFinitenessCore.lean | Approved | 2026-12-13
