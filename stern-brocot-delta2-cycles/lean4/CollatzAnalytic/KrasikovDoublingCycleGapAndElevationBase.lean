/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoobOdometerIsometryAndMartingaleOrthogonalityBase

/-!
# Ultrametric Bilinear Cutoff Bound & Doubling-Cycle Gap Floor (`#668` Base 2)

Base module 2 for Wall 3 Milestone `#668` (`KrasikovNegativeMomentElevationAndBootstrapCore`),
proving unconditionally across all odd primes `p ≥ 3`, `α > 0`, `B ≥ 1` (zero `sorry`,
zero `native_decide`, zero `maxHeartbeats`, `collatz_conjecture_closed = false`):
1. **Theorem 2d (`ultrametric_bilinear_cutoff_bound`):**
   Non-compounding finite-cutoff bilinear elevation bound under any filtration-preserving bijection.
2. **Theorem 3 (`klCycleSum_step_eq_two_pow_mul2`,
   `normalizedSyracuseDensity_ge_two_pow_mul2PowP`,
   `doubling_cycle_sublinear_gap_implies_fekete_floor_one`):**
   Exact doubling-cycle shift identity, pointwise gap lower bound, and sublinear-gap-to-`Q1`
   equivalence.
-/

namespace CollatzAnalytic.KrasikovDoublingCycleGapAndElevationBase

noncomputable section

open scoped BigOperators Classical
open Filter Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovDoobGeometricKernelBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovDoobOdometerIsometryAndMartingaleOrthogonalityBase

/-! ## 1. Theorem 2d: Non-Compounding Finite-Cutoff Bilinear Elevation Bound -/

private lemma condExpClassModP_prod_step {p B c m : ℕ}
    (hp : p.Prime) (hm1 : 1 ≤ m) (hmB : m + 1 ≤ B) (f g : ℕ → ℝ) :
    meanClassModP p B c (fun u => condExpClassModP p B c (m + 1) f u * condExpClassModP p B c (m + 1) g u) =
      meanClassModP p B c (fun u => condExpClassModP p B c m f u * condExpClassModP p B c m g u) +
        meanClassModP p B c (fun u => martDiffClassModP p B c (m + 1) f u * martDiffClassModP p B c (m + 1) g u) := by
  have ho : ∀ a b : ℕ → ℝ,
      ∑ u ∈ classModP p B c, condExpClassModP p B c m a u * martDiffClassModP p B c (m + 1) b u = 0 :=
    fun a b => by
      rw [condExpClassModP_self_adjoint]
      exact Finset.sum_eq_zero fun u hu => by
        rw [condExpClassModP_martDiff_eq_zero hp hm1 hmB b hu, mul_zero]
  unfold meanClassModP
  rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
  have hexp : ∑ u ∈ classModP p B c,
      condExpClassModP p B c (m + 1) f u * condExpClassModP p B c (m + 1) g u =
      ∑ u ∈ classModP p B c,
        (condExpClassModP p B c m f u * condExpClassModP p B c m g u +
          martDiffClassModP p B c (m + 1) f u * martDiffClassModP p B c (m + 1) g u) +
      ∑ u ∈ classModP p B c, condExpClassModP p B c m f u * martDiffClassModP p B c (m + 1) g u +
      ∑ u ∈ classModP p B c, condExpClassModP p B c m g u * martDiffClassModP p B c (m + 1) f u := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold martDiffClassModP; rw [show m + 1 - 1 = m by omega]; ring
  rw [hexp, ho f g, ho g f, add_zero, add_zero]

private lemma condExpClassModP_prod_telescope {p B c k₀ : ℕ}
    (hp : p.Prime) (hk₀1 : 1 ≤ k₀) (hk₀B : k₀ ≤ B) (f g : ℕ → ℝ) :
    meanClassModP p B c (fun u => f u * g u) =
      meanClassModP p B c (fun u => condExpClassModP p B c k₀ f u * condExpClassModP p B c k₀ g u) +
        ∑ k ∈ Finset.Icc (k₀ + 1) B,
          meanClassModP p B c (fun u => martDiffClassModP p B c k f u * martDiffClassModP p B c k g u) := by
  have hgen : ∀ m : ℕ, k₀ ≤ m → m ≤ B →
      meanClassModP p B c (fun u => condExpClassModP p B c m f u * condExpClassModP p B c m g u) =
        meanClassModP p B c (fun u => condExpClassModP p B c k₀ f u * condExpClassModP p B c k₀ g u) +
          ∑ k ∈ Finset.Icc (k₀ + 1) m,
            meanClassModP p B c (fun u => martDiffClassModP p B c k f u * martDiffClassModP p B c k g u) := by
    intro m hkm hmB
    induction m with
    | zero => omega
    | succ m ih =>
        by_cases hmeq : k₀ = m + 1
        · subst hmeq; simp
        · have hI : Finset.Icc (k₀ + 1) (m + 1) = insert (m + 1) (Finset.Icc (k₀ + 1) m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp),
              condExpClassModP_prod_step hp (by omega) hmB f g, ih (by omega) (by omega)]
          ring
  have hB_eq : meanClassModP p B c (fun u => f u * g u) =
      meanClassModP p B c (fun u => condExpClassModP p B c B f u * condExpClassModP p B c B g u) := by
    unfold meanClassModP; congr 1
    exact Finset.sum_congr rfl fun u hu => by
      dsimp only
      rw [condExpClassModP_self_id f hu, condExpClassModP_self_id g hu]
  rw [hB_eq]; exact hgen B hk₀B le_rfl

private lemma martDiff_sum_sq_le_mean_sq {p B c k₀ : ℕ}
    (hp : p.Prime) (hk₀1 : 1 ≤ k₀) (hk₀B : k₀ ≤ B) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc (k₀ + 1) B,
      meanClassModP p B c (fun u => martDiffClassModP p B c k f u ^ 2) ≤
      meanClassModP p B c (fun u => f u ^ 2) := by
  have ht := condExpClassModP_prod_telescope hp hk₀1 hk₀B f f (c := c)
  have hnn : 0 ≤ meanClassModP p B c (fun u => condExpClassModP p B c k₀ f u ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h1 : ∀ u, f u * f u = f u ^ 2 := fun _ => (sq _).symm
  have h2 : ∀ u, condExpClassModP p B c k₀ f u * condExpClassModP p B c k₀ f u =
      condExpClassModP p B c k₀ f u ^ 2 := fun _ => (sq _).symm
  have h3 : ∀ k u, martDiffClassModP p B c k f u * martDiffClassModP p B c k f u =
      martDiffClassModP p B c k f u ^ 2 := fun _ _ => (sq _).symm
  simp_rw [h1, h2, h3] at ht
  linarith

/-- **Theorem 2d (`ultrametric_bilinear_cutoff_bound`):**
Non-compounding finite-cutoff bilinear elevation bound under any filtration-preserving bijection. -/
theorem ultrametric_bilinear_cutoff_bound {p B c₁ c₂ k₀ : ℕ} {ψ : ℕ → ℕ} {ρ_tail : ℝ}
    (hp : p.Prime) (hk₀1 : 1 ≤ k₀) (hk₀B : k₀ ≤ B)
    (hψ : IsFiltrationPreservingBij p B c₁ c₂ ψ)
    (F G : ℕ → ℝ) (hF : ∀ u ∈ classModP p B c₁, 0 ≤ F u) (hG : ∀ v ∈ classModP p B c₂, 0 ≤ G v)
    (hρ_nn : 0 ≤ ρ_tail)
    (htail : ∀ k ∈ Finset.Icc (k₀ + 1) B,
      meanClassModP p B c₁ (fun u =>
        martDiffClassModP p B c₁ k F u * martDiffClassModP p B c₁ k (fun x => G (ψ x)) u) ≤
      ρ_tail * Real.sqrt (
        meanClassModP p B c₁ (fun u => martDiffClassModP p B c₁ k F u ^ 2) *
        meanClassModP p B c₁ (fun u => martDiffClassModP p B c₁ k (fun x => G (ψ x)) u ^ 2))) :
    meanClassModP p B c₁ (fun u => F u * G (ψ u)) ≤
      (p : ℝ) ^ (k₀ - 1) * meanClassModP p B c₁ F * meanClassModP p B c₂ G +
      ρ_tail * Real.sqrt (meanClassModP p B c₁ (fun u => F u ^ 2) *
        meanClassModP p B c₂ (fun v => G v ^ 2)) := by
  set Gψ : ℕ → ℝ := fun x => G (ψ x)
  have hmean_bij : ∀ φ : ℝ → ℝ,
      meanClassModP p B c₁ (fun u => φ (Gψ u)) = meanClassModP p B c₂ (fun v => φ (G v)) := fun φ => by
    unfold meanClassModP
    have hcard : (classModP p B c₁).card = (classModP p B c₂).card :=
      Finset.card_bij (fun v _ => ψ v) (fun v hv => hψ.1.1 hv)
        (fun v₁ h₁ v₂ h₂ he => hψ.1.2.1 h₁ h₂ he)
        (fun y hy => by rcases hψ.1.2.2 hy with ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩)
    rw [hcard]; congr 1
    exact Finset.sum_bij (fun v _ => ψ v) (fun v hv => hψ.1.1 hv)
      (fun v₁ h₁ v₂ h₂ he => hψ.1.2.1 h₁ h₂ he)
      (fun y hy => by rcases hψ.1.2.2 hy with ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩)
      (fun _ _ => rfl)
  have hmean_G : meanClassModP p B c₁ Gψ = meanClassModP p B c₂ G := hmean_bij id
  have hmean_G2 : meanClassModP p B c₁ (fun u => Gψ u ^ 2) =
      meanClassModP p B c₂ (fun v => G v ^ 2) := hmean_bij (fun x => x ^ 2)
  have hsplit := condExpClassModP_prod_telescope hp hk₀1 hk₀B F Gψ (c := c₁)
  have hcoarse_le : meanClassModP p B c₁
        (fun u => condExpClassModP p B c₁ k₀ F u * condExpClassModP p B c₁ k₀ Gψ u) ≤
      (p : ℝ) ^ (k₀ - 1) * meanClassModP p B c₁ F * meanClassModP p B c₂ G := by
    rw [← hmean_G]
    have hpt : ∀ u ∈ classModP p B c₁,
        condExpClassModP p B c₁ k₀ F u ≤ (p : ℝ) ^ (k₀ - 1) * meanClassModP p B c₁ F := fun u hu => by
      have hcard_c : (classModP p B c₁).card = p ^ (B - 1) := by
        have hf := card_fiber_classModP hp le_rfl (by omega) hu
        have hall : (classModP p B c₁).filter (fun v => v % p ^ 1 = u % p ^ 1) = classModP p B c₁ :=
          Finset.filter_true_of_mem fun v hv => by
            rw [pow_one, (Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hu).2]
        rwa [hall] at hf
      unfold condExpClassModP meanClassModP; rw [hcard_c]
      have hsum_le : ∑ v ∈ classModP p B c₁, (if v % p ^ k₀ = u % p ^ k₀ then F v else 0) ≤
          ∑ v ∈ classModP p B c₁, F v :=
        Finset.sum_le_sum fun v hv => by split_ifs <;> [exact le_rfl; exact hF v hv]
      have hpow_eq : ((p ^ (B - 1) : ℕ) : ℝ) = (p : ℝ) ^ (k₀ - 1) * ((p ^ (B - k₀) : ℕ) : ℝ) := by
        push_cast; rw [← pow_add]; congr 1; omega
      have hpos : (0 : ℝ) < ((p ^ (B - k₀) : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos (B - k₀)
      have hpk_pos : (0 : ℝ) < (p : ℝ) ^ (k₀ - 1) := pow_pos (by exact_mod_cast hp.pos) _
      calc (1 / ((p ^ (B - k₀) : ℕ) : ℝ)) * ∑ v ∈ classModP p B c₁, (if v % p ^ k₀ = u % p ^ k₀ then F v else 0)
          ≤ (1 / ((p ^ (B - k₀) : ℕ) : ℝ)) * ∑ v ∈ classModP p B c₁, F v :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (p : ℝ) ^ (k₀ - 1) * ((1 / ((p ^ (B - 1) : ℕ) : ℝ)) * ∑ v ∈ classModP p B c₁, F v) := by
            rw [hpow_eq]; field_simp [hpos.ne', hpk_pos.ne']
    have hmean_ce : meanClassModP p B c₁ (condExpClassModP p B c₁ k₀ Gψ) = meanClassModP p B c₁ Gψ := by
      unfold meanClassModP; congr 1
      have h1 := condExpClassModP_self_adjoint (p := p) (B := B) (c := c₁) (k := k₀) Gψ (fun _ => 1)
      have hce1 : ∀ u ∈ classModP p B c₁, condExpClassModP p B c₁ k₀ (fun _ => 1) u = 1 := fun u hu => by
        unfold condExpClassModP; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          card_fiber_classModP hp hk₀1 hk₀B hu]
        have hp_pos : (0 : ℝ) < ((p ^ (B - k₀) : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos (B - k₀)
        field_simp [hp_pos.ne']
      calc ∑ u ∈ classModP p B c₁, condExpClassModP p B c₁ k₀ Gψ u
          = ∑ u ∈ classModP p B c₁, condExpClassModP p B c₁ k₀ Gψ u * 1 := by simp
        _ = ∑ u ∈ classModP p B c₁, Gψ u * condExpClassModP p B c₁ k₀ (fun _ => 1) u := h1
        _ = ∑ u ∈ classModP p B c₁, Gψ u :=
            Finset.sum_congr rfl fun u hu => by rw [hce1 u hu, mul_one]
    have hG_ce_nn : ∀ u ∈ classModP p B c₁, 0 ≤ condExpClassModP p B c₁ k₀ Gψ u := fun u _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun v hv => by
        split_ifs <;> [exact hG (ψ v) (hψ.1.1 hv); exact le_rfl])
    calc meanClassModP p B c₁ (fun u => condExpClassModP p B c₁ k₀ F u * condExpClassModP p B c₁ k₀ Gψ u)
        ≤ meanClassModP p B c₁ (fun u => ((p : ℝ) ^ (k₀ - 1) * meanClassModP p B c₁ F) *
            condExpClassModP p B c₁ k₀ Gψ u) := by
          unfold meanClassModP; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu =>
            mul_le_mul_of_nonneg_right (hpt u hu) (hG_ce_nn u hu)) (by positivity)
      _ = (p : ℝ) ^ (k₀ - 1) * meanClassModP p B c₁ F * meanClassModP p B c₁ Gψ := by
          rw [← hmean_ce]; unfold meanClassModP; rw [← Finset.mul_sum]; ring
  have htail_le : ∑ k ∈ Finset.Icc (k₀ + 1) B,
        meanClassModP p B c₁ (fun u => martDiffClassModP p B c₁ k F u * martDiffClassModP p B c₁ k Gψ u) ≤
      ρ_tail * Real.sqrt (meanClassModP p B c₁ (fun u => F u ^ 2) * meanClassModP p B c₂ (fun v => G v ^ 2)) := by
    rw [← hmean_G2]
    set S := Finset.Icc (k₀ + 1) B
    set a := fun k => meanClassModP p B c₁ (fun u => martDiffClassModP p B c₁ k F u ^ 2)
    set b := fun k => meanClassModP p B c₁ (fun u => martDiffClassModP p B c₁ k Gψ u ^ 2)
    have ha_nn : ∀ k, 0 ≤ a k := fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hb_nn : ∀ k, 0 ≤ b k := fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hcs : ∑ k ∈ S, Real.sqrt (a k * b k) ≤ Real.sqrt ((∑ k ∈ S, a k) * (∑ k ∈ S, b k)) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun k => Real.sqrt (a k)) (fun k => Real.sqrt (b k))
      have hrew : ∑ k ∈ S, Real.sqrt (a k) * Real.sqrt (b k) = ∑ k ∈ S, Real.sqrt (a k * b k) :=
        Finset.sum_congr rfl fun k _ => (Real.sqrt_mul (ha_nn k) (b k)).symm
      rw [hrew] at h1
      simp_rw [fun k => Real.sq_sqrt (ha_nn k), fun k => Real.sq_sqrt (hb_nn k)] at h1
      exact Real.le_sqrt_of_sq_le h1
    have hA_le := martDiff_sum_sq_le_mean_sq hp hk₀1 hk₀B F (c := c₁)
    have hB_le := martDiff_sum_sq_le_mean_sq hp hk₀1 hk₀B Gψ (c := c₁)
    calc ∑ k ∈ S, meanClassModP p B c₁ (fun u => martDiffClassModP p B c₁ k F u * martDiffClassModP p B c₁ k Gψ u)
        ≤ ∑ k ∈ S, ρ_tail * Real.sqrt (a k * b k) := Finset.sum_le_sum htail
      _ = ρ_tail * ∑ k ∈ S, Real.sqrt (a k * b k) := (Finset.mul_sum _ _ _).symm
      _ ≤ ρ_tail * Real.sqrt ((∑ k ∈ S, a k) * (∑ k ∈ S, b k)) := mul_le_mul_of_nonneg_left hcs hρ_nn
      _ ≤ ρ_tail * Real.sqrt (meanClassModP p B c₁ (fun u => F u ^ 2) *
            meanClassModP p B c₁ (fun u => Gψ u ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul hA_le hB_le
            (Finset.sum_nonneg fun k _ => hb_nn k)
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))) hρ_nn
  linarith

/-! ## 2. Theorem 3: Doubling-Cycle Shift Identity & Sublinear Gap Equivalence -/

lemma not_prime_dvd_one {p : ℕ} (hp : p.Prime) : ¬ ((p : ℤ) ∣ 1) := by
  intro hdv
  have h1 : (p : ℕ) ∣ 1 := by exact_mod_cast hdv
  exact absurd (Nat.le_of_dvd (by decide) h1) (by have := hp.two_le; omega)

/-- **Theorem 3a (`klCycleSum_step_eq_two_pow_mul2`):**
Exact doubling-cycle recurrence for `klCycleSum`. -/
theorem klCycleSum_step_eq_two_pow_mul2 {p k : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hα : 0 < α)
    (f : ℕ → ℝ) {r : ℕ} (hr : r ∈ coprimeModP p k) :
    klCycleSum p c k α f r =
      (2 : ℝ) ^ (-α) * klCycleSum p c k α f (mul2PowP p k 1 r) +
        ((p : ℝ) / 2) ^ α * dualCP p c k f r := by
  set D := Nat.totient (p ^ k)
  set q : ℝ := (2 : ℝ) ^ (-α)
  have hD_pos : 1 ≤ D := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hqD_lt1 : q ^ D < 1 := pow_lt_one₀ hq_pos.le
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)) (by omega)
  have hden_ne : 1 - q ^ D ≠ 0 := (sub_pos.mpr hqD_lt1).ne'
  have hshift : ∀ j : ℕ, mul2PowP p k j (mul2PowP p k 1 r) = mul2PowP p k (j + 1) r := fun j => by
    unfold mul2PowP; rw [Nat.mul_mod_mod, pow_succ, pow_zero]; congr 1; ring
  have hD_eq : mul2PowP p k D r = r := mul2PowP_totient hp hp_odd (coprimeModP_mem_iff.mp hr).1
  unfold klCycleSum; dsimp only
  change (1 - (2 : ℝ) ^ (-(D : ℝ) * α))⁻¹ *
      ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-(j : ℝ) * α) * ((p : ℝ) / 2) ^ α *
        dualCP p c k f (mul2PowP p k j r) =
    q * ((1 - (2 : ℝ) ^ (-(D : ℝ) * α))⁻¹ *
      ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-(j : ℝ) * α) * ((p : ℝ) / 2) ^ α *
        dualCP p c k f (mul2PowP p k j (mul2PowP p k 1 r))) +
    ((p : ℝ) / 2) ^ α * dualCP p c k f r
  rw [show (2 : ℝ) ^ (-(D : ℝ) * α) = q ^ D from rpow_neg_nat_mul_eq_pow α D]
  simp_rw [rpow_neg_nat_mul_eq_pow, hshift]
  set g := fun j => ((p : ℝ) / 2) ^ α * dualCP p c k f (mul2PowP p k j r)
  have hS1 : ∑ j ∈ Finset.range D, q ^ j * g j =
      g 0 + q * ∑ j ∈ Finset.range (D - 1), q ^ j * g (j + 1) := by
    conv_lhs => rw [show D = (D - 1) + 1 by omega, Finset.sum_range_succ']
    rw [add_comm, pow_zero, one_mul, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
  have hS2 : ∑ j ∈ Finset.range D, q ^ j * g (j + 1) =
      ∑ j ∈ Finset.range (D - 1), q ^ j * g (j + 1) + q ^ (D - 1) * g 0 := by
    conv_lhs => rw [show D = (D - 1) + 1 by omega, Finset.sum_range_succ]
    congr 1; congr 1
    simp only [g, show D - 1 + 1 = D by omega, hD_eq, mul2PowP_zero (coprimeModP_mem_iff.mp hr).1]
  have h1 : ∑ j ∈ Finset.range D, q ^ j * ((p : ℝ) / 2) ^ α * dualCP p c k f (mul2PowP p k j r) =
      ∑ j ∈ Finset.range D, q ^ j * g j := Finset.sum_congr rfl fun j _ => by dsimp [g]; ring
  have h2 : ∑ j ∈ Finset.range D, q ^ j * ((p : ℝ) / 2) ^ α * dualCP p c k f (mul2PowP p k (j + 1) r) =
      ∑ j ∈ Finset.range D, q ^ j * g (j + 1) := Finset.sum_congr rfl fun j _ => by dsimp [g]; ring
  rw [h1, h2, hS1, hS2]
  have hg0 : g 0 = ((p : ℝ) / 2) ^ α * dualCP p c k f r := by
    simp [g, mul2PowP_zero (coprimeModP_mem_iff.mp hr).1]
  rw [hg0]
  set S := ∑ j ∈ Finset.range (D - 1), q ^ j * g (j + 1)
  set A := ((p : ℝ) / 2) ^ α * dualCP p c k f r
  have hqpow : q * q ^ (D - 1) = q ^ D := by
    conv_rhs => rw [show D = (D - 1) + 1 by omega, pow_succ, mul_comm]
  have hrew_r : q * ((1 - q ^ D)⁻¹ * (S + q ^ (D - 1) * A)) =
      (1 - q ^ D)⁻¹ * (q * S + q ^ D * A) := by
    rw [← mul_assoc, mul_comm q (1 - q ^ D)⁻¹, mul_assoc, mul_add, ← mul_assoc, hqpow]
  rw [hrew_r]; field_simp [hden_ne]; ring

/-- **Theorem 3b (`normalizedSyracuseDensity_ge_two_pow_mul2PowP`):**
Pointwise doubling-cycle decay floor `h_M(r) ≥ 2^{-j α} h_M(2^j r)` for all `j : ℕ`. -/
theorem normalizedSyracuseDensity_ge_two_pow_mul2PowP {p M j r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hr : r ∈ coprimeModP p (1 + M)) :
    (2 : ℝ) ^ (-(j : ℝ) * α) * normalizedSyracuseDensity p c α M (mul2PowP p (1 + M) j r) ≤
      normalizedSyracuseDensity p c α M r := by
  induction j generalizing r with
  | zero =>
      simp [mul2PowP_zero (coprimeModP_mem_iff.mp hr).1]
  | succ j ih =>
      have hstep1 : (2 : ℝ) ^ (-α) * normalizedSyracuseDensity p c α M (mul2PowP p (1 + M) 1 r) ≤
          normalizedSyracuseDensity p c α M r := by
        cases M with
        | zero =>
            simp only [normalizedSyracuseDensity_zero, mul_one]
            exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
        | succ m =>
            have hmod : 1 + (m + 1) = 1 + m + 1 := by omega
            have hr' : r ∈ coprimeModP p (1 + m + 1) := by rwa [← hmod]
            have hlam_pos := kirchhoffLamP_pos hp hα
            have hrec := klCycleSum_step_eq_two_pow_mul2 (c := c) hp hp_odd (by omega) hα
              (normalizedSyracuseDensity p c α m) hr'
            have hcp_nn : 0 ≤ ((p : ℝ) / 2) ^ α *
                dualCP p c (1 + m + 1) (normalizedSyracuseDensity p c α m) r :=
              mul_nonneg (Real.rpow_nonneg (by positivity) _)
                (dualCP_nonneg (fun u hu => normalizedSyracuseDensity_nonneg_on hp hα
                  (by simpa [show 1 + m + 1 - 1 = 1 + m by omega] using hu)) r)
            rw [hmod, normalizedSyracuseDensity_succ, normalizedSyracuseDensity_succ, hrec, add_div,
                mul_div_assoc]
            have hdiv_nn : 0 ≤ ((p : ℝ) / 2) ^ α *
                dualCP p c (1 + m + 1) (normalizedSyracuseDensity p c α m) r / kirchhoffLamP p α :=
              div_nonneg hcp_nn hlam_pos.le
            linarith
      have hr1 : mul2PowP p (1 + M) 1 r ∈ coprimeModP p (1 + M) := mul2PowP_mem hp hp_odd hr
      have hih := ih hr1
      have hshift : mul2PowP p (1 + M) j (mul2PowP p (1 + M) 1 r) = mul2PowP p (1 + M) (j + 1) r := by
        unfold mul2PowP; rw [Nat.mul_mod_mod, pow_succ, pow_zero]; congr 1; ring
      rw [hshift] at hih
      have hpow : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * α) =
          (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-(j : ℝ) * α) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
      rw [hpow, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hih (Real.rpow_nonneg (by norm_num) _)).trans hstep1

/-- **Theorem 3c (`doubling_cycle_sublinear_gap_implies_fekete_floor_one`):**
If for every `τ ∈ (0, 1)` the uniform doubling-cycle hitting gap to `{h_M ≥ τ}` is `o(M)`,
then `feketeKrasikovFloor p α = 1`. -/
theorem doubling_cycle_sublinear_gap_implies_fekete_floor_one {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hgap : ∀ τ : ℝ, 0 < τ → τ < 1 →
      ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M ≥ M₀, ∃ G : ℕ,
        (G : ℝ) ≤ ε * (M : ℝ) ∧
        ∀ r ∈ coprimeModP p (1 + M), ∃ j ≤ G,
          τ ≤ normalizedSyracuseDensity p 1 α M (mul2PowP p (1 + M) j r)) :
    feketeKrasikovFloor p α = 1 := by
  have hc1 := not_prime_dvd_one hp
  have hsup_bdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd hc1 hα) (by positivity)
  have hle1 : feketeKrasikovFloor p α ≤ 1 := by
    unfold feketeKrasikovFloor
    exact ciSup_le fun M => Real.rpow_le_one
      (minSyracuseDensity_nonneg hp hα) (minSyracuseDensity_le_one hp hp_odd hc1 hα) (by positivity)
  have hge1 : 1 ≤ feketeKrasikovFloor p α := by
    refine le_of_forall_pos_lt_add fun δ₀ hδ₀ => ?_
    set δ := min δ₀ (1 / 2)
    have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
    have hδ_le : δ ≤ δ₀ := min_le_left _ _
    have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
    have htgt_lt : 1 - δ < 1 := by linarith
    have htgt_pos : 0 < 1 - δ := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hneg_pos : 0 < -Real.log (1 - δ) := by linarith [Real.log_neg htgt_pos htgt_lt]
    set ε := -Real.log (1 - δ) / (2 * α * Real.log 2)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨M₀, hM₀, hG⟩ := hgap (1 / 2) (by norm_num) (by norm_num) ε hε_pos
    set M := max M₀ (Nat.ceil (2 * Real.log 2 / (-Real.log (1 - δ))) + 1)
    have hM_ge : M ≥ M₀ := le_max_left _ _
    have hM_pos : 1 ≤ M := le_trans hM₀ hM_ge
    obtain ⟨G, hG_le, hhit⟩ := hG M hM_ge
    have hmin_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(G : ℝ) * α) ≤ minSyracuseDensity p 1 α M := by
      rw [minSyracuseDensity_eq_inf' hp]
      refine Finset.le_inf' _ _ fun r hr => ?_
      obtain ⟨j, hjG, hj_ge⟩ := hhit r hr
      have hdec := normalizedSyracuseDensity_ge_two_pow_mul2PowP (c := 1) hp hp_odd hα hr (j := j)
      have hpow_le : (2 : ℝ) ^ (-(G : ℝ) * α) ≤ (2 : ℝ) ^ (-(j : ℝ) * α) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (j : ℝ) ≤ (G : ℝ) := by exact_mod_cast hjG
          nlinarith)
      calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-(G : ℝ) * α)
          ≤ (2 : ℝ) ^ (-(j : ℝ) * α) * (1 / 2 : ℝ) := by linarith
        _ ≤ (2 : ℝ) ^ (-(j : ℝ) * α) * normalizedSyracuseDensity p 1 α M (mul2PowP p (1 + M) j r) :=
            mul_le_mul_of_nonneg_left hj_ge (Real.rpow_nonneg (by norm_num) _)
        _ ≤ normalizedSyracuseDensity p 1 α M r := hdec
    have hroot_gt : 1 - δ < ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(G : ℝ) * α)) ^ ((1 : ℝ) / (M : ℝ)) := by
      refine (Real.log_lt_log_iff htgt_pos (Real.rpow_pos_of_pos (by positivity) _)).mp ?_
      rw [Real.log_rpow (by positivity),
          Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
          show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_rpow (by norm_num)]
      have hM_gt : 2 * Real.log 2 / (-Real.log (1 - δ)) < (M : ℝ) := by
        have h1 : Nat.ceil (2 * Real.log 2 / (-Real.log (1 - δ))) < M := by
          have := le_max_right M₀ (Nat.ceil (2 * Real.log 2 / (-Real.log (1 - δ))) + 1); omega
        exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
      have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have ht1 : Real.log 2 / (M : ℝ) < -Real.log (1 - δ) / 2 := by
        have := (div_lt_iff₀ hneg_pos).mp hM_gt
        rw [div_lt_div_iff₀ hM_rpos (by norm_num)]; linarith
      have ht2 : (G : ℝ) * α * Real.log 2 / (M : ℝ) ≤ -Real.log (1 - δ) / 2 := by
        have : (G : ℝ) * α * Real.log 2 ≤ ε * (M : ℝ) * α * Real.log 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG_le hα.le) hlog2_pos.le
        have heps_eq : ε * α * Real.log 2 = -Real.log (1 - δ) / 2 := by
          dsimp [ε]; field_simp [hα.ne', hlog2_pos.ne']
        rw [div_le_iff₀ hM_rpos]; nlinarith
      have hcomb : (1 : ℝ) / (M : ℝ) * (-Real.log 2 + -(G : ℝ) * α * Real.log 2) =
          -(Real.log 2 / (M : ℝ) + (G : ℝ) * α * Real.log 2 / (M : ℝ)) := by ring
      rw [hcomb]; linarith
    have hroot_le : ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(G : ℝ) * α)) ^ ((1 : ℝ) / (M : ℝ)) ≤
        feketeKrasikovFloor p α :=
      (Real.rpow_le_rpow (by positivity) hmin_ge (by positivity)).trans
        (le_ciSup hsup_bdd ⟨M, hM_pos⟩)
    linarith
  exact le_antisymm hle1 hge1

end

end CollatzAnalytic.KrasikovDoublingCycleGapAndElevationBase

-- APAF Bioinformatics | KrasikovDoublingCycleGapAndElevationBase.lean | Approved | 2026-12-25
