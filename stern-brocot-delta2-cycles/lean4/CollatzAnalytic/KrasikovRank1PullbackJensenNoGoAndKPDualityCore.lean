/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import CollatzAnalytic.KrasikovRank1OdometerPullbackBase
import CollatzAnalytic.KrasikovKahanePeyriereFreezingBase

/-!
# Rank-1 Pullback, Pure-Jensen No-Go, Kahane-Peyrière Duality & Frozen Separator (`#670` Core)

Principal Wall 3 Milestone `#670` module (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hubs;
`collatz_conjecture_closed = false`):

1. **`W3-C1` (Density factorisation & moment pushforward):**
   `normalizedSyracuseDensity_eq_rank1` (`h_M(2^{-r₀} b^u mod p^{M+1}) = c_{r₀}(p, α) F_M(u)` with
   base `F₁ = (I - q_odo S)⁻¹ 1_{p ∤ v}` and autonomous transfer `F_{M+1} = L_{p, α} F_M`) and
   `negMomentSyracuse_eq_rank1` (`M_M(q) = κ_q(p, α) E[F_M^{-q}]`).
2. **`W3-C2a` (`W3-A1` pure-Jensen no-go):**
   Exact row-sum identity `klIterKernel_row_sum_eq`, exact Haar-averaged pullback weight identity
   `pure_jensen_weight_mean_eq_negMoment` (`E_w[W_r^{(q)}(w)] = M_r(q)`), and strict lower bound
   `negMomentSyracuse_gt_one` (`1 < M_r(q)`).
3. **`W3-B1` (Kahane-Peyrière convexity, duality & exact roots):**
   `kpFreeEnergy_at_one = 0`, `hasDerivAt_kpFreeEnergy_at_one`, `strictConvexOn_kpFreeEnergy`,
   `kpFreeEnergy_duality`, `kpFreeEnergy_three_one_two`, `kpFreeEnergy_three_two_half`, and
   `kpFreeEnergy_five_one_eq_zero_iff`.
4. **`W3-A3` (Unconditional frozen phase separator):**
   `tauLinear_additive_gap` and `tauLinear_scaling_gap`.
5. **Principal Declaration `#670`:**
   `krasikov_rank1_odometer_pullback_jensen_nogo_and_kp_duality`.
-/

namespace CollatzAnalytic.KrasikovRank1PullbackJensenNoGoAndKPDualityCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovKahanePeyriereFreezingBase
open CollatzAnalytic.KrasikovNegativeMomentElevationAndBootstrapCore
open CollatzAnalytic.KrasikovRank1OdometerPullbackBase

/-! ## 1. `W3-C1`: Global Rank-1 Density Factorisation & Moment Pushforward -/

private lemma two_mul_halfCMod_modEq_loc {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (2 : ℤ) * (halfCMod p c m : ℤ) ≡ c [ZMOD ((p ^ m : ℕ) : ℤ)] := by
  have h2m : (2 : ℤ) * (((p ^ m + 1) / 2 : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := m)
  have hpos : (0 : ℤ) < ((p ^ m : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos m
  have h1 : (halfCMod p c m : ℤ) ≡ c * (((p ^ m + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ m : ℕ) : ℤ)] := by
    unfold halfCMod; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]; exact Int.mod_modEq _ _
  have h2 := h1.mul_left 2
  rw [show (2 : ℤ) * (c * (((p ^ m + 1) / 2 : ℕ) : ℤ)) = c * ((p ^ m : ℕ) : ℤ) + c by
    linear_combination c * h2m] at h2
  exact h2.trans (Int.modEq_iff_dvd.mpr ⟨-c, by ring⟩)

private lemma halfCMod_lt_pow {p m : ℕ} (hp : p.Prime) : halfCMod p 1 m < p ^ m := by
  unfold halfCMod
  have hpos : (0 : ℤ) < ((p ^ m : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos m
  exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]; exact Int.emod_lt_of_pos _ hpos)

private lemma klCycleSum_div_const (p : ℕ) (c : ℤ) (k : ℕ) (α s : ℝ) (f : ℕ → ℝ) (r : ℕ) :
    klCycleSum p c k α (fun u => f u / s) r = klCycleSum p c k α f r / s := by
  unfold klCycleSum dualCP
  have hpull : ∀ t, ∑ r' ∈ coprimeModP p (k - 1), (if oddChildModP p c k r' = t then f r' / s else 0) =
      (∑ r' ∈ coprimeModP p (k - 1), if oddChildModP p c k r' = t then f r' else 0) / s := fun t => by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  simp_rw [hpull, mul_div_assoc', ← Finset.sum_div, mul_div_assoc]

/-- **Theorem (`normalizedSyracuseDensity_eq_rank1`, `W3-C1`):**
Global rank-1 factorisation `h_M(2^{-r₀} b^u mod p^{M+1}) = c_{r₀}(p, α) * F_M(u)` with exact
base `F₁ = (I - q_odo S)⁻¹ 1_{p ∤ v}` and autonomous scalar transfer `F_{M+1} = L_{p, α} F_M`. -/
theorem normalizedSyracuseDensity_eq_rank1 {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hα : 0 < α) :
    ∀ M : ℕ, 1 ≤ M → ∀ r₀ ∈ Finset.Icc 1 (p - 1), ∀ u < p ^ M,
      normalizedSyracuseDensity p 1 α M (rank1Coord p M r₀ u) =
        rank1Weight p α r₀ * odoF p α M u := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => hp.not_dvd_one (Int.natCast_dvd.mp h)
  have hq_nn : 0 ≤ (2 : ℝ) ^ (-((p - 1 : ℕ) : ℝ) * α) := Real.rpow_nonneg (by norm_num) _
  have hq_lt1 : (2 : ℝ) ^ (-((p - 1 : ℕ) : ℝ) * α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
      have : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
      nlinarith)
  have hlam_ratio : ((p : ℝ) / 2) ^ α / kirchhoffLamP p α = rank1Weight p α 1 := by
    unfold kirchhoffLamP rank1Weight
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hden : (2 : ℝ) ^ α - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα)).ne'
    rw [Real.div_rpow hp_pos.le (by norm_num),
        show (p : ℝ) ^ α = (p : ℝ) * (p : ℝ) ^ (α - 1) by
          conv_lhs => rw [show α = 1 + (α - 1) by ring]
          rw [Real.rpow_add hp_pos, Real.rpow_one],
        Nat.cast_one, neg_one_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [hden, (Real.rpow_pos_of_pos hp_pos (α - 1)).ne',
                (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α).ne']
  have hw1_pos : 0 < rank1Weight p α 1 := by
    unfold rank1Weight
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have h2 : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα)
    exact mul_pos (mul_pos hp_pos h2) (Real.rpow_pos_of_pos (by norm_num) _)
  have hoff : ∀ M r₀ u (f : ℕ → ℝ), 1 ≤ M → 2 ≤ r₀ → r₀ ≤ p - 1 →
      dualCP p 1 (M + 1) f (rank1Coord p M r₀ u) = 0 := by
    intro M r₀ u f hM hr₀ hr_le
    refine dualCP_eq_zero_of_not_mem_shell hp hp_odd hc1 hM fun hmem => ?_
    have h2 := two_mul_halfCMod_modEq_loc (p := p) (m := 1) (c := 1) hp hp_odd
    rw [pow_one, ← (Finset.mem_filter.mp hmem).2.1] at h2
    have h2r_n : (2 * rank1Coord p M r₀ u) % p = 1 := by
      have hm := Int.natCast_modEq_iff.mp h2
      change (2 * (rank1Coord p M r₀ u % p)) % p = 1 % p at hm
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mod_eq_of_lt hp.one_lt] at hm
      exact hm
    have hpow : (2 ^ (r₀ - 1)) % p = 1 := by
      have hl : (2 ^ (r₀ - 1) * (2 * rank1Coord p M r₀ u)) % p = 1 := by
        unfold rank1Coord
        rw [Nat.mul_mod (2 ^ (r₀ - 1)), Nat.mul_mod 2,
            Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : M + 1 ≠ 0)),
            ← Nat.mul_mod 2, ← Nat.mul_mod (2 ^ (r₀ - 1))]
        have heq : 2 ^ (r₀ - 1) * (2 * (2 ^ ((p - 1) * p ^ M - r₀) * (odoBase p) ^ u)) =
            2 ^ ((p - 1) * p ^ M) * (odoBase p) ^ u := by
          have hexp : r₀ - 1 + 1 + ((p - 1) * p ^ M - r₀) = (p - 1) * p ^ M := by
            have := Nat.le_mul_of_pos_right (p - 1) (pow_pos hp.pos M); omega
          calc 2 ^ (r₀ - 1) * (2 * (2 ^ ((p - 1) * p ^ M - r₀) * (odoBase p) ^ u))
              = (2 ^ (r₀ - 1) * 2 ^ 1 * 2 ^ ((p - 1) * p ^ M - r₀)) * (odoBase p) ^ u := by ring
            _ = 2 ^ (r₀ - 1 + 1 + ((p - 1) * p ^ M - r₀)) * (odoBase p) ^ u := by rw [← pow_add, ← pow_add]
            _ = _ := by rw [hexp]
        rw [heq, Nat.mul_mod,
            show 2 ^ ((p - 1) * p ^ M) % p = 1 by
              rw [← Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : M + 1 ≠ 0)),
                  two_pow_totient_mod hp hp_odd, Nat.mod_eq_of_lt hp.one_lt],
            one_mul, Nat.pow_mod, odoBase_mod_p_eq_one hp hp_odd, one_pow, Nat.mod_mod, Nat.mod_eq_of_lt hp.one_lt]
      calc (2 ^ (r₀ - 1)) % p
          = (2 ^ (r₀ - 1) * 1) % p := by rw [mul_one]
        _ = (2 ^ (r₀ - 1) % p * ((2 * rank1Coord p M r₀ u) % p)) % p := by
              rw [Nat.mul_mod, Nat.mod_eq_of_lt hp.one_lt, ← h2r_n]
        _ = (2 ^ (r₀ - 1) * (2 * rank1Coord p M r₀ u)) % p := (Nat.mul_mod _ _ _).symm
        _ = 1 := hl
    have hord_p : orderOf (2 : ZMod p) = p - 1 := by
      have h := orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2 1 le_rfl
      rwa [pow_one, Nat.totient_prime hp] at h
    have hd : p - 1 ∣ r₀ - 1 := hord_p ▸ orderOf_dvd_of_pow_eq_one (by
      have hc : ((2 ^ (r₀ - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [← ZMod.natCast_mod, hpow]
      simpa [Nat.cast_pow, Nat.cast_one] using hc)
    have := Nat.le_of_dvd (by omega) hd; omega
  have hstep_gen : ∀ M : ℕ, 1 ≤ M → ∀ src : ℕ → ℝ,
      (∀ u < p ^ M, dualCP p 1 (M + 1) (normalizedSyracuseDensity p 1 α (M - 1)) (rank1Coord p M 1 u) = src u) →
      ∀ r₀ ∈ Finset.Icc 1 (p - 1), ∀ u < p ^ M,
        normalizedSyracuseDensity p 1 α M (rank1Coord p M r₀ u) =
          rank1Weight p α r₀ * cyclicResolvent (p ^ M) ((2 : ℝ) ^ (-((p - 1 : ℕ) : ℝ) * α)) src u := by
    intro M hM src hsrc
    have hrec : ∀ r₀ ∈ Finset.Icc 1 (p - 1), ∀ u < p ^ M,
        normalizedSyracuseDensity p 1 α M (rank1Coord p M r₀ u) =
          (2 : ℝ) ^ (-α) * normalizedSyracuseDensity p 1 α M (mul2ModP p (M + 1) (rank1Coord p M r₀ u)) +
            rank1Weight p α 1 * dualCP p 1 (M + 1) (normalizedSyracuseDensity p 1 α (M - 1)) (rank1Coord p M r₀ u) := by
      intro r₀ _ u _
      have hsucc : ∀ x, normalizedSyracuseDensity p 1 α M x =
          klCycleSum p 1 (M + 1) α (normalizedSyracuseDensity p 1 α (M - 1)) x / kirchhoffLamP p α := fun x => by
        obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
        unfold normalizedSyracuseDensity
        have hk2 : 1 + k + 1 = k + 2 := by omega
        change klCycleSum p 1 (1 + k + 1) α (klLiftIter p 1 α 1 (fun _ => 1) k) x / kirchhoffLamP p α ^ (k + 1) =
          klCycleSum p 1 (k + 2) α (fun r => klLiftIter p 1 α 1 (fun _ => 1) k r / kirchhoffLamP p α ^ k) x /
            kirchhoffLamP p α
        rw [hk2, klCycleSum_div_const, div_div, pow_succ]
      rw [hsucc (rank1Coord p M r₀ u), klCycleSum_exact_recurrence hp hp_odd hα _ (rank1Coord_mem hp hp_odd),
          add_div, mul_div_assoc, ← hsucc (mul2ModP p (M + 1) (rank1Coord p M r₀ u)),
          mul_div_right_comm, hlam_ratio]
    have hdown : ∀ k : ℕ, k + 1 ≤ p - 1 → ∀ u < p ^ M,
        normalizedSyracuseDensity p 1 α M (rank1Coord p M (k + 1) u) =
          (2 : ℝ) ^ (-((k : ℕ) : ℝ) * α) * normalizedSyracuseDensity p 1 α M (rank1Coord p M 1 u) := by
      intro k; induction k with
      | zero => intro _ _ _; simp
      | succ k ih =>
          intro hk u hu
          have h1 := hrec (k + 2) (Finset.mem_Icc.mpr ⟨by omega, hk⟩) u hu
          have hm2 : mul2ModP p (M + 1) (rank1Coord p M (k + 2) u) = rank1Coord p M (k + 1) u := by
            unfold mul2ModP rank1Coord; rw [Nat.mul_mod_mod, ← mul_assoc, ← pow_succ']; congr 2
            have hle : k + 2 ≤ (p - 1) * p ^ M := hk.trans (Nat.le_mul_of_pos_right (p - 1) (pow_pos hp.pos M))
            congr 1; omega
          rw [hm2, hoff M (k + 2) u _ hM (by omega) hk, mul_zero, add_zero, ih (by omega) u hu] at h1
          rw [h1, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; push_cast; ring
    have hf_eq := cyclicResolvent_unique (pow_pos hp.pos M) hq_nn hq_lt1
      (f := fun u => normalizedSyracuseDensity p 1 α M (rank1Coord p M 1 u) / rank1Weight p α 1)
      (fun u hu => by
        have h1 := hrec 1 (Finset.mem_Icc.mpr ⟨le_rfl, by have := hp.two_le; omega⟩) u hu
        rw [mul2ModP_rank1Coord_one hp hp_odd, hsrc u hu] at h1
        have hd := hdown (p - 2) (by have := hp.two_le; omega) ((u + 1) % p ^ M) (Nat.mod_lt _ (pow_pos hp.pos M))
        rw [show p - 2 + 1 = p - 1 by have := hp.two_le; omega] at hd
        rw [hd, ← mul_assoc, show (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-((p - 2 : ℕ) : ℝ) * α) =
            (2 : ℝ) ^ (-((p - 1 : ℕ) : ℝ) * α) by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1
              have hp2 : ((p - 2 : ℕ) : ℝ) + 1 = ((p - 1 : ℕ) : ℝ) := by
                exact_mod_cast (show p - 2 + 1 = p - 1 by have := hp.two_le; omega)
              linear_combination -α * hp2] at h1
        have hdiv := congrArg (· / rank1Weight p α 1) h1
        rw [add_div, mul_div_cancel_left₀ _ hw1_pos.ne', mul_div_assoc, add_comm] at hdiv
        exact hdiv)
    intro r₀ hr₀ u hu
    obtain ⟨k, rfl⟩ : ∃ k, r₀ = k + 1 := ⟨r₀ - 1, by have := (Finset.mem_Icc.mp hr₀).1; omega⟩
    have hw_k : rank1Weight p α (k + 1) = (2 : ℝ) ^ (-((k : ℕ) : ℝ) * α) * rank1Weight p α 1 := by
      unfold rank1Weight
      calc (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * α)
          = (p : ℝ) * ((2 : ℝ) ^ α - 1) * ((2 : ℝ) ^ (-((k : ℕ) : ℝ) * α) * (2 : ℝ) ^ (-(1 : ℝ) * α)) := by
              rw [← Real.rpow_add (by norm_num)]; congr 2; push_cast; ring
        _ = _ := by push_cast; ring
    rw [hdown k (Finset.mem_Icc.mp hr₀).2 u hu, show normalizedSyracuseDensity p 1 α M (rank1Coord p M 1 u) =
        rank1Weight p α 1 * (normalizedSyracuseDensity p 1 α M (rank1Coord p M 1 u) / rank1Weight p α 1)
        by field_simp [hw1_pos.ne'], hf_eq u hu, hw_k]; ring
  have hdual_one : ∀ M : ℕ, 1 ≤ M → ∀ u < p ^ M, ∀ f : ℕ → ℝ,
      dualCP p 1 (M + 1) f (rank1Coord p M 1 u) = if u % p ≠ 0 then f (odoGamma p M u) else 0 := by
    intro M hM u _ f
    by_cases hup : u % p ≠ 0
    · rw [ite_eq_left hup]
      have hcop : IsCoprime ((p ^ (M + 1) : ℕ) : ℤ) (2 : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using (coprime_two_pow_p hp_odd).symm)
      have hchild : oddChildModP p 1 (M + 1) (odoGamma p M u) = rank1Coord p M 1 u := by
        have ha : ((p * odoGamma p M u + 1 : ℕ) : ℤ) ≡ ((odoBase p ^ u : ℕ) : ℤ) [ZMOD ((p ^ (M + 1) : ℕ) : ℤ)] := by
          exact_mod_cast odoGamma_mul_p_add_one (M := M) (v := u) hp hp_odd
        have hb : ((2 * rank1Coord p M 1 u : ℕ) : ℤ) ≡ ((odoBase p ^ u : ℕ) : ℤ) [ZMOD ((p ^ (M + 1) : ℕ) : ℤ)] := by
          exact_mod_cast two_mul_rank1Coord_one (M := M) (u := u) hp hp_odd
        have h3 := two_mul_oddChildModP_modEq_bm (p := p) (k := M + 1) (u := odoGamma p M u) (c := 1) hp hp_odd
        rcases Int.modEq_iff_dvd.mp (h3.trans (by push_cast at ha hb; exact ha.trans hb.symm)) with ⟨q, hq⟩
        have hdv : ((p ^ (M + 1) : ℕ) : ℤ) ∣
            (rank1Coord p M 1 u : ℤ) - (oddChildModP p 1 (M + 1) (odoGamma p M u) : ℤ) :=
          hcop.dvd_of_dvd_mul_left ⟨q, by push_cast at hq ⊢; linarith⟩
        have hm := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdv)
        change _ % _ = _ % _ at hm
        rwa [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (oddChildModP_mem hp hp_odd hc1 (by omega))).1,
             Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (rank1Coord_mem hp hp_odd)).1] at hm
      rw [← hchild]; exact dualCP_oddChildModP_eq hp hp_odd hM (odoGamma_mem_coprimeModP hp hp_odd hord2 hM hup)
    · push Not at hup; simp only [hup, ne_eq, not_true_eq_false, ↓reduceIte]
      refine dualCP_eq_zero_of_not_mem_shell hp hp_odd hc1 hM fun hmem => ?_
      have hbu : (odoBase p) ^ u % p ^ 2 = 1 := by
        have hm := odoBase_pow_mod_sq (u := u) hp hp_odd; change _ % _ = _ % _ at hm
        rw [hm]; rcases Nat.dvd_of_mod_eq_zero hup with ⟨k, hk⟩
        rw [hk, show p * k * odoKap p * p = k * odoKap p * p ^ 2 by ring,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (one_lt_pow₀ hp.one_lt (by decide))]
      have h2r2 : (2 * rank1Coord p M 1 u) % p ^ 2 = 1 := by
        have hd : p ^ 2 ∣ p ^ (M + 1) := Nat.pow_dvd_pow p (by omega : 2 ≤ M + 1)
        rw [← Nat.mod_mod_of_dvd _ hd, two_mul_rank1Coord_one hp hp_odd, Nat.mod_mod_of_dvd _ hd, hbu]
      have ha : ((2 * rank1Coord p M 1 u : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
        exact_mod_cast (show 2 * rank1Coord p M 1 u ≡ 1 [MOD p ^ 2] by
          change _ % _ = 1 % _; rwa [Nat.mod_eq_of_lt (one_lt_pow₀ hp.one_lt (by decide))])
      rcases Int.modEq_iff_dvd.mp (ha.trans (two_mul_halfCMod_modEq_loc (p := p) (m := 2) (c := 1) hp hp_odd).symm) with ⟨q, hq⟩
      have hcop2 : IsCoprime ((p ^ 2 : ℕ) : ℤ) (2 : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using (coprime_two_pow_p hp_odd).symm)
      have hdv2 : ((p ^ 2 : ℕ) : ℤ) ∣ (halfCMod p 1 2 : ℤ) - (rank1Coord p M 1 u : ℤ) :=
        hcop2.dvd_of_dvd_mul_left ⟨q, by push_cast at hq ⊢; linarith⟩
      have hm := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdv2)
      change rank1Coord p M 1 u % p ^ 2 = halfCMod p 1 2 % p ^ 2 at hm
      exact (Finset.mem_filter.mp hmem).2.2 (by rwa [Nat.mod_eq_of_lt (halfCMod_lt_pow hp)] at hm)
  intro M hM; induction M with
  | zero => omega
  | succ M ih =>
      by_cases hM0 : M = 0
      · subst hM0
        intro r₀ hr₀ u hu
        have h1 := hstep_gen 1 le_rfl (fun v => if v % p ≠ 0 then 1 else 0) (fun u' hu' => by
          rw [hdual_one 1 le_rfl u' hu']; split_ifs
          · unfold normalizedSyracuseDensity; simp [klLiftIter]
          · rfl) r₀ hr₀ u (by simpa using hu)
        simpa [odoF] using h1
      · have hM1 : 1 ≤ M := by omega
        have hs := hstep_gen (M + 1) (by omega)
          (fun v => if v % p ≠ 0 then rank1Weight p α (odoR0 p v) * odoF p α M (odoGMap p (M + 1) v) else 0)
          fun u hu => by
            rw [hdual_one (M + 1) (by omega) u hu]
            by_cases hup : u % p ≠ 0
            · rw [ite_eq_left hup, ite_eq_left hup]
              have hsp := odoGMap_spec hp hp_odd hord2 (by omega : 1 ≤ M + 1) hup
              have hr0 := (odoR0_spec hp hp_odd hord2 (by omega : 1 ≤ M + 1) hup).1
              have hgm : odoGamma p (M + 1) u = rank1Coord p M (odoR0 p u) (odoGMap p (M + 1) u) := by
                simpa [Nat.add_sub_cancel] using hsp.2.2
              have hlt : odoGMap p (M + 1) u < p ^ M := by
                simpa [Nat.add_sub_cancel] using hsp.1
              rw [hgm, Nat.add_sub_cancel]; exact ih hM1 _ hr0 _ hlt
            · simp [hup]
        intro r₀ hr₀ u hu
        obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
        exact hs r₀ hr₀ u hu

private lemma cyclicResolvent_nonneg_loc {n : ℕ} {q : ℝ} {src : ℕ → ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hs : ∀ v, 0 ≤ src v) (x : ℕ) :
    0 ≤ cyclicResolvent n q src x := by
  unfold cyclicResolvent
  exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (pow_le_one₀ hq0 hq1.le)))
    (Finset.sum_nonneg fun m _ => mul_nonneg (pow_nonneg hq0 m) (hs _))

private lemma odoF_nonneg_loc {p : ℕ} {α : ℝ} (hp : p.Prime) (hα : 0 < α) :
    ∀ m x, 0 ≤ odoF p α m x := by
  have hq0 : 0 ≤ (2 : ℝ) ^ (-((p - 1 : ℕ) : ℝ) * α) := Real.rpow_nonneg (by norm_num) _
  have hq1 : (2 : ℝ) ^ (-((p - 1 : ℕ) : ℝ) * α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
      have : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
      nlinarith)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have h2_nn : 0 ≤ (2 : ℝ) ^ α - 1 := sub_nonneg.mpr (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hα.le)
  intro m; induction m with
  | zero => intro _; norm_num [odoF]
  | succ m ih =>
      intro x; cases m with
      | zero =>
          dsimp only [odoF]
          refine cyclicResolvent_nonneg_loc hq0 hq1 (fun v => ?_) x
          split_ifs <;> norm_num
      | succ m =>
          dsimp only [odoF, odoLStep]
          refine cyclicResolvent_nonneg_loc hq0 hq1 (fun v => ?_) x
          split_ifs
          · unfold rank1Weight
            exact mul_nonneg (mul_nonneg (mul_nonneg hp_pos.le h2_nn) (Real.rpow_nonneg (by norm_num) _)) (ih _)
          · exact le_rfl

/-- **Haar Pushforward Moment Factorisation (`W3-C1`):**
`negMomentSyracuse p 1 α M q = κ_q(p, α) * E_{u ∈ range (p^M)}[odoF p α M u ^ (-q)]`. -/
theorem negMomentSyracuse_eq_rank1 {p M : ℕ} {α q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hα : 0 < α) (hM : 1 ≤ M) :
    negMomentSyracuse p 1 α M q =
      ((1 / ((p - 1 : ℕ) : ℝ)) * ∑ r₀ ∈ Finset.Icc 1 (p - 1), (rank1Weight p α r₀) ^ (-q)) *
      ((1 / ((p ^ M : ℕ) : ℝ)) * ∑ u ∈ Finset.range (p ^ M), (odoF p α M u) ^ (-q)) := by
  unfold negMomentSyracuse
  have hcard : ((coprimeModP p (1 + M)).card : ℝ) = ((p - 1 : ℕ) : ℝ) * ((p ^ M : ℕ) : ℝ) := by
    rw [card_coprimeModP_eq_totient hp (by omega), Nat.totient_prime_pow hp (by omega),
        show 1 + M - 1 = M by omega]; push_cast; ring
  have hsum : ∑ r ∈ coprimeModP p (1 + M), (normalizedSyracuseDensity p 1 α M r) ^ (-q) =
      (∑ r₀ ∈ Finset.Icc 1 (p - 1), (rank1Weight p α r₀) ^ (-q)) *
      (∑ u ∈ Finset.range (p ^ M), (odoF p α M u) ^ (-q)) := by
    rw [show 1 + M = M + 1 by omega, ← rank1Coord_image_eq hp hp_odd hord2,
        Finset.sum_image (fun x hx y hy heq => by
          rcases Finset.mem_product.mp (Finset.mem_coe.mp hx) with ⟨hx1, hx2⟩
          rcases Finset.mem_product.mp (Finset.mem_coe.mp hy) with ⟨hy1, hy2⟩
          obtain ⟨h1, h2⟩ := rank1Coord_injOn hp hp_odd hord2 hx1 hy1
            (Finset.mem_range.mp hx2) (Finset.mem_range.mp hy2) heq
          exact Prod.ext h1 h2), Finset.sum_product]
    have hpt : ∀ r₀ ∈ Finset.Icc 1 (p - 1), ∀ u ∈ Finset.range (p ^ M),
        (normalizedSyracuseDensity p 1 α M (rank1Coord p M r₀ u)) ^ (-q) =
          (rank1Weight p α r₀) ^ (-q) * (odoF p α M u) ^ (-q) := fun r₀ hr₀ u hu => by
      have hw_nn : 0 ≤ rank1Weight p α r₀ := by
        unfold rank1Weight
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg p)
          (sub_nonneg.mpr (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hα.le)))
          (Real.rpow_nonneg (by norm_num) _)
      rw [normalizedSyracuseDensity_eq_rank1 hp hp_odd hord2 hα M hM r₀ hr₀ u (Finset.mem_range.mp hu)]
      exact Real.mul_rpow hw_nn (odoF_nonneg_loc hp hα M u)
    calc ∑ r₀ ∈ Finset.Icc 1 (p - 1), ∑ u ∈ Finset.range (p ^ M),
            (normalizedSyracuseDensity p 1 α M (rank1Coord p M r₀ u)) ^ (-q)
        = ∑ r₀ ∈ Finset.Icc 1 (p - 1), ∑ u ∈ Finset.range (p ^ M),
            (rank1Weight p α r₀) ^ (-q) * (odoF p α M u) ^ (-q) :=
            Finset.sum_congr rfl fun r₀ hr₀ => Finset.sum_congr rfl fun u hu => hpt r₀ hr₀ u hu
      _ = ∑ r₀ ∈ Finset.Icc 1 (p - 1), (rank1Weight p α r₀) ^ (-q) *
            ∑ u ∈ Finset.range (p ^ M), (odoF p α M u) ^ (-q) :=
            Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ = _ := (Finset.sum_mul _ _ _).symm
  rw [hcard, hsum]; ring

/-! ## 2. `W3-C2a`: Exact `r`-Step Pure-Jensen No-Go -/

/-- Normalized `1`-step matrix entry `K_{k → k-1}^{(α)}(r, w) / λ_p(α)`. -/
def klNormStepEntry (p : ℕ) (c : ℤ) (α : ℝ) (k r w : ℕ) : ℝ :=
  klMatrixCoeff p c k α r w / kirchhoffLamP p α

/-- Exact `r`-step linear transition kernel `K_r(r', w)` from `R_{k₀}` to `R_{k₀ + r}`. -/
def klIterKernel (p : ℕ) (c : ℤ) (α : ℝ) (k₀ : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, r, w => if r = w then 1 else 0
  | r + 1, r', w =>
      ∑ s ∈ coprimeModP p (k₀ + r),
        klNormStepEntry p c α (k₀ + r + 1) r' s * klIterKernel p c α k₀ r s w

/-- Pure-Jensen `r`-step pullback weight `W_r^{(q)}(w)` on `R_{1 + m_in}`. -/
def pureJensenWeight (p : ℕ) (α : ℝ) (m_in r : ℕ) (q : ℝ) (w : ℕ) : ℝ :=
  (1 / (p : ℝ) ^ r) *
    ∑ r' ∈ coprimeModP p (1 + m_in + r),
      klIterKernel p 1 α (1 + m_in) r r' w *
        (normalizedSyracuseDensity p 1 α r (r' % p ^ (1 + r))) ^ (-(q + 1))

lemma klIterKernel_row_sum_eq {p m_in r r' : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hr' : r' ∈ coprimeModP p (1 + m_in + r)) :
    ∑ w ∈ coprimeModP p (1 + m_in), klIterKernel p 1 α (1 + m_in) r r' w =
      normalizedSyracuseDensity p 1 α r (r' % p ^ (1 + r)) := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => hp.not_dvd_one (Int.natCast_dvd.mp h)
  have happly : ∀ k₀ r x, x ∈ coprimeModP p (k₀ + r) →
      ∑ w ∈ coprimeModP p k₀, klIterKernel p 1 α k₀ r x w =
        klLiftIter p 1 α k₀ (fun _ => 1) r x / (kirchhoffLamP p α) ^ r := by
    intro k₀ r; induction r with
    | zero =>
        intro x hx
        simp only [klIterKernel, pow_zero, div_one, klLiftIter, add_zero] at hx ⊢
        rw [Finset.sum_eq_single x]
        · simp
        · intro w _ hne; exact ite_eq_right hne.symm
        · intro hn; exact (hn hx).elim
    | succ r ih =>
        intro x hx; simp only [klIterKernel]
        calc ∑ w ∈ coprimeModP p k₀, ∑ s ∈ coprimeModP p (k₀ + r),
                klNormStepEntry p 1 α (k₀ + r + 1) x s * klIterKernel p 1 α k₀ r s w
            = ∑ s ∈ coprimeModP p (k₀ + r), klNormStepEntry p 1 α (k₀ + r + 1) x s *
                ∑ w ∈ coprimeModP p k₀, klIterKernel p 1 α k₀ r s w := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ s ∈ coprimeModP p (k₀ + r), (klMatrixCoeff p 1 (k₀ + r + 1) α x s / kirchhoffLamP p α) *
                (klLiftIter p 1 α k₀ (fun _ => 1) r s / (kirchhoffLamP p α) ^ r) :=
                Finset.sum_congr rfl fun s hs => by rw [klNormStepEntry, ih s hs]
          _ = (∑ s ∈ coprimeModP p (k₀ + r), klMatrixCoeff p 1 (k₀ + r + 1) α x s *
                klLiftIter p 1 α k₀ (fun _ => 1) r s) / (kirchhoffLamP p α) ^ (r + 1) := by
                rw [Finset.sum_div, pow_succ]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = klLiftIter p 1 α k₀ (fun _ => 1) (r + 1) x / (kirchhoffLamP p α) ^ (r + 1) := by
                congr 1; change _ = klCycleSum p 1 (k₀ + r + 1) α _ x
                rw [klCycleSum_eq_sum_klMatrixCoeff, show k₀ + r + 1 - 1 = k₀ + r by omega]
  rw [happly (1 + m_in) r r' hr']
  have hlift : ∀ m r x, x ∈ coprimeModP p (1 + m + r) →
      klLiftIter p 1 α (1 + m) (fun _ => 1) r x = klLiftIter p 1 α 1 (fun _ => 1) r (x % p ^ (1 + r)) := by
    intro m r; induction r with
    | zero => intro x _; simp [klLiftIter]
    | succ r ih =>
        intro x hx
        by_cases hm0 : m = 0
        · subst hm0; simp only [add_zero] at hx ⊢
          rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hx).1]
        · have hcongr : klCycleSum p 1 (1 + m + r + 1) α (klLiftIter p 1 α (1 + m) (fun _ => 1) r) x =
              klCycleSum p 1 (1 + m + r + 1) α (fun u => klLiftIter p 1 α 1 (fun _ => 1) r (u % p ^ (1 + r))) x := by
            unfold klCycleSum dualCP
            rw [show 1 + m + r + 1 - 1 = 1 + m + r by omega]
            refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => congrArg (_ * ·)
              (Finset.sum_congr rfl fun u hu => ?_))
            split_ifs with h
            · exact ih u hu
            · rfl
          change klCycleSum p 1 (1 + m + r + 1) α _ x = klCycleSum p 1 (1 + r + 1) α _ _
          rw [hcongr]
          exact klCycleSum_lift_compat hp hp_odd hc1 (by omega : 1 ≤ 1 + r) (by omega) hα _ hx
  rw [hlift m_in r r' hr']; rfl

/-- **Theorem (`pure_jensen_weight_mean_eq_negMoment`, `W3-C2a`):**
Exact Haar-averaged `r`-step pullback weight identity `E_{w ∈ R_{1 + m_in}}[W_r^{(q)}(w)] = M_r(q)`. -/
theorem pure_jensen_weight_mean_eq_negMoment {p m_in r : ℕ} {α q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hpos : ∀ s ∈ coprimeModP p (1 + r), 0 < normalizedSyracuseDensity p 1 α r s) :
    (1 / ((coprimeModP p (1 + m_in)).card : ℝ)) *
      ∑ w ∈ coprimeModP p (1 + m_in), pureJensenWeight p α m_in r q w =
      negMomentSyracuse p 1 α r q := by
  have hmod_mem : ∀ r' ∈ coprimeModP p (1 + m_in + r), r' % p ^ (1 + r) ∈ coprimeModP p (1 + r) := by
    intro r' hr'; rw [coprimeModP_mem_iff] at hr' ⊢
    exact ⟨Nat.mod_lt _ (pow_pos hp.pos _), by rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact hr'.2⟩
  have hcard_rel : ((coprimeModP p (1 + m_in + r)).card : ℝ) =
      (p : ℝ) ^ r * ((coprimeModP p (1 + m_in)).card : ℝ) ∧
      ((coprimeModP p (1 + m_in + r)).card : ℝ) =
      (p : ℝ) ^ m_in * ((coprimeModP p (1 + r)).card : ℝ) := by
    constructor
    · rw [card_coprimeModP_eq_totient hp (by omega), card_coprimeModP_eq_totient hp (by omega),
          totient_prime_pow_mul hp (by omega : 1 ≤ 1 + m_in) (by omega), show 1 + m_in + r - (1 + m_in) = r by omega]
      push_cast; rfl
    · rw [card_coprimeModP_eq_totient hp (by omega), card_coprimeModP_eq_totient hp (by omega),
          totient_prime_pow_mul hp (by omega : 1 ≤ 1 + r) (by omega), show 1 + m_in + r - (1 + r) = m_in by omega]
      push_cast; rfl
  have hfib_sum : ∀ f : ℕ → ℝ,
      ∑ r' ∈ coprimeModP p (1 + m_in + r), f (r' % p ^ (1 + r)) =
        (p : ℝ) ^ m_in * ∑ s ∈ coprimeModP p (1 + r), f s := fun f => by
    have hstep : ∀ k : ℕ, ∑ r' ∈ coprimeModP p (1 + r + k), f (r' % p ^ (1 + r)) =
        (p : ℝ) ^ k * ∑ s ∈ coprimeModP p (1 + r), f s := fun k => by
      induction k with
      | zero =>
          simp only [add_zero, pow_zero, one_mul]
          exact Finset.sum_congr rfl fun s hs => by rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hs).1]
      | succ k ih =>
          rw [show 1 + r + (k + 1) = (1 + r + k) + 1 by omega]
          rw [liftFiber_sum_eq hp (B := 1 + r + k) (by omega) (fun r' => f (r' % p ^ (1 + r)))]
          have h2 : ∑ u ∈ coprimeModP p (1 + r + k),
              ∑ r' ∈ liftFiber p (1 + r + k) u, f (r' % p ^ (1 + r)) =
              ∑ u ∈ coprimeModP p (1 + r + k), (p : ℝ) * f (u % p ^ (1 + r)) :=
            Finset.sum_congr rfl fun u hu => by
              have hcon : ∀ r' ∈ liftFiber p (1 + r + k) u, f (r' % p ^ (1 + r)) = f (u % p ^ (1 + r)) :=
                fun r' hr' => by
                  rw [← Nat.mod_mod_of_dvd r' (Nat.pow_dvd_pow p (by omega : 1 + r ≤ 1 + r + k)),
                      (Finset.mem_filter.mp hr').2]
              rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, liftFiber_card_eq hp (by omega) hu]
          rw [h2, ← Finset.mul_sum, ih, pow_succ]; ring
    rw [show 1 + m_in + r = 1 + r + m_in by omega]; exact hstep m_in
  unfold pureJensenWeight negMomentSyracuse
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∑ r' ∈ coprimeModP p (1 + m_in + r),
      ∑ w ∈ coprimeModP p (1 + m_in),
        klIterKernel p 1 α (1 + m_in) r r' w *
          (normalizedSyracuseDensity p 1 α r (r' % p ^ (1 + r))) ^ (-(q + 1)) =
      ∑ r' ∈ coprimeModP p (1 + m_in + r),
        (normalizedSyracuseDensity p 1 α r (r' % p ^ (1 + r))) ^ (-q) :=
    Finset.sum_congr rfl fun r' hr' => by
      rw [← Finset.sum_mul, klIterKernel_row_sum_eq hp hp_odd hα hr']
      have hp' := hpos _ (hmod_mem r' hr')
      calc normalizedSyracuseDensity p 1 α r (r' % p ^ (1 + r)) *
              (normalizedSyracuseDensity p 1 α r (r' % p ^ (1 + r))) ^ (-(q + 1))
          = (normalizedSyracuseDensity p 1 α r (r' % p ^ (1 + r))) ^ (1 : ℝ) *
              (normalizedSyracuseDensity p 1 α r (r' % p ^ (1 + r))) ^ (-(q + 1)) := by rw [Real.rpow_one]
        _ = (normalizedSyracuseDensity p 1 α r (r' % p ^ (1 + r))) ^ (-q) := by
              rw [← Real.rpow_add hp']; congr 1; ring
  rw [hinner, hfib_sum (fun s => (normalizedSyracuseDensity p 1 α r s) ^ (-q))]
  have hne_cop : ∀ k : ℕ, 1 ≤ k → (coprimeModP p k).Nonempty := fun k hk =>
    ⟨1, coprimeModP_mem_iff.mpr ⟨one_lt_pow₀ hp.one_lt (by omega), by
      rw [Nat.mod_eq_of_lt hp.one_lt]; decide⟩⟩
  have hc1_ne : ((coprimeModP p (1 + m_in)).card : ℝ) ≠ 0 := by
    exact_mod_cast (hne_cop (1 + m_in) (by omega)).card_pos.ne'
  have hc2_ne : ((coprimeModP p (1 + r)).card : ℝ) ≠ 0 := by
    exact_mod_cast (hne_cop (1 + r) (by omega)).card_pos.ne'
  have hpr_ne : (p : ℝ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_pos.mpr hp.pos).ne'
  have hpm_ne : (p : ℝ) ^ m_in ≠ 0 := pow_ne_zero m_in (Nat.cast_pos.mpr hp.pos).ne'
  have hmul : (p : ℝ) ^ r * ((coprimeModP p (1 + m_in)).card : ℝ) =
      (p : ℝ) ^ m_in * ((coprimeModP p (1 + r)).card : ℝ) := hcard_rel.1.symm.trans hcard_rel.2
  rw [show ((1 / ((coprimeModP p (1 + m_in)).card : ℝ)) *
        ((1 / (p : ℝ) ^ r) * ((p : ℝ) ^ m_in * ∑ s ∈ coprimeModP p (1 + r),
          (normalizedSyracuseDensity p 1 α r s) ^ (-q)))) =
      (((p : ℝ) ^ m_in) / ((p : ℝ) ^ r * ((coprimeModP p (1 + m_in)).card : ℝ))) *
        ∑ s ∈ coprimeModP p (1 + r), (normalizedSyracuseDensity p 1 α r s) ^ (-q) by ring,
      hmul, show (p : ℝ) ^ m_in / ((p : ℝ) ^ m_in * ((coprimeModP p (1 + r)).card : ℝ)) =
        1 / ((coprimeModP p (1 + r)).card : ℝ) by field_simp [hpm_ne, hc2_ne]]

/-- **Strict Pure-Jensen Lower Bound (`W3-C2a`):**
For every odd prime `p ≥ 3` with `orderOf (2 : ZMod (p^2)) = p * (p - 1)`, `α > 0`, `r ≥ 1`, `q > 0`,
`1 < negMomentSyracuse p 1 α r q` (ruling out finite-`r` single-variable convex contractions). -/
theorem negMomentSyracuse_gt_one {p r : ℕ} {α q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hα : 0 < α) (hr : 1 ≤ r) (hq : 0 < q)
    (hpos : ∀ s ∈ coprimeModP p (1 + r), 0 < normalizedSyracuseDensity p 1 α r s) :
    1 < negMomentSyracuse p 1 α r q := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => hp.not_dvd_one (Int.natCast_dvd.mp h)
  have hsc : StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ => x ^ (-q)) := by
    refine strictConvexOn_of_deriv2_pos (convex_Ioi 0)
      (fun x hx => (Real.continuousAt_rpow_const x (-q) (Or.inl hx.ne')).continuousWithinAt) fun x hx => ?_
    rw [interior_Ioi] at hx
    have h1 : ∀ᶠ y in nhds x, deriv (fun t : ℝ => t ^ (-q)) y = (-q) * y ^ (-q - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv
    have h2 : HasDerivAt (fun y : ℝ => (-q) * y ^ (-q - 1)) ((-q) * ((-q - 1) * x ^ (-q - 1 - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (-q)
    rw [Function.iterate_succ_apply', Function.iterate_one, (h2.congr_of_eventuallyEq h1).deriv]
    have hx_pos : 0 < x ^ (-q - 1 - 1) := Real.rpow_pos_of_pos hx _
    have hc_pos : 0 < (-q) * (-q - 1) := by nlinarith
    linarith [mul_pos hc_pos hx_pos]
  set S := coprimeModP p (1 + r)
  have hS_ne : S.Nonempty := ⟨1, coprimeModP_mem_iff.mpr ⟨one_lt_pow₀ hp.one_lt (by omega), by
    rw [Nat.mod_eq_of_lt hp.one_lt]; decide⟩⟩
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha_mem : rank1Coord p r 1 0 ∈ S := by
    change _ ∈ coprimeModP p (1 + r); rw [show 1 + r = r + 1 by omega]; exact rank1Coord_mem hp hp_odd
  have hb_mem : rank1Coord p r 2 0 ∈ S := by
    change _ ∈ coprimeModP p (1 + r); rw [show 1 + r = r + 1 by omega]; exact rank1Coord_mem hp hp_odd
  have hne_val : normalizedSyracuseDensity p 1 α r (rank1Coord p r 1 0) ≠
      normalizedSyracuseDensity p 1 α r (rank1Coord p r 2 0) := by
    rw [normalizedSyracuseDensity_eq_rank1 hp hp_odd hord2 hα r hr 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) 0 (pow_pos hp.pos _),
        normalizedSyracuseDensity_eq_rank1 hp hp_odd hord2 hα r hr 2 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) 0 (pow_pos hp.pos _)]
    have hf_ne : odoF p α r 0 ≠ 0 := fun hz => by
      have hp' := hpos _ ha_mem
      rw [normalizedSyracuseDensity_eq_rank1 hp hp_odd hord2 hα r hr 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) 0 (pow_pos hp.pos _),
          hz, mul_zero] at hp'; linarith
    have hw_ne : rank1Weight p α 1 ≠ rank1Weight p α 2 := by
      unfold rank1Weight
      have h1 : (2 : ℝ) ^ (-(2 : ℝ) * α) < (2 : ℝ) ^ (-(1 : ℝ) * α) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      have hc : 0 < (p : ℝ) * ((2 : ℝ) ^ α - 1) :=
        mul_pos (Nat.cast_pos.mpr hp.pos) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα))
      push_cast; nlinarith
    exact fun heq => hw_ne (mul_right_cancel₀ hf_ne heq)
  have hsum_eq_one : ∑ _s ∈ S, (1 / (S.card : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hS_pos.ne']
  have havg_eq_one : ∑ s ∈ S, (1 / (S.card : ℝ)) * normalizedSyracuseDensity p 1 α r s = 1 := by
    rw [← Finset.mul_sum, normalizedSyracuseDensity_avg_eq_one hp hp_odd hc1 hα (M := r)]
    change (1 / (S.card : ℝ)) * (S.card : ℝ) = 1
    field_simp [hS_pos.ne']
  have hlt := hsc.map_sum_lt (t := S) (w := fun _ => 1 / (S.card : ℝ))
    (p := normalizedSyracuseDensity p 1 α r)
    (fun _ _ => div_pos one_pos hS_pos) hsum_eq_one
    (fun s hs => hpos s hs) ⟨_, ha_mem, _, hb_mem, hne_val⟩
  simp only [smul_eq_mul] at hlt
  rw [havg_eq_one, Real.one_rpow, ← Finset.mul_sum] at hlt
  unfold negMomentSyracuse; exact hlt

/-! ## 3. `W3-B1`: Kahane-Peyrière Free Energy Convexity, Duality & Exact Roots -/

/-- Kahane-Peyrière free energy `f_{p, α}(s) = s log(2^α - 1) - log(2^{α s} - 1) - (1 - s) log p`. -/
def kpFreeEnergy (p : ℕ) (α s : ℝ) : ℝ :=
  s * Real.log ((2 : ℝ) ^ α - 1) - Real.log ((2 : ℝ) ^ (α * s) - 1) - (1 - s) * Real.log (p : ℝ)

/-- Similarity dimension `s_sim(p, α) = (2^α α log 2 / (2^α - 1) - log(2^α - 1)) / log p`. -/
def sSimP (p : ℕ) (α : ℝ) : ℝ :=
  ((2 : ℝ) ^ α * α * Real.log 2 / ((2 : ℝ) ^ α - 1) - Real.log ((2 : ℝ) ^ α - 1)) / Real.log (p : ℝ)

lemma kpFreeEnergy_at_one (p : ℕ) (α : ℝ) : kpFreeEnergy p α 1 = 0 := by
  unfold kpFreeEnergy; ring_nf

lemma hasDerivAt_kpFreeEnergy {p : ℕ} {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    HasDerivAt (kpFreeEnergy p α)
      (Real.log ((2 : ℝ) ^ α - 1) + Real.log (p : ℝ) -
        (2 : ℝ) ^ (α * s) * α * Real.log 2 / ((2 : ℝ) ^ (α * s) - 1)) s := by
  unfold kpFreeEnergy
  have hden : (2 : ℝ) ^ (α * s) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (mul_pos hα hs))).ne'
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log ((2 : ℝ) ^ α - 1)) (Real.log ((2 : ℝ) ^ α - 1)) s := by
    simpa using (hasDerivAt_id s).mul_const _
  have h2 : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ (α * t) - 1) ((2 : ℝ) ^ (α * s) * (α * Real.log 2)) s := by
    have hmul : HasDerivAt (fun t : ℝ => α * t) α s := by simpa using (hasDerivAt_id s).const_mul α
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hmul.const_rpow (by norm_num : (0 : ℝ) < 2)).sub_const 1
  have h3 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (p : ℝ)) (-Real.log (p : ℝ)) s := by
    simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const _
  convert (h1.sub (h2.log hden)).sub h3 using 1; ring

lemma hasDerivAt_kpFreeEnergy_at_one {p : ℕ} {α : ℝ} (hp : p.Prime) (hα : 0 < α) :
    deriv (kpFreeEnergy p α) 1 = Real.log (p : ℝ) * (1 - sSimP p α) := by
  rw [(hasDerivAt_kpFreeEnergy hα one_pos).deriv, mul_one]; unfold sSimP
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  field_simp [hlogp]; ring

lemma strictConvexOn_kpFreeEnergy {p : ℕ} {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (kpFreeEnergy p α) := by
  have hmono : StrictMonoOn (deriv (kpFreeEnergy p α)) (interior (Ioi (0 : ℝ))) := by
    intro a ha b hb hab; rw [interior_Ioi] at ha hb
    rw [(hasDerivAt_kpFreeEnergy hα ha).deriv, (hasDerivAt_kpFreeEnergy hα hb).deriv]
    have ha2 : (1 : ℝ) < (2 : ℝ) ^ (α * a) := Real.one_lt_rpow (by norm_num) (mul_pos hα ha)
    have hb2 : (1 : ℝ) < (2 : ℝ) ^ (α * b) := Real.one_lt_rpow (by norm_num) (mul_pos hα hb)
    have hlt : (2 : ℝ) ^ (α * a) < (2 : ℝ) ^ (α * b) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (mul_lt_mul_of_pos_left hab hα)
    have hfrac : (2 : ℝ) ^ (α * b) / ((2 : ℝ) ^ (α * b) - 1) < (2 : ℝ) ^ (α * a) / ((2 : ℝ) ^ (α * a) - 1) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hmul := mul_lt_mul_of_pos_right hfrac (mul_pos hα (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    simp only [div_mul_eq_mul_div] at hmul
    rw [← mul_assoc, ← mul_assoc] at hmul
    linarith
  exact hmono.strictConvexOn_of_deriv (convex_Ioi 0) fun s hs =>
    (hasDerivAt_kpFreeEnergy hα hs).continuousAt.continuousWithinAt

lemma kpFreeEnergy_duality {p : ℕ} {α : ℝ} (hα : 0 < α) :
    kpFreeEnergy p α (1 / α) + (1 / α) * kpFreeEnergy p 1 α = 0 := by
  unfold kpFreeEnergy
  rw [mul_one_div_cancel hα.ne', Real.rpow_one, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one]
  field_simp [hα.ne']; ring

lemma kpFreeEnergy_one_eq_log_lam {p : ℕ} {s : ℝ} (hp : p.Prime) (hs : 0 < s) :
    kpFreeEnergy p 1 s = Real.log (kirchhoffLamP p s) := by
  rw [log_kirchhoffLamP_eq hp hs]; unfold kpFreeEnergy; norm_num; ring

lemma kpFreeEnergy_three_one_two : kpFreeEnergy 3 1 2 = 0 := by
  rw [kpFreeEnergy_one_eq_log_lam (by decide) (by norm_num), kirchhoffLamP_three_at_two, Real.log_one]

lemma kpFreeEnergy_three_two_half : kpFreeEnergy 3 2 (1 / 2) = 0 := by
  have h := kpFreeEnergy_duality (p := 3) (α := 2) (by norm_num)
  rw [kpFreeEnergy_three_one_two, mul_zero, add_zero] at h; exact h

lemma kpFreeEnergy_five_one_eq_zero_iff {s : ℝ} (hs : 0 < s) :
    kpFreeEnergy 5 1 s = 0 ↔ kirchhoffLamP 5 s = 1 := by
  rw [kpFreeEnergy_one_eq_log_lam (by decide) hs]
  have hlam : 0 < kirchhoffLamP 5 s := by
    unfold kirchhoffLamP
    have hden : 0 < (2 : ℝ) ^ s - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs); positivity
  exact ⟨fun h => by rw [← Real.exp_log hlam, h, Real.exp_zero], fun h => by rw [h, Real.log_one]⟩

/-! ## 4. `W3-A3`: Unconditional Frozen-Regime Phase Separator -/

/-- Linear multifractal spectrum `τ(q) = q log(1 / ρ_*) - log p`. -/
def tauLinear (p : ℕ) (ρ_star q : ℝ) : ℝ := q * Real.log (1 / ρ_star) - Real.log (p : ℝ)

lemma tauLinear_additive_gap {p : ℕ} {ρ_star q δ : ℝ} (hp : p.Prime) :
    tauLinear p ρ_star q + tauLinear p ρ_star δ - tauLinear p ρ_star (q + δ) = -Real.log (p : ℝ) ∧
    -Real.log (p : ℝ) < 0 :=
  ⟨by unfold tauLinear; ring, neg_lt_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt))⟩

lemma tauLinear_scaling_gap {p : ℕ} {ρ_star q δ : ℝ} (hp : p.Prime) (hq : 0 < q) (hδ : 0 < δ) :
    ((q + δ) / q) * tauLinear p ρ_star q - tauLinear p ρ_star (q + δ) = -(δ / q) * Real.log (p : ℝ) ∧
    -(δ / q) * Real.log (p : ℝ) < 0 :=
  ⟨by unfold tauLinear; field_simp [hq.ne']; ring,
   mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hδ hq)) (Real.log_pos (by exact_mod_cast hp.one_lt))⟩

/-! ## 5. Principal Declaration `#670` -/

/-- **Principal Declaration `#670`
(`krasikov_rank1_odometer_pullback_jensen_nogo_and_kp_duality`):**
Bundles unconditional non-closing Wall 3 theorems (`collatz_conjecture_closed = false`):
`W3-C1` (bijective rank-1 decomposition, exact mod-`p^{M-1}` top-digit shear, exact `d₀`-to-`1`
fibre cardinality, global rank-1 factorisation, Haar pushforward moment factorisation, certified
`p = 3, 5`), `W3-C2a` (pure-Jensen no-go `E_w[W_r^{(q)}] = M_r(q) > 1`), `W3-B1` (Kahane-Peyrière
convexity, duality & exact roots), and `W3-A3` (negative-intercept `τ(q)` frozen separator). -/
theorem krasikov_rank1_odometer_pullback_jensen_nogo_and_kp_duality :
    orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) ∧
    orderOf (2 : ZMod (5 ^ 2)) = 5 * (5 - 1) ∧
    (∀ {p : ℕ} {α : ℝ}, p.Prime → p % 2 = 1 → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) → 0 < α →
      (∀ M : ℕ, 1 ≤ M → ∀ r₀ ∈ Finset.Icc 1 (p - 1), ∀ u < p ^ M,
        normalizedSyracuseDensity p 1 α M (rank1Coord p M r₀ u) = rank1Weight p α r₀ * odoF p α M u) ∧
      (∀ M : ℕ, 1 ≤ M → ∀ q : ℝ,
        negMomentSyracuse p 1 α M q =
          ((1 / ((p - 1 : ℕ) : ℝ)) * ∑ r₀ ∈ Finset.Icc 1 (p - 1), (rank1Weight p α r₀) ^ (-q)) *
          ((1 / ((p ^ M : ℕ) : ℝ)) * ∑ u ∈ Finset.range (p ^ M), (odoF p α M u) ^ (-q))) ∧
      (∀ M : ℕ, 1 ≤ M → ∀ w < p ^ (M - 1),
        ((coprimeModP p M).filter (fun v => odoGMap p M v = w)).card = p - 1) ∧
      (∀ M : ℕ, 2 ≤ M → ∀ v t s : ℕ, v % p ≠ 0 → (odoKap p * v * s) % p = t % p →
        odoGMap p M (v + t * p ^ (M - 1)) ≡ odoGMap p M v + s * p ^ (M - 2) [MOD p ^ (M - 1)])) ∧
    (∀ {p m_in r : ℕ} {α q : ℝ}, p.Prime → p % 2 = 1 →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) → 0 < α → 1 ≤ r → 0 < q →
      (∀ s ∈ coprimeModP p (1 + r), 0 < normalizedSyracuseDensity p 1 α r s) →
      (1 / ((coprimeModP p (1 + m_in)).card : ℝ)) *
        ∑ w ∈ coprimeModP p (1 + m_in), pureJensenWeight p α m_in r q w =
          negMomentSyracuse p 1 α r q ∧
      1 < negMomentSyracuse p 1 α r q) ∧
    (∀ {p : ℕ} {α : ℝ}, p.Prime → 0 < α →
      kpFreeEnergy p α 1 = 0 ∧
      deriv (kpFreeEnergy p α) 1 = Real.log (p : ℝ) * (1 - sSimP p α) ∧
      StrictConvexOn ℝ (Ioi (0 : ℝ)) (kpFreeEnergy p α) ∧
      kpFreeEnergy p α (1 / α) + (1 / α) * kpFreeEnergy p 1 α = 0) ∧
    kpFreeEnergy 3 1 2 = 0 ∧
    kpFreeEnergy 3 2 (1 / 2) = 0 ∧
    (∀ s : ℝ, 0 < s → (kpFreeEnergy 5 1 s = 0 ↔ kirchhoffLamP 5 s = 1)) ∧
    (∀ {p : ℕ} {ρ_star q δ : ℝ}, p.Prime → 0 < q → 0 < δ →
      tauLinear p ρ_star q + tauLinear p ρ_star δ - tauLinear p ρ_star (q + δ) = -Real.log (p : ℝ) ∧
      -Real.log (p : ℝ) < 0 ∧
      ((q + δ) / q) * tauLinear p ρ_star q - tauLinear p ρ_star (q + δ) = -(δ / q) * Real.log (p : ℝ) ∧
      -(δ / q) * Real.log (p : ℝ) < 0) :=
  ⟨orderOf_two_mod_three_sq, orderOf_two_mod_five_sq,
   fun hp ho hord hα =>
     ⟨fun M hM r₀ hr₀ u hu => normalizedSyracuseDensity_eq_rank1 hp ho hord hα M hM r₀ hr₀ u hu,
      fun _ hM _ => negMomentSyracuse_eq_rank1 hp ho hord hα hM,
      fun _ hM _ hw => odoGMap_fiber_card hp ho hord hM hw,
      fun _ hM _ _ _ hv hs => odoGMap_top_digit_shear hp ho hord hM hv hs⟩,
   fun hp ho hord hα hr hq hpos =>
     ⟨pure_jensen_weight_mean_eq_negMoment hp ho hα hpos,
      negMomentSyracuse_gt_one hp ho hord hα hr hq hpos⟩,
   fun hp hα =>
     ⟨kpFreeEnergy_at_one _ _, hasDerivAt_kpFreeEnergy_at_one hp hα,
      strictConvexOn_kpFreeEnergy hα, kpFreeEnergy_duality hα⟩,
   kpFreeEnergy_three_one_two, kpFreeEnergy_three_two_half,
   fun _ hs => kpFreeEnergy_five_one_eq_zero_iff hs,
   fun hp hq hδ =>
     let h1 := tauLinear_additive_gap hp
     let h2 := tauLinear_scaling_gap hp hq hδ
     ⟨h1.1, h1.2, h2.1, h2.2⟩⟩

end

end CollatzAnalytic.KrasikovRank1PullbackJensenNoGoAndKPDualityCore

-- APAF Bioinformatics | KrasikovRank1PullbackJensenNoGoAndKPDualityCore.lean | Approved | 2026-12-26
