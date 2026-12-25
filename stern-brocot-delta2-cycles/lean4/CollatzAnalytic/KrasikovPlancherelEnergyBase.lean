/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import CollatzAnalytic.KrasikovConvolutionConductorRigidityCore
import CollatzAnalytic.KrasikovHaarMutualSingularityCore

/-!
# Plancherel Primitive-Shell Decomposition & Universal `TV → KL / L^q` Bounds (`#652` Base 3a)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) theorems:

1. `dirichlet_plancherel_eq` and `plancherel_primShell_decomposition`:
   `D_k * ∑ u, (σ_k u)^2 = 1 + ∑_{m=1}^k E_prim(m)` and
   `D_k * ∑ u, (σ_k u - 1/D_k)^2 = ∑_{m=1}^k E_prim(m)`.
2. `four_tv_sq_le_sum_primShellEnergy` and `young_plancherel_primShell_ceiling`.
3. `tv_partition_identities`, `haarKL_ge_tv_log_bound`, and `haarLq_ge_tv_power_bound`.
-/

namespace CollatzAnalytic.KrasikovPlancherelEnergyBase

noncomputable section

open scoped BigOperators Classical
open Complex Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovTwoMapEntropyRigidityBase
open CollatzAnalytic.KrasikovHaarMutualSingularityCore
open CollatzAnalytic.KrasikovMultiplicativeConvolutionBase
open CollatzAnalytic.KrasikovDirichletConductorShiftBase

/-! ## 1. Plancherel Identity & Primitive-Shell Energy Decomposition -/

private lemma dirichletHatP_pullback {p k t : ℕ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hproj : IsProjectiveProbSystem p σ) (hk : 1 ≤ k) :
    dirichletHatP p (k + 1) (σ (k + 1)) (p * t) = dirichletHatP p k (σ k) t := by
  unfold dirichletHatP
  have hchar_eq : ∀ r ∈ coprimeModP p (k + 1),
      dirichletCharP p (k + 1) (p * t) r = dirichletCharP p k t (r % p ^ k) := fun r hr => by
    have hrel := totient_prime_pow_succ hp hk
    have hDk1_pos : 0 < Nat.totient (p ^ (k + 1)) := Nat.totient_pos.mpr (pow_pos hp.pos (k + 1))
    have hr_mod : r % p ^ k ∈ coprimeModP p k := coprimeModP_mem_iff.mpr ⟨
      Nat.mod_lt _ (pow_pos hp.pos k), by
        rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hr).2⟩
    have h2eq : 2 ^ dlog2ModP p (k + 1) r % p ^ k = 2 ^ dlog2ModP p k (r % p ^ k) % p ^ k := by
      have h1 := pow2ModP_dlog2ModP hp hp_odd hord2 (by omega : 1 ≤ k + 1) hr
      have h2 := pow2ModP_dlog2ModP hp hp_odd hord2 hk hr_mod
      unfold pow2ModP at h1 h2
      calc 2 ^ dlog2ModP p (k + 1) r % p ^ k
          = (2 ^ dlog2ModP p (k + 1) r % p ^ (k + 1)) % p ^ k :=
            (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : k ≤ k + 1))).symm
        _ = r % p ^ k := by rw [h1]
        _ = 2 ^ dlog2ModP p k (r % p ^ k) % p ^ k := h2.symm
    have hord_k : twoOrderP p k = Nat.totient (p ^ k) :=
      orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2 k hk
    have hdj : (dlog2ModP p (k + 1) r : ℤ) ≡ (dlog2ModP p k (r % p ^ k) : ℤ)
        [ZMOD (Nat.totient (p ^ k) : ℤ)] := by
      set a := dlog2ModP p (k + 1) r; set b := dlog2ModP p k (r % p ^ k)
      have h2u : IsUnit (2 : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr
        ((Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
          have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega).pow_right k)
      have hz : (2 : ZMod (p ^ k)) ^ a = (2 : ZMod (p ^ k)) ^ b := by
        have := (ZMod.natCast_eq_natCast_iff (2 ^ a) (2 ^ b) (p ^ k)).mpr h2eq
        push_cast at this; exact this
      have hdvd : Nat.totient (p ^ k) ∣ (max a b - min a b) := by
        rw [← hord_k]; unfold twoOrderP; refine orderOf_dvd_of_pow_eq_one ?_
        rcases le_total a b with hle | hle
        · rw [max_eq_right hle, min_eq_left hle]
          exact (h2u.pow a).mul_left_cancel (by rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hz])
        · rw [max_eq_left hle, min_eq_right hle]
          exact (h2u.pow b).mul_left_cancel (by rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hz])
      refine Int.modEq_iff_dvd.mpr ?_
      rcases le_total a b with hle | hle
      · rw [max_eq_right hle, min_eq_left hle] at hdvd; rcases hdvd with ⟨q, hq⟩
        exact ⟨q, by
          have : (b : ℤ) - (a : ℤ) = (Nat.totient (p ^ k) : ℤ) * (q : ℤ) := by
            rw [← Nat.cast_sub hle, hq]; push_cast; ring
          linarith⟩
      · rw [max_eq_left hle, min_eq_right hle] at hdvd; rcases hdvd with ⟨q, hq⟩
        exact ⟨-(q : ℤ), by
          have : (a : ℤ) - (b : ℤ) = (Nat.totient (p ^ k) : ℤ) * (q : ℤ) := by
            rw [← Nat.cast_sub hle, hq]; push_cast; ring
          linarith⟩
    unfold dirichletCharP cycRoot
    have harg : ((p * t : ℕ) : ℤ) * (dlog2ModP p (k + 1) r : ℤ) ≡
        (p : ℤ) * ((t : ℤ) * (dlog2ModP p k (r % p ^ k) : ℤ)) [ZMOD (Nat.totient (p ^ (k + 1)) : ℤ)] := by
      rcases Int.modEq_iff_dvd.mp hdj.symm with ⟨w, hw⟩
      refine Int.modEq_iff_dvd.mpr ⟨-((t : ℤ) * w), ?_⟩
      rw [hrel]; push_cast; linear_combination -(p : ℤ) * (t : ℤ) * hw
    change cycRoot (Nat.totient (p ^ (k + 1))) _ = cycRoot (Nat.totient (p ^ k)) _
    rw [cycRoot_eq_of_modEq hDk1_pos harg]
    unfold cycRoot; congr 1
    have hrelC : (Nat.totient (p ^ (k + 1)) : ℂ) = (p : ℂ) * (Nat.totient (p ^ k) : ℂ) := by
      exact_mod_cast hrel
    rw [hrelC]; push_cast
    have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp [hpc]
  rw [Finset.sum_congr rfl fun r hr => by rw [hchar_eq r hr]]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := coprimeModP p (k + 1)) (t := coprimeModP p k) (g := fun r => r % p ^ k)
    (fun r hr => coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos k), by
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hr).2⟩)
    (fun r => (σ (k + 1) r : ℂ) * dirichletCharP p k t (r % p ^ k))
  rw [← hfib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h1 : ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u),
      (σ (k + 1) r : ℂ) * dirichletCharP p k t (r % p ^ k) =
      (∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u), (σ (k + 1) r : ℂ)) *
        dirichletCharP p k t u := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
  rw [h1]; congr 1
  exact_mod_cast hproj.proj k hk u hu

/-- **Exact Dirichlet-Fourier Plancherel Identity (`0` Axioms).** -/
theorem dirichlet_plancherel_eq {p k : ℕ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k) :
    (Nat.totient (p ^ k) : ℝ) * ∑ u ∈ coprimeModP p k, (f u) ^ 2 =
      ∑ t ∈ Finset.range (Nat.totient (p ^ k)), ‖dirichletHatP p k f t‖ ^ 2 := by
  set D := Nat.totient (p ^ k)
  have hD_pos : 0 < D := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hsumC : ∑ t ∈ Finset.range D, dirichletHatP p k f t * star (dirichletHatP p k f t) =
      (D : ℂ) * ∑ u ∈ coprimeModP p k, ((f u : ℂ) * (f u : ℂ)) := by
    have hstep : ∀ t : ℕ, dirichletHatP p k f t * star (dirichletHatP p k f t) =
        ∑ u ∈ coprimeModP p k, ∑ v ∈ coprimeModP p k,
          (f u : ℂ) * (f v : ℂ) * (dirichletCharP p k t u * star (dirichletCharP p k t v)) := fun t => by
      unfold dirichletHatP
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    calc ∑ u ∈ coprimeModP p k, ∑ t ∈ Finset.range D, ∑ v ∈ coprimeModP p k,
            (f u : ℂ) * (f v : ℂ) * (dirichletCharP p k t u * star (dirichletCharP p k t v))
        = ∑ u ∈ coprimeModP p k, ∑ v ∈ coprimeModP p k,
            (f u : ℂ) * (f v : ℂ) *
              ∑ t ∈ Finset.range D, cycRoot D (((dlog2ModP p k u : ℤ) - (dlog2ModP p k v : ℤ)) * (t : ℤ)) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              congr 1; unfold dirichletCharP
              rw [← cycRoot_neg, ← cycRoot_add]; congr 1; ring
      _ = ∑ u ∈ coprimeModP p k, (f u : ℂ) * (f u : ℂ) * (D : ℂ) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [Finset.sum_eq_single u]
            · simp only [sub_self, zero_mul, cycRoot_zero, Finset.sum_const, Finset.card_range,
                nsmul_eq_mul, mul_one]
            · intro v hv hne
              rw [cycRoot_sum_orth hD_pos]
              have hlu := dlog2ModP_lt_totient hp hp_odd hord2 hk hu
              have hlv := dlog2ModP_lt_totient hp hp_odd hord2 hk hv
              have hnd : ¬ ((D : ℤ) ∣ (dlog2ModP p k u : ℤ) - (dlog2ModP p k v : ℤ)) := by
                rintro ⟨m, hm⟩
                have habs : |(dlog2ModP p k u : ℤ) - (dlog2ModP p k v : ℤ)| < (D : ℤ) := by
                  rw [abs_lt]; constructor <;> omega
                rw [hm, abs_mul, abs_of_pos (by exact_mod_cast hD_pos : (0 : ℤ) < (D : ℤ))] at habs
                have hm0 : m = 0 := by by_contra hm'; have : 1 ≤ |m| := Int.one_le_abs hm'; nlinarith
                rw [hm0, mul_zero] at hm
                have hl : dlog2ModP p k u = dlog2ModP p k v := by omega
                apply hne
                rw [← pow2ModP_dlog2ModP hp hp_odd hord2 hk hu,
                    ← pow2ModP_dlog2ModP hp hp_odd hord2 hk hv, hl]
              rw [if_neg hnd, mul_zero]
            · intro hnot; exact absurd hu hnot
      _ = (D : ℂ) * ∑ u ∈ coprimeModP p k, ((f u : ℂ) * (f u : ℂ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hre := congrArg Complex.re hsumC
  have hlhs : (∑ t ∈ Finset.range D, dirichletHatP p k f t * star (dirichletHatP p k f t)).re =
      ∑ t ∈ Finset.range D, ‖dirichletHatP p k f t‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hrhs : ((D : ℂ) * ∑ u ∈ coprimeModP p k, ((f u : ℂ) * (f u : ℂ))).re =
      (D : ℝ) * ∑ u ∈ coprimeModP p k, (f u) ^ 2 := by
    rw [show (D : ℂ) * ∑ u ∈ coprimeModP p k, ((f u : ℂ) * (f u : ℂ)) =
        (((D : ℝ) * ∑ u ∈ coprimeModP p k, (f u) ^ 2 : ℝ) : ℂ) by push_cast; simp_rw [sq]]
    exact Complex.ofReal_re _
  linarith

private lemma dirichlet_sum_sq_eq_one_add_shells {p : ℕ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hproj : IsProjectiveProbSystem p σ) :
    ∀ k : ℕ, 1 ≤ k →
      ∑ t ∈ Finset.range (Nat.totient (p ^ k)), ‖dirichletHatP p k (σ k) t‖ ^ 2 =
        1 + ∑ m ∈ Finset.Icc 1 k, primShellEnergy p m σ := by
  intro k hk
  obtain ⟨d, rfl⟩ : ∃ d, k = 1 + d := ⟨k - 1, by omega⟩
  clear hk
  induction d with
  | zero =>
      have h0 : dirichletHatP p 1 (σ 1) 0 = 1 := by
        unfold dirichletHatP dirichletCharP
        simp only [Nat.cast_zero, zero_mul, cycRoot_zero, mul_one]
        exact_mod_cast hproj.sum_one 1 le_rfl
      have hD1 : Nat.totient (p ^ 1) = p - 1 := by rw [pow_one, Nat.totient_prime hp]
      have hp2 := hp.two_le
      have hprim1 : primFreqSetP p 1 = (Finset.range (Nat.totient (p ^ 1))).erase 0 := by
        ext t
        simp only [primFreqSetP, Finset.mem_filter, Finset.mem_erase, Finset.mem_range,
          isPrimitiveFreqP, ↓reduceIte, hD1]
        constructor
        · rintro ⟨ht, h1, _⟩; exact ⟨by omega, ht⟩
        · rintro ⟨hne, ht⟩; exact ⟨ht, by omega, ht⟩
      rw [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, primShellEnergy, hprim1,
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by rw [hD1]; exact Nat.sub_pos_of_lt hp.one_lt)),
          h0, norm_one, one_pow]
  | succ d ih =>
      set k := 1 + d
      have hk1 : 1 ≤ k := by omega
      have hrel := totient_prime_pow_succ hp hk1
      have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range (Nat.totient (p ^ (k + 1))))
        (p := fun t => p ∣ t) (f := fun t => ‖dirichletHatP p (k + 1) (σ (k + 1)) t‖ ^ 2)
      have hmult : (Finset.range (Nat.totient (p ^ (k + 1)))).filter (fun t => p ∣ t) =
          (Finset.range (Nat.totient (p ^ k))).image (fun t => p * t) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hrel]
        constructor
        · rintro ⟨hs, ⟨t, rfl⟩⟩; exact ⟨t, Nat.lt_of_mul_lt_mul_left hs, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨Nat.mul_lt_mul_of_pos_left ht hp.pos, dvd_mul_right p t⟩
      have hnot_mult : (Finset.range (Nat.totient (p ^ (k + 1)))).filter (fun t => ¬ p ∣ t) =
          primFreqSetP p (k + 1) := by
        ext s; simp only [primFreqSetP, Finset.mem_filter, Finset.mem_range, isPrimitiveFreqP,
          show k + 1 ≠ 1 by omega, ↓reduceIte]
        tauto
      have hmul_sum : ∑ s ∈ (Finset.range (Nat.totient (p ^ (k + 1)))).filter (fun t => p ∣ t),
            ‖dirichletHatP p (k + 1) (σ (k + 1)) s‖ ^ 2 =
          ∑ t ∈ Finset.range (Nat.totient (p ^ k)), ‖dirichletHatP p k (σ k) t‖ ^ 2 := by
        rw [hmult, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
        exact Finset.sum_congr rfl fun t _ => by rw [dirichletHatP_pullback hp hp_odd hord2 hproj hk1]
      rw [show 1 + (d + 1) = k + 1 by omega, ← hsplit, hmul_sum, hnot_mult, ih,
          Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), primShellEnergy]
      ring

/-- **Exact Plancherel Primitive-Shell Decomposition (`0` Axioms).** -/
theorem plancherel_primShell_decomposition {p k : ℕ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hproj : IsProjectiveProbSystem p σ) (hk : 1 ≤ k) :
    (Nat.totient (p ^ k) : ℝ) * ∑ u ∈ coprimeModP p k, (σ k u) ^ 2 =
      1 + ∑ m ∈ Finset.Icc 1 k, primShellEnergy p m σ ∧
    (Nat.totient (p ^ k) : ℝ) * ∑ u ∈ coprimeModP p k, (σ k u - 1 / (Nat.totient (p ^ k) : ℝ)) ^ 2 =
      ∑ m ∈ Finset.Icc 1 k, primShellEnergy p m σ := by
  have h1 : (Nat.totient (p ^ k) : ℝ) * ∑ u ∈ coprimeModP p k, (σ k u) ^ 2 =
      1 + ∑ m ∈ Finset.Icc 1 k, primShellEnergy p m σ :=
    (dirichlet_plancherel_eq hp hp_odd hord2 hk).trans
      (dirichlet_sum_sq_eq_one_add_shells hp hp_odd hord2 hproj k hk)
  refine ⟨h1, ?_⟩
  set D : ℝ := (Nat.totient (p ^ k) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (Nat.totient_pos.mpr (pow_pos hp.pos k))
  have hcard : ((coprimeModP p k).card : ℝ) = D := by
    dsimp [D]; exact_mod_cast card_coprimeModP_eq_totient hp hk
  have hexp : ∑ u ∈ coprimeModP p k, (σ k u - 1 / D) ^ 2 =
      ∑ u ∈ coprimeModP p k, (σ k u) ^ 2 - 1 / D := by
    calc _ = ∑ u ∈ coprimeModP p k, ((σ k u) ^ 2 - 2 / D * σ k u + 1 / D ^ 2) :=
              Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ u ∈ coprimeModP p k, (σ k u) ^ 2 - 2 / D * (∑ u ∈ coprimeModP p k, σ k u) +
            ((coprimeModP p k).card : ℝ) * (1 / D ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                  Finset.sum_const, nsmul_eq_mul]
      _ = _ := by rw [hproj.sum_one k hk, hcard]; field_simp [hD_pos.ne']; ring
  rw [hexp, mul_sub, mul_one_div_cancel hD_pos.ne', h1]; ring

/-- **TV-to-Energy Lower Bound `4 TV^2 ≤ ∑_{m=1}^k E_prim(m)` (`0` Axioms).** -/
theorem four_tv_sq_le_sum_primShellEnergy {p k : ℕ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hproj : IsProjectiveProbSystem p σ) (hk : 1 ≤ k) :
    4 * (finsetTV p k (σ k)) ^ 2 ≤ ∑ m ∈ Finset.Icc 1 k, primShellEnergy p m σ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (coprimeModP p k)
    (fun _ => (1 : ℝ))
    (fun u => |σ k u - 1 / ((coprimeModP p k).card : ℝ)|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hcard : ((coprimeModP p k).card : ℝ) = (Nat.totient (p ^ k) : ℝ) := by
    exact_mod_cast card_coprimeModP_eq_totient hp hk
  have hdecomp := (plancherel_primShell_decomposition hp hp_odd hord2 hproj hk).2
  unfold finsetTV
  rw [← hcard] at hdecomp
  have hlhs : 4 * (1 / 2 * ∑ u ∈ coprimeModP p k, |σ k u - 1 / ((coprimeModP p k).card : ℝ)|) ^ 2 =
      (∑ u ∈ coprimeModP p k, |σ k u - 1 / ((coprimeModP p k).card : ℝ)|) ^ 2 := by ring
  rw [hlhs]; exact hcs.trans_eq hdecomp

/-- **Young-Plancherel Primitive-Shell Energy Ceiling (`0` Axioms).** -/
theorem young_plancherel_primShell_ceiling {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hα : 0 < α) (hμ : 0 < μ) (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u) (hk : 1 ≤ k) :
    1 + ∑ m ∈ Finset.Icc 1 k, primShellEnergy p m σ ≤
      (Nat.totient (p ^ k) : ℝ) *
        (((1 - (2 : ℝ) ^ (-α)) / (1 + (2 : ℝ) ^ (-α))) *
          ((1 + (2 : ℝ) ^ (-(Nat.totient (p ^ k) : ℝ) * α)) /
            (1 - (2 : ℝ) ^ (-(Nat.totient (p ^ k) : ℝ) * α)))) := by
  rw [← (plancherel_primShell_decomposition hp hp_odd hord2 hproj hk).1]
  have hord : twoOrderP p k = Nat.totient (p ^ k) :=
    orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2 k hk
  have hb := sigma_l2_sum_le_closed_form hp hp_odd hc hα hμ hproj heq hk
  rw [hord] at hb
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

/-! ## 2. Universal `TV → KL` & `TV → L^q(Haar)` Lower Bounds -/

lemma tv_partition_identities {p k : ℕ} {P : ℕ → ℝ}
    (hp : p.Prime) (hk : 1 ≤ k)
    (hnn : ∀ u ∈ coprimeModP p k, 0 ≤ P u)
    (hsum : ∑ u ∈ coprimeModP p k, P u = 1) :
    let S := coprimeModP p k
    let D : ℝ := (S.card : ℝ)
    let A := S.filter (fun u => 1 / D ≤ P u)
    let _B := S.filter (fun u => P u < 1 / D)
    let pA := ∑ u ∈ A, P u
    let uA := (A.card : ℝ) / D
    0 < D ∧ A.Nonempty ∧ 0 < uA ∧ uA ≤ 1 ∧
    finsetTV p k P = pA - uA ∧ finsetTV p k P < 1 ∧
    uA ≤ 1 - finsetTV p k P ∧ finsetTV p k P ≤ pA := by
  intro S D A B pA uA
  have hD_pos : 0 < D := Nat.cast_pos.mpr (coprimeModP_nonempty hp hk).card_pos
  have hdisj : A.card + B.card = S.card := by
    simpa only [A, B, not_le] using Finset.card_filter_add_card_filter_not (s := S) (p := fun u => 1 / D ≤ P u)
  have hpsum : pA + ∑ u ∈ B, P u = 1 := by
    simpa only [A, B, pA, not_le] using (Finset.sum_filter_add_sum_filter_not S (fun u => 1 / D ≤ P u) P).trans hsum
  have hA_ne : A.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hB_eq : B = S := by
      have : A.card = 0 := by rw [hemp]; simp
      refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (by omega)
    have hlt : ∑ u ∈ B, P u < ∑ _u ∈ B, (1 / D) :=
      Finset.sum_lt_sum_of_nonempty (by rw [hB_eq]; exact coprimeModP_nonempty hp hk)
        (fun u hu => (Finset.mem_filter.mp hu).2)
    rw [Finset.sum_const, nsmul_eq_mul, hB_eq, mul_one_div_cancel hD_pos.ne', hsum] at hlt
    exact lt_irrefl 1 hlt
  have hpos_sum : ∑ u ∈ A, |P u - 1 / D| = pA - uA := by
    rw [Finset.sum_congr rfl fun u hu => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hu).2),
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hneg_sum : ∑ u ∈ B, |P u - 1 / D| = (1 - uA) - (1 - pA) := by
    rw [Finset.sum_congr rfl fun u hu => abs_of_neg (sub_neg.mpr (Finset.mem_filter.mp hu).2)]
    simp only [neg_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hB_card : (B.card : ℝ) / D = 1 - uA := by
      have : (A.card : ℝ) + (B.card : ℝ) = D := by dsimp [D]; exact_mod_cast hdisj
      dsimp [uA]; field_simp [hD_pos.ne']; linarith
    rw [hB_card]; linarith
  have htv_eq : finsetTV p k P = pA - uA := by
    unfold finsetTV
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun u => 1 / D ≤ P u) (fun u => |P u - 1 / D|)
    simp only [not_le] at hsplit
    rw [← hsplit, hpos_sum, hneg_sum]; ring
  have huA_pos : 0 < uA := div_pos (by exact_mod_cast hA_ne.card_pos) hD_pos
  have huA_le1 : uA ≤ 1 := (div_le_one hD_pos).mpr (by dsimp [D]; exact_mod_cast Finset.card_filter_le S _)
  have hpA_le1 : pA ≤ 1 := by
    have : 0 ≤ ∑ u ∈ B, P u := Finset.sum_nonneg fun u hu => hnn u (Finset.mem_filter.mp hu).1
    linarith
  exact ⟨hD_pos, hA_ne, huA_pos, huA_le1, htv_eq, by linarith, by linarith, by linarith⟩

/-- **Universal `TV → KL` Lower Bound (`0` Axioms):**
For `1/2 ≤ finsetTV p k P`, `TV * log (TV / (1 - TV)) - 1 ≤ haarKL p k P`. -/
theorem haarKL_ge_tv_log_bound {p k : ℕ} {P : ℕ → ℝ}
    (hp : p.Prime) (hk : 1 ≤ k)
    (hnn : ∀ u ∈ coprimeModP p k, 0 ≤ P u)
    (hsum : ∑ u ∈ coprimeModP p k, P u = 1)
    (htv_half : 1 / 2 ≤ finsetTV p k P) :
    finsetTV p k P * Real.log (finsetTV p k P / (1 - finsetTV p k P)) - 1 ≤ haarKL p k P := by
  set S := coprimeModP p k
  set D : ℝ := (S.card : ℝ)
  set A := S.filter (fun u => 1 / D ≤ P u)
  set B := S.filter (fun u => P u < 1 / D)
  set pA := ∑ u ∈ A, P u
  set uA := (A.card : ℝ) / D
  obtain ⟨hD_pos, hA_ne, huA_pos, huA_le1, htv_eq, htv_lt1, huA_le, htv_le_pA⟩ :=
    tv_partition_identities hp hk hnn hsum
  have h1mtv_pos : 0 < 1 - finsetTV p k P := sub_pos.mpr htv_lt1
  have hlog_eq : haarKL p k P = ∑ u ∈ S, P u * Real.log (D * P u) := by
    unfold haarKL shannonEntropy Real.negMulLog
    have hsplit : ∑ u ∈ S, P u * Real.log (D * P u) =
        ∑ u ∈ S, (P u * Real.log D + P u * Real.log (P u)) := Finset.sum_congr rfl fun u hu => by
      rcases eq_or_lt_of_le (hnn u hu) with h0 | hp'
      · simp [← h0]
      · rw [Real.log_mul hD_pos.ne' hp'.ne']; ring
    rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, sub_eq_add_neg]
    dsimp only [D, S]; congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hA_lb : pA * Real.log (pA / uA) ≤ ∑ u ∈ A, P u * Real.log (D * P u) := by
    have hpA_pos : 0 < pA := by linarith
    have hc := condHaarKL_nonneg hA_ne (P := fun u => P u / pA)
      (fun u hu => div_nonneg (hnn u (Finset.mem_filter.mp hu).1) hpA_pos.le)
      (by rw [← Finset.sum_div, div_self hpA_pos.ne'])
    have hrew : ∑ u ∈ A, P u * Real.log (D * P u) =
        pA * Real.log (pA / uA) + pA * condHaarKL A (fun u => P u / pA) := by
      unfold condHaarKL shannonEntropy Real.negMulLog
      have hterm : ∀ u ∈ A, P u * Real.log (D * P u) =
          P u * Real.log (pA / uA) + P u * Real.log ((A.card : ℝ) * (P u / pA)) := fun u hu => by
        have hpu : 0 < P u := lt_of_lt_of_le (div_pos one_pos hD_pos) (Finset.mem_filter.mp hu).2
        have hmul_arg : (pA / uA) * ((A.card : ℝ) * (P u / pA)) = D * P u := by
          dsimp [uA]; field_simp [hD_pos.ne', hpA_pos.ne', (show (A.card : ℝ) ≠ 0 by exact_mod_cast hA_ne.card_pos.ne')]
        rw [← mul_add, ← Real.log_mul (div_pos hpA_pos huA_pos).ne' (by positivity), hmul_arg]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      have h2 : ∑ u ∈ A, P u * Real.log ((A.card : ℝ) * (P u / pA)) =
          pA * ∑ u ∈ A, (P u / pA) * (Real.log (A.card : ℝ) + Real.log (P u / pA)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => ?_
        have hpu : 0 < P u := lt_of_lt_of_le (div_pos one_pos hD_pos) (Finset.mem_filter.mp hu).2
        rw [Real.log_mul (by exact_mod_cast hA_ne.card_pos.ne') (div_pos hpu hpA_pos).ne']
        field_simp [hpA_pos.ne']
      rw [h2]; congr 1
      have hlin : ∑ u ∈ A, (P u / pA) * (Real.log (A.card : ℝ) + Real.log (P u / pA)) =
          ∑ u ∈ A, (P u / pA) * Real.log (A.card : ℝ) +
          ∑ u ∈ A, (P u / pA) * Real.log (P u / pA) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
      rw [hlin, ← Finset.sum_mul, ← Finset.sum_div, div_self hpA_pos.ne', one_mul, sub_eq_add_neg]
      congr 1
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith [mul_nonneg hpA_pos.le hc]
  have hB_lb : (-1 : ℝ) ≤ ∑ u ∈ B, P u * Real.log (D * P u) := by
    have h1 : ∀ u ∈ B, -(1 / D) ≤ P u * Real.log (D * P u) := fun u hu => by
      rcases eq_or_lt_of_le (hnn u (Finset.mem_filter.mp hu).1) with h0 | hpu
      · rw [← h0]; simp; positivity
      · have hy := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hD_pos hpu))
        rw [Real.log_inv] at hy
        have hDP_pos : 0 < D * P u := mul_pos hD_pos hpu
        have hmul := mul_le_mul_of_nonneg_left hy hDP_pos.le
        rw [mul_sub, mul_inv_cancel₀ hDP_pos.ne', mul_one] at hmul
        have hdiv := div_le_div_of_nonneg_right hmul hD_pos.le
        have h_eq1 : (D * P u * -Real.log (D * P u)) / D = -(P u * Real.log (D * P u)) := by
          rw [show D * P u * -Real.log (D * P u) = -(P u * Real.log (D * P u)) * D by ring,
              mul_div_cancel_right₀ _ hD_pos.ne']
        have h_eq2 : (1 - D * P u) / D = 1 / D - P u := by
          rw [sub_div, mul_div_cancel_left₀ _ hD_pos.ne']
        have hPu_nn : 0 ≤ P u := hnn u (Finset.mem_filter.mp hu).1
        linarith
    have hs := Finset.sum_le_sum h1
    rw [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one_div] at hs
    have hB_le : (B.card : ℝ) / D ≤ 1 :=
      (div_le_one hD_pos).mpr (Nat.cast_le.mpr (Finset.card_filter_le S _))
    linarith
  have hlog_mono : finsetTV p k P * Real.log (finsetTV p k P / (1 - finsetTV p k P)) ≤
      pA * Real.log (pA / uA) := by
    have hrat_ge1 : 1 ≤ finsetTV p k P / (1 - finsetTV p k P) :=
      (one_le_div h1mtv_pos).mpr (by linarith)
    have hrat_le : finsetTV p k P / (1 - finsetTV p k P) ≤ pA / uA :=
      div_le_div₀ (by linarith) htv_le_pA huA_pos huA_le
    have hl1 : Real.log (finsetTV p k P / (1 - finsetTV p k P)) ≤ Real.log (pA / uA) :=
      Real.log_le_log (by positivity) hrat_le
    have hlog_nn : 0 ≤ Real.log (finsetTV p k P / (1 - finsetTV p k P)) :=
      Real.log_nonneg hrat_ge1
    calc finsetTV p k P * Real.log (finsetTV p k P / (1 - finsetTV p k P))
        ≤ pA * Real.log (finsetTV p k P / (1 - finsetTV p k P)) :=
            mul_le_mul_of_nonneg_right htv_le_pA hlog_nn
      _ ≤ pA * Real.log (pA / uA) := mul_le_mul_of_nonneg_left hl1 (by linarith)
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun u => 1 / D ≤ P u) (fun u => P u * Real.log (D * P u))
  simp only [not_le] at hsplit
  linarith [hlog_eq, hsplit, hA_lb, hB_lb, hlog_mono]

/-- **Universal `TV → L^q(Haar)` Lower Bound (`0` Axioms, All `q > 1`).** -/
theorem haarLq_ge_tv_power_bound {p k : ℕ} {q : ℝ} {P : ℕ → ℝ}
    (hp : p.Prime) (hk : 1 ≤ k) (hq : 1 < q)
    (hnn : ∀ u ∈ coprimeModP p k, 0 ≤ P u)
    (hsum : ∑ u ∈ coprimeModP p k, P u = 1) :
    (finsetTV p k P) ^ q / (1 - finsetTV p k P) ^ (q - 1) ≤
      ((coprimeModP p k).card : ℝ) ^ (q - 1) * ∑ u ∈ coprimeModP p k, (P u) ^ q := by
  set S := coprimeModP p k
  set D : ℝ := (S.card : ℝ)
  set A := S.filter (fun u => 1 / D ≤ P u)
  set pA := ∑ u ∈ A, P u
  set uA := (A.card : ℝ) / D
  obtain ⟨hD_pos, hA_ne, huA_pos, _, htv_eq, htv_lt1, huA_le, htv_le_pA⟩ :=
    tv_partition_identities hp hk hnn hsum
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA_ne.card_pos
  have hjensen := (convexOn_rpow hq.le).map_sum_le
    (t := A) (w := fun _ => (1 / (A.card : ℝ))) (p := P)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hA_pos.ne'])
    (fun u hu => hnn u (Finset.mem_filter.mp hu).1)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have htv_nn : 0 ≤ finsetTV p k P :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hpow_split : (1 / (A.card : ℝ) * pA) ^ q = pA ^ q / (A.card : ℝ) ^ q := by
    rw [one_div_mul_eq_div, Real.div_rpow (htv_nn.trans htv_le_pA) hA_pos.le]
  rw [hpow_split] at hjensen
  have hA_le : pA ^ q / (A.card : ℝ) ^ (q - 1) ≤ ∑ u ∈ A, (P u) ^ q := by
    have hm := mul_le_mul_of_nonneg_left hjensen hA_pos.le
    have hl : (A.card : ℝ) * (pA ^ q / (A.card : ℝ) ^ q) = pA ^ q / (A.card : ℝ) ^ (q - 1) := by
      rw [Real.rpow_sub hA_pos, Real.rpow_one]; field_simp [hA_pos.ne']
    have hr : (A.card : ℝ) * (1 / (A.card : ℝ) * ∑ u ∈ A, (P u) ^ q) = ∑ u ∈ A, (P u) ^ q := by
      field_simp [hA_pos.ne']
    linarith
  have hsub_sum : ∑ u ∈ A, (P u) ^ q ≤ ∑ u ∈ S, (P u) ^ q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun u hu _ =>
      Real.rpow_nonneg (hnn u hu) _
  have huA_eq : D ^ (q - 1) * (pA ^ q / (A.card : ℝ) ^ (q - 1)) = pA ^ q / uA ^ (q - 1) := by
    dsimp [uA]; rw [Real.div_rpow hA_pos.le hD_pos.le]
    have hAq : (A.card : ℝ) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hA_pos (q - 1)).ne'
    have hDq : D ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hD_pos (q - 1)).ne'
    rw [div_div_eq_mul_div, mul_div_assoc', mul_comm (pA ^ q) (D ^ (q - 1)), mul_div_assoc]
  have hnum : (finsetTV p k P) ^ q ≤ pA ^ q := Real.rpow_le_rpow htv_nn htv_le_pA (by linarith)
  have hden : uA ^ (q - 1) ≤ (1 - finsetTV p k P) ^ (q - 1) :=
    Real.rpow_le_rpow huA_pos.le huA_le (by linarith)
  calc (finsetTV p k P) ^ q / (1 - finsetTV p k P) ^ (q - 1)
      ≤ pA ^ q / uA ^ (q - 1) :=
          div_le_div₀ (Real.rpow_nonneg (htv_nn.trans htv_le_pA) _) hnum (Real.rpow_pos_of_pos huA_pos _) hden
    _ = D ^ (q - 1) * (pA ^ q / (A.card : ℝ) ^ (q - 1)) := huA_eq.symm
    _ ≤ D ^ (q - 1) * ∑ u ∈ S, (P u) ^ q :=
          mul_le_mul_of_nonneg_left (hA_le.trans hsub_sum) (Real.rpow_nonneg hD_pos.le _)

end

end CollatzAnalytic.KrasikovPlancherelEnergyBase

/- APAF Bioinformatics | KrasikovPlancherelEnergyBase.lean | Approved | 2026-12-24 -/
