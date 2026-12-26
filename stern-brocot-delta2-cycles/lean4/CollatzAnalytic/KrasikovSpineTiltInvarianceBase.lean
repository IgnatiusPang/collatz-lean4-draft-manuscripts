/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import CollatzAnalytic.KrasikovRank1PullbackJensenNoGoAndKPDualityCore

/-!
# Spine-Tilt Renewal Invariance Base (`SB #677` Base)

Unconditional Side-A universal corollaries of `#670` (`W3-C1`) across every odd prime `p` with
`orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`, every `α > 0`, every `M ≥ 1`, and every `q > 0`
(zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy
`#613`/`#614`/`#689` hubs; `collatz_conjecture_closed = false`):

1. `normalizedSyracuseDensity_pos_of_ord2`: strict positivity on `coprimeModP p (1 + M)`.
2. `stepMass_eq_h1`: `∑ v, klNormStepEntry p 1 α (2 + M) u v = h_1(u % p^2)`.
3. `pureJensenWeight_step1_proj`: exact mod-`p` projection `W_1^{(q)}(v) = W_1^{(q)}(v % p)`.
4. `spine_tilt_renewal_ratio_invariant`: `E_u[T_{M, q}(u)] / M_M(q) = spineTiltRatio p α q`.
5. `thetaQ_mem_Ioc_and_renewal_factorisation`: `0 < Θ_q(u) ≤ 1`, `tiltQ` normalisation, and
   `M_{M+1}(q) / M_M(q) = spineTiltRatio p α q * E_{Q_{M, q}}[Θ_q(u)]`.
-/

namespace CollatzAnalytic.KrasikovSpineTiltInvarianceAndBulkDecouplingCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovNegativeMomentElevationAndBootstrapCore
open CollatzAnalytic.KrasikovRank1OdometerPullbackBase
open CollatzAnalytic.KrasikovRank1PullbackJensenNoGoAndKPDualityCore

/-! ## 1. Definitions: Spine-Tilt Kernel, Jensen Defect & `M`-Invariant Constant -/

/-- One-step transition mass `S(u) = ∑_{v ∈ R_{1 + M}} K_{2 + M}(u, v) / λ_p(α)`. -/
def stepMass (p : ℕ) (α : ℝ) (M u : ℕ) : ℝ :=
  ∑ v ∈ coprimeModP p (1 + M), klNormStepEntry p 1 α (2 + M) u v

/-- Un-Jensen'd one-step spine term `T_{M, q}(u) = S(u)^{-(q+1)} ∑_v (K/λ) h_M(v)^{-q}`. -/
def spineTerm (p : ℕ) (α : ℝ) (M : ℕ) (q : ℝ) (u : ℕ) : ℝ :=
  (stepMass p α M u) ^ (-(q + 1)) *
    ∑ v ∈ coprimeModP p (1 + M),
      klNormStepEntry p 1 α (2 + M) u v * (normalizedSyracuseDensity p 1 α M v) ^ (-q)

/-- One-step power-mean Jensen defect `Θ_q(u) = h_{M+1}(u)^{-q} / T_{M, q}(u)`. -/
def thetaQ (p : ℕ) (α : ℝ) (M : ℕ) (q : ℝ) (u : ℕ) : ℝ :=
  (normalizedSyracuseDensity p 1 α (M + 1) u) ^ (-q) / spineTerm p α M q u

/-- Tilted spine probability weight `Q_{M, q}(u) ∝ T_{M, q}(u)` on `R_{2 + M}`. -/
def tiltQ (p : ℕ) (α : ℝ) (M : ℕ) (q : ℝ) (u : ℕ) : ℝ :=
  spineTerm p α M q u / ∑ u' ∈ coprimeModP p (2 + M), spineTerm p α M q u'

/-- `M`-independent `#670 W3-C1` spine-tilt renewal constant `M̃_1(p, α, q)`. -/
def spineTiltRatio (p : ℕ) (α q : ℝ) : ℝ :=
  (∑ r₀ ∈ Finset.Icc 1 (p - 1), (2 : ℝ) ^ (q * α * (r₀ : ℝ)) *
      pureJensenWeight p α 0 1 q (rank1Coord p 0 r₀ 0)) /
    ∑ r₀ ∈ Finset.Icc 1 (p - 1), (2 : ℝ) ^ (q * α * (r₀ : ℝ))

/-! ## 2. Positivity, Row-Sum Projection & `W_1^{(q)}` Mod-`p` Invariance -/

private lemma kirchhoffLamP_pos_loc {p : ℕ} {α : ℝ} (hp : p.Prime) (hα : 0 < α) :
    0 < kirchhoffLamP p α := by
  unfold kirchhoffLamP
  exact div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _)
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα))

lemma normalizedSyracuseDensity_pos_of_ord2 {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hα : 0 < α) :
    ∀ M : ℕ, ∀ r ∈ coprimeModP p (1 + M), 0 < normalizedSyracuseDensity p 1 α M r := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => hp.not_dvd_one (Int.natCast_dvd.mp h)
  have hlam := kirchhoffLamP_pos_loc hp hα
  intro M; induction M with
  | zero => intro _ _; unfold normalizedSyracuseDensity; simp [klLiftIter]
  | succ M ih =>
      intro r hr
      have hord : orderOf (2 : ZMod (p ^ (2 + M))) = Nat.totient (p ^ (2 + M)) :=
        orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2 (2 + M) (by omega)
      have hrec : normalizedSyracuseDensity p 1 α (M + 1) r =
          ∑ v ∈ coprimeModP p (1 + M),
            klNormStepEntry p 1 α (2 + M) r v * normalizedSyracuseDensity p 1 α M v := by
        unfold normalizedSyracuseDensity klNormStepEntry
        have heq : klLiftIter p 1 α 1 (fun _ => 1) (M + 1) r =
            ∑ v ∈ coprimeModP p (1 + M),
              klMatrixCoeff p 1 (2 + M) α r v * klLiftIter p 1 α 1 (fun _ => 1) M v := by
          change klCycleSum p 1 (1 + M + 1) α (klLiftIter p 1 α 1 (fun _ => 1) M) r = _
          rw [klCycleSum_eq_sum_klMatrixCoeff, show 1 + M + 1 = 2 + M by omega,
              show 2 + M - 1 = 1 + M by omega]
        rw [heq, Finset.sum_div, pow_succ]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hrec]
      have hne : (coprimeModP p (1 + M)).Nonempty :=
        ⟨1, coprimeModP_mem_iff.mpr ⟨one_lt_pow₀ hp.one_lt (by omega), by
          rw [Nat.mod_eq_of_lt hp.one_lt]; decide⟩⟩
      exact Finset.sum_pos (fun v hv => mul_pos
        (div_pos (klMatrixCoeff_pos_of_orderOf_eq_totient hp hp_odd hc1 (by omega) hα hord
          (by rwa [show 2 + M = 1 + (M + 1) by omega]) (by rwa [show 2 + M - 1 = 1 + M by omega])) hlam)
        (ih v hv)) hne

private lemma klIterKernel_one_eq {p k₀ r' w : ℕ} {α : ℝ} (hw : w ∈ coprimeModP p k₀) :
    klIterKernel p 1 α k₀ 1 r' w = klNormStepEntry p 1 α (k₀ + 1) r' w := by
  simp only [klIterKernel, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single w]
  · simp
  · intro s _ hne; simp [hne]
  · intro hn; exact (hn hw).elim

lemma stepMass_eq_h1 {p M u : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hu : u ∈ coprimeModP p (2 + M)) :
    stepMass p α M u = normalizedSyracuseDensity p 1 α 1 (u % p ^ 2) := by
  have hu' : u ∈ coprimeModP p (1 + M + 1) := by rwa [show 1 + M + 1 = 2 + M by omega]
  have h := klIterKernel_row_sum_eq (m_in := M) (r := 1) hp hp_odd hα hu'
  unfold stepMass
  have heq : ∑ v ∈ coprimeModP p (1 + M), klNormStepEntry p 1 α (2 + M) u v =
      ∑ v ∈ coprimeModP p (1 + M), klIterKernel p 1 α (1 + M) 1 u v :=
    Finset.sum_congr rfl fun v hv => by
      rw [klIterKernel_one_eq hv, show 1 + M + 1 = 2 + M by omega]
  rw [heq, h]

private lemma oddChildModP_mod_sq_eq {p M v : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    oddChildModP p 1 (2 + M) v % p ^ 2 = oddChildModP p 1 2 (v % p) := by
  have hcop2 : IsCoprime ((p ^ 2 : ℕ) : ℤ) (2 : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using (coprime_two_pow_p hp_odd).symm)
  have h1 := two_mul_oddChildModP_modEq_bm (p := p) (k := 2 + M) (u := v) (c := 1) hp hp_odd
  have h2 := two_mul_oddChildModP_modEq_bm (p := p) (k := 2) (u := v % p) (c := 1) hp hp_odd
  have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ ((p ^ (2 + M) : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (by omega : 2 ≤ 2 + M))
  have hv_m : (p : ℤ) * (v : ℤ) + 1 ≡ (p : ℤ) * ((v % p : ℕ) : ℤ) + 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ⟨-((v / p : ℕ) : ℤ), ?_⟩
    have hdmZ : (v % p : ℤ) + (p : ℤ) * (v / p : ℤ) = (v : ℤ) := by exact_mod_cast Nat.mod_add_div v p
    push_cast; linear_combination (p : ℤ) * hdmZ
  rcases Int.modEq_iff_dvd.mp (((h1.of_dvd hdvd).trans hv_m).trans h2.symm) with ⟨q, hq⟩
  have hdv : ((p ^ 2 : ℕ) : ℤ) ∣
      (oddChildModP p 1 2 (v % p) : ℤ) - (oddChildModP p 1 (2 + M) v : ℤ) :=
    hcop2.dvd_of_dvd_mul_left ⟨q, by linarith⟩
  have hm := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdv)
  change oddChildModP p 1 (2 + M) v % p ^ 2 = oddChildModP p 1 2 (v % p) % p ^ 2 at hm
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => hp.not_dvd_one (Int.natCast_dvd.mp h)
  rwa [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (oddChildModP_mem hp hp_odd hc1 (by omega))).1] at hm

private lemma mul2PowP_sum_unique_col {p k j s : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hk : 1 ≤ k) (hs : s ∈ coprimeModP p k) (g : ℕ → ℝ) :
    ∑ r ∈ coprimeModP p k, (if s = mul2PowP p k j r then g r else 0) =
      g ((s * (((p ^ k + 1) / 2) ^ j)) % p ^ k) := by
  let inv : ℕ := (s * ((p ^ k + 1) / 2) ^ j) % p ^ k
  have h2inv : (2 * ((p ^ k + 1) / 2)) % p ^ k = 1 := by
    rw [show 2 * ((p ^ k + 1) / 2) = p ^ k + 1 from two_mul_inv2_pow_p hp_odd (k := k),
        Nat.add_mod_left, Nat.mod_eq_of_lt (one_lt_pow₀ hp.one_lt (by omega))]
  have h2j_inv : (2 ^ j * ((p ^ k + 1) / 2) ^ j) % p ^ k = 1 := by
    rw [← mul_pow, Nat.pow_mod, h2inv, one_pow, Nat.mod_eq_of_lt (one_lt_pow₀ hp.one_lt (by omega))]
  have hinv_mem : inv ∈ coprimeModP p k := by
    rw [coprimeModP_mem_iff]
    refine ⟨Nat.mod_lt _ (pow_pos hp.pos k), ?_⟩
    dsimp [inv]; rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
    intro hz
    rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz) with h1 | h2
    · exact (coprimeModP_mem_iff.mp hs).2 (Nat.mod_eq_zero_of_dvd h1)
    · have hm1 := Nat.mod_mod_of_dvd (2 ^ j * ((p ^ k + 1) / 2) ^ j) (dvd_pow_self p (by omega : k ≠ 0))
      rw [h2j_inv, Nat.mod_eq_of_lt hp.one_lt, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2 _)] at hm1
      exact absurd hm1 (by decide)
  have hhit : mul2PowP p k j inv = s := by
    unfold mul2PowP; dsimp [inv]
    rw [Nat.mul_mod_mod, show 2 ^ j * (s * ((p ^ k + 1) / 2) ^ j) =
          s * (2 ^ j * ((p ^ k + 1) / 2) ^ j) by ring,
        Nat.mul_mod, h2j_inv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hs).1]
  rw [Finset.sum_eq_single inv]
  · simp [hhit]; rfl
  · intro r hr hne; refine ite_eq_right fun h => hne ?_
    have hr1 : (r * (2 ^ j * ((p ^ k + 1) / 2) ^ j)) % p ^ k = r := by
      rw [Nat.mul_mod, h2j_inv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr).1]
    have hmul : (s * ((p ^ k + 1) / 2) ^ j) % p ^ k =
        (mul2PowP p k j r * ((p ^ k + 1) / 2) ^ j) % p ^ k := by rw [← h]
    have hrhs : (mul2PowP p k j r * ((p ^ k + 1) / 2) ^ j) % p ^ k = r := by
      unfold mul2PowP
      rw [Nat.mod_mul_mod, show 2 ^ j * r * ((p ^ k + 1) / 2) ^ j =
            r * (2 ^ j * ((p ^ k + 1) / 2) ^ j) by ring, hr1]
    exact (hmul.trans hrhs).symm
  · intro hn; exact (hn hinv_mem).elim

private lemma inv_mul_mod_sq_eq {p M j s : ℕ} (_hp : p.Prime) (hp_odd : p % 2 = 1) :
    ((s * ((p ^ (2 + M) + 1) / 2) ^ j) % p ^ (2 + M)) % p ^ 2 =
      ((s % p ^ 2) * ((p ^ 2 + 1) / 2) ^ j) % p ^ 2 := by
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : 2 ≤ 2 + M))]
  have h2a_eq : (2 : ℤ) * (((p ^ (2 + M) + 1) / 2 : ℕ) : ℤ) =
      ((p ^ 2 : ℕ) : ℤ) * ((p ^ M : ℕ) : ℤ) + 1 := by
    have h1 : (2 : ℤ) * (((p ^ (2 + M) + 1) / 2 : ℕ) : ℤ) = ((p ^ (2 + M) : ℕ) : ℤ) + 1 := by
      exact_mod_cast two_mul_inv2_pow_p hp_odd (k := 2 + M)
    have h2 : ((p ^ (2 + M) : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) * ((p ^ M : ℕ) : ℤ) := by
      exact_mod_cast pow_add p 2 M
    linarith
  have h2b_eq : (2 : ℤ) * (((p ^ 2 + 1) / 2 : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := 2)
  have h2a : (2 : ℤ) * (((p ^ (2 + M) + 1) / 2 : ℕ) : ℤ) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-((p ^ M : ℕ) : ℤ), by linarith⟩
  have h2b : (2 : ℤ) * (((p ^ 2 + 1) / 2 : ℕ) : ℤ) ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-1, by linarith⟩
  have hcop2 : IsCoprime ((p ^ 2 : ℕ) : ℤ) (2 : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using (coprime_two_pow_p hp_odd).symm)
  have hinv_eq : ((p ^ (2 + M) + 1) / 2) % p ^ 2 = ((p ^ 2 + 1) / 2) % p ^ 2 := by
    rcases Int.modEq_iff_dvd.mp (h2a.trans h2b.symm) with ⟨q, hq⟩
    have hd : ((p ^ 2 : ℕ) : ℤ) ∣ (((p ^ 2 + 1) / 2 : ℕ) : ℤ) - (((p ^ (2 + M) + 1) / 2 : ℕ) : ℤ) :=
      hcop2.dvd_of_dvd_mul_left ⟨q, by linarith⟩
    exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd)
  rw [Nat.mul_mod, Nat.pow_mod, hinv_eq, ← Nat.pow_mod, ← Nat.mul_mod, Nat.mod_mul_mod]

private lemma sum_col_klMatrixCoeff {p k s : ℕ} {α : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hα : 0 < α) (hk : 2 ≤ k) (g : ℕ → ℝ) :
    ∑ r ∈ coprimeModP p k, klMatrixCoeff p 1 k α r s * g r =
      (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * α))⁻¹ *
        ∑ j ∈ Finset.range (Nat.totient (p ^ k)),
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            g ((oddChildModP p 1 k s * ((p ^ k + 1) / 2) ^ j) % p ^ k) := by
  have _ := hα
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => hp.not_dvd_one (Int.natCast_dvd.mp h)
  have hch : oddChildModP p 1 k s ∈ coprimeModP p k :=
    oddChildModP_mem (p := p) (c := 1) (k := k) (r₀ := s) hp hp_odd hc1 hk
  have hrew : ∀ r : ℕ, klMatrixCoeff p 1 k α r s * g r =
      (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * α))⁻¹ *
        ∑ j ∈ Finset.range (Nat.totient (p ^ k)),
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            (if oddChildModP p 1 k s = mul2PowP p k j r then g r else 0) := fun r => by
    unfold klMatrixCoeff
    rw [mul_assoc, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : oddChildModP p 1 k s = mul2PowP p k j r <;> simp [h]
  simp_rw [hrew, ← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, mul2PowP_sum_unique_col hp hp_odd (by omega) hch g]

private lemma geom_period_collapse (d m : ℕ) (α c : ℝ) (f1 f2 : ℕ → ℝ)
    (hd : 0 < d) (hα : 0 < α) (hm : 0 < m)
    (hper : ∀ t i : ℕ, f1 (t * d + i) = f2 i) :
    (1 - (2 : ℝ) ^ (-((m * d : ℕ) : ℝ) * α))⁻¹ *
        ∑ j ∈ Finset.range (m * d), (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * c * f1 j =
      (1 - (2 : ℝ) ^ (-((d : ℕ) : ℝ) * α))⁻¹ *
        ∑ i ∈ Finset.range d, (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) * c * f2 i := by
  set x : ℝ := (2 : ℝ) ^ (-((d : ℕ) : ℝ) * α)
  set S_d : ℝ := ∑ i ∈ Finset.range d, (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) * c * f2 i
  have hx_lt : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; nlinarith)
  have hxq : x ^ m = (2 : ℝ) ^ (-((m * d : ℕ) : ℝ) * α) := by
    dsimp [x]; rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; ring
  have hxm_lt : x ^ m < 1 := by
    rw [hxq]; refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
    have : (0 : ℝ) < ((m * d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm hd); nlinarith
  have hblk : ∀ n : ℕ,
      ∑ j ∈ Finset.range (n * d), (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * c * f1 j =
        (∑ t ∈ Finset.range n, x ^ t) * S_d := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [show (n + 1) * d = n * d + d by ring, Finset.sum_range_add, Finset.sum_range_succ,
            add_mul, ih]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [hper n i]
        have hx_n : x ^ n = (2 : ℝ) ^ (-((n * d : ℕ) : ℝ) * α) := by
          dsimp [x]; rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; push_cast; ring
        have hp_add : (2 : ℝ) ^ (-((n * d + i : ℕ) : ℝ) * α) =
            (2 : ℝ) ^ (-((n * d : ℕ) : ℝ) * α) * (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
        rw [hp_add, hx_n]; ring
  rw [hblk m, geom_sum_eq hx_lt.ne, ← hxq]
  field_simp [(sub_pos.mpr hxm_lt).ne', (sub_pos.mpr hx_lt).ne', (sub_neg.mpr hx_lt).ne]; ring

private lemma inv2_pow_totient_sq_mod {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (((p ^ 2 + 1) / 2) ^ Nat.totient (p ^ 2)) % p ^ 2 = 1 := by
  set d := Nat.totient (p ^ 2)
  have h2d : (2 ^ d) % p ^ 2 = 1 := by
    have hm := Nat.ModEq.pow_totient (coprime_two_pow_p (p := p) (k := 2) hp_odd)
    change 2 ^ d % p ^ 2 = 1 % p ^ 2 at hm
    rwa [Nat.mod_eq_of_lt (one_lt_pow₀ hp.one_lt (by decide))] at hm
  have h2inv : (2 * ((p ^ 2 + 1) / 2)) % p ^ 2 = 1 := by
    rw [show 2 * ((p ^ 2 + 1) / 2) = p ^ 2 + 1 from two_mul_inv2_pow_p hp_odd (k := 2),
        Nat.add_mod_left, Nat.mod_eq_of_lt (one_lt_pow₀ hp.one_lt (by decide))]
  have hmul : (2 ^ d * ((p ^ 2 + 1) / 2) ^ d) % p ^ 2 = 1 := by
    rw [← mul_pow, Nat.pow_mod, h2inv, one_pow, Nat.mod_eq_of_lt (one_lt_pow₀ hp.one_lt (by decide))]
  rwa [Nat.mul_mod, h2d, one_mul, Nat.mod_mod] at hmul

private lemma pureJensenWeight_step1_eq_sum {p M v : ℕ} {α q : ℝ}
    (hv : v ∈ coprimeModP p (1 + M)) :
    pureJensenWeight p α M 1 q v =
      (1 / (p : ℝ)) * (kirchhoffLamP p α)⁻¹ *
        ∑ r' ∈ coprimeModP p (2 + M),
          klMatrixCoeff p 1 (2 + M) α r' v *
            (normalizedSyracuseDensity p 1 α 1 (r' % p ^ 2)) ^ (-(q + 1)) := by
  unfold pureJensenWeight
  rw [pow_one, show 1 + M + 1 = 2 + M by omega, mul_assoc]
  refine congrArg ((1 / (p : ℝ)) * ·) ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => ?_
  rw [klIterKernel_one_eq hv, show 1 + M + 1 = 2 + M by omega, klNormStepEntry]
  ring

private lemma klMatrixCoeff_col_proj_eq {p M v : ℕ} {α : ℝ} (g : ℕ → ℝ)
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hg : ∀ x : ℕ, g (x % p ^ 2) = g x) :
    ∑ r' ∈ coprimeModP p (2 + M), klMatrixCoeff p 1 (2 + M) α r' v * g r' =
      ∑ r' ∈ coprimeModP p 2, klMatrixCoeff p 1 2 α r' (v % p) * g r' := by
  rw [sum_col_klMatrixCoeff hp hp_odd hα (by omega) g,
      sum_col_klMatrixCoeff hp hp_odd hα (by omega) g]
  have hD_eq : Nat.totient (p ^ (2 + M)) = p ^ M * Nat.totient (p ^ 2) := by
    simpa using totient_prime_pow_mul hp (m := 2) (k := 2 + M) (by omega) (by omega)
  have hinv_d := inv2_pow_totient_sq_mod hp hp_odd
  rw [hD_eq]
  refine geom_period_collapse (Nat.totient (p ^ 2)) (p ^ M) α (((p : ℝ) / 2) ^ α)
    (fun j => g ((oddChildModP p 1 (2 + M) v * ((p ^ (2 + M) + 1) / 2) ^ j) % p ^ (2 + M)))
    (fun i => g ((oddChildModP p 1 2 (v % p) * ((p ^ 2 + 1) / 2) ^ i) % p ^ 2))
    (Nat.totient_pos.mpr (pow_pos hp.pos 2)) hα (pow_pos hp.pos M) fun t i => ?_
  have hinner : ((((p ^ 2 + 1) / 2) ^ Nat.totient (p ^ 2)) ^ t * ((p ^ 2 + 1) / 2) ^ i) % p ^ 2 =
      ((p ^ 2 + 1) / 2) ^ i % p ^ 2 := by
    rw [Nat.mul_mod, Nat.pow_mod, hinv_d, one_pow,
        Nat.mod_eq_of_lt (one_lt_pow₀ hp.one_lt (by decide)), one_mul, Nat.mod_mod]
  rw [← hg ((oddChildModP p 1 (2 + M) v * ((p ^ (2 + M) + 1) / 2) ^ (t * Nat.totient (p ^ 2) + i)) % p ^ (2 + M)),
      ← hg ((oddChildModP p 1 2 (v % p) * ((p ^ 2 + 1) / 2) ^ i) % p ^ 2),
      inv_mul_mod_sq_eq hp hp_odd, oddChildModP_mod_sq_eq hp hp_odd,
      pow_add, mul_comm t, pow_mul, Nat.mul_mod (oddChildModP p 1 2 (v % p)),
      hinner, ← Nat.mul_mod, Nat.mod_mod]

/-- **Exact Mod-`p` Projection of `W_1^{(q)}` (`#670 W3-C1` Corollary):**
For every odd prime `p`, every `M : ℕ`, every `α > 0`, every `q : ℝ`, and every `v ∈ R_{1 + M}`,
`pureJensenWeight p α M 1 q v = pureJensenWeight p α 0 1 q (v % p)`. -/
theorem pureJensenWeight_step1_proj {p M v : ℕ} {α q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hv : v ∈ coprimeModP p (1 + M)) :
    pureJensenWeight p α M 1 q v = pureJensenWeight p α 0 1 q (v % p) := by
  have hv_p : v % p ∈ coprimeModP p (1 + 0) := by
    rw [coprimeModP_mem_iff] at hv ⊢
    exact ⟨by simpa [pow_one] using Nat.mod_lt v hp.pos, by rw [Nat.mod_mod]; exact hv.2⟩
  rw [pureJensenWeight_step1_eq_sum hv, pureJensenWeight_step1_eq_sum hv_p]
  refine congrArg ((1 / (p : ℝ)) * (kirchhoffLamP p α)⁻¹ * ·) ?_
  exact klMatrixCoeff_col_proj_eq (M := M) (v := v)
    (fun x => (normalizedSyracuseDensity p 1 α 1 (x % p ^ 2)) ^ (-(q + 1)))
    hp hp_odd hα (fun x => by simp only [Nat.mod_mod])

/-! ## 3. Exact `M`-Invariant Spine-Tilt Renewal & Jensen Defect Bounds -/

private lemma rank1Coord_mod_p_eq {p M r₀ u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hr₀ : r₀ ∈ Finset.Icc 1 (p - 1)) :
    rank1Coord p M r₀ u % p = rank1Coord p 0 r₀ 0 := by
  unfold rank1Coord
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega)), pow_zero, mul_one, zero_add, pow_one]
  have hpM : 1 ≤ p ^ M := pow_pos hp.pos M
  have hr_le : r₀ ≤ p - 1 := (Finset.mem_Icc.mp hr₀).2
  have h2d : 2 ^ (p - 1) % p = 1 := odoBase_mod_p_eq_one hp hp_odd
  have hsub : (p - 1) * p ^ M - r₀ = (p - 1) * (p ^ M - 1) + (p - 1 - r₀) := by
    zify [hr_le, hpM, show r₀ ≤ (p - 1) * p ^ M from hr_le.trans (Nat.le_mul_of_pos_right _ hpM)]; ring
  rw [pow_zero, mul_one, odoBase, hsub, pow_add, pow_mul, Nat.mul_mod, Nat.mul_mod ((2 ^ (p - 1)) ^ _),
      Nat.pow_mod (2 ^ (p - 1)), h2d, one_pow, Nat.mod_eq_of_lt hp.one_lt, one_mul,
      Nat.pow_mod (2 ^ (p - 1)), h2d, one_pow, Nat.mod_eq_of_lt hp.one_lt, mul_one,
      Nat.mod_mod, Nat.mod_mod]

/-- **Exact `M`-Invariant Spine-Tilt Renewal Identity (`#670 W3-C1` Corollary):**
For every odd prime `p` with `orderOf (2 : ZMod (p^2)) = p * (p - 1)`, `α > 0`, `M ≥ 1`, and `q : ℝ`,
`E_{u ∈ R_{2 + M}}[T_{M, q}(u)] / M_M(q) = spineTiltRatio p α q`. -/
theorem spine_tilt_renewal_ratio_invariant {p M : ℕ} {α q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hα : 0 < α) (hM : 1 ≤ M) :
    ((1 / ((coprimeModP p (2 + M)).card : ℝ)) *
        ∑ u ∈ coprimeModP p (2 + M), spineTerm p α M q u) /
      negMomentSyracuse p 1 α M q = spineTiltRatio p α q := by
  have hswap : (1 / ((coprimeModP p (2 + M)).card : ℝ)) *
        ∑ u ∈ coprimeModP p (2 + M), spineTerm p α M q u =
      (1 / ((coprimeModP p (1 + M)).card : ℝ)) *
        ∑ v ∈ coprimeModP p (1 + M),
          (normalizedSyracuseDensity p 1 α M v) ^ (-q) * pureJensenWeight p α 0 1 q (v % p) := by
    have hcard : ((coprimeModP p (2 + M)).card : ℝ) = (p : ℝ) * ((coprimeModP p (1 + M)).card : ℝ) := by
      have := card_coprimeModP_step hp (k := 2 + M) (by omega)
      rw [show 2 + M - 1 = 1 + M by omega] at this; exact_mod_cast this
    have hstep_eq : ∑ u ∈ coprimeModP p (2 + M), spineTerm p α M q u =
        ∑ u ∈ coprimeModP p (2 + M),
          (normalizedSyracuseDensity p 1 α 1 (u % p ^ 2)) ^ (-(q + 1)) *
            ∑ v ∈ coprimeModP p (1 + M),
              klNormStepEntry p 1 α (2 + M) u v * (normalizedSyracuseDensity p 1 α M v) ^ (-q) :=
      Finset.sum_congr rfl fun u hu => by unfold spineTerm; rw [stepMass_eq_h1 hp hp_odd hα hu]
    have hinner : ∑ u ∈ coprimeModP p (2 + M),
        (normalizedSyracuseDensity p 1 α 1 (u % p ^ 2)) ^ (-(q + 1)) *
          ∑ v ∈ coprimeModP p (1 + M),
            klNormStepEntry p 1 α (2 + M) u v * (normalizedSyracuseDensity p 1 α M v) ^ (-q) =
        ∑ v ∈ coprimeModP p (1 + M),
          (normalizedSyracuseDensity p 1 α M v) ^ (-q) *
            ((p : ℝ) * pureJensenWeight p α M 1 q v) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      unfold pureJensenWeight
      have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp.pos).ne'
      rw [pow_one, ← mul_assoc (p : ℝ), mul_one_div_cancel hp_ne, one_mul,
          show 1 + M + 1 = 2 + M by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [klIterKernel_one_eq hv, show 1 + M + 1 = 2 + M by omega]; ring
    rw [hstep_eq, hinner, hcard]
    have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp.pos).ne'
    calc (1 / ((p : ℝ) * ((coprimeModP p (1 + M)).card : ℝ))) *
          ∑ v ∈ coprimeModP p (1 + M),
            (normalizedSyracuseDensity p 1 α M v) ^ (-q) * ((p : ℝ) * pureJensenWeight p α M 1 q v)
        = (1 / ((coprimeModP p (1 + M)).card : ℝ)) *
            ∑ v ∈ coprimeModP p (1 + M),
              (normalizedSyracuseDensity p 1 α M v) ^ (-q) * pureJensenWeight p α M 1 q v := by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by field_simp [hp_ne]
      _ = _ := congrArg _ (Finset.sum_congr rfl fun v hv => by rw [pureJensenWeight_step1_proj hp hp_odd hα hv])
  have hwt_rpow : ∀ r₀ : ℕ,
      (rank1Weight p α r₀) ^ (-q) =
        ((p : ℝ) * ((2 : ℝ) ^ α - 1)) ^ (-q) * (2 : ℝ) ^ (q * α * (r₀ : ℝ)) := fun r₀ => by
    unfold rank1Weight
    have hc_nn : 0 ≤ (p : ℝ) * ((2 : ℝ) ^ α - 1) :=
      mul_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hα.le))
    rw [Real.mul_rpow hc_nn (Real.rpow_nonneg (by norm_num) _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 2; ring
  have hnum_fac : (1 / ((coprimeModP p (1 + M)).card : ℝ)) *
        ∑ v ∈ coprimeModP p (1 + M),
          (normalizedSyracuseDensity p 1 α M v) ^ (-q) * pureJensenWeight p α 0 1 q (v % p) =
      ((1 / ((p - 1 : ℕ) : ℝ)) * ((p : ℝ) * ((2 : ℝ) ^ α - 1)) ^ (-q) *
        ∑ r₀ ∈ Finset.Icc 1 (p - 1),
          (2 : ℝ) ^ (q * α * (r₀ : ℝ)) * pureJensenWeight p α 0 1 q (rank1Coord p 0 r₀ 0)) *
      ((1 / ((p ^ M : ℕ) : ℝ)) * ∑ u ∈ Finset.range (p ^ M), (odoF p α M u) ^ (-q)) := by
    have hcard : ((coprimeModP p (1 + M)).card : ℝ) = ((p - 1 : ℕ) : ℝ) * ((p ^ M : ℕ) : ℝ) := by
      rw [card_coprimeModP_eq_totient hp (by omega), Nat.totient_prime_pow hp (by omega),
          show 1 + M - 1 = M by omega]; push_cast; ring
    have hsum : ∑ v ∈ coprimeModP p (1 + M),
          (normalizedSyracuseDensity p 1 α M v) ^ (-q) * pureJensenWeight p α 0 1 q (v % p) =
        (((p : ℝ) * ((2 : ℝ) ^ α - 1)) ^ (-q) *
          ∑ r₀ ∈ Finset.Icc 1 (p - 1),
            (2 : ℝ) ^ (q * α * (r₀ : ℝ)) * pureJensenWeight p α 0 1 q (rank1Coord p 0 r₀ 0)) *
        ∑ u ∈ Finset.range (p ^ M), (odoF p α M u) ^ (-q) := by
      rw [show 1 + M = M + 1 by omega, ← rank1Coord_image_eq hp hp_odd hord2,
          Finset.sum_image (fun x hx y hy heq => by
            rcases Finset.mem_product.mp (Finset.mem_coe.mp hx) with ⟨hx1, hx2⟩
            rcases Finset.mem_product.mp (Finset.mem_coe.mp hy) with ⟨hy1, hy2⟩
            obtain ⟨h1, h2⟩ := rank1Coord_injOn hp hp_odd hord2 hx1 hy1
              (Finset.mem_range.mp hx2) (Finset.mem_range.mp hy2) heq
            exact Prod.ext h1 h2), Finset.sum_product, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hpos_v := normalizedSyracuseDensity_pos_of_ord2 hp hp_odd hord2 hα M
        (rank1Coord p M r₀ u) (by rw [show 1 + M = M + 1 by omega]; exact rank1Coord_mem hp hp_odd)
      rw [normalizedSyracuseDensity_eq_rank1 hp hp_odd hord2 hα M hM r₀ hr₀ u (Finset.mem_range.mp hu)] at hpos_v ⊢
      have hw_pos : 0 < rank1Weight p α r₀ := by
        unfold rank1Weight
        exact mul_pos (mul_pos (Nat.cast_pos.mpr hp.pos)
          (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα))) (Real.rpow_pos_of_pos (by norm_num) _)
      have hf_nn : 0 ≤ odoF p α M u := (pos_of_mul_pos_right hpos_v hw_pos.le).le
      rw [Real.mul_rpow hw_pos.le hf_nn, hwt_rpow r₀, rank1Coord_mod_p_eq hp hp_odd hr₀]; ring
    rw [hcard, hsum]; ring
  rw [hswap, hnum_fac, negMomentSyracuse_eq_rank1 hp hp_odd hord2 hα hM]
  have hc_pos : 0 < (p : ℝ) * ((2 : ℝ) ^ α - 1) :=
    mul_pos (Nat.cast_pos.mpr hp.pos) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα))
  have hc_ne : ((p : ℝ) * ((2 : ℝ) ^ α - 1)) ^ (-q) ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
  have hden_sum : ∑ r₀ ∈ Finset.Icc 1 (p - 1), (rank1Weight p α r₀) ^ (-q) =
      ((p : ℝ) * ((2 : ℝ) ^ α - 1)) ^ (-q) *
        ∑ r₀ ∈ Finset.Icc 1 (p - 1), (2 : ℝ) ^ (q * α * (r₀ : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r₀ _ => hwt_rpow r₀
  rw [hden_sum]
  have hpm1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp.one_lt)).ne'
  have hsum2_ne : (∑ r₀ ∈ Finset.Icc 1 (p - 1), (2 : ℝ) ^ (q * α * (r₀ : ℝ))) ≠ 0 :=
    (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by have := hp.two_le; omega⟩⟩).ne'
  have hF_pos : 0 < (1 / ((p ^ M : ℕ) : ℝ)) * ∑ u ∈ Finset.range (p ^ M), (odoF p α M u) ^ (-q) := by
    refine mul_pos (div_pos one_pos (Nat.cast_pos.mpr (pow_pos hp.pos M)))
      (Finset.sum_pos (fun u hu => ?_) ⟨0, Finset.mem_range.mpr (pow_pos hp.pos M)⟩)
    have hpos_v := normalizedSyracuseDensity_pos_of_ord2 hp hp_odd hord2 hα M
      (rank1Coord p M 1 u) (by rw [show 1 + M = M + 1 by omega]; exact rank1Coord_mem hp hp_odd)
    rw [normalizedSyracuseDensity_eq_rank1 hp hp_odd hord2 hα M hM 1
        (Finset.mem_Icc.mpr ⟨le_rfl, by have := hp.two_le; omega⟩) u (Finset.mem_range.mp hu)] at hpos_v
    have hw_pos : 0 < rank1Weight p α 1 := by
      unfold rank1Weight
      exact mul_pos (mul_pos (Nat.cast_pos.mpr hp.pos)
        (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα))) (Real.rpow_pos_of_pos (by norm_num) _)
    exact Real.rpow_pos_of_pos (pos_of_mul_pos_right hpos_v hw_pos.le) _
  unfold spineTiltRatio
  have hpM_ne : ((p ^ M : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pow_pos hp.pos M)).ne'
  have hFsum_ne : (∑ u ∈ Finset.range (p ^ M), (odoF p α M u) ^ (-q)) ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hF_pos; exact lt_irrefl _ hF_pos
  field_simp [hc_ne, hpm1_ne, hsum2_ne, hpM_ne, hFsum_ne]

/-- **Exact Jensen Defect Bounds & Tilted Measure Normalisation (`0 < Θ_q ≤ 1`):**
For every odd prime `p` with `orderOf (2 : ZMod (p^2)) = p * (p - 1)`, `α > 0`, `M ≥ 1`, `q > 0`. -/
theorem thetaQ_mem_Ioc_and_renewal_factorisation {p M : ℕ} {α q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hα : 0 < α) (hM : 1 ≤ M) (hq : 0 < q) :
    (∀ u ∈ coprimeModP p (2 + M), 0 < thetaQ p α M q u ∧ thetaQ p α M q u ≤ 1) ∧
    (∀ u ∈ coprimeModP p (2 + M), 0 < tiltQ p α M q u) ∧
    (∑ u ∈ coprimeModP p (2 + M), tiltQ p α M q u = 1) ∧
    negMomentSyracuse p 1 α (M + 1) q / negMomentSyracuse p 1 α M q =
      spineTiltRatio p α q *
        ∑ u ∈ coprimeModP p (2 + M), tiltQ p α M q u * thetaQ p α M q u := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => hp.not_dvd_one (Int.natCast_dvd.mp h)
  have hlam := kirchhoffLamP_pos_loc hp hα
  have hord := orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2 (2 + M) (by omega)
  have hpos_M := normalizedSyracuseDensity_pos_of_ord2 hp hp_odd hord2 hα M
  have hpos_M1 := normalizedSyracuseDensity_pos_of_ord2 hp hp_odd hord2 hα (M + 1)
  have hS_pos_fn : ∀ u ∈ coprimeModP p (2 + M), 0 < stepMass p α M u := fun u hu => by
    rw [stepMass_eq_h1 hp hp_odd hα hu]
    exact normalizedSyracuseDensity_pos_of_ord2 hp hp_odd hord2 hα 1 _ (by
      rw [coprimeModP_mem_iff] at hu ⊢
      exact ⟨Nat.mod_lt _ (pow_pos hp.pos 2),
        by rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide))]; exact hu.2⟩)
  have hT_pos : ∀ u ∈ coprimeModP p (2 + M), 0 < spineTerm p α M q u := fun u hu => by
    unfold spineTerm
    exact mul_pos (Real.rpow_pos_of_pos (hS_pos_fn u hu) _)
      (Finset.sum_pos (fun v hv => mul_pos
        (div_pos (klMatrixCoeff_pos_of_orderOf_eq_totient hp hp_odd hc1 (by omega) hα hord
          (by rw [show 2 + M = 2 + M from rfl]; exact hu) (by rwa [show 2 + M - 1 = 1 + M by omega])) hlam)
        (Real.rpow_pos_of_pos (hpos_M v hv) _))
        ⟨1, coprimeModP_mem_iff.mpr ⟨one_lt_pow₀ hp.one_lt (by omega), by
          rw [Nat.mod_eq_of_lt hp.one_lt]; decide⟩⟩)
  have hconv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ => x ^ (-q)) := by
    have hsc : StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ => x ^ (-q)) := by
      refine strictConvexOn_of_deriv2_pos (convex_Ioi 0)
        (fun x hx => (Real.continuousAt_rpow_const x (-q) (Or.inl hx.ne')).continuousWithinAt) fun x hx => ?_
      rw [interior_Ioi] at hx
      have h1 : ∀ᶠ y in nhds x, deriv (fun t : ℝ => t ^ (-q)) y = (-q) * y ^ (-q - 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv
      have h2 : HasDerivAt (fun y : ℝ => (-q) * y ^ (-q - 1))
          ((-q) * ((-q - 1) * x ^ (-q - 1 - 1))) x :=
        (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (-q)
      rw [Function.iterate_succ_apply', Function.iterate_one, (h2.congr_of_eventuallyEq h1).deriv, ← mul_assoc]
      exact mul_pos (by nlinarith only [hq] : 0 < (-q) * (-q - 1)) (Real.rpow_pos_of_pos hx _)
    exact hsc.convexOn
  have htheta : ∀ u ∈ coprimeModP p (2 + M), 0 < thetaQ p α M q u ∧ thetaQ p α M q u ≤ 1 := fun u hu => by
    have hS_pos := hS_pos_fn u hu
    have hrec : normalizedSyracuseDensity p 1 α (M + 1) u =
        ∑ v ∈ coprimeModP p (1 + M),
          klNormStepEntry p 1 α (2 + M) u v * normalizedSyracuseDensity p 1 α M v := by
      unfold normalizedSyracuseDensity klNormStepEntry
      have heq : klLiftIter p 1 α 1 (fun _ => 1) (M + 1) u =
          ∑ v ∈ coprimeModP p (1 + M),
            klMatrixCoeff p 1 (2 + M) α u v * klLiftIter p 1 α 1 (fun _ => 1) M v := by
        change klCycleSum p 1 (1 + M + 1) α (klLiftIter p 1 α 1 (fun _ => 1) M) u = _
        rw [klCycleSum_eq_sum_klMatrixCoeff, show 1 + M + 1 = 2 + M by omega,
            show 2 + M - 1 = 1 + M by omega]
      rw [heq, Finset.sum_div, pow_succ]; exact Finset.sum_congr rfl fun _ _ => by ring
    let wt : ℕ → ℝ := fun v => klNormStepEntry p 1 α (2 + M) u v / stepMass p α M u
    have hwt_nn : ∀ v ∈ coprimeModP p (1 + M), 0 ≤ wt v := fun v _ =>
      div_nonneg (div_nonneg (klMatrixCoeff_nonneg hp hα u v) hlam.le) hS_pos.le
    have hwt_sum : ∑ v ∈ coprimeModP p (1 + M), wt v = 1 := by
      dsimp [wt]; rw [← Finset.sum_div]; exact div_self hS_pos.ne'
    have hj := hconv.map_sum_le (p := normalizedSyracuseDensity p 1 α M) hwt_nn hwt_sum
      (fun v hv => hpos_M v hv)
    simp only [smul_eq_mul] at hj
    have havg : ∑ v ∈ coprimeModP p (1 + M), wt v * normalizedSyracuseDensity p 1 α M v =
        normalizedSyracuseDensity p 1 α (M + 1) u / stepMass p α M u := by
      dsimp [wt]; rw [hrec, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [havg, Real.div_rpow (hpos_M1 u (by rwa [show 1 + (M + 1) = 2 + M by omega])).le hS_pos.le] at hj
    have hle_T : (normalizedSyracuseDensity p 1 α (M + 1) u) ^ (-q) ≤ spineTerm p α M q u := by
      have hm := mul_le_mul_of_nonneg_left hj (Real.rpow_pos_of_pos hS_pos (-q)).le
      have hl : (stepMass p α M u) ^ (-q) *
          ((normalizedSyracuseDensity p 1 α (M + 1) u) ^ (-q) / (stepMass p α M u) ^ (-q)) =
          (normalizedSyracuseDensity p 1 α (M + 1) u) ^ (-q) := by
        field_simp [(Real.rpow_pos_of_pos hS_pos (-q)).ne']
      rw [hl] at hm; refine hm.trans_eq ?_
      unfold spineTerm; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp [wt]
      have hpow : (stepMass p α M u) ^ (-(q + 1)) = (stepMass p α M u) ^ (-q) / stepMass p α M u := by
        rw [show -(q + 1) = -q - 1 by ring, Real.rpow_sub hS_pos, Real.rpow_one]
      rw [hpow]; ring
    exact ⟨div_pos (Real.rpow_pos_of_pos (hpos_M1 u (by rwa [show 1 + (M + 1) = 2 + M by omega])) _) (hT_pos u hu),
           (div_le_one (hT_pos u hu)).mpr hle_T⟩
  have hsumT_pos : 0 < ∑ u' ∈ coprimeModP p (2 + M), spineTerm p α M q u' :=
    Finset.sum_pos hT_pos ⟨1, coprimeModP_mem_iff.mpr ⟨one_lt_pow₀ hp.one_lt (by omega), by
      rw [Nat.mod_eq_of_lt hp.one_lt]; decide⟩⟩
  refine ⟨htheta, fun u hu => div_pos (hT_pos u hu) hsumT_pos,
    by unfold tiltQ; rw [← Finset.sum_div, div_self hsumT_pos.ne'], ?_⟩
  have heq_Q : ∑ u ∈ coprimeModP p (2 + M), tiltQ p α M q u * thetaQ p α M q u =
      (∑ u ∈ coprimeModP p (2 + M), (normalizedSyracuseDensity p 1 α (M + 1) u) ^ (-q)) /
        (∑ u' ∈ coprimeModP p (2 + M), spineTerm p α M q u') := by
    unfold tiltQ thetaQ; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun u hu => by field_simp [(hT_pos u hu).ne', hsumT_pos.ne']
  rw [heq_Q, ← spine_tilt_renewal_ratio_invariant (q := q) hp hp_odd hord2 hα hM]
  unfold negMomentSyracuse
  have hcard_ne : ((coprimeModP p (2 + M)).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, coprimeModP_mem_iff.mpr
      ⟨one_lt_pow₀ hp.one_lt (by omega), by rw [Nat.mod_eq_of_lt hp.one_lt]; decide⟩⟩)).ne'
  rw [show 1 + (M + 1) = 2 + M by omega]; field_simp [hsumT_pos.ne', hcard_ne]

end

end CollatzAnalytic.KrasikovSpineTiltInvarianceAndBulkDecouplingCore

-- APAF Bioinformatics | KrasikovSpineTiltInvarianceBase.lean | Approved | 2026-12-26
