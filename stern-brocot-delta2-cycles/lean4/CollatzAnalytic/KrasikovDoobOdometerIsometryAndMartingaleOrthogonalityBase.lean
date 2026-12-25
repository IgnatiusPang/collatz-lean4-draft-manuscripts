/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import CollatzAnalytic.KrasikovDoobGeometricKernelAndThermodynamicFreeEnergyCore

/-!
# Full-Wrap Policy Independence, `p`-Adic Odometer Isometry & Martingale Orthogonality

Base module 1 for Wall 3 Milestone `#668` (`KrasikovNegativeMomentElevationAndBootstrapCore`),
proving unconditionally across all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, `B ≥ 2` (zero `sorry`,
zero `native_decide`, zero `maxHeartbeats`, `collatz_conjecture_closed = false`):
1. **Theorem 1 (`klPolicyIter_eq_normalizedSyracuseDensity_of_lt`, `klPolicyIter_policy_indep_of_lt`):**
   Exact full-wrap `k ≤ B - 1` policy-independence of `(P_σ^k 1)`.
2. **Theorem 2a (`padic_odometer_shift_valuation_isometry`, `odometerShiftModP_preserves_filtration`):**
   Rigid `p`-adic odometer valuation isometry `v_p(ψ_Δ(u) - u) + 1 = v_p(2^Δ - 1)` and exact
   mod-`p^k` filtration preservation.
3. **Theorems 2b--2c (`ultrametric_martingale_diff_cross_orthogonality`,
   `ultrametric_martingale_diff_cov_sum`):**
   Exact cross-level martingale-difference orthogonality and covariance telescoping.
-/

namespace CollatzAnalytic.KrasikovDoobOdometerIsometryAndMartingaleOrthogonalityBase

noncomputable section

open scoped BigOperators Classical
open Filter Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovDoobPolicyReversedKLBase
open CollatzAnalytic.KrasikovDoobGeometricKernelBase

/-! ## 1. Theorem 1: Exact Full-Wrap `k ≤ B - 1` Policy Independence -/

/-- One policy-selected lifted `klCycleSum` step normalised by `λ_p(α)`. -/
def klPolicyStep (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (σ : ℕ → ℕ) (v : ℕ → ℝ) (u : ℕ) : ℝ :=
  klCycleSum p c (B + 1) α v (σ u) / kirchhoffLamP p α

/-- `k`-fold iterate of `klPolicyStep` on `R_B`. -/
def klPolicyIter (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (σ : ℕ → ℕ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, v => v
  | k + 1, v => klPolicyStep p c B α σ (klPolicyIter p c B α σ k v)

/-- **Theorem 1a (`klPolicyIter_eq_normalizedSyracuseDensity_of_lt`):**
For every lift policy `σ` on `R_B` and every `k ≤ B - 1`, `klPolicyIter` started from `1`
agrees identically with `normalizedSyracuseDensity p c α k (u % p^(k + 1))`. -/
theorem klPolicyIter_eq_normalizedSyracuseDensity_of_lt {p B k : ℕ} {c : ℤ} {α : ℝ} {σ : ℕ → ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (hpol : IsLiftPolicy p B σ)
    (hk : k ≤ B - 1) :
    ∀ u ∈ coprimeModP p B,
      klPolicyIter p c B α σ k (fun _ => 1) u =
        normalizedSyracuseDensity p c α k (u % p ^ (k + 1)) := by
  induction k with
  | zero =>
      intro u _
      simp [klPolicyIter, normalizedSyracuseDensity, klLiftIter]
  | succ k ih =>
      intro u hu
      have hk_prev : k ≤ B - 1 := by omega
      have hσ_mem := mem_liftFiber_iff.mp (hpol u hu)
      have hcongr : ∀ w ∈ coprimeModP p (B + 1 - 1),
          klPolicyIter p c B α σ k (fun _ => 1) w =
            normalizedSyracuseDensity p c α k (w % p ^ (k + 1)) :=
        fun w hw => ih hk_prev w (by simpa using hw)
      have hstep : klPolicyIter p c B α σ (k + 1) (fun _ => 1) u =
          klCycleSum p c (B + 1) α (klPolicyIter p c B α σ k (fun _ => 1)) (σ u) /
            kirchhoffLamP p α := rfl
      rw [hstep, klCycleSum_congr_on hcongr (σ u),
          klCycleSum_lift_compat hp hp_odd hc (m := k + 1) (k := B + 1)
            (by omega) (by omega) hα (normalizedSyracuseDensity p c α k) hσ_mem.1]
      have hmod_eq : σ u % p ^ (k + 1 + 1) = u % p ^ (k + 1 + 1) := by
        rw [← Nat.mod_mod_of_dvd (σ u) (Nat.pow_dvd_pow p (by omega : k + 1 + 1 ≤ B)), hσ_mem.2]
      rw [hmod_eq]
      unfold normalizedSyracuseDensity
      have hrew : (fun w => klLiftIter p c α 1 (fun _ => 1) k w / (kirchhoffLamP p α) ^ k) =
          (fun w => ((kirchhoffLamP p α) ^ k)⁻¹ * klLiftIter p c α 1 (fun _ => 1) k w) := by
        ext w; rw [div_eq_inv_mul]
      rw [hrew, klCycleSum_const_mul]
      have hlam_pos := kirchhoffLamP_pos hp hα
      have hidx : k + 1 + 1 = 1 + k + 1 := by omega
      rw [hidx]
      change ((kirchhoffLamP p α) ^ k)⁻¹ *
          klCycleSum p c (1 + k + 1) α (klLiftIter p c α 1 (fun _ => 1) k)
            (u % p ^ (1 + k + 1)) / kirchhoffLamP p α =
        klCycleSum p c (1 + k + 1) α (klLiftIter p c α 1 (fun _ => 1) k)
            (u % p ^ (1 + k + 1)) / (kirchhoffLamP p α) ^ (k + 1)
      rw [pow_succ]; field_simp [hlam_pos.ne', (pow_pos hlam_pos k).ne']; ring

/-- **Theorem 1b (`klPolicyIter_policy_indep_of_lt`):**
Any two lift policies `σ₁, σ₂` on `R_B` produce identical `k`-step iterates for all `k ≤ B - 1`. -/
theorem klPolicyIter_policy_indep_of_lt {p B k : ℕ} {c : ℤ} {α : ℝ} {σ₁ σ₂ : ℕ → ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (hpol₁ : IsLiftPolicy p B σ₁) (hpol₂ : IsLiftPolicy p B σ₂)
    (hk : k ≤ B - 1) {u : ℕ} (hu : u ∈ coprimeModP p B) :
    klPolicyIter p c B α σ₁ k (fun _ => 1) u =
      klPolicyIter p c B α σ₂ k (fun _ => 1) u := by
  rw [klPolicyIter_eq_normalizedSyracuseDensity_of_lt hp hp_odd hc hB hα hpol₁ hk u hu,
      klPolicyIter_eq_normalizedSyracuseDensity_of_lt hp hp_odd hc hB hα hpol₂ hk u hu]

/-! ## 2. Theorem 2a: Rigid `p`-Adic Odometer Valuation Isometry -/

/-- Exact integer affine odometer shift `ψ_Δ(u) = 2^Δ * u + (2^Δ - 1) / p`. -/
def odometerShiftInt (p Δ : ℕ) (u : ℤ) : ℤ :=
  (2 ^ Δ : ℤ) * u + ((2 ^ Δ - 1 : ℤ) / (p : ℤ))

/-- **Theorem 2a (`padic_odometer_shift_valuation_isometry`):**
For every odd prime `p`, every `Δ ≥ 1` with `p ∣ (2^Δ - 1)`, and every `u : ℤ`,
`ψ_Δ(u) ≠ u` and `v_p(ψ_Δ(u) - u) + 1 = v_p(2^Δ - 1)`. -/
theorem padic_odometer_shift_valuation_isometry {p Δ : ℕ} {u : ℤ}
    (hp : p.Prime) (hΔ : 1 ≤ Δ) (hdvd : p ∣ (2 ^ Δ - 1)) :
    odometerShiftInt p Δ u ≠ u ∧
    padicValInt p (odometerShiftInt p Δ u - u) + 1 = padicValNat p (2 ^ Δ - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2gt : 1 < 2 ^ Δ := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hΔ
    omega
  set q : ℕ := (2 ^ Δ - 1) / p
  have hmul_q : p * q = 2 ^ Δ - 1 := Nat.mul_div_cancel' hdvd
  have hq_pos : 0 < q := by
    by_contra h0; push Not at h0; interval_cases q; simp at hmul_q; omega
  have hpu1_ne : (p : ℤ) * u + 1 ≠ 0 := by
    intro h0
    have hdv : (p : ℤ) ∣ 1 := ⟨-u, by linarith⟩
    have : (p : ℕ) ∣ 1 := by exact_mod_cast hdv
    exact absurd (Nat.le_of_dvd (by decide) this) (by have := hp.two_le; omega)
  have hcast_eq : ((2 ^ Δ : ℤ) - 1) = (p : ℤ) * (q : ℤ) := by
    have h1 : (2 ^ Δ : ℕ) = p * q + 1 := by omega
    have h2 : (2 ^ Δ : ℤ) = (p : ℤ) * (q : ℤ) + 1 := by exact_mod_cast h1
    linarith
  have hdiv_eq : ((2 ^ Δ - 1 : ℤ) / (p : ℤ)) = (q : ℤ) := by
    rw [hcast_eq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero)]
  have hdiff : odometerShiftInt p Δ u - u = (q : ℤ) * ((p : ℤ) * u + 1) := by
    unfold odometerShiftInt; rw [hdiv_eq]
    have h2eq : (2 : ℤ) ^ Δ = (p : ℤ) * (q : ℤ) + 1 := by linarith
    rw [h2eq]; ring
  have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  refine ⟨?_, ?_⟩
  · intro heq; rw [sub_eq_zero.mpr heq] at hdiff
    exact mul_ne_zero hq_ne hpu1_ne hdiff.symm
  · have hndvd : ¬ ((p : ℤ) ∣ ((p : ℤ) * u + 1)) := by
      intro ⟨t, ht⟩
      have : (p : ℕ) ∣ 1 := by exact_mod_cast (show (p : ℤ) ∣ 1 from ⟨t - u, by linarith⟩)
      exact absurd (Nat.le_of_dvd (by decide) this) (by have := hp.two_le; omega)
    have hv_pu1 : padicValInt p ((p : ℤ) * u + 1) = 0 :=
      padicValInt.eq_zero_of_not_dvd hndvd
    rw [hdiff, padicValInt.mul hq_ne hpu1_ne, hv_pu1, add_zero, padicValInt.of_nat,
        ← hmul_q, Nat.padicValNat_def, Nat.multiplicity_mul hp.ne_zero hq_pos.ne',
        Nat.multiplicity_self hp.one_lt]
    omega

/-! ## 3. Ultrametric Filtration Definitions & Theorems 2b--2c -/

/-- Modular odometer shift `ψ_Δ(u) = (2^Δ * u + (2^Δ - 1) / p) % p^B`. -/
def odometerShiftModP (p B Δ u : ℕ) : ℕ :=
  (2 ^ Δ * u + (2 ^ Δ - 1) / p) % p ^ B

/-- Fixed mod-`p` residue class `C_{B, c} = {u ∈ (ℤ/p^Bℤ)ˣ : u % p = c % p}`. -/
def classModP (p B c : ℕ) : Finset ℕ :=
  (coprimeModP p B).filter (fun u => u % p = c % p)

/-- Uniform mean over `classModP p B c`. -/
def meanClassModP (p B c : ℕ) (f : ℕ → ℝ) : ℝ :=
  (1 / ((classModP p B c).card : ℝ)) * ∑ u ∈ classModP p B c, f u

/-- Covariance over `classModP p B c`. -/
def covClassModP (p B c : ℕ) (f g : ℕ → ℝ) : ℝ :=
  meanClassModP p B c (fun u => (f u - meanClassModP p B c f) * (g u - meanClassModP p B c g))

/-- Mod-`p^k` conditional expectation on `classModP p B c` (`1 ≤ k ≤ B`). -/
def condExpClassModP (p B c k : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  (1 / ((p ^ (B - k) : ℕ) : ℝ)) *
    ∑ v ∈ classModP p B c, if v % p ^ k = u % p ^ k then f v else 0

/-- Level-`k` ultrametric martingale difference `Δ_k f = E[f | F_k] - E[f | F_{k-1}]`. -/
def martDiffClassModP (p B c k : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  condExpClassModP p B c k f u - condExpClassModP p B c (k - 1) f u

/-- Filtration-preserving bijection between `classModP p B c₁` and `classModP p B c₂`. -/
def IsFiltrationPreservingBij (p B c₁ c₂ : ℕ) (ψ : ℕ → ℕ) : Prop :=
  Set.BijOn ψ (classModP p B c₁ : Set ℕ) (classModP p B c₂ : Set ℕ) ∧
  ∀ k : ℕ, 1 ≤ k → k ≤ B → ∀ u ∈ classModP p B c₁, ∀ v ∈ classModP p B c₁,
    ψ u % p ^ k = ψ v % p ^ k ↔ u % p ^ k = v % p ^ k

lemma card_classModP_eq {p B c : ℕ} (hp : p.Prime) (hB : 1 ≤ B) (hc : c % p ≠ 0) :
    (classModP p B c).card = p ^ (B - 1) := by
  have hbij := Finset.card_bij
    (s := Finset.range (p ^ (B - 1)))
    (t := classModP p B c)
    (fun t _ => c % p + p * t)
    (fun t ht => by
      have ht_lt : t < p ^ (B - 1) := Finset.mem_range.mp ht
      have hlt : c % p + p * t < p ^ B := by
        have hc_lt : c % p < p := Nat.mod_lt _ hp.pos
        have hp_eq : p ^ B = p * p ^ (B - 1) := by
          conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hp_eq]; nlinarith
      have hmp : (c % p + p * t) % p = c % p := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
      exact Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr ⟨hlt, by rw [hmp]; exact hc⟩, hmp⟩)
    (fun t₁ _ t₂ _ heq => Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel heq))
    (fun u hu => by
      have huc := Finset.mem_filter.mp hu
      have hp_eq : p ^ B = p * p ^ (B - 1) := by
        conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ, mul_comm]
      have hlt := (coprimeModP_mem_iff.mp huc.1).1
      exact ⟨u / p, Finset.mem_range.mpr
        ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [mul_comm, ← hp_eq]; exact hlt)),
        by rw [← huc.2]; exact Nat.mod_add_div u p⟩)
  rw [← hbij, Finset.card_range]

lemma card_fiber_classModP {p B c k u : ℕ}
    (hp : p.Prime) (hk1 : 1 ≤ k) (hkB : k ≤ B) (hu : u ∈ classModP p B c) :
    ((classModP p B c).filter (fun v => v % p ^ k = u % p ^ k)).card = p ^ (B - k) := by
  have hu_lt : u % p ^ k < p ^ k := Nat.mod_lt _ (pow_pos hp.pos k)
  have hp_eq : p ^ B = p ^ k * p ^ (B - k) := by rw [← pow_add, Nat.add_sub_cancel' hkB]
  have huf := Finset.mem_filter.mp hu
  have hmp_u : (u % p ^ k) % p = c % p := by
    rw [Nat.mod_mod_of_dvd u (dvd_pow_self p (by omega : k ≠ 0)), huf.2]
  have hc_ne : c % p ≠ 0 := by
    have := (coprimeModP_mem_iff.mp huf.1).2; rwa [huf.2] at this
  have hbij := Finset.card_bij
    (s := Finset.range (p ^ (B - k)))
    (t := (classModP p B c).filter (fun v => v % p ^ k = u % p ^ k))
    (fun t _ => u % p ^ k + p ^ k * t)
    (fun t ht => by
      have ht_lt : t < p ^ (B - k) := Finset.mem_range.mp ht
      have hlt : u % p ^ k + p ^ k * t < p ^ B := by
        rw [hp_eq]
        have hmul : p ^ k * (t + 1) ≤ p ^ k * p ^ (B - k) := Nat.mul_le_mul_left _ ht_lt
        linarith
      have hmk : (u % p ^ k + p ^ k * t) % p ^ k = u % p ^ k := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
      have hmp : (u % p ^ k + p ^ k * t) % p = c % p := by
        rw [← Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : k ≠ 0)), hmk, hmp_u]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr ⟨hlt, by rw [hmp]; exact hc_ne⟩, hmp⟩, hmk⟩)
    (fun t₁ _ t₂ _ heq => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) (Nat.add_left_cancel heq))
    (fun v hv => by
      have hvf := Finset.mem_filter.mp hv
      have hlt := (coprimeModP_mem_iff.mp (Finset.mem_filter.mp hvf.1).1).1
      exact ⟨v / p ^ k, Finset.mem_range.mpr
        ((Nat.div_lt_iff_lt_mul (pow_pos hp.pos k)).mpr (by rw [mul_comm, ← hp_eq]; exact hlt)),
        by rw [← hvf.2]; exact Nat.mod_add_div v (p ^ k)⟩)
  rw [← hbij, Finset.card_range]

/-- The modular odometer shift `odometerShiftModP` preserves every mod-`p^k` filtration. -/
theorem odometerShiftModP_preserves_filtration {p B Δ c₁ c₂ : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 1 ≤ B) (_hΔ : 1 ≤ Δ)
    (hdvd : p ∣ (2 ^ Δ - 1)) (hc₁ : c₁ % p ≠ 0) (hc₂ : c₂ % p ≠ 0)
    (hshift_c : (c₁ + (2 ^ Δ - 1) / p) % p = c₂ % p) :
    IsFiltrationPreservingBij p B c₁ c₂ (odometerShiftModP p B Δ) := by
  set a : ℕ := (2 ^ Δ - 1) / p
  have h2Δ_mod : 2 ^ Δ % p = 1 := by
    have hge : 1 ≤ 2 ^ Δ := Nat.one_le_two_pow
    rcases hdvd with ⟨t, ht⟩
    have : 2 ^ Δ = p * t + 1 := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := hp.two_le; omega)]
  have hmod_k : ∀ k : ℕ, 1 ≤ k → k ≤ B → ∀ u : ℕ,
      odometerShiftModP p B Δ u % p ^ k = (2 ^ Δ * u + a) % p ^ k := fun k _ hkB u => by
    unfold odometerShiftModP; exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p hkB)
  have hmaps : Set.MapsTo (odometerShiftModP p B Δ) (classModP p B c₁ : Set ℕ)
      (classModP p B c₂ : Set ℕ) := by
    intro u hu
    have huc := Finset.mem_filter.mp hu
    have hlt : odometerShiftModP p B Δ u < p ^ B := Nat.mod_lt _ (pow_pos hp.pos B)
    have hmodp : odometerShiftModP p B Δ u % p = c₂ % p := by
      have h1 := hmod_k 1 (by decide) hB u
      rw [pow_one] at h1; rw [h1]
      calc (2 ^ Δ * u + a) % p
          = (((2 ^ Δ % p) * (u % p)) % p + a % p) % p := by rw [Nat.add_mod, Nat.mul_mod]
        _ = (u % p % p + a % p) % p := by rw [h2Δ_mod, one_mul]
        _ = (c₁ % p + a % p) % p := by rw [Nat.mod_mod, huc.2]
        _ = (c₁ + a) % p := (Nat.add_mod c₁ a p).symm
        _ = c₂ % p := hshift_c
    exact Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr ⟨hlt, by rw [hmodp]; exact hc₂⟩, hmodp⟩
  have hiff : ∀ k : ℕ, 1 ≤ k → k ≤ B → ∀ u ∈ classModP p B c₁, ∀ v ∈ classModP p B c₁,
      odometerShiftModP p B Δ u % p ^ k = odometerShiftModP p B Δ v % p ^ k ↔
        u % p ^ k = v % p ^ k := by
    intro k hk1 hkB u _ v _
    rw [hmod_k k hk1 hkB u, hmod_k k hk1 hkB v]
    constructor
    · intro h
      have hz : ((2 ^ Δ * u + a : ℕ) : ZMod (p ^ k)) = ((2 ^ Δ * v + a : ℕ) : ZMod (p ^ k)) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
      push_cast at hz
      have hz2 : (2 : ZMod (p ^ k)) ^ Δ * (u : ZMod (p ^ k)) =
          (2 : ZMod (p ^ k)) ^ Δ * (v : ZMod (p ^ k)) := add_right_cancel hz
      have h2p : Nat.Coprime 2 p := by
        rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hp_odd
      have hcop : Nat.Coprime (2 ^ Δ) (p ^ k) := (h2p.pow_left Δ).pow_right k
      have hu2 : IsUnit ((2 : ZMod (p ^ k)) ^ Δ) := by
        simpa [Nat.cast_pow] using (ZMod.isUnit_iff_coprime (2 ^ Δ) (p ^ k)).mpr hcop
      exact (ZMod.natCast_eq_natCast_iff' u v (p ^ k)).mp (hu2.mul_left_cancel hz2)
    · intro h
      have hz : (u : ZMod (p ^ k)) = (v : ZMod (p ^ k)) :=
        (ZMod.natCast_eq_natCast_iff' u v (p ^ k)).mpr h
      refine (ZMod.natCast_eq_natCast_iff' _ _ _).mp ?_
      push_cast; rw [hz]
  have hinj : Set.InjOn (odometerShiftModP p B Δ) (classModP p B c₁ : Set ℕ) := by
    intro u hu v hv heq
    have hm := (hiff B hB le_rfl u hu v hv).mp (by rw [heq])
    rwa [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (Finset.mem_filter.mp hu).1).1,
         Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (Finset.mem_filter.mp hv).1).1] at hm
  have hsurj : Set.SurjOn (odometerShiftModP p B Δ) (classModP p B c₁ : Set ℕ)
      (classModP p B c₂ : Set ℕ) :=
    Finset.surjOn_of_injOn_of_card_le (f := odometerShiftModP p B Δ)
      (fun u hu => hmaps hu) hinj (by rw [card_classModP_eq hp hB hc₁, card_classModP_eq hp hB hc₂])
  exact ⟨⟨hmaps, hinj, hsurj⟩, hiff⟩

lemma condExpClassModP_self_adjoint {p B c k : ℕ} (f g : ℕ → ℝ) :
    ∑ u ∈ classModP p B c, condExpClassModP p B c k f u * g u =
      ∑ u ∈ classModP p B c, f u * condExpClassModP p B c k g u := by
  unfold condExpClassModP
  simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v % p ^ k = u % p ^ k
  · simp [h]; ring
  · simp [h, Ne.symm h]

lemma condExpClassModP_tower {p B c j k : ℕ}
    (hp : p.Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkB : k ≤ B) (f : ℕ → ℝ)
    {u : ℕ} (_hu : u ∈ classModP p B c) :
    condExpClassModP p B c j (condExpClassModP p B c k f) u =
      condExpClassModP p B c j f u := by
  have hdvd : p ^ j ∣ p ^ k := Nat.pow_dvd_pow p hjk
  unfold condExpClassModP
  have hpull : ∑ v ∈ classModP p B c,
        (if v % p ^ j = u % p ^ j then
          (1 / ((p ^ (B - k) : ℕ) : ℝ)) *
            ∑ w ∈ classModP p B c, if w % p ^ k = v % p ^ k then f w else 0
        else 0) =
      (1 / ((p ^ (B - k) : ℕ) : ℝ)) *
        ∑ w ∈ classModP p B c, ∑ v ∈ classModP p B c,
          if v % p ^ j = u % p ^ j ∧ w % p ^ k = v % p ^ k then f w else 0 := by
    have h1 : ∀ v ∈ classModP p B c,
        (if v % p ^ j = u % p ^ j then
          (1 / ((p ^ (B - k) : ℕ) : ℝ)) *
            ∑ w ∈ classModP p B c, if w % p ^ k = v % p ^ k then f w else 0
        else 0) =
        (1 / ((p ^ (B - k) : ℕ) : ℝ)) *
          ∑ w ∈ classModP p B c,
            if v % p ^ j = u % p ^ j ∧ w % p ^ k = v % p ^ k then f w else 0 := fun v _ => by
      split_ifs with h
      · congr 1; exact Finset.sum_congr rfl fun w _ => by simp [h]
      · simp [h]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
  rw [hpull]
  have hinner : ∀ w ∈ classModP p B c,
      ∑ v ∈ classModP p B c,
        (if v % p ^ j = u % p ^ j ∧ w % p ^ k = v % p ^ k then f w else 0) =
      ((p ^ (B - k) : ℕ) : ℝ) * (if w % p ^ j = u % p ^ j then f w else 0) := fun w hw => by
    by_cases hwj : w % p ^ j = u % p ^ j
    · rw [ite_eq_left hwj]
      have hpred : ∀ v, (v % p ^ j = u % p ^ j ∧ w % p ^ k = v % p ^ k) ↔
          v % p ^ k = w % p ^ k := fun v =>
        ⟨fun h => h.2.symm, fun h => ⟨by
          rw [← Nat.mod_mod_of_dvd v hdvd, h, Nat.mod_mod_of_dvd w hdvd, hwj], h.symm⟩⟩
      simp_rw [hpred]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          card_fiber_classModP hp (by omega) hkB hw]
    · rw [ite_eq_right hwj, mul_zero]
      exact Finset.sum_eq_zero fun v _ => ite_eq_right fun h => hwj (by
        rw [← Nat.mod_mod_of_dvd w hdvd, h.2, Nat.mod_mod_of_dvd v hdvd, h.1])
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hp_pos : (0 : ℝ) < ((p ^ (B - k) : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos (B - k)
  field_simp [hp_pos.ne']

lemma condExpClassModP_one_eq_mean {p B c : ℕ}
    (hp : p.Prime) (hB : 1 ≤ B) (f : ℕ → ℝ) {u : ℕ} (hu : u ∈ classModP p B c) :
    condExpClassModP p B c 1 f u = meanClassModP p B c f := by
  have hcf : (classModP p B c).card = p ^ (B - 1) := by
    have hf := card_fiber_classModP hp le_rfl hB hu
    have hall : (classModP p B c).filter (fun v => v % p ^ 1 = u % p ^ 1) = classModP p B c :=
      Finset.filter_true_of_mem fun v hv => by
        rw [pow_one, (Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hu).2]
    rwa [hall] at hf
  unfold condExpClassModP meanClassModP
  rw [hcf]; congr 1
  exact Finset.sum_congr rfl fun v hv => ite_eq_left (by
    rw [pow_one, (Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hu).2])

lemma condExpClassModP_self_id {p B c : ℕ} (f : ℕ → ℝ) {u : ℕ} (hu : u ∈ classModP p B c) :
    condExpClassModP p B c B f u = f u := by
  unfold condExpClassModP
  rw [Nat.sub_self, pow_zero, Nat.cast_one, div_one, one_mul, Finset.sum_eq_single u]
  · exact ite_eq_left rfl
  · intro v hv hne
    exact ite_eq_right fun hm => hne (by
      rwa [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (Finset.mem_filter.mp hv).1).1,
           Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (Finset.mem_filter.mp hu).1).1] at hm)
  · intro h; exact absurd hu h

lemma condExpClassModP_sub {p B c k : ℕ} (f g : ℕ → ℝ) (u : ℕ) :
    condExpClassModP p B c k (fun v => f v - g v) u =
      condExpClassModP p B c k f u - condExpClassModP p B c k g u := by
  unfold condExpClassModP; rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

lemma condExpClassModP_martDiff_eq_zero {p B c m : ℕ}
    (hp : p.Prime) (hm1 : 1 ≤ m) (hmB : m + 1 ≤ B) (f : ℕ → ℝ)
    {u : ℕ} (hu : u ∈ classModP p B c) :
    condExpClassModP p B c m (martDiffClassModP p B c (m + 1) f) u = 0 := by
  unfold martDiffClassModP
  rw [show m + 1 - 1 = m by omega, condExpClassModP_sub,
      condExpClassModP_tower hp hm1 (by omega) hmB f hu,
      condExpClassModP_tower hp hm1 le_rfl (by omega) f hu, sub_self]

/-- **Theorem 2b (`ultrametric_martingale_diff_cross_orthogonality`):**
Exact cross-level orthogonality `∑ Δ_k F * Δ_j G = 0` for all `2 ≤ j < k ≤ B`. -/
theorem ultrametric_martingale_diff_cross_orthogonality {p B c j k : ℕ}
    (hp : p.Prime) (hj2 : 2 ≤ j) (hjk : j < k) (hkB : k ≤ B) (F G : ℕ → ℝ) :
    ∑ u ∈ classModP p B c, martDiffClassModP p B c k F u * martDiffClassModP p B c j G u = 0 := by
  have hkeep : ∀ m : ℕ, 1 ≤ m → m ≤ k - 1 → ∀ g : ℕ → ℝ, ∀ u ∈ classModP p B c,
      condExpClassModP p B c (k - 1) (condExpClassModP p B c m g) u =
        condExpClassModP p B c m g u := fun m hm1 hmk g u hu => by
    have hdvd : p ^ m ∣ p ^ (k - 1) := Nat.pow_dvd_pow p hmk
    unfold condExpClassModP
    have hrew : ∀ v ∈ classModP p B c,
        (if v % p ^ (k - 1) = u % p ^ (k - 1) then
          (1 / ((p ^ (B - m) : ℕ) : ℝ)) *
            ∑ w ∈ classModP p B c, if w % p ^ m = v % p ^ m then g w else 0
        else 0) =
        if v % p ^ (k - 1) = u % p ^ (k - 1) then
          (1 / ((p ^ (B - m) : ℕ) : ℝ)) *
            ∑ w ∈ classModP p B c, if w % p ^ m = u % p ^ m then g w else 0
        else 0 := fun v _ => by
      by_cases hv : v % p ^ (k - 1) = u % p ^ (k - 1)
      · have hvm : v % p ^ m = u % p ^ m := by
          rw [← Nat.mod_mod_of_dvd v hdvd, hv, Nat.mod_mod_of_dvd u hdvd]
        simp [hv, hvm]
      · simp [hv]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_fiber_classModP hp (by omega) (by omega) hu]
    have hp_pos : (0 : ℝ) < ((p ^ (B - (k - 1)) : ℕ) : ℝ) := by
      exact_mod_cast pow_pos hp.pos (B - (k - 1))
    field_simp [hp_pos.ne']
  have hconst : ∀ u ∈ classModP p B c,
      condExpClassModP p B c (k - 1) (martDiffClassModP p B c j G) u =
        martDiffClassModP p B c j G u := fun u hu => by
    unfold martDiffClassModP
    rw [condExpClassModP_sub, hkeep j (by omega) (by omega) G u hu,
        hkeep (j - 1) (by omega) (by omega) G u hu]
  have hzero : ∀ u ∈ classModP p B c,
      condExpClassModP p B c (k - 1) (martDiffClassModP p B c k F) u = 0 := fun u hu => by
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq]
    exact condExpClassModP_martDiff_eq_zero hp (by omega) (by omega) F hu
  calc ∑ u ∈ classModP p B c, martDiffClassModP p B c k F u * martDiffClassModP p B c j G u
      = ∑ u ∈ classModP p B c,
          martDiffClassModP p B c k F u * condExpClassModP p B c (k - 1) (martDiffClassModP p B c j G) u :=
        Finset.sum_congr rfl fun u hu => by rw [hconst u hu]
    _ = ∑ u ∈ classModP p B c,
          condExpClassModP p B c (k - 1) (martDiffClassModP p B c k F) u * martDiffClassModP p B c j G u :=
        (condExpClassModP_self_adjoint _ _).symm
    _ = 0 := Finset.sum_eq_zero fun u hu => by rw [hzero u hu, zero_mul]

private lemma sum_martDiff_eq {p B c : ℕ} (f : ℕ → ℝ) (u : ℕ) :
    ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Icc 2 m, martDiffClassModP p B c k f u =
        condExpClassModP p B c m f u - condExpClassModP p B c 1 f u
  | 0, hm => absurd hm (by omega)
  | 1, _ => by simp
  | m + 2, _ => by
      have hI : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), sum_martDiff_eq f u (m + 1) (by omega)]
      unfold martDiffClassModP; rw [show m + 2 - 1 = m + 1 by omega]; ring

/-- **Theorem 2c (`ultrametric_martingale_diff_cov_sum`):**
Exact telescoping covariance identity `Cov(F, G ∘ ψ) = ∑_{k=2}^B E[Δ_k F * Δ_k (G ∘ ψ)]`. -/
theorem ultrametric_martingale_diff_cov_sum {p B c₁ c₂ : ℕ} {ψ : ℕ → ℕ}
    (hp : p.Prime) (hB : 2 ≤ B) (_hψ : IsFiltrationPreservingBij p B c₁ c₂ ψ) (F G : ℕ → ℝ) :
    covClassModP p B c₁ F (fun x => G (ψ x)) =
      ∑ k ∈ Finset.Icc 2 B,
        meanClassModP p B c₁ (fun u =>
          martDiffClassModP p B c₁ k F u * martDiffClassModP p B c₁ k (fun x => G (ψ x)) u) := by
  set Gψ : ℕ → ℝ := fun x => G (ψ x)
  unfold covClassModP meanClassModP
  rw [← Finset.mul_sum]; congr 1
  calc ∑ u ∈ classModP p B c₁, (F u - meanClassModP p B c₁ F) * (Gψ u - meanClassModP p B c₁ Gψ)
      = ∑ u ∈ classModP p B c₁,
          (∑ k ∈ Finset.Icc 2 B, martDiffClassModP p B c₁ k F u) *
            (∑ j ∈ Finset.Icc 2 B, martDiffClassModP p B c₁ j Gψ u) :=
        Finset.sum_congr rfl fun u hu => by
          rw [sum_martDiff_eq F u B (by omega), sum_martDiff_eq Gψ u B (by omega),
              condExpClassModP_self_id F hu, condExpClassModP_one_eq_mean hp (by omega) F hu,
              condExpClassModP_self_id Gψ hu, condExpClassModP_one_eq_mean hp (by omega) Gψ hu]
    _ = ∑ k ∈ Finset.Icc 2 B, ∑ j ∈ Finset.Icc 2 B,
          ∑ u ∈ classModP p B c₁, martDiffClassModP p B c₁ k F u * martDiffClassModP p B c₁ j Gψ u := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 2 B,
          ∑ u ∈ classModP p B c₁, martDiffClassModP p B c₁ k F u * martDiffClassModP p B c₁ k Gψ u := by
        refine Finset.sum_congr rfl fun k hk => Finset.sum_eq_single k (fun j hj hne => ?_)
          (fun h => absurd hk h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ultrametric_martingale_diff_cross_orthogonality hp (Finset.mem_Icc.mp hj).1 hlt
            (Finset.mem_Icc.mp hk).2 F Gψ
        · have hsw := ultrametric_martingale_diff_cross_orthogonality hp (Finset.mem_Icc.mp hk).1 hgt
            (Finset.mem_Icc.mp hj).2 Gψ F (c := c₁)
          rw [show (∑ u ∈ classModP p B c₁,
              martDiffClassModP p B c₁ k F u * martDiffClassModP p B c₁ j Gψ u) =
              ∑ u ∈ classModP p B c₁,
              martDiffClassModP p B c₁ j Gψ u * martDiffClassModP p B c₁ k F u from
            Finset.sum_congr rfl fun _ _ => mul_comm _ _]
          exact hsw

end

end CollatzAnalytic.KrasikovDoobOdometerIsometryAndMartingaleOrthogonalityBase

-- APAF Bioinformatics | KrasikovDoobOdometerIsometryAndMartingaleOrthogonalityBase.lean | Approved | 2026-12-25
