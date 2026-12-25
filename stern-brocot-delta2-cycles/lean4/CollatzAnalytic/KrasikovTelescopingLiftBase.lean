/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.KrasikovMdpLiftDualityCore

/-!
# Multi-Scale Lift Compatibility Base for `klCycleSum` (`#636` Base)

Defines `kirchhoffLamP`, `klLiftIter`, `klTelescopingLam`, and `normalizedSyracuseDensity`,
and proves unconditionally (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) the universal multi-scale lift-compatibility theorem
`klCycleSum_lift_compat` across all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, `1 ≤ m`, `m + 1 < k`.
-/

namespace CollatzAnalytic.KrasikovTelescopingLiftBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovMdpLiftDualityCore

/-! ## 1. Definitions: Kirchhoff Eigenvalue, Iterated Lift, & Telescoping Sum -/

/-- Parametric Kirchhoff eigenvalue `λ_p(α) = p^(α - 1) / (2^α - 1)`. -/
def kirchhoffLamP (p : ℕ) (α : ℝ) : ℝ :=
  (p : ℝ) ^ (α - 1) / ((2 : ℝ) ^ α - 1)

/-- Iterated `klCycleSum` sequence starting from `g₀` on level `k₀`. -/
def klLiftIter (p : ℕ) (c : ℤ) (α : ℝ) (k₀ : ℕ) (g₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => g₀
  | m + 1 => klCycleSum p c (k₀ + m + 1) α (klLiftIter p c α k₀ g₀ m)

/-- Cumulative telescoping dual vector `Λ_M(u) = ∑_{m=0}^{M-1} g_m(u % p^(k₀ + m))`. -/
def klTelescopingLam (p : ℕ) (c : ℤ) (α : ℝ) (k₀ : ℕ) (g₀ : ℕ → ℝ) (M u : ℕ) : ℝ :=
  ∑ m ∈ Finset.range M, klLiftIter p c α k₀ g₀ m (u % p ^ (k₀ + m))

/-- Normalized `M`-step tilted Syracuse density `h_M(r) = g_M(r) / λ_p(α)^M` from `g₀ ≡ 1` on `R_1`. -/
def normalizedSyracuseDensity (p : ℕ) (c : ℤ) (α : ℝ) (M r : ℕ) : ℝ :=
  klLiftIter p c α 1 (fun _ => 1) M r / (kirchhoffLamP p α) ^ M

/-! ## 2. Modular Lift Helpers & Exact Multi-Scale Lift Compatibility -/

lemma card_coprimeModP_eq_totient {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (coprimeModP p k).card = Nat.totient (p ^ k) := by
  have heq : coprimeModP p k = (Finset.range (p ^ k)).filter (fun r => (p ^ k).Coprime r) := by
    ext r; simp only [coprimeModP, Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro _
    rw [Nat.coprime_pow_left_iff hk, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  rw [heq]; rfl

lemma totient_prime_pow_mul {p m k : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hmk : m ≤ k) :
    Nat.totient (p ^ k) = p ^ (k - m) * Nat.totient (p ^ m) := by
  rw [Nat.totient_prime_pow hp (by omega : 0 < k), Nat.totient_prime_pow hp (by omega : 0 < m)]
  have hexp : k - 1 = (k - m) + (m - 1) := by omega
  rw [hexp, pow_add]; ring

lemma card_coprimeModP_step {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    (coprimeModP p k).card = p * (coprimeModP p (k - 1)).card := by
  rw [card_coprimeModP_eq_totient hp (by omega), card_coprimeModP_eq_totient hp (by omega),
    totient_prime_pow_mul hp (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ k)]
  rw [show k - (k - 1) = 1 by omega, pow_one]

private lemma oddChildModP_mod_dvd {p : ℕ} (c : ℤ) {m k : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 1 ≤ m) (hmk : m + 1 ≤ k) (r₀ : ℕ) :
    oddChildModP p c k r₀ % p ^ (m + 1) = oddChildModP p c (m + 1) (r₀ % p ^ m) := by
  have hdvd : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_dvd_pow p hmk
  have h2k : (2 : ℤ) * (((p ^ k + 1) / 2 : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k)
  have h2m : (2 : ℤ) * (((p ^ (m + 1) + 1) / 2 : ℕ) : ℤ) = ((p ^ (m + 1) : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := m + 1)
  have hck := oddChildModP_cast_eq c hp r₀ (k := k)
  have hcm := oddChildModP_cast_eq c hp (r₀ % p ^ m) (k := m + 1)
  have hmod_rhs : (2 : ℤ) * (oddChildModP p c k r₀ : ℤ) ≡
      (2 : ℤ) * (oddChildModP p c (m + 1) (r₀ % p ^ m) : ℤ) [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)] := by
    have h1 : (oddChildModP p c k r₀ : ℤ) ≡
        ((p : ℤ) * (r₀ : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)] := by
      have : (oddChildModP p c k r₀ : ℤ) ≡
          ((p : ℤ) * (r₀ : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
        rw [hck]; exact Int.mod_modEq _ _
      exact this.of_dvd hdvd
    have h2 : (oddChildModP p c (m + 1) (r₀ % p ^ m) : ℤ) ≡
        ((p : ℤ) * ((r₀ % p ^ m : ℕ) : ℤ) + c) * (((p ^ (m + 1) + 1) / 2 : ℕ) : ℤ)
          [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)] := by
      rw [hcm]; exact Int.mod_modEq _ _
    have hm1 := h1.mul_left 2
    have hm2 := h2.mul_left 2
    have hr1 : (2 : ℤ) * (((p : ℤ) * (r₀ : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) ≡
        (p : ℤ) * (r₀ : ℤ) + c [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)] := by
      rw [show (2 : ℤ) * (((p : ℤ) * (r₀ : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) =
          ((p : ℤ) * (r₀ : ℤ) + c) * ((p ^ k : ℕ) : ℤ) + ((p : ℤ) * (r₀ : ℤ) + c) by
        rw [mul_left_comm, h2k]; ring]
      rw [Int.modEq_iff_dvd]; rcases hdvd with ⟨t, ht⟩
      exact ⟨-((p : ℤ) * (r₀ : ℤ) + c) * t, by rw [ht]; ring⟩
    have hr2 : (2 : ℤ) * (((p : ℤ) * ((r₀ % p ^ m : ℕ) : ℤ) + c) * (((p ^ (m + 1) + 1) / 2 : ℕ) : ℤ)) ≡
        (p : ℤ) * ((r₀ % p ^ m : ℕ) : ℤ) + c [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)] := by
      rw [show (2 : ℤ) * (((p : ℤ) * ((r₀ % p ^ m : ℕ) : ℤ) + c) * (((p ^ (m + 1) + 1) / 2 : ℕ) : ℤ)) =
          ((p : ℤ) * ((r₀ % p ^ m : ℕ) : ℤ) + c) * ((p ^ (m + 1) : ℕ) : ℤ) +
            ((p : ℤ) * ((r₀ % p ^ m : ℕ) : ℤ) + c) by
        rw [mul_left_comm, h2m]; ring]
      rw [Int.modEq_iff_dvd]
      exact ⟨-((p : ℤ) * ((r₀ % p ^ m : ℕ) : ℤ) + c), by ring⟩
    have hr_eq : (p : ℤ) * (r₀ : ℤ) + c ≡
        (p : ℤ) * ((r₀ % p ^ m : ℕ) : ℤ) + c [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)] := by
      have hd : r₀ = r₀ % p ^ m + p ^ m * (r₀ / p ^ m) := by linarith [Nat.div_add_mod r₀ (p ^ m)]
      have hpow : p ^ (m + 1) = p * p ^ m := by rw [pow_succ']
      rw [Int.modEq_iff_dvd]
      have h1Z : (r₀ : ℤ) = ((r₀ % p ^ m : ℕ) : ℤ) + ((p ^ m : ℕ) : ℤ) * ((r₀ / p ^ m : ℕ) : ℤ) := by
        exact_mod_cast hd
      have hpZ : ((p ^ (m + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ m : ℕ) : ℤ) := by exact_mod_cast hpow
      refine ⟨-((r₀ / p ^ m : ℕ) : ℤ), ?_⟩; rw [h1Z, hpZ]; ring
    exact (hm1.trans hr1).trans (hr_eq.trans (hm2.trans hr2).symm)
  have hcancel : (oddChildModP p c k r₀ : ℤ) ≡
      (oddChildModP p c (m + 1) (r₀ % p ^ m) : ℤ) [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)] := by
    have hmul := hmod_rhs.mul_left (((p ^ (m + 1) + 1) / 2 : ℕ) : ℤ)
    have hrew : ∀ x : ℤ, (((p ^ (m + 1) + 1) / 2 : ℕ) : ℤ) * (2 * x) ≡
        x [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)] := fun x => by
      rw [show (((p ^ (m + 1) + 1) / 2 : ℕ) : ℤ) * (2 * x) =
          x * ((p ^ (m + 1) : ℕ) : ℤ) + x by rw [← mul_assoc, mul_comm _ (2 : ℤ), h2m]; ring]
      rw [Int.modEq_iff_dvd]; exact ⟨-x, by ring⟩
    exact (hrew _).symm.trans (hmul.trans (hrew _))
  have hlt_m : oddChildModP p c (m + 1) (r₀ % p ^ m) < p ^ (m + 1) := by
    have hpos : (0 : ℤ) < ((p ^ (m + 1) : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos (m + 1)
    have hl := Int.emod_lt_of_pos
      (((p : ℤ) * ((r₀ % p ^ m : ℕ) : ℤ) + c) * (((p ^ (m + 1) + 1) / 2 : ℕ) : ℤ)) hpos
    rw [← hcm] at hl; exact_mod_cast hl
  have hmodZ : (oddChildModP p c k r₀ : ℤ) % ((p ^ (m + 1) : ℕ) : ℤ) =
      (oddChildModP p c (m + 1) (r₀ % p ^ m) : ℤ) := by
    rw [show (oddChildModP p c (m + 1) (r₀ % p ^ m) : ℤ) =
        (oddChildModP p c (m + 1) (r₀ % p ^ m) : ℤ) % ((p ^ (m + 1) : ℕ) : ℤ) from
      (Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt_m)).symm]
    exact hcancel
  have _hm := hm
  exact_mod_cast hmodZ

private lemma oddChildModP_inj_mod {p : ℕ} {c : ℤ} {m : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 1 ≤ m)
    {u₁ u₂ : ℕ} (hu₁ : u₁ < p ^ m) (hu₂ : u₂ < p ^ m)
    (heq : oddChildModP p c (m + 1) u₁ = oddChildModP p c (m + 1) u₂) : u₁ = u₂ := by
  have h2m : (2 : ℤ) * (((p ^ (m + 1) + 1) / 2 : ℕ) : ℤ) = ((p ^ (m + 1) : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := m + 1)
  have hc1 := oddChildModP_cast_eq c hp u₁ (k := m + 1)
  have hc2 := oddChildModP_cast_eq c hp u₂ (k := m + 1)
  have hm_eq : (p : ℤ) * (u₁ : ℤ) + c ≡ (p : ℤ) * (u₂ : ℤ) + c [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)] := by
    have h1 : (oddChildModP p c (m + 1) u₁ : ℤ) = (oddChildModP p c (m + 1) u₂ : ℤ) := by
      exact_mod_cast heq
    rw [hc1, hc2] at h1
    have hme : ((p : ℤ) * (u₁ : ℤ) + c) * (((p ^ (m + 1) + 1) / 2 : ℕ) : ℤ) ≡
        ((p : ℤ) * (u₂ : ℤ) + c) * (((p ^ (m + 1) + 1) / 2 : ℕ) : ℤ)
          [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)] := h1
    have hmul := hme.mul_left 2
    have hrew : ∀ x : ℤ, (2 : ℤ) * (x * (((p ^ (m + 1) + 1) / 2 : ℕ) : ℤ)) =
        x * ((p ^ (m + 1) : ℕ) : ℤ) + x := fun x => by rw [mul_left_comm, h2m]; ring
    rw [hrew, hrew] at hmul
    rw [Int.modEq_iff_dvd] at hmul ⊢
    rcases hmul with ⟨q, hq⟩
    exact ⟨q + ((p : ℤ) * (u₁ : ℤ) + c) - ((p : ℤ) * (u₂ : ℤ) + c), by linarith⟩
  rw [Int.modEq_iff_dvd] at hm_eq
  rcases hm_eq with ⟨q, hq⟩
  have hpowZ : ((p ^ (m + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ m : ℕ) : ℤ) := by
    exact_mod_cast (by rw [pow_succ'] : p ^ (m + 1) = p * p ^ m)
  have hdiff : (u₂ : ℤ) - (u₁ : ℤ) = ((p ^ m : ℕ) : ℤ) * q := by
    have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [hpowZ] at hq
    exact mul_left_cancel₀ hp_ne (by linarith)
  have hpm_pos : (0 : ℤ) < ((p ^ m : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos m
  have hq0 : q = 0 := by
    by_cases hn : q ≤ -1
    · exfalso; have : ((p ^ m : ℕ) : ℤ) * q ≤ -((p ^ m : ℕ) : ℤ) := by nlinarith
      omega
    · by_cases hp' : 1 ≤ q
      · exfalso; have : ((p ^ m : ℕ) : ℤ) ≤ ((p ^ m : ℕ) : ℤ) * q := by nlinarith
        omega
      · omega
  have _hm := hm
  rw [hq0, mul_zero] at hdiff; omega

private lemma dualCP_lift_compat {p : ℕ} {c : ℤ} {m k : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hm : 1 ≤ m) (hmk : m + 1 < k) (f : ℕ → ℝ)
    {s : ℕ} (hs : s ∈ coprimeModP p k) :
    dualCP p c k (fun u => f (u % p ^ m)) s =
      dualCP p c (m + 1) f (s % p ^ (m + 1)) := by
  have hs_lt : s < p ^ k := (coprimeModP_mem_iff.mp hs).1
  have _hc := hc
  have h2k : (2 : ℤ) * (((p ^ k + 1) / 2 : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k)
  unfold dualCP
  have hsum_zero_or_single :
      ∀ u ∈ coprimeModP p m,
        (if oddChildModP p c (m + 1) u = s % p ^ (m + 1) then f u else 0) =
        ∑ r₀ ∈ (coprimeModP p (k - 1)).filter (fun r₀ => r₀ % p ^ m = u),
          if oddChildModP p c k r₀ = s then f u else 0 := by
    intro u hu
    have hu_lt : u < p ^ m := (coprimeModP_mem_iff.mp hu).1
    have hu_modp : u % p ≠ 0 := (coprimeModP_mem_iff.mp hu).2
    by_cases hhit : oddChildModP p c (m + 1) u = s % p ^ (m + 1)
    · rw [ite_eq_left hhit]
      have hdiv_pm1 : ((p ^ (m + 1) : ℕ) : ℤ) ∣ (2 * (s : ℤ) - ((p : ℤ) * (u : ℤ) + c)) := by
        have h2m : (2 : ℤ) * (((p ^ (m + 1) + 1) / 2 : ℕ) : ℤ) = ((p ^ (m + 1) : ℕ) : ℤ) + 1 := by
          exact_mod_cast two_mul_inv2_pow_p hp_odd (k := m + 1)
        have hcm := oddChildModP_cast_eq c hp u (k := m + 1)
        rw [hhit] at hcm
        have h1 : (s : ℤ) ≡
            ((p : ℤ) * (u : ℤ) + c) * (((p ^ (m + 1) + 1) / 2 : ℕ) : ℤ)
              [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)] := by
          have hs_eq : ((s % p ^ (m + 1) : ℕ) : ℤ) = (s : ℤ) % ((p ^ (m + 1) : ℕ) : ℤ) := by
            push_cast; rfl
          rw [hs_eq] at hcm
          exact (Int.mod_modEq (s : ℤ) _).symm.trans (hcm ▸ Int.mod_modEq _ _)
        have hm2 := h1.mul_left 2
        rw [show (2 : ℤ) * (((p : ℤ) * (u : ℤ) + c) * (((p ^ (m + 1) + 1) / 2 : ℕ) : ℤ)) =
            ((p : ℤ) * (u : ℤ) + c) * ((p ^ (m + 1) : ℕ) : ℤ) + ((p : ℤ) * (u : ℤ) + c) by
          rw [mul_left_comm, h2m]; ring] at hm2
        have hfin : (2 : ℤ) * (s : ℤ) ≡ (p : ℤ) * (u : ℤ) + c [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)] := by
          refine hm2.trans ?_; rw [Int.modEq_iff_dvd]; exact ⟨-((p : ℤ) * (u : ℤ) + c), by ring⟩
        rw [Int.modEq_iff_dvd] at hfin
        rcases hfin with ⟨q, hq⟩; exact ⟨-q, by linarith⟩
      rcases hdiv_pm1 with ⟨t, ht⟩
      set Q : ℕ := p ^ (k - 1 - m)
      have hQ_pos : 0 < Q := pow_pos hp.pos _
      set j₀ : ℕ := (t % (Q : ℤ)).toNat
      have hj0_lt : j₀ < Q := by
        have hQZ : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
        have := Int.emod_lt_of_pos t hQZ
        exact_mod_cast (Int.toNat_of_nonneg (Int.emod_nonneg t hQZ.ne')).symm ▸ this
      set r_star : ℕ := u + j₀ * p ^ m
      have hpk1_eq : p ^ (k - 1) = Q * p ^ m := by
        dsimp only [Q]; rw [← pow_add, show k - 1 - m + m = k - 1 by omega]
      have hpk_eq : p ^ k = p * p ^ (k - 1) := by
        rw [← pow_succ', show k - 1 + 1 = k by omega]
      have hr_star_lt : r_star < p ^ (k - 1) := by
        dsimp only [r_star]; rw [hpk1_eq]; nlinarith [pow_pos hp.pos m]
      have hr_star_modm : r_star % p ^ m = u := by
        dsimp only [r_star]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt]
      have hr_star_mem : r_star ∈ coprimeModP p (k - 1) := by
        rw [coprimeModP_mem_iff]
        refine ⟨hr_star_lt, ?_⟩
        rw [← Nat.mod_mod_of_dvd r_star (dvd_pow_self p (by omega : m ≠ 0)), hr_star_modm]
        exact hu_modp
      have hr_star_child : oddChildModP p c k r_star = s := by
        have hck := oddChildModP_cast_eq c hp r_star (k := k)
        have hj0Z : (j₀ : ℤ) = t % (Q : ℤ) := by
          dsimp only [j₀]
          exact Int.toNat_of_nonneg (Int.emod_nonneg t (by exact_mod_cast hQ_pos.ne'))
        have ht_cong : (2 : ℤ) * (s : ℤ) ≡ (p : ℤ) * (r_star : ℤ) + c [ZMOD ((p ^ k : ℕ) : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          have hd_t : (Q : ℤ) ∣ (j₀ : ℤ) - t := by
            rw [hj0Z]
            exact (Int.modEq_iff_dvd.mp (Int.mod_modEq t (Q : ℤ))).elim fun q hq =>
              ⟨-q, by linarith⟩
          rcases hd_t with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hrZ : (r_star : ℤ) = (u : ℤ) + (j₀ : ℤ) * ((p ^ m : ℕ) : ℤ) := by
            dsimp only [r_star]; push_cast; rfl
          have hpm1Z : ((p ^ (m + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ m : ℕ) : ℤ) := by
            exact_mod_cast (by rw [pow_succ'] : p ^ (m + 1) = p * p ^ m)
          have hpkZ : ((p ^ k : ℕ) : ℤ) = (Q : ℤ) * ((p ^ (m + 1) : ℕ) : ℤ) := by
            exact_mod_cast (by rw [hpk_eq, hpk1_eq]; ring : p ^ k = Q * p ^ (m + 1))
          have hsub : (p : ℤ) * (r_star : ℤ) + c - 2 * (s : ℤ) =
              ((p ^ (m + 1) : ℕ) : ℤ) * ((j₀ : ℤ) - t) := by
            rw [hrZ, hpm1Z]; rw [hpm1Z] at ht; linarith
          rw [hsub, hq, hpkZ]; ring
        have hmul_c := ht_cong.mul_left (((p ^ k + 1) / 2 : ℕ) : ℤ)
        have h1 : (((p ^ k + 1) / 2 : ℕ) : ℤ) * (2 * (s : ℤ)) ≡
            (s : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
          rw [show (((p ^ k + 1) / 2 : ℕ) : ℤ) * (2 * (s : ℤ)) =
              (s : ℤ) * ((p ^ k : ℕ) : ℤ) + (s : ℤ) by rw [← mul_assoc, mul_comm _ (2 : ℤ), h2k]; ring]
          rw [Int.modEq_iff_dvd]; exact ⟨-(s : ℤ), by ring⟩
        have hfin : (s : ℤ) ≡
            ((p : ℤ) * (r_star : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)
              [ZMOD ((p ^ k : ℕ) : ℤ)] := by
          refine h1.symm.trans (hmul_c.trans ?_)
          rw [mul_comm]
        have hmodZ : (oddChildModP p c k r_star : ℤ) = (s : ℤ) := by
          rw [hck, show (s : ℤ) = (s : ℤ) % ((p ^ k : ℕ) : ℤ) from
            (Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hs_lt)).symm]
          exact hfin.symm
        exact_mod_cast hmodZ
      symm
      rw [Finset.sum_eq_single r_star]
      · rw [ite_eq_left hr_star_child]
      · intro r₀ hr₀ hne
        rw [Finset.mem_filter] at hr₀
        split_ifs with hchild
        · exfalso
          have h1 := oddChildModP_inj_mod hp hp_odd (by omega : 1 ≤ k - 1)
            (coprimeModP_mem_iff.mp hr₀.1).1 hr_star_lt
            (by rw [show k - 1 + 1 = k by omega]; exact hchild.trans hr_star_child.symm)
          exact hne h1
        · rfl
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hr_star_mem, hr_star_modm⟩) hnot
    · rw [ite_eq_right hhit]
      symm
      refine Finset.sum_eq_zero fun r₀ hr₀ => ?_
      rw [Finset.mem_filter] at hr₀
      split_ifs with hchild
      · exfalso
        have hm' := oddChildModP_mod_dvd c hp hp_odd hm (by omega : m + 1 ≤ k) r₀
        rw [hchild, hr₀.2] at hm'
        exact hhit hm'.symm
      · rfl
  have hbi : (coprimeModP p m).biUnion
      (fun u => (coprimeModP p (k - 1)).filter (fun r₀ => r₀ % p ^ m = u)) =
      coprimeModP p (k - 1) := by
    ext r₀; rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨_, _, hr⟩; exact (Finset.mem_filter.mp hr).1
    · intro hr
      refine ⟨r₀ % p ^ m, ?_, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
      rw [coprimeModP_mem_iff] at hr ⊢
      refine ⟨Nat.mod_lt _ (pow_pos hp.pos m), ?_⟩
      rw [Nat.mod_mod_of_dvd r₀ (dvd_pow_self p (by omega))]; exact hr.2
  have hdisj : (coprimeModP p m : Set ℕ).PairwiseDisjoint
      (fun u => (coprimeModP p (k - 1)).filter (fun r₀ => r₀ % p ^ m = u)) := by
    intro u₁ _ u₂ _ hne; refine Finset.disjoint_left.mpr ?_
    intro r₀ h1 h2; rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hsum_all := Finset.sum_congr rfl hsum_zero_or_single
  have hbi_sum : (∑ x ∈ coprimeModP p m,
      ∑ r₀ ∈ (coprimeModP p (k - 1)).filter (fun r₀ => r₀ % p ^ m = x),
        if oddChildModP p c k r₀ = s then f x else 0) =
      ∑ r₀ ∈ coprimeModP p (k - 1),
        if oddChildModP p c k r₀ = s then f (r₀ % p ^ m) else 0 := by
    have hinner_eq : ∀ x ∈ coprimeModP p m,
        (∑ r₀ ∈ (coprimeModP p (k - 1)).filter (fun r₀ => r₀ % p ^ m = x),
          if oddChildModP p c k r₀ = s then f x else 0) =
        ∑ r₀ ∈ (coprimeModP p (k - 1)).filter (fun r₀ => r₀ % p ^ m = x),
          if oddChildModP p c k r₀ = s then f (r₀ % p ^ m) else 0 := fun x _ =>
      Finset.sum_congr rfl fun r₀ hr₀ => by rw [(Finset.mem_filter.mp hr₀).2]
    rw [Finset.sum_congr rfl hinner_eq, ← Finset.sum_biUnion hdisj, hbi]
  have hmk_eq : m + 1 - 1 = m := by omega
  rw [hmk_eq, ← hbi_sum, ← hsum_all]

private lemma mul2PowP_mod_dvd {p m k : ℕ} (hmk : m ≤ k) (j r : ℕ) :
    mul2PowP p k j r % p ^ m = mul2PowP p m j (r % p ^ m) := by
  unfold mul2PowP
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p hmk), Nat.mul_mod_mod]

/-- **Exact Multi-Scale Lift Compatibility of `klCycleSum` (`#636` Base Theorem):**
Across all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, `1 ≤ m`, and `m + 1 < k`. -/
theorem klCycleSum_lift_compat {p : ℕ} {c : ℤ} {m k : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hm : 1 ≤ m) (hmk : m + 1 < k) (hα : 0 < α) (f : ℕ → ℝ)
    {r : ℕ} (hr : r ∈ coprimeModP p k) :
    klCycleSum p c k α (fun u => f (u % p ^ m)) r =
      klCycleSum p c (m + 1) α f (r % p ^ (m + 1)) := by
  set d := Nat.totient (p ^ (m + 1))
  set D := Nat.totient (p ^ k)
  set q := p ^ (k - (m + 1))
  have hD_eq : D = q * d := totient_prime_pow_mul hp (by omega) hmk.le
  have hr_mod : r % p ^ (m + 1) ∈ coprimeModP p (m + 1) := by
    rw [coprimeModP_mem_iff] at hr ⊢
    refine ⟨Nat.mod_lt _ (pow_pos hp.pos (m + 1)), ?_⟩
    rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]; exact hr.2
  have hterm : ∀ j : ℕ,
      (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
        dualCP p c k (fun u => f (u % p ^ m)) (mul2PowP p k j r) =
      (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
        dualCP p c (m + 1) f (mul2PowP p (m + 1) j (r % p ^ (m + 1))) := fun j => by
    rw [dualCP_lift_compat hp hp_odd hc hm hmk f (mul2PowP_mem hp hp_odd hr),
      mul2PowP_mod_dvd hmk.le j r]
  have hg_per : ∀ t i : ℕ,
      mul2PowP p (m + 1) (t * d + i) (r % p ^ (m + 1)) =
        mul2PowP p (m + 1) i (r % p ^ (m + 1)) := fun t i => by
    have h1 : ∀ t : ℕ, mul2PowP p (m + 1) (t * d) (r % p ^ (m + 1)) = r % p ^ (m + 1) := by
      intro t; induction t with
      | zero => simp [mul2PowP_zero (coprimeModP_mem_iff.mp hr_mod).1]
      | succ t ih =>
          rw [show (t + 1) * d = d + t * d by ring]
          unfold mul2PowP at ih ⊢
          rw [pow_add, mul_assoc]
          rw [← Nat.mul_mod_mod (2 ^ d) (2 ^ (t * d) * (r % p ^ (m + 1))) (p ^ (m + 1))]
          change mul2PowP p (m + 1) d (mul2PowP p (m + 1) (t * d) (r % p ^ (m + 1))) = _
          rw [show mul2PowP p (m + 1) (t * d) (r % p ^ (m + 1)) = r % p ^ (m + 1) from ih]
          exact mul2PowP_totient hp hp_odd (coprimeModP_mem_iff.mp hr_mod).1
    unfold mul2PowP at h1 ⊢
    rw [pow_add, mul_comm (2 ^ (t * d)), mul_assoc,
      ← Nat.mul_mod_mod (2 ^ i) (2 ^ (t * d) * (r % p ^ (m + 1))) (p ^ (m + 1)), h1 t]
  set x : ℝ := (2 : ℝ) ^ (-((d : ℕ) : ℝ) * α)
  have hd_pos : 0 < d := Nat.totient_pos.mpr (pow_pos hp.pos (m + 1))
  have hx_lt : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    nlinarith)
  have hx_ne : x ≠ 1 := hx_lt.ne
  have hxq : x ^ q = (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := by
    dsimp only [x]
    rw [← Real.rpow_natCast _ q, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; rw [hD_eq]; push_cast; ring
  have h1qx_pos : 0 < 1 - x ^ q := by
    rw [hxq]; have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos k)
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by nlinarith : -((D : ℕ) : ℝ) * α < 0)]
  set S_d : ℝ := ∑ i ∈ Finset.range d,
    (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
      dualCP p c (m + 1) f (mul2PowP p (m + 1) i (r % p ^ (m + 1)))
  have hblock_sum : ∀ n : ℕ,
      (∑ j ∈ Finset.range (n * d),
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          dualCP p c (m + 1) f (mul2PowP p (m + 1) j (r % p ^ (m + 1)))) =
      (∑ t ∈ Finset.range n, x ^ t) * S_d := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        rw [show (n + 1) * d = n * d + d by ring, Finset.sum_range_add, Finset.sum_range_succ,
          add_mul, ih]
        congr 1
        dsimp only [S_d]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hg_per n i]
        have hpw : x ^ n * (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) =
            (2 : ℝ) ^ (-(((n * d + i : ℕ) : ℝ) * α)) := by
          dsimp only [x]
          rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; push_cast; ring
        have heq_neg : -(((n * d + i : ℕ) : ℝ) * α) = -((n * d + i : ℕ) : ℝ) * α := by ring
        rw [heq_neg] at hpw
        rw [← hpw]; ring
  have hgeom : (∑ t ∈ Finset.range q, x ^ t) = (1 - x ^ q) / (1 - x) := by
    have h := geom_sum_eq hx_ne q
    rw [h]; field_simp [sub_ne_zero.mpr hx_ne, sub_ne_zero.mpr hx_ne.symm]; ring
  dsimp only [klCycleSum]
  change (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
      (∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
        dualCP p c k (fun u => f (u % p ^ m)) (mul2PowP p k j r)) =
    (1 - x)⁻¹ * S_d
  have hsrw : (∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
        dualCP p c k (fun u => f (u % p ^ m)) (mul2PowP p k j r)) =
      (∑ t ∈ Finset.range q, x ^ t) * S_d := by
    rw [Finset.sum_congr rfl fun j _ => hterm j, hD_eq, hblock_sum q]
  rw [hsrw, hgeom, ← hxq]
  field_simp [h1qx_pos.ne', (show 1 - x ≠ 0 by linarith)]

end

end CollatzAnalytic.KrasikovTelescopingLiftBase

/- APAF Bioinformatics | KrasikovTelescopingLiftBase.lean | Approved | 2026-12-24 -/
