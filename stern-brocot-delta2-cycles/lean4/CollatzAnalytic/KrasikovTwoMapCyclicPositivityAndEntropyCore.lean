/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.KrasikovTwoMapCollatzTransferBase

/-!
# Two-Map Forward-Collatz Level-2 Cylinder Cap, `div2`-Closed Support, & Cyclic Log-Product (`#648`)

For every odd prime `p ≥ 3`, integer offset `c` with `¬ (p ∣ c)`, exponent `α > 0`,
and constant `μ > 0`, proves unconditionally on `#647`'s projective two-map forward-Collatz
sub-measures `σ` over `ℤ_pˣ` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`):

1. **Exact level-2 cylinder characterisation (`oddChildModP_image_eq_level2_shell`):**
   `oddChildModP p c (k + 1)` maps `coprimeModP p k` bijectively onto the level-2 cylinder
   `{r ∈ coprimeModP p (k + 1) | r % p = halfCMod p c 1 ∧ r % p ^ 2 ≠ halfCMod p c 2}`
   of cardinality `Nat.totient (p ^ k)`.
2. **Exact `k`-independent level-2 scalar mass cap (`twoMapCollatzSubMeasure_level2_shell_mass_le`):**
   `∑ u ∈ coprimeModP p k, σ (k + 1) (oddChildModP p c (k + 1) u) = σ 1 (halfCMod p c 1) - σ 2 (halfCMod p c 2)`
   (independent of `k ≥ 1`), bounded above by `μ * (2^α - 1) / p^α`, with projective complement
   mass at least `1 - μ * (2^α - 1) / p^α`.
3. **Exact `div2`-closed positive support (`twoMapCollatzSubMeasure_support_div2_closed`):**
   For every odd prime `p ≥ 3` (including `p = 7` dead cosets with no primitive-root hypothesis),
   `0 < σ k u ↔ 0 < σ k (div2ModP p k u)`, plus the positivity corollary
   `twoMapCollatzSubMeasure_pos_of_orderOf_eq_totient` under
   `orderOf (2 : ZMod (p ^ k)) = Nat.totient (p ^ k)`.
4. **Cyclic log-product inequality on support (`twoMapCollatzSubMeasure_cyclic_log_prod_le_zero`):**
   On `S_k := (coprimeModP p k).filter (fun u => 0 < σ k u)`,
   `∑ u ∈ S_k, Real.log (2^(-α) + ((p / 2)^α / μ) * (σ (k + 1) (oddChildModP p c (k + 1) u) / σ k (div2ModP p k u))) ≤ 0`.
-/

namespace CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase

/-! ## 1. Level-2 Cylinder Definition & Exact Image Characterisation -/

/-- Canonical residue of `c * 2⁻¹` modulo `p ^ m`. -/
def halfCMod (p : ℕ) (c : ℤ) (m : ℕ) : ℕ :=
  ((c * (((p ^ m + 1) / 2 : ℕ) : ℤ)) % ((p ^ m : ℕ) : ℤ)).toNat

/-- Positive support of `σ k` inside `coprimeModP p k`. -/
def sigmaSupport (p k : ℕ) (σ : ℕ → ℕ → ℝ) : Finset ℕ :=
  (coprimeModP p k).filter (fun u => 0 < σ k u)

/-- Level-2 cylinder `{r ∈ R_{k+1} | r ≡ c·2⁻¹ (mod p), r ≢ c·2⁻¹ (mod p²)}`. -/
def oddChildLevel2Shell (p : ℕ) (c : ℤ) (k : ℕ) : Finset ℕ :=
  (coprimeModP p (k + 1)).filter (fun r => r % p = halfCMod p c 1 ∧ r % p ^ 2 ≠ halfCMod p c 2)

private lemma halfCMod_cast_eq (p : ℕ) (c : ℤ) {m : ℕ} (hp : p.Prime) :
    (halfCMod p c m : ℤ) = (c * (((p ^ m + 1) / 2 : ℕ) : ℤ)) % ((p ^ m : ℕ) : ℤ) := by
  unfold halfCMod
  have hpos : (0 : ℤ) < ((p ^ m : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos m
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')

private lemma coprime_two_p_pow_loc {p : ℕ} (_hp : p.Prime) (hp_odd : p % 2 = 1) (m : ℕ) :
    Nat.Coprime 2 (p ^ m) :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
    have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega).pow_right m

private lemma two_mul_halfCMod_modEq {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (2 : ℤ) * (halfCMod p c m : ℤ) ≡ c [ZMOD ((p ^ m : ℕ) : ℤ)] := by
  have h2m : (2 : ℤ) * (((p ^ m + 1) / 2 : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := m)
  have h1 : (halfCMod p c m : ℤ) ≡ c * (((p ^ m + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ m : ℕ) : ℤ)] := by
    rw [halfCMod_cast_eq p c hp]; exact Int.mod_modEq _ _
  have h2 := h1.mul_left 2
  rw [show (2 : ℤ) * (c * (((p ^ m + 1) / 2 : ℕ) : ℤ)) =
      c * ((p ^ m : ℕ) : ℤ) + c by linear_combination c * h2m] at h2
  exact h2.trans (Int.modEq_iff_dvd.mpr ⟨-c, by ring⟩)

private lemma two_mul_oddChildModP_modEq {p k u : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (2 : ℤ) * (oddChildModP p c k u : ℤ) ≡ (p : ℤ) * (u : ℤ) + c [ZMOD ((p ^ k : ℕ) : ℤ)] := by
  have h2k : (2 : ℤ) * (((p ^ k + 1) / 2 : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k)
  have h1 : (oddChildModP p c k u : ℤ) ≡
      ((p : ℤ) * (u : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    rw [oddChildModP_cast_eq c hp u]; exact Int.mod_modEq _ _
  have h2 := h1.mul_left 2
  rw [show (2 : ℤ) * (((p : ℤ) * (u : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) =
      ((p : ℤ) * (u : ℤ) + c) * ((p ^ k : ℕ) : ℤ) + ((p : ℤ) * (u : ℤ) + c) by
    linear_combination ((p : ℤ) * (u : ℤ) + c) * h2k] at h2
  exact h2.trans (Int.modEq_iff_dvd.mpr ⟨-((p : ℤ) * (u : ℤ) + c), by ring⟩)

private lemma coprimeModP_card_loc {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (coprimeModP p k).card = Nat.totient (p ^ k) := by
  rw [Nat.totient_eq_card_coprime]
  congr 1; ext u; simp only [coprimeModP_mem_iff, Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun _ => ?_
  rw [Nat.coprime_pow_left_iff (by omega : 0 < k), hp.coprime_iff_not_dvd]
  exact ⟨fun hne hd => hne (Nat.mod_eq_zero_of_dvd hd), fun hnd hz => hnd (Nat.dvd_of_mod_eq_zero hz)⟩

private lemma coprimeModP_nonempty_loc {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (coprimeModP p k).Nonempty :=
  ⟨1, coprimeModP_mem_iff.mpr ⟨by
    have hpow := Nat.pow_le_pow_right hp.pos hk
    rw [pow_one] at hpow; have := hp.two_le; omega, by
    rw [Nat.mod_eq_of_lt (by have := hp.two_le; omega : 1 < p)]; decide⟩⟩

private lemma halfCMod_mem_coprime {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m) :
    halfCMod p c m ∈ coprimeModP p m := by
  have hposZ : (0 : ℤ) < ((p ^ m : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos m
  have hlt : halfCMod p c m < p ^ m := by
    have hltZ := Int.emod_lt_of_pos (c * (((p ^ m + 1) / 2 : ℕ) : ℤ)) hposZ
    exact_mod_cast (by rw [← halfCMod_cast_eq p c hp] at hltZ; exact hltZ : (halfCMod p c m : ℤ) < ((p ^ m : ℕ) : ℤ))
  refine coprimeModP_mem_iff.mpr ⟨hlt, fun hz => ?_⟩
  have hdvd_pm : (p : ℤ) ∣ ((p ^ m : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega : m ≠ 0)
  have h1 := (two_mul_halfCMod_modEq (p := p) (m := m) (c := c) hp hp_odd).of_dvd hdvd_pm
  have hd_h : (p : ℤ) ∣ (halfCMod p c m : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hz
  rcases Int.modEq_iff_dvd.mp h1 with ⟨q, hq⟩
  exact hc ⟨2 * ((halfCMod p c m : ℤ) / p) + q, by
    have he : (p : ℤ) * ((halfCMod p c m : ℤ) / p) = (halfCMod p c m : ℤ) := by
      rw [mul_comm]; exact Int.ediv_mul_cancel hd_h
    linarith⟩

lemma halfCMod_two_mod_p {p : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) :
    halfCMod p c 2 % p = halfCMod p c 1 := by
  have hdvd_p2 : (p : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by decide : 2 ≠ 0)
  have h1 := (two_mul_halfCMod_modEq (p := p) (m := 2) (c := c) hp hp_odd).of_dvd hdvd_p2
  have h2 := two_mul_halfCMod_modEq (p := p) (m := 1) (c := c) hp hp_odd
  rw [pow_one] at h2
  have hdiff : (p : ℤ) ∣ (2 : ℤ) * ((halfCMod p c 1 : ℤ) - (halfCMod p c 2 : ℤ)) := by
    have htr := h1.trans h2.symm
    rcases Int.modEq_iff_dvd.mp htr with ⟨q, hq⟩
    exact ⟨q, by linarith⟩
  have hcop : IsCoprime (p : ℤ) (2 : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by
      change Nat.Coprime p 2
      have h := coprime_two_p_pow_loc hp hp_odd 1
      rw [pow_one] at h; exact h.symm)
  have hmod : halfCMod p c 2 % p = halfCMod p c 1 % p :=
    Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left hdiff))
  have hlt1 : halfCMod p c 1 < p := by
    simpa [pow_one] using (coprimeModP_mem_iff.mp (halfCMod_mem_coprime hp hp_odd hc le_rfl)).1
  rwa [Nat.mod_eq_of_lt hlt1] at hmod

lemma oddChildModP_injOn {p k : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (_hk : 1 ≤ k) :
    Set.InjOn (oddChildModP p c (k + 1)) (coprimeModP p k : Set ℕ) := by
  intro u₁ hu₁ u₂ hu₂ heq
  have h1 := two_mul_oddChildModP_modEq (p := p) (k := k + 1) (u := u₁) (c := c) hp hp_odd
  have h2 := two_mul_oddChildModP_modEq (p := p) (k := k + 1) (u := u₂) (c := c) hp hp_odd
  rw [heq] at h1
  rcases Int.modEq_iff_dvd.mp (h1.symm.trans h2) with ⟨q, hq⟩
  have hdiv : ((p ^ k : ℕ) : ℤ) ∣ ((u₂ : ℤ) - (u₁ : ℤ)) :=
    ⟨q, by
      have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      apply mul_left_cancel₀ hp_ne
      calc (p : ℤ) * ((u₂ : ℤ) - (u₁ : ℤ))
          = ((p : ℤ) * (u₂ : ℤ) + c) - ((p : ℤ) * (u₁ : ℤ) + c) := by ring
        _ = ((p ^ (k + 1) : ℕ) : ℤ) * q := hq
        _ = (p : ℤ) * (((p ^ k : ℕ) : ℤ) * q) := by push_cast; rw [pow_succ']; ring⟩
  have hmod : u₁ % p ^ k = u₂ % p ^ k := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdiv)
  rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (Finset.mem_coe.mp hu₁)).1,
      Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (Finset.mem_coe.mp hu₂)).1] at hmod
  exact hmod

/-- **Exact Level-2 Cylinder Characterisation & Cardinality:**
For every odd prime `p ≥ 3`, `p ∤ c`, and `k ≥ 1`, `oddChildModP p c (k + 1)` maps
`coprimeModP p k` bijectively onto `oddChildLevel2Shell p c k`, of cardinality `φ(p ^ k)`. -/
theorem oddChildModP_image_eq_level2_shell {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) :
    (coprimeModP p k).image (oddChildModP p c (k + 1)) = oddChildLevel2Shell p c k ∧
    (oddChildLevel2Shell p c k).card = Nat.totient (p ^ k) := by
  have heq : (coprimeModP p k).image (oddChildModP p c (k + 1)) = oddChildLevel2Shell p c k := by
    ext r
    simp only [Finset.mem_image, oddChildLevel2Shell, Finset.mem_filter]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨oddChildModP_mem_loc hp hp_odd hc (by omega), ?_, ?_⟩
      · have hdvd_pk1 : (p : ℤ) ∣ ((p ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega : k + 1 ≠ 0)
        have h1 := (two_mul_oddChildModP_modEq (p := p) (k := k + 1) (u := u) (c := c) hp hp_odd).of_dvd hdvd_pk1
        have h2 := two_mul_halfCMod_modEq (p := p) (m := 1) (c := c) hp hp_odd
        rw [pow_one] at h2
        have hdiff : (p : ℤ) ∣ (2 : ℤ) * ((halfCMod p c 1 : ℤ) - (oddChildModP p c (k + 1) u : ℤ)) := by
          have h1c : (2 : ℤ) * (oddChildModP p c (k + 1) u : ℤ) ≡ c [ZMOD (p : ℤ)] :=
            h1.trans (Int.modEq_iff_dvd.mpr ⟨-(u : ℤ), by ring⟩)
          rcases Int.modEq_iff_dvd.mp (h1c.trans h2.symm) with ⟨q, hq⟩
          exact ⟨q, by linarith⟩
        have hcop : IsCoprime (p : ℤ) (2 : ℤ) :=
          Int.isCoprime_iff_nat_coprime.mpr (by
            change Nat.Coprime p 2
            have h := coprime_two_p_pow_loc hp hp_odd 1
            rw [pow_one] at h; exact h.symm)
        have hmod : oddChildModP p c (k + 1) u % p = halfCMod p c 1 % p :=
          Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left hdiff))
        have hlt1 : halfCMod p c 1 < p := by
          simpa [pow_one] using (coprimeModP_mem_iff.mp (halfCMod_mem_coprime hp hp_odd hc le_rfl)).1
        rwa [Nat.mod_eq_of_lt hlt1] at hmod
      · intro hmod2
        have hdvd_p2k : ((p ^ 2 : ℕ) : ℤ) ∣ ((p ^ (k + 1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_dvd_pow p (by omega : 2 ≤ k + 1)
        have h1 := (two_mul_oddChildModP_modEq (p := p) (k := k + 1) (u := u) (c := c) hp hp_odd).of_dvd hdvd_p2k
        have h2 := two_mul_halfCMod_modEq (p := p) (m := 2) (c := c) hp hp_odd
        have hrm : (oddChildModP p c (k + 1) u : ℤ) ≡ (halfCMod p c 2 : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
          have := Nat.mod_modEq (oddChildModP p c (k + 1) u) (p ^ 2)
          rw [hmod2] at this
          exact Int.natCast_modEq_iff.mpr this.symm
        have hmod_pu : (p : ℤ) * (u : ℤ) + c ≡ c [ZMOD ((p ^ 2 : ℕ) : ℤ)] :=
          h1.symm.trans ((hrm.mul_left 2).trans h2)
        rcases Int.modEq_iff_dvd.mp hmod_pu with ⟨q, hq⟩
        have hpu : (p : ℤ) ∣ (u : ℤ) := by
          have hpd : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) * (u : ℤ) := ⟨-q, by push_cast at hq ⊢; linarith⟩
          rcases hpd with ⟨v, hv⟩
          exact ⟨v, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by push_cast at hv; linarith)⟩
        exact (coprimeModP_mem_iff.mp hu).2 (Nat.mod_eq_zero_of_dvd (by exact_mod_cast hpu))
    · rintro ⟨hr, hr1, hr2⟩
      have h1 := (two_mul_halfCMod_modEq (p := p) (m := 1) (c := c) hp hp_odd)
      rw [pow_one] at h1
      have hrm1 : (r : ℤ) ≡ (halfCMod p c 1 : ℤ) [ZMOD (p : ℤ)] :=
        Int.natCast_modEq_iff.mpr (by
          have := Nat.mod_modEq r p
          rw [hr1] at this; exact this.symm)
      have hd_p : (p : ℤ) ∣ ((2 : ℤ) * (r : ℤ) - c) :=
        Int.modEq_iff_dvd.mp (h1.symm.trans (hrm1.symm.mul_left 2)) |>.imp fun q hq => by linarith
      rcases hd_p with ⟨wZ, hwZ⟩
      set u : ℕ := (wZ % ((p ^ k : ℕ) : ℤ)).toNat
      have hu_eq : (u : ℤ) = wZ % ((p ^ k : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (pow_pos hp.pos k).ne'))
      have hu_lt : u < p ^ k := by
        exact_mod_cast (by
          rw [hu_eq]
          exact Int.emod_lt_of_pos wZ (by exact_mod_cast pow_pos hp.pos k) :
            (u : ℤ) < ((p ^ k : ℕ) : ℤ))
      have hu_nz : u % p ≠ 0 := by
        intro hz
        have hpu : (p : ℤ) ∣ wZ := by
          have hdvd_pk : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
          have hm := (Int.mod_modEq wZ ((p ^ k : ℕ) : ℤ)).symm.of_dvd hdvd_pk
          rw [← hu_eq] at hm
          rcases Int.modEq_iff_dvd.mp hm with ⟨q, hq⟩
          have hdu : (p : ℤ) ∣ (u : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hz
          exact ⟨(u : ℤ) / p - q, by
            have he : (p : ℤ) * ((u : ℤ) / p) = (u : ℤ) := by
              rw [mul_comm]; exact Int.ediv_mul_cancel hdu
            linarith⟩
        rcases hpu with ⟨v, hv⟩
        have h2r_c : (2 : ℤ) * (r : ℤ) ≡ c [ZMOD ((p ^ 2 : ℕ) : ℤ)] :=
          Int.modEq_iff_dvd.mpr ⟨-v, by
            have : (2 : ℤ) * (r : ℤ) - c = ((p ^ 2 : ℕ) : ℤ) * v := by rw [hwZ, hv]; push_cast; ring
            linarith⟩
        have h2 := two_mul_halfCMod_modEq (p := p) (m := 2) (c := c) hp hp_odd
        rcases Int.modEq_iff_dvd.mp (h2r_c.trans h2.symm) with ⟨q, hq⟩
        have hdiff : ((p ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) * ((halfCMod p c 2 : ℤ) - (r : ℤ)) :=
          ⟨q, by linarith⟩
        have hcop : IsCoprime ((p ^ 2 : ℕ) : ℤ) (2 : ℤ) :=
          Int.isCoprime_iff_nat_coprime.mpr (by
            change Nat.Coprime (p ^ 2) 2; exact (coprime_two_p_pow_loc hp hp_odd 2).symm)
        have hmod : r % p ^ 2 = halfCMod p c 2 % p ^ 2 :=
          Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left hdiff))
        have hlt2 := (coprimeModP_mem_iff.mp (halfCMod_mem_coprime hp hp_odd hc (by decide : 1 ≤ 2))).1
        rw [Nat.mod_eq_of_lt hlt2] at hmod
        exact hr2 hmod
      have hu_mem : u ∈ coprimeModP p k := coprimeModP_mem_iff.mpr ⟨hu_lt, hu_nz⟩
      refine ⟨u, hu_mem, ?_⟩
      have hpu_mod : (u : ℤ) ≡ wZ [ZMOD ((p ^ k : ℕ) : ℤ)] := by rw [hu_eq]; exact Int.mod_modEq _ _
      rcases Int.modEq_iff_dvd.mp hpu_mod with ⟨q, hq⟩
      have h2eq : (2 : ℤ) * (oddChildModP p c (k + 1) u : ℤ) ≡ (2 : ℤ) * (r : ℤ) [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
        have hch := two_mul_oddChildModP_modEq (p := p) (k := k + 1) (u := u) (c := c) hp hp_odd
        refine hch.trans (Int.modEq_iff_dvd.mpr ⟨q, ?_⟩)
        have hw : (2 : ℤ) * (r : ℤ) - c = (p : ℤ) * wZ := hwZ
        calc (2 : ℤ) * (r : ℤ) - ((p : ℤ) * (u : ℤ) + c)
            = (p : ℤ) * (wZ - (u : ℤ)) := by linarith
          _ = (p : ℤ) * (((p ^ k : ℕ) : ℤ) * q) := by rw [hq]
          _ = ((p ^ (k + 1) : ℕ) : ℤ) * q := by push_cast; rw [pow_succ']; ring
      rcases Int.modEq_iff_dvd.mp h2eq with ⟨q', hq'⟩
      have hdiff : ((p ^ (k + 1) : ℕ) : ℤ) ∣ (2 : ℤ) * ((r : ℤ) - (oddChildModP p c (k + 1) u : ℤ)) :=
        ⟨q', by linarith⟩
      have hcop : IsCoprime ((p ^ (k + 1) : ℕ) : ℤ) (2 : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by
          change Nat.Coprime (p ^ (k + 1)) 2; exact (coprime_two_p_pow_loc hp hp_odd (k + 1)).symm)
      have hmod : oddChildModP p c (k + 1) u % p ^ (k + 1) = r % p ^ (k + 1) :=
        Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left hdiff))
      rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (oddChildModP_mem_loc hp hp_odd hc (by omega))).1,
          Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr).1] at hmod
      exact hmod
  refine ⟨heq, ?_⟩
  rw [← heq, Finset.card_image_of_injOn (oddChildModP_injOn hp hp_odd hk)]
  exact coprimeModP_card_loc hp hk

/-! ## 2. Exact `k`-Independent Level-2 Scalar Mass Cap -/

lemma twoMapCollatzSubMeasure_level2_shell_mass_eq {p k : ℕ} {c : ℤ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hproj : IsProjectiveProbSystem p σ) (hk : 1 ≤ k) :
    ∑ u ∈ coprimeModP p k, σ (k + 1) (oddChildModP p c (k + 1) u) =
      σ 1 (halfCMod p c 1) - σ 2 (halfCMod p c 2) := by
  have hbij : ∑ u ∈ coprimeModP p k, σ (k + 1) (oddChildModP p c (k + 1) u) =
      ∑ r ∈ oddChildLevel2Shell p c k, σ (k + 1) r := by
    rw [← (oddChildModP_image_eq_level2_shell hp hp_odd hc hk).1,
        Finset.sum_image (oddChildModP_injOn hp hp_odd hk)]
  have hproj_ge : ∀ (m j : ℕ), 1 ≤ m → m ≤ j → ∀ v ∈ coprimeModP p m,
      ∑ r ∈ (coprimeModP p j).filter (fun r => r % p ^ m = v), σ j r = σ m v := by
    intro m j hm hmj
    induction j with
    | zero => omega
    | succ j ih =>
        intro v hv
        rcases eq_or_lt_of_le hmj with heq | hlt
        · subst heq
          have hset : (coprimeModP p (j + 1)).filter (fun r => r % p ^ (j + 1) = v) = {v} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hr, hrm⟩; rwa [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr).1] at hrm
            · rintro rfl; exact ⟨hv, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hv).1⟩
          rw [hset, Finset.sum_singleton]
        · have hj_ge : m ≤ j := by omega
          have hstep : ∑ r ∈ (coprimeModP p (j + 1)).filter (fun r => r % p ^ m = v), σ (j + 1) r =
              ∑ w ∈ (coprimeModP p j).filter (fun w => w % p ^ m = v),
                ∑ r ∈ (coprimeModP p (j + 1)).filter (fun r => r % p ^ j = w), σ (j + 1) r := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext r
              simp only [Finset.mem_filter, Finset.mem_biUnion]
              constructor
              · rintro ⟨hr, hrm⟩
                have hmod_mem : r % p ^ j ∈ coprimeModP p j :=
                  coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos j), by
                    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : j ≠ 0))]
                    exact (coprimeModP_mem_iff.mp hr).2⟩
                refine ⟨r % p ^ j, ⟨hmod_mem, ?_⟩, hr, rfl⟩
                rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p hj_ge)]; exact hrm
              · rintro ⟨w, ⟨_, hwm⟩, hr, hrw⟩
                refine ⟨hr, ?_⟩
                rw [← Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p hj_ge), hrw]; exact hwm
            · intro w₁ _ w₂ _ hne s hs₁ hs₂ r hr
              have h1 := (Finset.mem_filter.mp (hs₁ hr)).2
              have h2 := (Finset.mem_filter.mp (hs₂ hr)).2
              exact absurd (h1.symm.trans h2) hne
          rw [hstep]
          have hcongr : ∑ w ∈ (coprimeModP p j).filter (fun w => w % p ^ m = v),
                ∑ r ∈ (coprimeModP p (j + 1)).filter (fun r => r % p ^ j = w), σ (j + 1) r =
              ∑ w ∈ (coprimeModP p j).filter (fun w => w % p ^ m = v), σ j w :=
            Finset.sum_congr rfl fun w hw => hproj.proj j (by omega) w (Finset.mem_filter.mp hw).1
          rw [hcongr]; exact ih hj_ge v hv
  have hpart : ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ 1 = halfCMod p c 1), σ (k + 1) r =
      ∑ r ∈ oddChildLevel2Shell p c k, σ (k + 1) r +
      ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ 2 = halfCMod p c 2), σ (k + 1) r := by
    have hsplit := Finset.sum_filter_add_sum_filter_not
      ((coprimeModP p (k + 1)).filter (fun r => r % p ^ 1 = halfCMod p c 1))
      (fun r => r % p ^ 2 ≠ halfCMod p c 2) (fun r => σ (k + 1) r)
    rw [← hsplit]; congr 1
    · congr 1; ext r; simp [oddChildLevel2Shell, pow_one, and_assoc]
    · congr 1; ext r; simp only [Finset.mem_filter, not_not, pow_one]
      constructor
      · rintro ⟨⟨hr, _⟩, hr2⟩; exact ⟨hr, hr2⟩
      · rintro ⟨hr, hr2⟩
        refine ⟨⟨hr, ?_⟩, hr2⟩
        rw [← Nat.mod_mod_of_dvd r (dvd_pow_self p (by decide : 2 ≠ 0)), hr2]
        exact halfCMod_two_mod_p hp hp_odd hc
  have h1_mem := halfCMod_mem_coprime (m := 1) hp hp_odd hc le_rfl
  have h2_mem := halfCMod_mem_coprime (m := 2) hp hp_odd hc (by decide : 1 ≤ 2)
  have hm1 := hproj_ge 1 (k + 1) le_rfl (by omega) _ h1_mem
  have hm2 := hproj_ge 2 (k + 1) (by decide : 1 ≤ 2) (by omega) _ h2_mem
  rw [hbij]; linarith

theorem twoMapCollatzSubMeasure_level2_shell_mass_le {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (_hα : 0 < α) (hμ : 0 < μ)
    (hproj : IsProjectiveProbSystem p σ) (hsub : IsTwoMapCollatzSubMeasure p c α μ σ) (hk : 1 ≤ k) :
    σ 1 (halfCMod p c 1) - σ 2 (halfCMod p c 2) ≤ μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α ∧
    1 - μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α ≤
      ∑ r ∈ (coprimeModP p (k + 1)) \ oddChildLevel2Shell p c k, σ (k + 1) r := by
  have hsum := Finset.sum_le_sum fun u hu => hsub k hk u hu
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show ∑ u ∈ coprimeModP p k, σ k (div2ModP p k u) = ∑ v ∈ coprimeModP p k, σ k v by
        simpa [div2PowP_one] using sum_div2PowP_eq (p := p) (k := k) (j := 1) (f := σ k) hp hp_odd hk,
      hproj.sum_one k hk,
      twoMapCollatzSubMeasure_level2_shell_mass_eq hp hp_odd hc hproj hk] at hsum
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hpa_pos : (0 : ℝ) < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp_pos α
  have hq : (2 : ℝ) ^ (-α) = 1 / (2 : ℝ) ^ α := by rw [Real.rpow_neg (by norm_num), one_div]
  have hp2 : ((p : ℝ) / 2) ^ α = (p : ℝ) ^ α / (2 : ℝ) ^ α :=
    Real.div_rpow hp_pos.le (by norm_num) α
  have hcap : σ 1 (halfCMod p c 1) - σ 2 (halfCMod p c 2) ≤ μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α := by
    rw [hq, hp2] at hsum
    have hmul : (p : ℝ) ^ α / ((2 : ℝ) ^ α * μ) * (σ 1 (halfCMod p c 1) - σ 2 (halfCMod p c 2)) ≤
        ((2 : ℝ) ^ α - 1) / (2 : ℝ) ^ α := by
      have h1 : (p : ℝ) ^ α / 2 ^ α / μ = (p : ℝ) ^ α / (2 ^ α * μ) := div_div _ _ _
      rw [h1] at hsum
      have h2 : 1 - 1 / (2 : ℝ) ^ α = ((2 : ℝ) ^ α - 1) / (2 : ℝ) ^ α := by field_simp [h2a_pos.ne']
      linarith
    have hpos_fac : 0 < (2 : ℝ) ^ α * μ / (p : ℝ) ^ α := by positivity
    have hsc := mul_le_mul_of_nonneg_left hmul hpos_fac.le
    calc σ 1 (halfCMod p c 1) - σ 2 (halfCMod p c 2)
        = (2 : ℝ) ^ α * μ / (p : ℝ) ^ α *
            ((p : ℝ) ^ α / ((2 : ℝ) ^ α * μ) * (σ 1 (halfCMod p c 1) - σ 2 (halfCMod p c 2))) := by
              field_simp [h2a_pos.ne', hμ.ne', hpa_pos.ne']
      _ ≤ (2 : ℝ) ^ α * μ / (p : ℝ) ^ α * (((2 : ℝ) ^ α - 1) / (2 : ℝ) ^ α) := hsc
      _ = μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α := by field_simp [h2a_pos.ne', hpa_pos.ne']
  have hsub_set : oddChildLevel2Shell p c k ⊆ coprimeModP p (k + 1) := Finset.filter_subset _ _
  have htot := Finset.sum_sdiff hsub_set (f := σ (k + 1))
  rw [hproj.sum_one (k + 1) (by omega)] at htot
  have hsh : ∑ r ∈ oddChildLevel2Shell p c k, σ (k + 1) r =
      σ 1 (halfCMod p c 1) - σ 2 (halfCMod p c 2) := by
    rw [← (oddChildModP_image_eq_level2_shell hp hp_odd hc hk).1,
        Finset.sum_image (oddChildModP_injOn hp hp_odd hk)]
    exact twoMapCollatzSubMeasure_level2_shell_mass_eq hp hp_odd hc hproj hk
  exact ⟨hcap, by linarith⟩

/-! ## 3. Exact `div2`-Closed Positive Support & Cyclic Log-Product Inequality -/

lemma twoMapCollatzSubMeasure_support_div2_closed {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) (hμ : 0 < μ)
    (hproj : IsProjectiveProbSystem p σ) (hsub : IsTwoMapCollatzSubMeasure p c α μ σ)
    (hk : 1 ≤ k) {u : ℕ} (hu : u ∈ coprimeModP p k) :
    0 < σ k u ↔ 0 < σ k (div2ModP p k u) := by
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
  have hstep : ∀ v ∈ coprimeModP p k, (2 : ℝ) ^ (-α) * σ k (div2ModP p k v) ≤ σ k v := fun v hv => by
    have hc_nn : 0 ≤ ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) v) :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) hμ.le)
        (hproj.nonneg (k + 1) (by omega) _ (oddChildModP_mem_loc hp hp_odd hc (by omega)))
    linarith [hsub k hk v hv]
  constructor
  · intro hpos
    by_contra hnp
    have h0 : σ k (div2ModP p k u) = 0 :=
      le_antisymm (not_lt.mp hnp) (hproj.nonneg k hk _ (by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd hk hu))
    have hc_le := twoMapCollatzSubMeasure_mul2_cocycle hp hp_odd hc hα hμ hproj hsub hk hu
      (Nat.totient (p ^ k) - 1)
    have hD_pos : 1 ≤ Nat.totient (p ^ k) := Nat.totient_pos.mpr (pow_pos hp.pos k)
    have htot_eq : mul2PowP p k (Nat.totient (p ^ k) - 1) u = div2ModP p k u := by
      have hm := div2PowP_totient hp hp_odd hu
      have hsplit : div2PowP p k (Nat.totient (p ^ k)) u =
          div2PowP p k 1 (div2PowP p k (Nat.totient (p ^ k) - 1) u) := by
        rw [div2PowP_add, show 1 + (Nat.totient (p ^ k) - 1) = Nat.totient (p ^ k) by omega]
      have hd1 := congrArg (mul2PowP p k (Nat.totient (p ^ k) - 1)) hm
      have hinv : mul2PowP p k (Nat.totient (p ^ k) - 1) (div2PowP p k (Nat.totient (p ^ k)) u) =
          div2ModP p k u := by
        have hsp : div2PowP p k (Nat.totient (p ^ k)) u =
            div2PowP p k (Nat.totient (p ^ k) - 1) (div2PowP p k 1 u) := by
          rw [div2PowP_add, show Nat.totient (p ^ k) - 1 + 1 = Nat.totient (p ^ k) by omega]
        rw [hsp, mul2PowP_div2PowP hp hp_odd (div2PowP_mem hp hp_odd hk hu), div2PowP_one]
      rw [hinv] at hd1; exact hd1.symm
    rw [htot_eq, h0] at hc_le
    have hmul_pos : 0 < (2 : ℝ) ^ (-((Nat.totient (p ^ k) - 1 : ℕ) : ℝ) * α) * σ k u :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hpos
    linarith
  · intro hpos
    exact lt_of_lt_of_le (mul_pos h2a_pos hpos) (hstep u hu)

/-- Positivity corollary when `2` generates `(ZMod (p ^ k))ˣ` (without requiring an order-lift lemma). -/
theorem twoMapCollatzSubMeasure_pos_of_orderOf_eq_totient {p k : ℕ} {c : ℤ} {α μ : ℝ}
    {σ : ℕ → ℕ → ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (hproj : IsProjectiveProbSystem p σ)
    (hsub : IsTwoMapCollatzSubMeasure p c α μ σ) (hk : 1 ≤ k)
    (hord : orderOf (2 : ZMod (p ^ k)) = Nat.totient (p ^ k)) :
    ∀ u ∈ coprimeModP p k,
      (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * α) / (Nat.totient (p ^ k) : ℝ) ≤ σ k u := by
  have hnz : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hcop := coprime_two_p_pow_loc hp hp_odd k
  set D := Nat.totient (p ^ k)
  have hD_pos : 1 ≤ D := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hcard : (coprimeModP p k).card = D := coprimeModP_card_loc hp hk
  have hex_max : ∃ u₀ ∈ coprimeModP p k, (1 : ℝ) / (D : ℝ) ≤ σ k u₀ := by
    by_contra hnone; push Not at hnone
    have hsum_lt : ∑ u ∈ coprimeModP p k, σ k u < ∑ _u ∈ coprimeModP p k, (1 : ℝ) / (D : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (coprimeModP_nonempty_loc hp hk) fun u hu => hnone u hu
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div_cancel (by exact_mod_cast (by omega : D ≠ 0)),
        hproj.sum_one k hk] at hsum_lt
    linarith
  rcases hex_max with ⟨u₀, hu₀, hu₀_ge⟩
  let u2 : (ZMod (p ^ k))ˣ := ZMod.unitOfCoprime 2 hcop
  have hord_u2 : orderOf u2 = D := by
    have h : orderOf (u2 : ZMod (p ^ k)) = orderOf u2 := orderOf_units
    have hv : (u2 : ZMod (p ^ k)) = 2 := by simp [u2, ZMod.coe_unitOfCoprime]
    rw [hv] at h; exact h.symm.trans hord
  have htop : Subgroup.zpowers u2 = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by
      rw [Nat.card_zpowers, hord_u2, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient])
  intro u hu
  have hu0_cop : Nat.Coprime u₀ (p ^ k) :=
    ((hp.coprime_iff_not_dvd).mpr fun hd => (coprimeModP_mem_iff.mp hu₀).2 (Nat.mod_eq_zero_of_dvd hd)).symm.pow_right k
  have hu_cop : Nat.Coprime u (p ^ k) :=
    ((hp.coprime_iff_not_dvd).mpr fun hd => (coprimeModP_mem_iff.mp hu).2 (Nat.mod_eq_zero_of_dvd hd)).symm.pow_right k
  let target : (ZMod (p ^ k))ˣ := ZMod.unitOfCoprime u hu_cop * (ZMod.unitOfCoprime u₀ hu0_cop)⁻¹
  rcases (show target ∈ Subgroup.zpowers u2 by rw [htop]; trivial) with ⟨z, hz⟩
  set j : ℕ := (z % (D : ℤ)).toNat
  have hj_lt : j < D := by
    have hnn := Int.emod_nonneg z (Int.natCast_ne_zero.mpr (by omega : D ≠ 0))
    have hlt := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hD_pos)
    exact_mod_cast (by rw [Int.toNat_of_nonneg hnn]; exact hlt : (j : ℤ) < (D : ℤ))
  have hpowD : u2 ^ D = 1 := by rw [← hord_u2]; exact pow_orderOf_eq_one u2
  have hzj : u2 ^ j = target := by
    have hnn := Int.emod_nonneg z (Int.natCast_ne_zero.mpr (by omega : D ≠ 0))
    have h1 : u2 ^ (j : ℤ) = u2 ^ z := by
      rw [show (j : ℤ) = z % (D : ℤ) from Int.toNat_of_nonneg hnn]
      conv_rhs => rw [← Int.emod_add_mul_ediv z (D : ℤ)]
      rw [zpow_add, zpow_mul, zpow_natCast, hpowD, one_zpow, mul_one]
    simpa [zpow_natCast] using h1.trans hz
  have hmul_eq : mul2PowP p k j u₀ = u := by
    have hprod : (2 : ZMod (p ^ k)) ^ j * (u₀ : ZMod (p ^ k)) = (u : ZMod (p ^ k)) := by
      have h1 := congrArg (fun x : (ZMod (p ^ k))ˣ => (x * ZMod.unitOfCoprime u₀ hu0_cop).val) hzj
      rw [show target * ZMod.unitOfCoprime u₀ hu0_cop = ZMod.unitOfCoprime u hu_cop by
        dsimp [target]; rw [mul_assoc, inv_mul_cancel, mul_one]] at h1
      simp [u2, ZMod.coe_unitOfCoprime] at h1 ⊢; exact h1
    have hmod : (2 ^ j * u₀) % p ^ k = u % p ^ k :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact hprod)
    unfold mul2PowP; rwa [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1] at hmod
  have hcoc := twoMapCollatzSubMeasure_mul2_cocycle hp hp_odd hc hα hμ hproj hsub hk hu₀ j
  rw [hmul_eq] at hcoc
  have hj_pow : (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have hjD : (j : ℝ) ≤ (D : ℝ) := by exact_mod_cast hj_lt.le
      nlinarith)
  calc (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) / (D : ℝ)
      = (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) * ((1 : ℝ) / (D : ℝ)) := by ring
    _ ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * σ k u₀ :=
        mul_le_mul hj_pow hu₀_ge (by positivity) (Real.rpow_nonneg (by norm_num) _)
    _ ≤ σ k u := hcoc

/-- **Cyclic Log-Product Inequality on Support (All Odd Primes `p ≥ 3`):**
Without any primitive-root hypothesis (covering `p = 7` dead cosets seamlessly),
every projective two-map forward-Collatz sub-measure satisfies the exact cyclic log-product
inequality on its `div2`-closed positive support `sigmaSupport p k σ`. -/
theorem twoMapCollatzSubMeasure_cyclic_log_prod_le_zero {p k : ℕ} {c : ℤ} {α μ : ℝ}
    {σ : ℕ → ℕ → ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (hproj : IsProjectiveProbSystem p σ)
    (hsub : IsTwoMapCollatzSubMeasure p c α μ σ) (hk : 1 ≤ k) :
    ∑ u ∈ sigmaSupport p k σ,
      Real.log ((2 : ℝ) ^ (-α) +
        ((p : ℝ) / 2) ^ α / μ *
          (σ (k + 1) (oddChildModP p c (k + 1) u) / σ k (div2ModP p k u))) ≤ 0 := by
  have hpoint : ∀ u ∈ sigmaSupport p k σ,
      Real.log ((2 : ℝ) ^ (-α) +
        ((p : ℝ) / 2) ^ α / μ *
          (σ (k + 1) (oddChildModP p c (k + 1) u) / σ k (div2ModP p k u))) ≤
      Real.log (σ k u) - Real.log (σ k (div2ModP p k u)) := by
    intro u hu
    have hu_mem := (Finset.mem_filter.mp hu).1
    have hsu_pos := (Finset.mem_filter.mp hu).2
    have hdiv_pos : 0 < σ k (div2ModP p k u) :=
      (twoMapCollatzSubMeasure_support_div2_closed hp hp_odd hc hα hμ hproj hsub hk hu_mem).mp hsu_pos
    have hc_nn : 0 ≤ ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) hμ.le)
        (hproj.nonneg (k + 1) (by omega) _ (oddChildModP_mem_loc hp hp_odd hc (by omega)))
    have harg_pos : 0 < (2 : ℝ) ^ (-α) + ((p : ℝ) / 2) ^ α / μ *
        (σ (k + 1) (oddChildModP p c (k + 1) u) / σ k (div2ModP p k u)) :=
      add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (by norm_num) _)
        (mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) hμ.le)
          (div_nonneg (hproj.nonneg (k + 1) (by omega) _ (oddChildModP_mem_loc hp hp_odd hc (by omega))) hdiv_pos.le))
    have hle_div : (2 : ℝ) ^ (-α) + ((p : ℝ) / 2) ^ α / μ *
        (σ (k + 1) (oddChildModP p c (k + 1) u) / σ k (div2ModP p k u)) ≤
        σ k u / σ k (div2ModP p k u) := by
      rw [le_div_iff₀ hdiv_pos]
      have hrew : ((2 : ℝ) ^ (-α) + ((p : ℝ) / 2) ^ α / μ *
          (σ (k + 1) (oddChildModP p c (k + 1) u) / σ k (div2ModP p k u))) * σ k (div2ModP p k u) =
          ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
            (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) := by
        field_simp [hdiv_pos.ne']; ring
      rw [hrew]; exact hsub k hk u hu_mem
    exact (Real.log_le_log harg_pos hle_div).trans_eq (Real.log_div hsu_pos.ne' hdiv_pos.ne')
  have hsum_le := Finset.sum_le_sum hpoint
  rw [Finset.sum_sub_distrib] at hsum_le
  have hbij : ∑ u ∈ sigmaSupport p k σ, Real.log (σ k (div2ModP p k u)) =
      ∑ v ∈ sigmaSupport p k σ, Real.log (σ k v) :=
    Finset.sum_nbij (div2ModP p k)
      (fun u hu => by
        rw [sigmaSupport, Finset.mem_filter] at hu ⊢
        refine ⟨by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd hk hu.1,
          (twoMapCollatzSubMeasure_support_div2_closed hp hp_odd hc hα hμ hproj hsub hk hu.1).mp hu.2⟩)
      (fun u₁ hu₁ u₂ hu₂ heq => by
        have h1 := (Finset.mem_filter.mp hu₁).1
        have h2 := (Finset.mem_filter.mp hu₂).1
        have := congrArg (mul2PowP p k 1) heq
        simpa [← div2PowP_one, mul2PowP_div2PowP hp hp_odd h1, mul2PowP_div2PowP hp hp_odd h2] using this)
      (fun v hv => by
        have hv' := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
        have hm := mul2PowP_mem (j := 1) hp hp_odd hk hv'.1
        have hd_eq : div2ModP p k (mul2PowP p k 1 v) = v := by
          rw [← div2PowP_one]; exact div2PowP_mul2PowP hp hp_odd hv'.1
        have hpos_m : 0 < σ k (mul2PowP p k 1 v) :=
          (twoMapCollatzSubMeasure_support_div2_closed hp hp_odd hc hα hμ hproj hsub hk hm).mpr
            (by rw [hd_eq]; exact hv'.2)
        exact ⟨mul2PowP p k 1 v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hm, hpos_m⟩), hd_eq⟩)
      (fun _ _ => rfl)
  linarith

/-! ## 4. Principal `#648` Bundle -/

/-- **Principal `#648` Theorem (`0` Axioms, All Odd Primes `p ≥ 3`):**
Packages exact level-2 cylinder characterisation, `k`-independent level-2 mass cap
and complement floor, `div2`-closed positive support (with primitive-root positivity
corollary), and exact cyclic log-product inequality on support. -/
theorem krasikov_two_map_cyclic_support_level2_cap_and_log_prod_core :
    (∀ {p k : ℕ} {c : ℤ}, p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ k →
      (coprimeModP p k).image (oddChildModP p c (k + 1)) = oddChildLevel2Shell p c k ∧
      (oddChildLevel2Shell p c k).card = Nat.totient (p ^ k)) ∧
    (∀ {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α → 0 < μ →
      IsProjectiveProbSystem p σ → IsTwoMapCollatzSubMeasure p c α μ σ → 1 ≤ k →
      σ 1 (halfCMod p c 1) - σ 2 (halfCMod p c 2) ≤ μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α ∧
      1 - μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α ≤
        ∑ r ∈ (coprimeModP p (k + 1)) \ oddChildLevel2Shell p c k, σ (k + 1) r) ∧
    (∀ {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α → 0 < μ →
      IsProjectiveProbSystem p σ → IsTwoMapCollatzSubMeasure p c α μ σ → 1 ≤ k →
      (∀ u ∈ coprimeModP p k, 0 < σ k u ↔ 0 < σ k (div2ModP p k u)) ∧
      ∑ u ∈ sigmaSupport p k σ,
        Real.log ((2 : ℝ) ^ (-α) +
          ((p : ℝ) / 2) ^ α / μ *
            (σ (k + 1) (oddChildModP p c (k + 1) u) / σ k (div2ModP p k u))) ≤ 0) :=
  ⟨fun hp hp_odd hc hk => oddChildModP_image_eq_level2_shell hp hp_odd hc hk,
   fun hp hp_odd hc hα hμ hproj hsub hk =>
     twoMapCollatzSubMeasure_level2_shell_mass_le hp hp_odd hc hα hμ hproj hsub hk,
   fun hp hp_odd hc hα hμ hproj hsub hk =>
     ⟨fun _ hu => twoMapCollatzSubMeasure_support_div2_closed hp hp_odd hc hα hμ hproj hsub hk hu,
      twoMapCollatzSubMeasure_cyclic_log_prod_le_zero hp hp_odd hc hα hμ hproj hsub hk⟩⟩

end

end CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore

/- APAF Bioinformatics | KrasikovTwoMapCyclicPositivityAndEntropyCore.lean | Approved | 2026-12-24 -/
