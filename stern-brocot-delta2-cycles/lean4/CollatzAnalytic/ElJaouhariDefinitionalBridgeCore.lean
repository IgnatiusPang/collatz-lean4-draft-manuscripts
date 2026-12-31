/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ElJaouhariDefinitionalBridgeBase

/-!
# El Jaouhari `SyracuseReport.density` to `statSyracuseDensity` Definitional Bridge Core

Core module pairing with `ElJaouhariDefinitionalBridgeBase`:
1. Unconditional all-`k >= 1`, all-`3 nmid c` definitional equivalence
   `eljaouhari_density_eq_statSyracuseDensity` (canonical `SB #662`) and
   `eljaouhari_density_eq_standalone_statSyracuseDensity` (standalone `SB #731`), plus Euler-totient
   form `eljaouhari_c1_totient_form`.
2. Conditional transfer `eljaouhari_mainTheoremA_implies_feketeKrasikovFloor_eq_one` deducing
   `feketeKrasikovFloor 3 1 = 1` from El Jaouhari's externally kernel-audited `ejUniformAtomFloor`
   (`doi:10.5281/zenodo.23377671`; `ELJAOUHARI_KERNEL_AUDIT_20261229.json`).
3. Concrete `k = 2, c = 1, 5` non-vacuity and twist-orientation separation witnesses
   (`c⁻¹ * r` vs `c * r`, `-r`, and `r`).

`collatz_conjecture_closed = false`; `wall3_q1_closed_ours = false`.
-/

namespace CollatzAnalytic.ElJaouhariDefinitionalBridgeCore

noncomputable section

open scoped BigOperators Classical ENNReal
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovStationaryMartingaleBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.ElJaouhariDefinitionalBridgeBase

/-! ## 5. Exact `c`-Conjugation (`c⁻¹ * r`) & All-`c` Definitional Equivalence -/

private lemma scaleModP_lift_mod {p : ℕ} {c : ℤ} {u j : ℕ} (hp : p.Prime) :
    scaleModP p c 2 (u + j * p) % p = scaleModP p c 1 u := by
  have hp2_pos : (0 : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos 2
  have hp1_pos : (0 : ℤ) < ((p ^ 1 : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos 1
  have h1 : (scaleModP p c 2 (u + j * p) : ℤ) ≡ c * (u : ℤ) [ZMOD (p : ℤ)] := by
    unfold scaleModP
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp2_pos.ne')]
    have hm := (Int.mod_modEq (c * ((u + j * p : ℕ) : ℤ)) ((p ^ 2 : ℕ) : ℤ)).of_dvd
      (show (p : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ) by exact_mod_cast dvd_pow_self p (by decide : 2 ≠ 0))
    refine hm.trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨-(c * (j : ℤ)), by push_cast; ring⟩
  have h2 : (scaleModP p c 1 u : ℤ) ≡ c * (u : ℤ) [ZMOD (p : ℤ)] := by
    unfold scaleModP
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp1_pos.ne')]
    simpa only [pow_one] using Int.mod_modEq (c * (u : ℤ)) (p : ℤ)
  have hnat : scaleModP p c 2 (u + j * p) % p = scaleModP p c 1 u % p :=
    Int.natCast_modEq_iff.mp (h1.trans h2.symm)
  have hlt : scaleModP p c 1 u < p := by
    unfold scaleModP
    have hltZ := Int.emod_lt_of_pos (c * (u : ℤ)) hp1_pos
    have hnnZ := Int.emod_nonneg (c * (u : ℤ)) hp1_pos.ne'
    rw [pow_one] at hltZ hnnZ ⊢
    omega
  rwa [Nat.mod_eq_of_lt hlt] at hnat

lemma statSeedModP_c_conjugacy {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    {u : ℕ} (hu : u ∈ coprimeModP p 1) :
    statSeedModP p c α (scaleModP p c 1 u) = statSeedModP p 1 α u := by
  have hbij2 := scaleModP_bijOn hp hc (k := 2)
  have hsu : scaleModP p c 1 u ∈ coprimeModP p 1 := (scaleModP_bijOn hp hc (k := 1)).1 hu
  have hinj_fib : Set.InjOn (scaleModP p c 2) (liftFiber p 1 u) := fun a ha b hb hab =>
    hbij2.2.1 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  have hnorm_conj : ∀ r ∈ coprimeModP p 2,
      normalizedSyracuseDensity p c α 1 (scaleModP p c 2 r) =
        normalizedSyracuseDensity p 1 α 1 r := fun r hr => by
    unfold normalizedSyracuseDensity
    refine congrArg (· / (kirchhoffLamP p α) ^ 1) ?_
    exact klCycleSum_odd_c_conjugacy hp hp_odd hc le_rfl (fun _ => 1) (fun _ => 1)
      (fun _ _ => rfl) hr
  have hfib_img : (liftFiber p 1 u).image (scaleModP p c 2) =
      liftFiber p 1 (scaleModP p c 1 u) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
      rw [liftFiber_eq_image hp le_rfl hu] at hr
      rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
      have hr2 : u + j * p ^ 1 ∈ coprimeModP p 2 := by
        have hmem : u + j * p ^ 1 ∈ liftFiber p 1 u :=
          (liftFiber_eq_image hp le_rfl hu) ▸ Finset.mem_image.mpr ⟨j, hj, rfl⟩
        exact (Finset.mem_filter.mp hmem).1
      refine Finset.mem_filter.mpr ⟨hbij2.1 hr2, ?_⟩
      simpa only [pow_one] using scaleModP_lift_mod (c := c) (u := u) (j := j) hp
    · rw [Finset.card_image_of_injOn hinj_fib,
        liftFiber_card_eq hp le_rfl hu, liftFiber_card_eq hp le_rfl hsu]
  have hsum_eq : ∀ (c' : ℤ) (w : ℕ), w ∈ coprimeModP p 1 →
      (∑ j ∈ Finset.range p, normalizedSyracuseDensity p c' α 1 (w + j * p)) =
      ∑ r ∈ liftFiber p 1 w, normalizedSyracuseDensity p c' α 1 r := fun c' w hw => by
    rw [liftFiber_eq_image hp le_rfl hw, Finset.sum_image (fun j₁ _ j₂ _ heq =>
      Nat.eq_of_mul_eq_mul_right hp.pos (by simpa [pow_one] using Nat.add_left_cancel heq))]
    simp [pow_one]
  unfold statSeedModP
  rw [hsum_eq c _ hsu, hsum_eq 1 _ hu, ← hfib_img, Finset.sum_image hinj_fib]
  congr 1
  refine Finset.sum_congr rfl fun r hr => hnorm_conj r (Finset.mem_filter.mp hr).1

/-- Odd-`c` conjugation law for `statSyracuseDensity`: scaling residues by `c` conjugates the
`p`-adic stationary density for `c` identically to `c = 1`. -/
theorem statSyracuseDensity_c_conjugacy {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) :
    ∀ (M r : ℕ), r ∈ coprimeModP p (1 + M) →
      statSyracuseDensity p c α M (scaleModP p c (1 + M) r) =
        statSyracuseDensity p 1 α M r
  | 0, r, hr => by
      simpa only [statSyracuseDensity_zero] using statSeedModP_c_conjugacy hp hp_odd hc hr
  | M + 1, r, hr => by
      rw [statSyracuseDensity_succ, statSyracuseDensity_succ]
      congr 1
      refine klCycleSum_odd_c_conjugacy hp hp_odd hc (by omega) _ _ (fun u hu => ?_) hr
      have hu' : u ∈ coprimeModP p (1 + M) := by
        simpa [show 1 + (M + 1) - 1 = 1 + M by omega] using hu
      simpa [show 1 + (M + 1) - 1 = 1 + M by omega] using
        statSyracuseDensity_c_conjugacy hp hp_odd hc M u hu'

private lemma zmod_inv_mul_pullback {k r : ℕ} {c : ℤ}
    (hk : 1 ≤ k) (hc : ¬ (3 : ℤ) ∣ c) (hr : r ∈ coprimeModP 3 k) :
    let u := (((c : ZMod (3 ^ k))⁻¹ * (r : ZMod (3 ^ k))).val)
    u ∈ coprimeModP 3 k ∧ scaleModP 3 c k u = r := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  set u := (((c : ZMod (3 ^ k))⁻¹ * (r : ZMod (3 ^ k))).val)
  have hu_lt : u < 3 ^ k := ZMod.val_lt _
  have hc_unit : IsUnit (c : ZMod (3 ^ k)) := by
    have hcop1 : IsCoprime c (3 : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact Nat.prime_three.coprime_iff_not_dvd.mpr fun hd => hc (Int.natCast_dvd.mpr hd)
    have hcopk : IsCoprime c ((3 ^ k : ℕ) : ℤ) := by
      simpa using hcop1.pow_right (n := k)
    have hu_abs : IsUnit ((c.natAbs : ℕ) : ZMod (3 ^ k)) :=
      (ZMod.isUnit_iff_coprime c.natAbs (3 ^ k)).mpr (by
        have := Int.isCoprime_iff_gcd_eq_one.mp hcopk
        rwa [Int.gcd] at this)
    cases Int.natAbs_eq c with
    | inl hpos =>
      have hcast : (c : ZMod (3 ^ k)) = ((c.natAbs : ℕ) : ZMod (3 ^ k)) := by
        simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ZMod (3 ^ k)) hpos
      rwa [hcast]
    | inr hneg =>
      have hcast : (c : ZMod (3 ^ k)) = -((c.natAbs : ℕ) : ZMod (3 ^ k)) := by
        simpa only [Int.cast_neg, Int.cast_natCast] using
          congrArg (Int.cast : ℤ → ZMod (3 ^ k)) hneg
      rw [hcast]
      exact hu_abs.neg
  have hc_mul_inv : (c : ZMod (3 ^ k)) * (c : ZMod (3 ^ k))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hc_unit
  have hr_lt : r < 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have hr_mod : r % 3 ≠ 0 := (Finset.mem_filter.mp hr).2
  have hcu_zmod : (c : ZMod (3 ^ k)) * (u : ZMod (3 ^ k)) = (r : ZMod (3 ^ k)) := by
    change (c : ZMod (3 ^ k)) *
      ((((c : ZMod (3 ^ k))⁻¹ * (r : ZMod (3 ^ k))).val : ℕ) : ZMod (3 ^ k)) = _
    rw [ZMod.natCast_zmod_val, ← mul_assoc, hc_mul_inv, one_mul]
  have hscale : scaleModP 3 c k u = r := by
    have h3k_pos : (0 : ℤ) < ((3 ^ k : ℕ) : ℤ) := by positivity
    have hmodZ : (c * (u : ℤ)) % ((3 ^ k : ℕ) : ℤ) = (r : ℤ) % ((3 ^ k : ℕ) : ℤ) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp (by
        simpa only [Int.cast_mul, Int.cast_natCast] using hcu_zmod)
    have hsZ : (scaleModP 3 c k u : ℤ) = (c * (u : ℤ)) % ((3 ^ k : ℕ) : ℤ) := by
      unfold scaleModP
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ h3k_pos.ne')
    have hrZ : (r : ℤ) % ((3 ^ k : ℕ) : ℤ) = (r : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg r) (by exact_mod_cast hr_lt)
    exact Int.ofNat.inj (hsZ.trans (hmodZ.trans hrZ))
  have hu_mem : u ∈ coprimeModP 3 k := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, fun h3u => hr_mod ?_⟩
    have hdvd3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
    let f : ZMod (3 ^ k) →+* ZMod 3 := ZMod.castHom hdvd3 (ZMod 3)
    have hu0 : f (u : ZMod (3 ^ k)) = 0 := by
      rw [map_natCast, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero h3u
    have hr0 : (r : ZMod 3) = 0 := by
      have := congrArg f hcu_zmod
      simp only [map_mul, map_natCast, hu0, mul_zero] at this
      exact this.symm
    exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff r 3).mp hr0)
  exact ⟨hu_mem, hscale⟩

/-- **Unconditional All-`c`, All-Level Definitional Equivalence Bridge (`#662` to El Jaouhari):**
For every `k ≥ 1`, every `c : ℤ` with `3 ∤ c`, and every `r ∈ coprimeModP 3 k`,
`statSyracuseDensity 3 c 1 (k - 1) r = ejDensity k ((c : ZMod (3 ^ k))⁻¹ * (r : ZMod (3 ^ k)))`. -/
theorem eljaouhari_density_eq_statSyracuseDensity
    (k : ℕ) (hk : 1 ≤ k) {c : ℤ} (hc : ¬ (3 : ℤ) ∣ c)
    (r : ℕ) (hr : r ∈ coprimeModP 3 k) :
    statSyracuseDensity 3 c 1 (k - 1) r =
      ejDensity k ((c : ZMod (3 ^ k))⁻¹ * (r : ZMod (3 ^ k))) := by
  have hk_eq : 1 + (k - 1) = k := by omega
  have hk_eq' : (k - 1) + 1 = k := by omega
  rcases zmod_inv_mul_pullback hk hc hr with ⟨hu_mem, hscale⟩
  set u := (((c : ZMod (3 ^ k))⁻¹ * (r : ZMod (3 ^ k))).val)
  have hconj := statSyracuseDensity_c_conjugacy (α := 1) Nat.prime_three (by decide) hc (k - 1) u
    (by rwa [hk_eq])
  rw [hk_eq, hscale] at hconj
  rw [hconj, statSyracuseDensity_c1_eq_ejDensity (k - 1) u (by rwa [hk_eq'])]
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hcast_u : (u : ZMod (3 ^ k)) = (c : ZMod (3 ^ k))⁻¹ * (r : ZMod (3 ^ k)) :=
    ZMod.natCast_zmod_val _
  rw [hk_eq', hcast_u]

/-- Exact Euler-totient form at `c = 1`:
`statSyracuseDensity 3 1 1 (k - 1) r = φ(3^k) * P(ejSyracuseLaw k = r)`. -/
theorem eljaouhari_c1_totient_form (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (hr : r ∈ coprimeModP 3 k) :
    statSyracuseDensity 3 1 1 (k - 1) r =
      (Nat.totient (3 ^ k) : ℝ) * (ejSyracuseLaw k (r : ZMod (3 ^ k))).toReal := by
  have hc1 : ¬ (3 : ℤ) ∣ (1 : ℤ) := by decide
  rw [eljaouhari_density_eq_statSyracuseDensity k hk hc1 r hr]
  have h1inv : (1 : ZMod (3 ^ k))⁻¹ = 1 := by
    have h := ZMod.mul_inv_of_unit (1 : ZMod (3 ^ k)) isUnit_one
    rwa [one_mul] at h
  simp only [Int.cast_one, h1inv, one_mul, ejDensity]
  have htot : (Nat.totient (3 ^ k) : ℝ) = (2 / 3 : ℝ) * (3 : ℝ) ^ k := by
    have hnat : Nat.totient (3 ^ k) = 3 ^ (k - 1) * 2 := by
      simpa using Nat.totient_prime_pow Nat.prime_three (by omega : 0 < k)
    have hpow : (3 : ℝ) ^ k = (3 : ℝ) ^ (k - 1) * 3 := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hnat, hpow]
    push_cast
    ring
  rw [htot]

/-- Exact parity between canonical `KrasikovBellmanMartingaleQuotientBase.statSyracuseDensity`
and standalone `OddPrimeLqCollisionTrichotomyBase.statSyracuseDensity`. -/
theorem standalone_statSyracuseDensity_eq_canonical (p : ℕ) (c : ℤ) (α : ℝ) (M r : ℕ) :
    OddPrimeLqCollisionTrichotomyBase.statSyracuseDensity p c α M r =
      statSyracuseDensity p c α M r := by
  have hkl : ∀ (k : ℕ) (f : ℕ → ℝ) (x : ℕ),
      OddPrimeLqCollisionTrichotomyBase.klCycleSum p c k α f x = klCycleSum p c k α f x :=
    fun _ _ _ => rfl
  have hiter : ∀ (k₀ : ℕ) (g₀ : ℕ → ℝ) (m x : ℕ),
      OddPrimeLqCollisionTrichotomyBase.klLiftIter p c α k₀ g₀ m x =
        klLiftIter p c α k₀ g₀ m x := by
    intro k₀ g₀ m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro x
      change OddPrimeLqCollisionTrichotomyBase.klCycleSum p c (k₀ + m + 1) α
          (OddPrimeLqCollisionTrichotomyBase.klLiftIter p c α k₀ g₀ m) x =
        klCycleSum p c (k₀ + m + 1) α (klLiftIter p c α k₀ g₀ m) x
      rw [hkl]
      have hfun : OddPrimeLqCollisionTrichotomyBase.klLiftIter p c α k₀ g₀ m =
          klLiftIter p c α k₀ g₀ m := funext ih
      rw [hfun]
  have hlam : OddPrimeLqCollisionTrichotomyBase.kirchhoffLamP p α = kirchhoffLamP p α := rfl
  have hseed : OddPrimeLqCollisionTrichotomyBase.statSeedModP p c α = statSeedModP p c α := by
    funext u
    simp only [OddPrimeLqCollisionTrichotomyBase.statSeedModP, statSeedModP,
      OddPrimeLqCollisionTrichotomyBase.normalizedSyracuseDensity, normalizedSyracuseDensity,
      hiter, hlam]
  unfold OddPrimeLqCollisionTrichotomyBase.statSyracuseDensity statSyracuseDensity
  rw [hseed, hiter, hlam]

/-- Exact definitional equivalence for standalone `OddPrimeLqCollisionTrichotomyBase.statSyracuseDensity`. -/
theorem eljaouhari_density_eq_standalone_statSyracuseDensity
    (k : ℕ) (hk : 1 ≤ k) {c : ℤ} (hc : ¬ (3 : ℤ) ∣ c)
    (r : ℕ) (hr : r ∈ coprimeModP 3 k) :
    OddPrimeLqCollisionTrichotomyBase.statSyracuseDensity 3 c 1 (k - 1) r =
      ejDensity k ((c : ZMod (3 ^ k))⁻¹ * (r : ZMod (3 ^ k))) := by
  rw [standalone_statSyracuseDensity_eq_canonical]
  exact eljaouhari_density_eq_statSyracuseDensity k hk hc r hr

/-! ## 6. Conditional Implication from El Jaouhari `MainTheoremA` to `feketeKrasikovFloor 3 1 = 1` -/

/-- **Conditional Transfer (`[conditional_external_bridge]`):**
Given El Jaouhari's externally kernel-audited uniform atom floor `ejUniformAtomFloor`
(`MainTheoremA`, `doi:10.5281/zenodo.23377671`), deduce unconditionally that:
1. `statSyracuseDensity 3 c 1 M r ≥ ℓ` and `normalizedSyracuseDensity 3 c 1 M r ≥ (3/4) * ℓ`
   uniformly for all `3 ∤ c`, all `M : ℕ`, and all `r ∈ coprimeModP 3 (1 + M)`;
2. `feketeKrasikovFloor 3 1 = 1`.

Explicit scope notice: `ejUniformAtomFloor` is taken as an explicit hypothesis rather than
re-proved here (`wall3_q1_closed_ours = false`, `collatz_conjecture_closed = false`). -/
theorem eljaouhari_mainTheoremA_implies_feketeKrasikovFloor_eq_one
    (hEJ : ejUniformAtomFloor) :
    (∃ ℓ : ℝ, 0 < ℓ ∧ ∀ (c : ℤ), ¬ (3 : ℤ) ∣ c → ∀ (M r : ℕ), r ∈ coprimeModP 3 (1 + M) →
      ℓ ≤ statSyracuseDensity 3 c 1 M r ∧
      (3 / 4 : ℝ) * ℓ ≤ normalizedSyracuseDensity 3 c 1 M r) ∧
    feketeKrasikovFloor 3 1 = 1 := by
  rcases hEJ with ⟨ℓ, hℓ_pos, hℓ_bound⟩
  have hseed_bd : ∀ (c : ℤ), ¬ (3 : ℤ) ∣ c → ∀ u ∈ coprimeModP 3 1,
      (2 / 3 : ℝ) ≤ statSeedModP 3 c 1 u ∧ statSeedModP 3 c 1 u ≤ 4 / 3 := by
    intro c hc u hu
    have hstat := eljaouhari_density_eq_statSyracuseDensity 1 le_rfl hc u hu
    rw [Nat.sub_self, statSyracuseDensity_zero] at hstat
    rw [hstat]
    rcases zmod_inv_mul_pullback (k := 1) le_rfl hc hu with ⟨hv_mem, _⟩
    have hcop : coprimeModP 3 1 = {1, 2} := by decide
    have hv_cases : (((c : ZMod 3)⁻¹ * (u : ZMod 3)).val) = 1 ∨
        (((c : ZMod 3)⁻¹ * (u : ZMod 3)).val) = 2 := by
      simpa [hcop] using hv_mem
    have hval_cast : ((((c : ZMod 3)⁻¹ * (u : ZMod 3)).val : ℕ) : ZMod 3) =
        (c : ZMod 3)⁻¹ * (u : ZMod 3) := ZMod.natCast_zmod_val _
    rcases hv_cases with h1 | h2
    · rw [← hval_cast, h1, Nat.cast_one, ejDensity_one_eval.1]; constructor <;> norm_num
    · rw [← hval_cast, h2, Nat.cast_ofNat, ejDensity_one_eval.2]; constructor <;> norm_num
  have hpart1 : ∀ (c : ℤ), ¬ (3 : ℤ) ∣ c → ∀ (M r : ℕ), r ∈ coprimeModP 3 (1 + M) →
      ℓ ≤ statSyracuseDensity 3 c 1 M r ∧
      (3 / 4 : ℝ) * ℓ ≤ normalizedSyracuseDensity 3 c 1 M r := by
    intro c hc M r hr
    have hk : 1 ≤ 1 + M := by omega
    have hbridge := eljaouhari_density_eq_statSyracuseDensity (1 + M) hk hc r hr
    rw [show 1 + M - 1 = M by omega] at hbridge
    rcases zmod_inv_mul_pullback hk hc hr with ⟨hu_mem, _⟩
    have : NeZero (3 ^ (1 + M)) := ⟨pow_ne_zero (1 + M) (by decide)⟩
    have hcast : ((((c : ZMod (3 ^ (1 + M)))⁻¹ * (r : ZMod (3 ^ (1 + M)))).val : ℕ) :
        ZMod (3 ^ (1 + M))) = (c : ZMod (3 ^ (1 + M)))⁻¹ * (r : ZMod (3 ^ (1 + M))) :=
      ZMod.natCast_zmod_val _
    have hlow : ℓ ≤ statSyracuseDensity 3 c 1 M r := by
      rw [hbridge, ← hcast]
      exact hℓ_bound (1 + M) hk _ hu_mem
    have hequiv := (statSyracuseDensity_uniform_equiv Nat.prime_three zero_lt_one
      (hseed_bd c hc) M r hr).2
    exact ⟨hlow, by linarith⟩
  refine ⟨⟨ℓ, hℓ_pos, hpart1⟩, ?_⟩
  have hc1 : ¬ (3 : ℤ) ∣ (1 : ℤ) := by decide
  have hmin_ge : ∀ M : ℕ, (3 / 4 : ℝ) * ℓ ≤ minSyracuseDensity 3 1 1 M := fun M => by
    rw [minSyracuseDensity_eq_inf' Nat.prime_three]
    exact Finset.le_inf' _ _ fun r hr => (hpart1 1 hc1 M r hr).2
  have hmin_pos : ∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity 3 1 1 M := fun M _ =>
    lt_of_lt_of_le (by positivity) (hmin_ge M)
  have hfek := fekete_supermult_tendsto_iSup Nat.prime_three (by decide) zero_lt_one hmin_pos
  have htend_const : Tendsto (fun M : ℕ => ((3 / 4 : ℝ) * ℓ) ^ ((1 : ℝ) / (M : ℝ)))
      atTop (nhds 1) := by
    have hpos_c : 0 < (3 / 4 : ℝ) * ℓ := by positivity
    have hlim0 : Tendsto (fun M : ℕ => Real.log ((3 / 4 : ℝ) * ℓ) * ((1 : ℝ) / (M : ℝ)))
        atTop (nhds 0) := by
      have hinv : Tendsto (fun M : ℕ => (1 : ℝ) / (M : ℝ)) atTop (nhds 0) := by
        simpa only [Function.comp_def, one_div] using
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [mul_zero] using hinv.const_mul (Real.log ((3 / 4 : ℝ) * ℓ))
    have hexp : Tendsto (fun M : ℕ => Real.exp (Real.log ((3 / 4 : ℝ) * ℓ) * ((1 : ℝ) / (M : ℝ))))
        atTop (nhds 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp hlim0
    refine hexp.congr fun M => ?_
    rw [Real.rpow_def_of_pos hpos_c]
  have hle_ev : (fun M : ℕ => ((3 / 4 : ℝ) * ℓ) ^ ((1 : ℝ) / (M : ℝ))) ≤ᶠ[atTop]
      (fun M : ℕ => (minSyracuseDensity 3 1 1 M) ^ ((1 : ℝ) / (M : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    exact Real.rpow_le_rpow (by positivity) (hmin_ge M) (by positivity)
  exact le_antisymm hfek.2.1 (le_of_tendsto_of_tendsto htend_const hfek.2.2 hle_ev)

/-! ## 7. Concrete Non-Vacuity & `c = 5, k = 2` Twist-Orientation Separation Witnesses -/

private lemma statSyracuseDensity_level2_eval :
    statSyracuseDensity 3 1 1 1 1 = 16 / 21 ∧
    statSyracuseDensity 3 1 1 1 2 = 32 / 21 ∧
    statSyracuseDensity 3 1 1 1 5 = 8 / 21 ∧
    statSyracuseDensity 3 1 1 1 7 = 4 / 21 ∧
    statSyracuseDensity 3 1 1 1 8 = 44 / 21 := by
  have hstep : ∀ r : ℕ, statSyracuseDensity 3 1 1 1 r =
      (64 / 63 : ℝ) * ∑ j ∈ Finset.range 6, (2 : ℝ) ^ (-((j : ℕ) : ℝ)) * (3 / 2 : ℝ) *
        ∑ r₀ ∈ ({1, 2} : Finset ℕ),
          if oddChildModP 3 1 2 r₀ = mul2PowP 3 2 j r then statSeedModP 3 1 1 r₀ else 0 := fun r => by
    rw [statSyracuseDensity_succ, kirchhoffLamP_three_one, div_one]
    unfold klCycleSum dualCP
    have hD : Nat.totient (3 ^ 2) = 6 := by decide
    have hcop : coprimeModP 3 1 = {1, 2} := by decide
    simp only [Nat.reduceAdd, hD, hcop, mul_one, Real.rpow_one, statSyracuseDensity_zero,
      Nat.cast_ofNat]
    have h64 : (1 - (2 : ℝ) ^ (-(6 : ℝ)))⁻¹ = 64 / 63 := by
      rw [show (-(6 : ℝ)) = -((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      norm_num
    rw [h64]
  have heval : ∀ r : ℕ, statSyracuseDensity 3 1 1 1 r =
      (64 / 63 : ℝ) *
        ((3 / 2 : ℝ) *
          ((if oddChildModP 3 1 2 1 = mul2PowP 3 2 0 r then (2 / 3 : ℝ) else 0) +
           (if oddChildModP 3 1 2 2 = mul2PowP 3 2 0 r then (4 / 3 : ℝ) else 0)) +
         (3 / 4 : ℝ) *
          ((if oddChildModP 3 1 2 1 = mul2PowP 3 2 1 r then (2 / 3 : ℝ) else 0) +
           (if oddChildModP 3 1 2 2 = mul2PowP 3 2 1 r then (4 / 3 : ℝ) else 0)) +
         (3 / 8 : ℝ) *
          ((if oddChildModP 3 1 2 1 = mul2PowP 3 2 2 r then (2 / 3 : ℝ) else 0) +
           (if oddChildModP 3 1 2 2 = mul2PowP 3 2 2 r then (4 / 3 : ℝ) else 0)) +
         (3 / 16 : ℝ) *
          ((if oddChildModP 3 1 2 1 = mul2PowP 3 2 3 r then (2 / 3 : ℝ) else 0) +
           (if oddChildModP 3 1 2 2 = mul2PowP 3 2 3 r then (4 / 3 : ℝ) else 0)) +
         (3 / 32 : ℝ) *
          ((if oddChildModP 3 1 2 1 = mul2PowP 3 2 4 r then (2 / 3 : ℝ) else 0) +
           (if oddChildModP 3 1 2 2 = mul2PowP 3 2 4 r then (4 / 3 : ℝ) else 0)) +
         (3 / 64 : ℝ) *
          ((if oddChildModP 3 1 2 1 = mul2PowP 3 2 5 r then (2 / 3 : ℝ) else 0) +
           (if oddChildModP 3 1 2 2 = mul2PowP 3 2 5 r then (4 / 3 : ℝ) else 0))) := fun r => by
    rw [hstep]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.sum_pair
      (by decide : (1 : ℕ) ≠ 2), statSeedModP_three_one_eval.1, statSeedModP_three_one_eval.2,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [heval]; norm_num [oddChildModP, mul2PowP])

/-- Non-vacuity and twist-orientation separation witness at `k = 2` (`mod 9`) and `c = 5`:
- `statSyracuseDensity 3 1 1 1 7 = ejDensity 2 7 = 4 / 21` (level-2 minimiser `7 mod 9`);
- `statSyracuseDensity 3 5 1 1 1 = ejDensity 2 ((5 : ZMod 9)⁻¹ * 1) = 32 / 21`, whereas
  the wrong orientations `c * r`, `-r`, and `r` evaluate to `8 / 21`, `44 / 21`, and `16 / 21`,
  all strictly different from `32 / 21`. -/
theorem eljaouhari_bridge_nonvacuity_and_twist_separation :
    statSyracuseDensity 3 1 1 1 7 = 4 / 21 ∧
    ejDensity 2 (7 : ZMod 9) = 4 / 21 ∧
    statSyracuseDensity 3 5 1 1 1 = 32 / 21 ∧
    ejDensity 2 ((5 : ZMod 9)⁻¹ * (1 : ZMod 9)) = 32 / 21 ∧
    ejDensity 2 ((5 : ZMod 9) * (1 : ZMod 9)) ≠ 32 / 21 ∧
    ejDensity 2 (-(1 : ZMod 9)) ≠ 32 / 21 ∧
    ejDensity 2 (1 : ZMod 9) ≠ 32 / 21 := by
  have hc1 : ¬ (3 : ℤ) ∣ (1 : ℤ) := by decide
  have hc5 : ¬ (3 : ℤ) ∣ (5 : ℤ) := by decide
  have h1inv : (1 : ZMod 9)⁻¹ = 1 := by
    have h := ZMod.mul_inv_of_unit (1 : ZMod 9) isUnit_one
    rwa [one_mul] at h
  have hej1 : ejDensity 2 (1 : ZMod 9) = 16 / 21 := by
    have h := eljaouhari_density_eq_statSyracuseDensity 2 (by decide) hc1 1 (by decide)
    simpa [h1inv, statSyracuseDensity_level2_eval.1] using h.symm
  have hej2 : ejDensity 2 (2 : ZMod 9) = 32 / 21 := by
    have h := eljaouhari_density_eq_statSyracuseDensity 2 (by decide) hc1 2 (by decide)
    simpa [h1inv, statSyracuseDensity_level2_eval.2.1] using h.symm
  have hej5 : ejDensity 2 (5 : ZMod 9) = 8 / 21 := by
    have h := eljaouhari_density_eq_statSyracuseDensity 2 (by decide) hc1 5 (by decide)
    simpa [h1inv, statSyracuseDensity_level2_eval.2.2.1] using h.symm
  have hej7 : ejDensity 2 (7 : ZMod 9) = 4 / 21 := by
    have h := eljaouhari_density_eq_statSyracuseDensity 2 (by decide) hc1 7 (by decide)
    simpa [h1inv, statSyracuseDensity_level2_eval.2.2.2.1] using h.symm
  have hej8 : ejDensity 2 (8 : ZMod 9) = 44 / 21 := by
    have h := eljaouhari_density_eq_statSyracuseDensity 2 (by decide) hc1 8 (by decide)
    simpa [h1inv, statSyracuseDensity_level2_eval.2.2.2.2] using h.symm
  have h5inv : (5 : ZMod 9)⁻¹ * (1 : ZMod 9) = (2 : ZMod 9) := by
    have hu5 : IsUnit (5 : ZMod 9) := by
      have h := (ZMod.isUnit_iff_coprime 5 9).mpr (by decide)
      simpa only [Nat.cast_ofNat] using h
    have hmul : (5 : ZMod 9) * ((5 : ZMod 9)⁻¹ * (1 : ZMod 9)) = (5 : ZMod 9) * (2 : ZMod 9) := by
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu5, one_mul]
      decide
    exact hu5.mul_left_cancel hmul
  have h5mul : (5 : ZMod 9) * (1 : ZMod 9) = (5 : ZMod 9) := by decide
  have hneg1 : -(1 : ZMod 9) = (8 : ZMod 9) := by decide
  have hstat5 : statSyracuseDensity 3 5 1 1 1 = 32 / 21 := by
    have h := eljaouhari_density_eq_statSyracuseDensity 2 (by decide) hc5 1 (by decide)
    simpa [h5inv, hej2] using h
  refine ⟨statSyracuseDensity_level2_eval.2.2.2.1, hej7, hstat5, ?_, ?_, ?_, ?_⟩
  · rw [h5inv, hej2]
  · rw [h5mul, hej5]; norm_num
  · rw [hneg1, hej8]; norm_num
  · rw [hej1]; norm_num

/-- Principal exported `SB #760` bundle (`[unconditional_definitional_bridge_and_conditional_transfer]`):
1. Unconditional all-`k ≥ 1`, all-`3 ∤ c` definitional equivalence between our canonical `SB #662`
   and standalone `SB #731` `statSyracuseDensity` and El Jaouhari's `SyracuseReport.density`
   (`ejDensity k ((c : ZMod (3 ^ k))⁻¹ * r)`), plus exact `c = 1` Euler-totient form;
2. Conditional transfer from El Jaouhari's externally kernel-audited uniform atom floor
   `ejUniformAtomFloor` (`doi:10.5281/zenodo.23377671`) to `feketeKrasikovFloor 3 1 = 1`;
3. Concrete `k = 2, c = 1, 5` non-vacuity and twist-orientation separation witnesses.

`collatz_conjecture_closed = false`; `wall3_q1_closed_ours = false`. -/
theorem sb760_eljaouhari_definitional_equivalence_and_bridge_core :
    (∀ (k : ℕ), 1 ≤ k → ∀ (c : ℤ), ¬ (3 : ℤ) ∣ c → ∀ (r : ℕ), r ∈ coprimeModP 3 k →
      statSyracuseDensity 3 c 1 (k - 1) r =
        ejDensity k ((c : ZMod (3 ^ k))⁻¹ * (r : ZMod (3 ^ k))) ∧
      OddPrimeLqCollisionTrichotomyBase.statSyracuseDensity 3 c 1 (k - 1) r =
        ejDensity k ((c : ZMod (3 ^ k))⁻¹ * (r : ZMod (3 ^ k)))) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (r : ℕ), r ∈ coprimeModP 3 k →
      statSyracuseDensity 3 1 1 (k - 1) r =
        (Nat.totient (3 ^ k) : ℝ) * (ejSyracuseLaw k (r : ZMod (3 ^ k))).toReal) ∧
    (ejUniformAtomFloor → feketeKrasikovFloor 3 1 = 1) ∧
    (statSyracuseDensity 3 1 1 1 7 = 4 / 21 ∧
      ejDensity 2 (7 : ZMod 9) = 4 / 21 ∧
      statSyracuseDensity 3 5 1 1 1 = 32 / 21 ∧
      ejDensity 2 ((5 : ZMod 9)⁻¹ * (1 : ZMod 9)) = 32 / 21 ∧
      ejDensity 2 ((5 : ZMod 9) * (1 : ZMod 9)) ≠ 32 / 21 ∧
      ejDensity 2 (-(1 : ZMod 9)) ≠ 32 / 21 ∧
      ejDensity 2 (1 : ZMod 9) ≠ 32 / 21) :=
  ⟨fun k hk _ hc r hr =>
    ⟨eljaouhari_density_eq_statSyracuseDensity k hk hc r hr,
     eljaouhari_density_eq_standalone_statSyracuseDensity k hk hc r hr⟩,
   fun k hk r hr => eljaouhari_c1_totient_form k hk r hr,
   fun hEJ => (eljaouhari_mainTheoremA_implies_feketeKrasikovFloor_eq_one hEJ).2,
   eljaouhari_bridge_nonvacuity_and_twist_separation⟩

end

end CollatzAnalytic.ElJaouhariDefinitionalBridgeCore

/- APAF Bioinformatics | ElJaouhariDefinitionalBridgeCore.lean | Approved | 2026-12-31 -/
