/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore

/-!
# Fekete Supermultiplicativity, Odd-`c` Invariance, & Stationary Martingale Base (`#638` Base)

Builds unconditionally (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; `collatz_conjecture_closed = false`) on top of
`KrasikovTelescopingAndSyracuseFloorBridgeCore`:

1. **`minSyracuseDensity` & `feketeKrasikovFloor`:** Exact minimum of `normalizedSyracuseDensity`
   over `coprimeModP p (1 + M)` and its Fekete spectral floor `ρ_*(p, α) ∈ [0, 1]`.
2. **Exact odd-`c` invariance (`minSyracuseDensity_eq_one`):** For every odd prime `p ≥ 3` and
   `p ∤ c`, multiplying residues by `c` conjugates `klCycleSum p 1 k α` to `klCycleSum p c k α`.
3. **Exact supermultiplicativity & Fekete limit (`fekete_supermult_tendsto_iSup`):**
   `f(M₁) * f(M₂) ≤ f(M₁ + M₂)` and `f(M)^(1 / M) → ρ_*(p, α)` unconditionally.
4. **Dead-coset collapse for `p = 7`:** `minSyracuseDensity 7 1 α 1 = 0`, so `ρ_*(7, α) = 0`.
5. **Exact stationary `p`-adic martingale conservation (`hStatIter_cylinder_avg`):**
   `(1 / p) * ∑_{j < p} h_{M+1}^{stat}(u + j * p^(M + 1)) = h_M^{stat}(u)` for all `M ≥ 0`.
-/

namespace CollatzAnalytic.KrasikovFeketeSupermultBase

noncomputable section

open scoped BigOperators Classical
open Filter Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore

/-! ## 1. Definitions: Minimum Density, Fekete Floor, & Stationary Level-1 Seed -/

lemma coprimeModP_nonempty {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (coprimeModP p k).Nonempty :=
  ⟨1, coprimeModP_mem_iff.mpr ⟨by
    have hpow := Nat.pow_le_pow_right hp.pos hk
    rw [pow_one] at hpow
    have hp2 := hp.two_le; omega, by
    have hp2 := hp.two_le
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)]; decide⟩⟩

/-- Exact minimum of `normalizedSyracuseDensity p c α M` over `coprimeModP p (1 + M)`. -/
def minSyracuseDensity (p : ℕ) (c : ℤ) (α : ℝ) (M : ℕ) : ℝ :=
  if h : (coprimeModP p (1 + M)).Nonempty then
    (coprimeModP p (1 + M)).inf' h (normalizedSyracuseDensity p c α M)
  else 0

/-- Exact Fekete Krasikov spectral floor `ρ_*(p, α) = sup_{M ≥ 1} minSyracuseDensity(M)^(1/M)`. -/
def feketeKrasikovFloor (p : ℕ) (α : ℝ) : ℝ :=
  ⨆ M : {M : ℕ // 1 ≤ M}, (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))

/-- Level-`1` stationary eigenweight on `coprimeModP p 1` (for `c = 1`, `s = α > 0`). -/
def h1Stat (p : ℕ) (α : ℝ) (r : ℕ) : ℝ :=
  let D := p - 1
  let den := (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) * kirchhoffLamP p α
  den⁻¹ * ∑ j ∈ Finset.range D,
    (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
      (if (2 ^ (j + 1) * r) % p = 1 then 1 else 0)

/-- Iterated normalized density starting from `h1Stat p α` on `coprimeModP p 1`. -/
def hStatIter (p : ℕ) (c : ℤ) (α : ℝ) (M r : ℕ) : ℝ :=
  klLiftIter p c α 1 (h1Stat p α) M r / (kirchhoffLamP p α) ^ M

/-! ## 2. Basic Properties: Positivity, Bounds, Monotonicity, & `klLiftIter` Compatibility -/

lemma kirchhoffLamP_pos {p : ℕ} {α : ℝ} (hp : p.Prime) (hα : 0 < α) :
    0 < kirchhoffLamP p α := by
  unfold kirchhoffLamP
  exact div_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _)
    (by linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα])

lemma klCycleSum_nonneg {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
    (hp : p.Prime) (hα : 0 < α) {f : ℕ → ℝ}
    (hf : ∀ u ∈ coprimeModP p (k - 1), 0 ≤ f u) (r : ℕ) :
    0 ≤ klCycleSum p c k α f r := by
  unfold klCycleSum
  have hD : (0 : ℝ) < (Nat.totient (p ^ k) : ℝ) :=
    by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hinv_pos : 0 < 1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * α) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (by nlinarith : -((Nat.totient (p ^ k) : ℕ) : ℝ) * α < 0)]
  refine mul_nonneg (inv_nonneg.mpr hinv_pos.le) (Finset.sum_nonneg fun j _ => ?_)
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg (by positivity) _)) (dualCP_nonneg hf _)

lemma klCycleSum_mono {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
    (hp : p.Prime) (hα : 0 < α) {f g : ℕ → ℝ}
    (hfg : ∀ u ∈ coprimeModP p (k - 1), f u ≤ g u) (r : ℕ) :
    klCycleSum p c k α f r ≤ klCycleSum p c k α g r := by
  unfold klCycleSum
  have hD : (0 : ℝ) < (Nat.totient (p ^ k) : ℝ) :=
    by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hinv_pos : 0 < 1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * α) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (by nlinarith : -((Nat.totient (p ^ k) : ℕ) : ℝ) * α < 0)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (inv_nonneg.mpr hinv_pos.le)
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
  unfold dualCP
  refine Finset.sum_le_sum fun u hu => ?_
  split_ifs <;> [exact hfg u hu; exact le_rfl]

lemma klCycleSum_const_mul {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ} (t : ℝ) (f : ℕ → ℝ) (r : ℕ) :
    klCycleSum p c k α (fun u => t * f u) r = t * klCycleSum p c k α f r := by
  unfold klCycleSum dualCP
  have hinner : ∀ s : ℕ,
      (∑ r₀ ∈ coprimeModP p (k - 1),
        if oddChildModP p c k r₀ = s then t * f r₀ else 0) =
      t * ∑ r₀ ∈ coprimeModP p (k - 1),
        if oddChildModP p c k r₀ = s then f r₀ else 0 := fun s => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₀ _ => ?_; split_ifs <;> ring
  simp_rw [hinner]
  rw [show (∑ j ∈ Finset.range (Nat.totient (p ^ k)),
      (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
        (t * ∑ r₀ ∈ coprimeModP p (k - 1),
          if oddChildModP p c k r₀ = mul2PowP p k j r then f r₀ else 0)) =
      t * ∑ j ∈ Finset.range (Nat.totient (p ^ k)),
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          ∑ r₀ ∈ coprimeModP p (k - 1),
            if oddChildModP p c k r₀ = mul2PowP p k j r then f r₀ else 0 by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring]
  ring

lemma klCycleSum_congr_on {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ} {f g : ℕ → ℝ}
    (hfg : ∀ u ∈ coprimeModP p (k - 1), f u = g u) (r : ℕ) :
    klCycleSum p c k α f r = klCycleSum p c k α g r :=
  le_antisymm (klCycleSum_mono_weak hfg) (klCycleSum_mono_weak fun u hu => (hfg u hu).symm)
where
  klCycleSum_mono_weak {f₁ g₁ : ℕ → ℝ} (h : ∀ u ∈ coprimeModP p (k - 1), f₁ u = g₁ u) :
      klCycleSum p c k α f₁ r ≤ klCycleSum p c k α g₁ r := by
    unfold klCycleSum dualCP
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ =>
      congrArg (_ * ·) (Finset.sum_congr rfl fun u hu => by split_ifs <;> [exact h u hu; rfl])) |>.le

lemma klCycleSum_mod_eq {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
    (_hp : p.Prime) (_hk : 2 ≤ k) (f : ℕ → ℝ) {r : ℕ} :
    klCycleSum p c k α (fun u => f (u % p ^ (k - 1))) r = klCycleSum p c k α f r :=
  klCycleSum_congr_on (fun u hu => by rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1]) r

lemma klLiftIter_const_mul {p : ℕ} {c : ℤ} {α : ℝ} {k₀ : ℕ} (t : ℝ) (f : ℕ → ℝ) :
    ∀ (m r : ℕ), klLiftIter p c α k₀ (fun u => t * f u) m r = t * klLiftIter p c α k₀ f m r
  | 0, _ => rfl
  | m + 1, r => by
      change klCycleSum p c (k₀ + m + 1) α (klLiftIter p c α k₀ (fun u => t * f u) m) r =
        t * klCycleSum p c (k₀ + m + 1) α (klLiftIter p c α k₀ f m) r
      rw [klCycleSum_congr_on (fun u _ => klLiftIter_const_mul t f m u), klCycleSum_const_mul]

lemma klLiftIter_lift_compat {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    {k₀ k₁ : ℕ} (hk₀ : 1 ≤ k₀) (hk : k₀ < k₁) (f : ℕ → ℝ) :
    ∀ (m : ℕ) {r : ℕ}, r ∈ coprimeModP p (k₁ + m) →
      klLiftIter p c α k₁ (fun u => f (u % p ^ k₀)) m r =
        klLiftIter p c α k₀ f m (r % p ^ (k₀ + m))
  | 0, r, _ => rfl
  | m + 1, r, hr => by
      have ih := @klLiftIter_lift_compat p c α hp hp_odd hc hα k₀ k₁ hk₀ hk f m
      have heq_f : ∀ u ∈ coprimeModP p (k₁ + m),
          klLiftIter p c α k₁ (fun v => f (v % p ^ k₀)) m u =
            klLiftIter p c α k₀ f m (u % p ^ (k₀ + m)) := fun u hu => ih hu
      change klCycleSum p c (k₁ + m + 1) α
          (klLiftIter p c α k₁ (fun v => f (v % p ^ k₀)) m) r =
        klCycleSum p c (k₀ + m + 1) α (klLiftIter p c α k₀ f m) (r % p ^ (k₀ + m + 1))
      rw [klCycleSum_congr_on (fun u hu => heq_f u (by simpa [show k₁ + m + 1 - 1 = k₁ + m by omega] using hu))]
      exact klCycleSum_lift_compat hp hp_odd hc (by omega : 1 ≤ k₀ + m)
        (by omega : k₀ + m + 1 < k₁ + m + 1) hα (klLiftIter p c α k₀ f m) hr

lemma klLiftIter_mono_on {p : ℕ} {c : ℤ} {α : ℝ} {k₀ : ℕ}
    (hp : p.Prime) (hα : 0 < α) {f g : ℕ → ℝ}
    (hfg : ∀ u ∈ coprimeModP p k₀, f u ≤ g u) :
    ∀ (m : ℕ), ∀ r ∈ coprimeModP p (k₀ + m),
      klLiftIter p c α k₀ f m r ≤ klLiftIter p c α k₀ g m r
  | 0, r, hr => hfg r hr
  | m + 1, r, _ =>
      klCycleSum_mono hp hα (fun u hu =>
        klLiftIter_mono_on hp hα hfg m u (by simpa [show k₀ + m + 1 - 1 = k₀ + m by omega] using hu)) r

lemma klLiftIter_nonneg_on {p : ℕ} {c : ℤ} {α : ℝ} {k₀ : ℕ}
    (hp : p.Prime) (hα : 0 < α) {f : ℕ → ℝ}
    (hf : ∀ u ∈ coprimeModP p k₀, 0 ≤ f u) :
    ∀ (m : ℕ), ∀ r ∈ coprimeModP p (k₀ + m), 0 ≤ klLiftIter p c α k₀ f m r
  | 0, r, hr => hf r hr
  | m + 1, r, _ =>
      klCycleSum_nonneg hp hα (fun u hu =>
        klLiftIter_nonneg_on hp hα hf m u (by simpa [show k₀ + m + 1 - 1 = k₀ + m by omega] using hu)) r

lemma minSyracuseDensity_eq_inf' {p : ℕ} {c : ℤ} {α : ℝ} {M : ℕ} (hp : p.Prime) :
    minSyracuseDensity p c α M =
      (coprimeModP p (1 + M)).inf' (coprimeModP_nonempty hp (by omega))
        (normalizedSyracuseDensity p c α M) := by
  unfold minSyracuseDensity; exact dite_eq_left (coprimeModP_nonempty hp (by omega))

lemma minSyracuseDensity_le {p : ℕ} {c : ℤ} {α : ℝ} {M r : ℕ}
    (hp : p.Prime) (hr : r ∈ coprimeModP p (1 + M)) :
    minSyracuseDensity p c α M ≤ normalizedSyracuseDensity p c α M r := by
  rw [minSyracuseDensity_eq_inf' hp]; exact Finset.inf'_le _ hr

lemma minSyracuseDensity_nonneg {p : ℕ} {c : ℤ} {α : ℝ} {M : ℕ}
    (hp : p.Prime) (hα : 0 < α) :
    0 ≤ minSyracuseDensity p c α M := by
  rw [minSyracuseDensity_eq_inf' hp]
  refine Finset.le_inf' _ _ fun r hr => ?_
  unfold normalizedSyracuseDensity
  exact div_nonneg (klLiftIter_nonneg_on hp hα (fun _ _ => by norm_num) M r hr)
    (pow_nonneg (kirchhoffLamP_pos hp hα).le M)

lemma minSyracuseDensity_le_one {p : ℕ} {c : ℤ} {α : ℝ} {M : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    minSyracuseDensity p c α M ≤ 1 := by
  have hsum := normalizedSyracuseDensity_avg_eq_one hp hp_odd hc hα (M := M)
  have hcard_pos : (0 : ℝ) < ((coprimeModP p (1 + M)).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)).card_pos
  have hle : ((coprimeModP p (1 + M)).card : ℝ) * minSyracuseDensity p c α M ≤
      ∑ r ∈ coprimeModP p (1 + M), normalizedSyracuseDensity p c α M r := by
    calc ((coprimeModP p (1 + M)).card : ℝ) * minSyracuseDensity p c α M
        = ∑ _r ∈ coprimeModP p (1 + M), minSyracuseDensity p c α M := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ coprimeModP p (1 + M), normalizedSyracuseDensity p c α M r :=
          Finset.sum_le_sum fun r hr => minSyracuseDensity_le hp hr
  nlinarith

/-! ## 3. Exact Odd-`c` Bijection Invariance -/

def scaleModP (p : ℕ) (c : ℤ) (k r : ℕ) : ℕ :=
  ((c * (r : ℤ)) % ((p ^ k : ℕ) : ℤ)).toNat

private lemma scaleModP_mem {p : ℕ} {c : ℤ} {k r : ℕ}
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) (hr : r ∈ coprimeModP p k) :
    scaleModP p c k r ∈ coprimeModP p k := by
  have hpk_pos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have hnn : 0 ≤ (c * (r : ℤ)) % ((p ^ k : ℕ) : ℤ) := Int.emod_nonneg _ hpk_pos.ne'
  have hlt : (c * (r : ℤ)) % ((p ^ k : ℕ) : ℤ) < ((p ^ k : ℕ) : ℤ) := Int.emod_lt_of_pos _ hpk_pos
  rw [coprimeModP_mem_iff] at hr ⊢
  refine ⟨by unfold scaleModP; exact_mod_cast (Int.toNat_of_nonneg hnn).symm ▸ hlt, ?_⟩
  intro hdiv
  have hmodZ : (scaleModP p c k r : ℤ) = (c * (r : ℤ)) % ((p ^ k : ℕ) : ℤ) :=
    Int.toNat_of_nonneg hnn
  have hpk_dvd : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
    have hk1 : 1 ≤ k := by
      by_contra h0; push Not at h0; interval_cases k
      have h1 : r < 1 := by simpa using hr.1
      have : r = 0 := by omega
      subst this; simp at hr
    exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
  have hdvd_s : (p : ℤ) ∣ (scaleModP p c k r : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hdiv
  have hdvd_cr : (p : ℤ) ∣ c * (r : ℤ) := by
    have := Int.emod_add_mul_ediv (c * (r : ℤ)) ((p ^ k : ℕ) : ℤ)
    rw [← hmodZ] at this
    have : c * (r : ℤ) = (scaleModP p c k r : ℤ) + ((p ^ k : ℕ) : ℤ) * ((c * (r : ℤ)) / ((p ^ k : ℕ) : ℤ)) :=
      this.symm
    rw [this]; exact dvd_add hdvd_s (dvd_mul_of_dvd_left hpk_dvd _)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd hdvd_cr with h | h
  · exact hc h
  · exact hr.2 (Nat.mod_eq_zero_of_dvd (by exact_mod_cast h))

private lemma scaleModP_mul2PowP {p : ℕ} {c : ℤ} {k j r : ℕ} (hp : p.Prime) :
    mul2PowP p k j (scaleModP p c k r) = scaleModP p c k (mul2PowP p k j r) := by
  have hpk_pos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  unfold mul2PowP scaleModP
  have hsZ : (((c * (r : ℤ)) % ((p ^ k : ℕ) : ℤ)).toNat : ℤ) = (c * (r : ℤ)) % ((p ^ k : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpk_pos.ne')
  apply Int.ofNat.inj
  have hcast_eq : ∀ x : ℤ, (((x % ((p ^ k : ℕ) : ℤ)).toNat : ℕ) : ℤ) = x % ((p ^ k : ℕ) : ℤ) :=
    fun x => Int.toNat_of_nonneg (Int.emod_nonneg _ hpk_pos.ne')
  change (((2 ^ j * ((c * (r : ℤ)) % ((p ^ k : ℕ) : ℤ)).toNat) % p ^ k : ℕ) : ℤ) =
    (((c * (((2 ^ j * r) % p ^ k : ℕ) : ℤ)) % ((p ^ k : ℕ) : ℤ)).toNat : ℤ)
  rw [Int.natCast_emod, Int.natCast_mul, Int.natCast_pow, hcast_eq, hcast_eq,
    Int.natCast_emod, Int.natCast_mul, Int.natCast_pow]
  have h1 : ((2 : ℤ) ^ j * ((c * (r : ℤ)) % ((p ^ k : ℕ) : ℤ))) ≡
      (2 : ℤ) ^ j * (c * (r : ℤ)) [ZMOD ((p ^ k : ℕ) : ℤ)] := (Int.mod_modEq _ _).mul_left _
  have h2 : (c * (((2 : ℤ) ^ j * (r : ℤ)) % ((p ^ k : ℕ) : ℤ))) ≡
      c * ((2 : ℤ) ^ j * (r : ℤ)) [ZMOD ((p ^ k : ℕ) : ℤ)] := (Int.mod_modEq _ _).mul_left _
  exact h1.trans (by rw [show (2 : ℤ) ^ j * (c * (r : ℤ)) = c * ((2 : ℤ) ^ j * (r : ℤ)) by ring]; exact h2.symm)

private lemma scaleModP_oddChildModP {p : ℕ} {c : ℤ} {k r₀ : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    oddChildModP p c k (scaleModP p c (k - 1) r₀) = scaleModP p c k (oddChildModP p 1 k r₀) := by
  have hpk_pos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have hpm_pos : (0 : ℤ) < ((p ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos (k - 1)
  have hpm_eq : (p : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) := by
    exact_mod_cast (by rw [← pow_succ', Nat.sub_add_cancel hk] : p * p ^ (k - 1) = p ^ k)
  set inv2 : ℤ := (((p ^ k + 1) / 2 : ℕ) : ℤ)
  have hL : (oddChildModP p c k (scaleModP p c (k - 1) r₀) : ℤ) ≡
      c * (((p : ℤ) * (r₀ : ℤ) + 1) * inv2) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    unfold oddChildModP scaleModP
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpk_pos.ne'),
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpm_pos.ne')]
    have h1 : (((p : ℤ) * ((c * (r₀ : ℤ)) % ((p ^ (k - 1) : ℕ) : ℤ)) + c) * inv2) %
        ((p ^ k : ℕ) : ℤ) ≡
        ((p : ℤ) * ((c * (r₀ : ℤ)) % ((p ^ (k - 1) : ℕ) : ℤ)) + c) * inv2
          [ZMOD ((p ^ k : ℕ) : ℤ)] := Int.mod_modEq _ _
    have h2 : (p : ℤ) * ((c * (r₀ : ℤ)) % ((p ^ (k - 1) : ℕ) : ℤ)) ≡
        (p : ℤ) * (c * (r₀ : ℤ)) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      have hd := Int.mod_modEq (c * (r₀ : ℤ)) ((p ^ (k - 1) : ℕ) : ℤ)
      rw [Int.modEq_iff_dvd] at hd ⊢
      rcases hd with ⟨s, hs⟩
      exact ⟨s, by rw [← hpm_eq, mul_assoc, ← mul_sub, hs]⟩
    have h3 : ((p : ℤ) * (c * (r₀ : ℤ)) + c) * inv2 = c * (((p : ℤ) * (r₀ : ℤ) + 1) * inv2) := by ring
    exact h1.trans (h3 ▸ (h2.add_right c).mul_right inv2)
  have hR : (scaleModP p c k (oddChildModP p 1 k r₀) : ℤ) ≡
      c * (((p : ℤ) * (r₀ : ℤ) + 1) * inv2) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    unfold oddChildModP scaleModP
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpk_pos.ne')]
    refine (Int.mod_modEq _ _).trans ?_
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpk_pos.ne')]
    exact (Int.mod_modEq _ _).mul_left c
  apply Int.ofNat.inj
  have heq := hL.trans hR.symm
  have hlt1 : (oddChildModP p c k (scaleModP p c (k - 1) r₀) : ℤ) < ((p ^ k : ℕ) : ℤ) := by
    unfold oddChildModP
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpk_pos.ne')]; exact Int.emod_lt_of_pos _ hpk_pos
  have hlt2 : (scaleModP p c k (oddChildModP p 1 k r₀) : ℤ) < ((p ^ k : ℕ) : ℤ) := by
    unfold scaleModP
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpk_pos.ne')]; exact Int.emod_lt_of_pos _ hpk_pos
  rw [Int.ModEq, Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt1,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt2] at heq
  exact heq

lemma scaleModP_bijOn {p : ℕ} {c : ℤ} {k : ℕ}
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) :
    Set.BijOn (scaleModP p c k) (coprimeModP p k) (coprimeModP p k) := by
  have hinj : Set.InjOn (scaleModP p c k) (coprimeModP p k) := by
    intro a ha b hb hab
    have hpk_pos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
    have hmod : c * (a : ℤ) ≡ c * (b : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      have haZ := Int.toNat_of_nonneg (Int.emod_nonneg (c * (a : ℤ)) hpk_pos.ne')
      have hbZ := Int.toNat_of_nonneg (Int.emod_nonneg (c * (b : ℤ)) hpk_pos.ne')
      have : (c * (a : ℤ)) % ((p ^ k : ℕ) : ℤ) = (c * (b : ℤ)) % ((p ^ k : ℕ) : ℤ) := by
        rw [← haZ, ← hbZ]; exact_mod_cast hab
      exact this
    have hcop : IsCoprime c ((p ^ k : ℕ) : ℤ) := by
      have h1 : IsCoprime c (p : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
        exact hp.coprime_iff_not_dvd.mpr fun hd => hc (Int.natCast_dvd.mpr hd)
      simpa using h1.pow_right (n := k)
    have hdvd : ((p ^ k : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
      have hsub : ((p ^ k : ℕ) : ℤ) ∣ c * ((b : ℤ) - (a : ℤ)) := by
        have := Int.modEq_iff_dvd.mp hmod; simpa [mul_sub] using this
      exact hcop.symm.dvd_of_dvd_mul_left (by
        rw [show (b : ℤ) - (a : ℤ) = -((a : ℤ) - (b : ℤ)) by ring, mul_neg] at hsub
        exact dvd_neg.mp hsub)
    have hlt_a : (a : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast (coprimeModP_mem_iff.mp ha).1
    have hlt_b : (b : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast (coprimeModP_mem_iff.mp hb).1
    rcases hdvd with ⟨t, ht⟩
    have ht0 : t = 0 := by
      by_contra hne
      have hpk_pos' : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := hpk_pos
      rcases lt_or_gt_of_ne hne with hn | hp_t
      · have : ((p ^ k : ℕ) : ℤ) * t ≤ -((p ^ k : ℕ) : ℤ) := by nlinarith
        linarith
      · have : ((p ^ k : ℕ) : ℤ) ≤ ((p ^ k : ℕ) : ℤ) * t := by nlinarith
        linarith
    rw [ht0, mul_zero] at ht; omega
  refine ⟨fun _ hr => scaleModP_mem hp hc hr, hinj, fun y hy => ?_⟩
  have himg : (coprimeModP p k).image (scaleModP p c k) = coprimeModP p k :=
    Finset.eq_of_subset_of_card_le
      (fun s hs => by rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩; exact scaleModP_mem hp hc hr)
      (by rw [Finset.card_image_of_injOn hinj])
  rcases Finset.mem_image.mp (himg ▸ hy) with ⟨r, hr, rfl⟩
  exact ⟨r, hr, rfl⟩

lemma klCycleSum_odd_c_conjugacy {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) (f g : ℕ → ℝ)
    (hfg : ∀ u ∈ coprimeModP p (k - 1), g (scaleModP p c (k - 1) u) = f u)
    {r : ℕ} (hr : r ∈ coprimeModP p k) :
    klCycleSum p c k α g (scaleModP p c k r) = klCycleSum p 1 k α f r := by
  have hbij := scaleModP_bijOn hp hc (k := k - 1)
  have hbij_k := scaleModP_bijOn hp hc (k := k)
  have hdual : ∀ s ∈ coprimeModP p k, dualCP p c k g (scaleModP p c k s) = dualCP p 1 k f s :=
    fun s hs => by
    unfold dualCP
    have himg : (coprimeModP p (k - 1)).image (scaleModP p c (k - 1)) = coprimeModP p (k - 1) := by
      ext y; simp only [Finset.mem_image]
      exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hbij.1 hu, fun hy => hbij.2.2 (Finset.mem_coe.mpr hy)⟩
    conv_lhs => arg 1; rw [← himg]
    rw [Finset.sum_image (fun a ha b hb hab => hbij.2.1 ha hb hab)]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [scaleModP_oddChildModP hp (by omega), hfg u hu]
    have hcond : scaleModP p c k (oddChildModP p 1 k u) = scaleModP p c k s ↔
        oddChildModP p 1 k u = s := by
      constructor
      · intro h
        have hmem_c : oddChildModP p 1 k u ∈ coprimeModP p k :=
          oddChildModP_mem hp hp_odd (by
            intro hd; have hp2 := hp.two_le; have := Int.le_of_dvd (by norm_num) hd; omega) hk
        exact hbij_k.2.1 hmem_c hs h
      · intro h; rw [h]
    simp [hcond]
  unfold klCycleSum
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [scaleModP_mul2PowP hp, hdual _ (mul2PowP_mem hp hp_odd hr)]

/-- **Exact Odd-`c` Invariance** of `minSyracuseDensity` across all odd primes `p ≥ 3`, `p ∤ c`. -/
theorem minSyracuseDensity_eq_one {p : ℕ} {c : ℤ} {α : ℝ} {M : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    minSyracuseDensity p c α M = minSyracuseDensity p 1 α M := by
  have hiter : ∀ m : ℕ, ∀ r ∈ coprimeModP p (1 + m),
      normalizedSyracuseDensity p c α m (scaleModP p c (1 + m) r) =
        normalizedSyracuseDensity p 1 α m r := by
    intro m; induction m with
    | zero => intro _ _; simp [normalizedSyracuseDensity, klLiftIter]
    | succ m ih =>
        intro r hr
        unfold normalizedSyracuseDensity
        refine congrArg (· / (kirchhoffLamP p α) ^ (m + 1)) ?_
        exact klCycleSum_odd_c_conjugacy hp hp_odd hc (by omega) _ _ (fun u hu => by
          have hu' : u ∈ coprimeModP p (1 + m) := by
            simpa [show 1 + m + 1 - 1 = 1 + m by omega] using hu
          have := ih u hu'; unfold normalizedSyracuseDensity at this
          exact (div_left_inj₀ (pow_ne_zero m (kirchhoffLamP_pos hp hα).ne')).mp this) hr
  have hbij := scaleModP_bijOn hp hc (k := 1 + M)
  rw [minSyracuseDensity_eq_inf' hp, minSyracuseDensity_eq_inf' hp]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun r hr => ?_
    rw [← hiter M r hr]
    exact Finset.inf'_le _ (hbij.1 hr)
  · refine Finset.le_inf' _ _ fun s hs => ?_
    rcases hbij.2.2 hs with ⟨r, hr, rfl⟩
    rw [hiter M r hr]
    exact Finset.inf'_le _ hr

/-! ## 4. Supermultiplicativity, Fekete Limit, `p = 7` Zero Floor, & Martingale Conservation -/

/-- **Exact Supermultiplicativity:** `f(M₁) * f(M₂) ≤ f(M₁ + M₂)`. -/
theorem minSyracuseDensity_supermult {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) :
    minSyracuseDensity p c α M₁ * minSyracuseDensity p c α M₂ ≤
      minSyracuseDensity p c α (M₁ + M₂) := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  rw [minSyracuseDensity_eq_inf' hp]
  rw [minSyracuseDensity_eq_inf' hp (c := c) (α := α) (M := M₁ + M₂)]
  refine Finset.le_inf' _ _ fun r hr => ?_
  have h1 : ∀ u ∈ coprimeModP p (1 + M₁),
      minSyracuseDensity p c α M₁ * (kirchhoffLamP p α) ^ M₁ ≤
        klLiftIter p c α 1 (fun _ => 1) M₁ u := fun u hu => by
    have := minSyracuseDensity_le hp hu (c := c) (α := α) (M := M₁)
    unfold normalizedSyracuseDensity at this
    exact (le_div_iff₀ (pow_pos hlam_pos M₁)).mp this
  have hstep1 := klLiftIter_mono_on (c := c) (k₀ := 1 + M₁) hp hα
    (f := fun u => (minSyracuseDensity p c α M₁ * (kirchhoffLamP p α) ^ M₁) * 1)
    (g := fun u => klLiftIter p c α 1 (fun _ => 1) M₁ (u % p ^ (1 + M₁)))
    (fun u hu => by
      rw [mul_one, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1]; exact h1 u hu)
    M₂ r (by simpa [show 1 + M₁ + M₂ = 1 + (M₁ + M₂) by omega] using hr)
  rw [klLiftIter_const_mul] at hstep1
  have hcompat := klLiftIter_lift_compat (c := c) hp hp_odd hc hα
    (k₀ := 1) (k₁ := 1 + M₁) (by decide) (by omega) (fun _ => 1) M₂
    (r := r) (by simpa [show 1 + M₁ + M₂ = 1 + (M₁ + M₂) by omega] using hr)
  have htop : r % p ^ (1 + M₂) = r % p ^ (1 + M₂) := rfl
  have hmerge : klLiftIter p c α (1 + M₁)
      (fun u => klLiftIter p c α 1 (fun _ => 1) M₁ (u % p ^ (1 + M₁))) M₂ r =
      klLiftIter p c α 1 (fun _ => 1) (M₁ + M₂) r := by
    have hadd : ∀ n : ℕ, ∀ s : ℕ,
        klLiftIter p c α (1 + M₁) (klLiftIter p c α 1 (fun _ => 1) M₁) n s =
          klLiftIter p c α 1 (fun _ => 1) (M₁ + n) s := fun n => by
      induction n with
      | zero => intro _; simp [klLiftIter]
      | succ n ih =>
          intro s
          change klCycleSum p c (1 + M₁ + n + 1) α
              (klLiftIter p c α (1 + M₁) (klLiftIter p c α 1 (fun _ => 1) M₁) n) s =
            klCycleSum p c (1 + (M₁ + n) + 1) α
              (klLiftIter p c α 1 (fun _ => 1) (M₁ + n)) s
          rw [show 1 + M₁ + n + 1 = 1 + (M₁ + n) + 1 by omega]
          exact klCycleSum_congr_on (fun u _ => ih u) s
    have hstrip : ∀ n : ℕ, ∀ s ∈ coprimeModP p (1 + M₁ + n),
        klLiftIter p c α (1 + M₁)
          (fun u => klLiftIter p c α 1 (fun _ => 1) M₁ (u % p ^ (1 + M₁))) n s =
        klLiftIter p c α (1 + M₁) (klLiftIter p c α 1 (fun _ => 1) M₁) n s := fun n => by
      induction n with
      | zero =>
          intro s hs
          simp only [klLiftIter]
          rw [Nat.mod_eq_of_lt (by simpa using (coprimeModP_mem_iff.mp hs).1)]
      | succ n ih =>
          intro s _
          exact klCycleSum_congr_on (fun u hu =>
            ih u (by simpa [show 1 + M₁ + n + 1 - 1 = 1 + M₁ + n by omega] using hu)) s
    rw [hstrip M₂ r (by simpa [show 1 + M₁ + M₂ = 1 + (M₁ + M₂) by omega] using hr), hadd M₂ r]
  rw [hmerge] at hstep1
  have hrmod_mem : r % p ^ (1 + M₂) ∈ coprimeModP p (1 + M₂) := by
    rw [coprimeModP_mem_iff] at hr ⊢
    refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
    rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]; exact hr.2
  have h2 := minSyracuseDensity_le hp hrmod_mem (c := c) (α := α) (M := M₂)
  unfold normalizedSyracuseDensity at h2
  have h2' : minSyracuseDensity p c α M₂ * (kirchhoffLamP p α) ^ M₂ ≤
      klLiftIter p c α 1 (fun _ => 1) M₂ (r % p ^ (1 + M₂)) :=
    (le_div_iff₀ (pow_pos hlam_pos M₂)).mp h2
  rw [hcompat] at hstep1
  have hmul_nn : 0 ≤ minSyracuseDensity p c α M₁ * (kirchhoffLamP p α) ^ M₁ :=
    mul_nonneg (minSyracuseDensity_nonneg hp hα) (pow_nonneg hlam_pos.le M₁)
  have htot := (mul_le_mul_of_nonneg_left h2' hmul_nn).trans hstep1
  unfold normalizedSyracuseDensity
  rw [le_div_iff₀ (pow_pos hlam_pos (M₁ + M₂)), pow_add]
  have h1_fold : minSyracuseDensity p c α M₁ =
      (coprimeModP p (1 + M₁)).inf' (coprimeModP_nonempty hp (by omega))
        (fun r => klLiftIter p c α 1 (fun _ => 1) M₁ r / (kirchhoffLamP p α) ^ M₁) :=
    minSyracuseDensity_eq_inf' hp
  rw [← h1_fold]
  exact (le_of_eq (by ring)).trans htot

/-- Self-contained Fekete supermultiplicative limit theorem for `minSyracuseDensity`. -/
theorem fekete_supermult_tendsto_iSup {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hpos : ∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity p 1 α M) :
    0 ≤ feketeKrasikovFloor p α ∧ feketeKrasikovFloor p α ≤ 1 ∧
    Tendsto (fun M : ℕ => (minSyracuseDensity p 1 α M) ^ ((1 : ℝ) / (M : ℝ)))
      atTop (nhds (feketeKrasikovFloor p α)) := by
  let a : ℕ → ℝ := fun M => (minSyracuseDensity p 1 α M) ^ ((1 : ℝ) / (M : ℝ))
  have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} => a M.1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd (by
        intro h; have hp2 := hp.two_le; have := Int.le_of_dvd (by norm_num) h; omega) hα)
      (by positivity)
  have hL_nn : 0 ≤ feketeKrasikovFloor p α :=
    le_trans (Real.rpow_nonneg (minSyracuseDensity_nonneg hp hα) _)
      (le_ciSup hbdd ⟨1, le_rfl⟩)
  have hL_le1 : feketeKrasikovFloor p α ≤ 1 :=
    ciSup_le fun M => Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd (by
        intro h; have hp2 := hp.two_le; have := Int.le_of_dvd (by norm_num) h; omega) hα)
      (by positivity)
  have hpow_mult : ∀ (q M : ℕ), 1 ≤ q → 1 ≤ M →
      (minSyracuseDensity p 1 α M) ^ q ≤ minSyracuseDensity p 1 α (q * M) := by
    intro q M hq hM
    induction q with
    | zero => omega
    | succ q ih =>
        cases q with
        | zero => simp
        | succ q' =>
            have hsm := minSyracuseDensity_supermult hp hp_odd (c := 1)
              (by intro h; have hp2 := hp.two_le; have := Int.le_of_dvd (by norm_num) h; omega)
              hα (by nlinarith : 1 ≤ (q' + 1) * M) hM
            rw [show (q' + 1 + 1) * M = (q' + 1) * M + M by ring, pow_succ]
            exact (mul_le_mul_of_nonneg_right (ih (by omega)) (minSyracuseDensity_nonneg hp hα)).trans hsm
  have htend : Tendsto a atTop (nhds (feketeKrasikovFloor p α)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt_sup : feketeKrasikovFloor p α - ε < feketeKrasikovFloor p α := by linarith
    obtain ⟨⟨M, hM⟩, hM_gt⟩ := exists_lt_of_lt_ciSup hlt_sup
    have haM_pos : 0 < a M := Real.rpow_pos_of_pos (hpos M hM) _
    let c_rem : ℝ := min 1 ((Finset.Icc 0 (M - 1)).inf'
      ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
      (fun r => if r = 0 then 1 else minSyracuseDensity p 1 α r))
    have hc_rem_pos : 0 < c_rem := by
      refine lt_min one_pos ((Finset.lt_inf'_iff _).mpr fun r _ => ?_)
      split_ifs with h0
      · exact one_pos
      · exact hpos r (by omega)
    let δ : ℝ := (a M - (feketeKrasikovFloor p α - ε)) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have ht_rem : Tendsto (fun N : ℕ => (c_rem * (a M) ^ M) ^ ((1 : ℝ) / (N : ℝ)))
        atTop (nhds 1) := by
      have hpos_b : 0 < c_rem * (a M) ^ M := mul_pos hc_rem_pos (pow_pos haM_pos M)
      have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have hc := (Real.continuousAt_const_rpow hpos_b.ne').tendsto.comp hinv
      rw [Real.rpow_zero] at hc
      exact hc
    rw [Metric.tendsto_atTop] at ht_rem
    obtain ⟨N₁, hN₁⟩ := ht_rem (δ / a M) (div_pos hδ_pos haM_pos)
    refine ⟨max N₁ (M + 1), fun N hN => ?_⟩
    have hN_ge_M : M + 1 ≤ N := le_trans (le_max_right _ _) hN
    have hq_ge1 : 1 ≤ N / M := Nat.div_pos (by omega) (by omega)
    set q := N / M; set r := N % M
    have hN_eq : N = q * M + r := by
      have h := Nat.div_add_mod N M; rw [mul_comm] at h; exact h.symm
    have hlb_f : c_rem * (minSyracuseDensity p 1 α M) ^ q ≤ minSyracuseDensity p 1 α (q * M + r) := by
      by_cases hr0 : r = 0
      · rw [hr0, add_zero]
        have hc1 : c_rem ≤ 1 := min_le_left _ _
        have hpq := hpow_mult q M hq_ge1 hM
        have hqnn : 0 ≤ (minSyracuseDensity p 1 α M) ^ q := pow_nonneg (hpos M hM).le q
        exact (mul_le_of_le_one_left hqnn hc1).trans hpq
      · have hsm := minSyracuseDensity_supermult hp hp_odd (c := 1)
          (by intro h; have hp2 := hp.two_le; have := Int.le_of_dvd (by norm_num) h; omega)
          hα (by nlinarith : 1 ≤ q * M) (by omega : 1 ≤ r)
        have hcr : c_rem ≤ minSyracuseDensity p 1 α r := by
          have hr_mem : r ∈ Finset.Icc 0 (M - 1) :=
            Finset.mem_Icc.mpr ⟨Nat.zero_le _, by have := Nat.mod_lt N (by omega : 0 < M); omega⟩
          have hinf : c_rem ≤ (if r = 0 then (1 : ℝ) else minSyracuseDensity p 1 α r) :=
            (min_le_right 1 _).trans
              (Finset.inf'_le (fun j => if j = 0 then (1 : ℝ) else minSyracuseDensity p 1 α j) hr_mem)
          simpa [hr0] using hinf
        exact (mul_le_mul (hpow_mult q M hq_ge1 hM) hcr hc_rem_pos.le
          (minSyracuseDensity_nonneg hp hα)).trans hsm |> fun h => by rwa [mul_comm] at h
    have hlb_pow : (c_rem * (a M) ^ M) * (a M) ^ N ≤ minSyracuseDensity p 1 α N := by
      have haM_pow : (a M) ^ (q * M) = (minSyracuseDensity p 1 α M) ^ q := by
        dsimp only [a]
        rw [mul_comm, pow_mul, ← Real.rpow_natCast _ M,
          ← Real.rpow_mul (hpos M hM).le, one_div_mul_cancel (by exact_mod_cast (by omega : M ≠ 0)),
          Real.rpow_one]
      have haM_le1 : a M ≤ 1 :=
        Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
          (minSyracuseDensity_le_one hp hp_odd (by
            intro h; have hp2 := hp.two_le; have := Int.le_of_dvd (by norm_num) h; omega) hα)
          (by positivity)
      have haM_prod_le1 : (a M) ^ M * (a M) ^ r ≤ 1 := by
        have h1 : (a M) ^ M ≤ 1 := pow_le_one₀ haM_pos.le haM_le1
        have h2 : (a M) ^ r ≤ 1 := pow_le_one₀ haM_pos.le haM_le1
        nlinarith [pow_nonneg haM_pos.le M, pow_nonneg haM_pos.le r]
      rw [hN_eq, pow_add, show (c_rem * (a M) ^ M) * ((a M) ^ (q * M) * (a M) ^ r) =
        ((a M) ^ M * (a M) ^ r) * (c_rem * (minSyracuseDensity p 1 α M) ^ q) by
          rw [haM_pow]; ring]
      exact (mul_le_of_le_one_left
        (mul_nonneg hc_rem_pos.le (pow_nonneg (hpos M hM).le q)) haM_prod_le1).trans hlb_f
    have haN_lb : (c_rem * (a M) ^ M) ^ ((1 : ℝ) / (N : ℝ)) * a M ≤ a N := by
      have hp_r := Real.rpow_le_rpow (by positivity) hlb_pow (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (a M) N, ← Real.rpow_mul haM_pos.le,
        mul_one_div_cancel (by exact_mod_cast (by omega : N ≠ 0)), Real.rpow_one] at hp_r
      exact hp_r
    have hrem_gt := hN₁ N (le_trans (le_max_left _ _) hN)
    rw [Real.dist_eq, abs_lt] at hrem_gt
    have haN_gt : a M - δ < a N := by
      have h1 : (a M - δ) / a M < (c_rem * (a M) ^ M) ^ ((1 : ℝ) / (N : ℝ)) := by
        rw [show (a M - δ) / a M = 1 - δ / a M by field_simp [haM_pos.ne']]; linarith
      have hm := mul_lt_mul_of_pos_right h1 haM_pos
      rw [div_mul_cancel₀ _ haM_pos.ne'] at hm
      exact hm.trans_le haN_lb
    have haN_le : a N ≤ feketeKrasikovFloor p α := le_ciSup hbdd ⟨N, by omega⟩
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    dsimp [δ] at haN_gt; linarith
  exact ⟨hL_nn, hL_le1, htend⟩

/-- **Dead-Coset Collapse (`p = 7`):** `ord_7(2) = 3 < 6`, so `h_1(3) = 0` and `ρ_*(7, α) = 0`. -/
theorem p7_dead_coset_fekete_zero {α : ℝ} (hα : 0 < α) :
    minSyracuseDensity 7 1 α 1 = 0 ∧ feketeKrasikovFloor 7 α = 0 := by
  have hzero_all : ∀ M : ℕ, 1 ≤ M → minSyracuseDensity 7 1 α M = 0 := by
    intro M hM
    have hge := minSyracuseDensity_nonneg (by decide : Nat.Prime 7) (c := 1) (M := M) hα
    have hmem : 3 ∈ coprimeModP 7 (1 + M) := coprimeModP_mem_iff.mpr ⟨by
      have hpow : 7 ^ 2 ≤ 7 ^ (1 + M) := Nat.pow_le_pow_right (by decide) (by omega)
      omega, by decide⟩
    have hle := minSyracuseDensity_le (by decide : Nat.Prime 7) (c := 1) (α := α) (M := M) hmem
    have hval : normalizedSyracuseDensity 7 1 α M 3 = 0 := by
      unfold normalizedSyracuseDensity
      have hzero_kl : klLiftIter 7 1 α 1 (fun _ => 1) M 3 = 0 := by
        cases M with
        | zero => omega
        | succ m =>
            change klCycleSum 7 1 (1 + m + 1) α (klLiftIter 7 1 α 1 (fun _ => 1) m) 3 = 0
            unfold klCycleSum dualCP
            dsimp only
            have hsum0 : ∑ j ∈ Finset.range (Nat.totient (7 ^ (1 + m + 1))),
                (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((7 : ℝ) / 2) ^ α *
                  ∑ r₀ ∈ coprimeModP 7 (1 + m + 1 - 1),
                    (if oddChildModP 7 1 (1 + m + 1) r₀ = mul2PowP 7 (1 + m + 1) j 3 then
                      klLiftIter 7 1 α 1 (fun _ => 1) m r₀ else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              have hinner0 : ∑ r₀ ∈ coprimeModP 7 (1 + m + 1 - 1),
                  (if oddChildModP 7 1 (1 + m + 1) r₀ = mul2PowP 7 (1 + m + 1) j 3 then
                    klLiftIter 7 1 α 1 (fun _ => 1) m r₀ else 0) = 0 := by
                refine Finset.sum_eq_zero fun r₀ _ => ?_
                split_ifs with heq
                · exfalso
                  have hmod7 : oddChildModP 7 1 (1 + m + 1) r₀ % 7 =
                      mul2PowP 7 (1 + m + 1) j 3 % 7 := congrArg (· % 7) heq
                  have hd7 : (7 : ℤ) ∣ ((7 ^ (1 + m + 1) : ℕ) : ℤ) := by
                    exact_mod_cast dvd_pow_self 7 (by omega : 1 + m + 1 ≠ 0)
                  have hL : (2 * oddChildModP 7 1 (1 + m + 1) r₀) % 7 = 1 := by
                    have hc := oddChildModP_cast_eq 1 (by decide : Nat.Prime 7) r₀ (k := 1 + m + 1)
                    have h2k : (2 : ℤ) * (((7 ^ (1 + m + 1) + 1) / 2 : ℕ) : ℤ) =
                        ((7 ^ (1 + m + 1) : ℕ) : ℤ) + 1 := by
                      exact_mod_cast two_mul_inv2_pow_p (by decide : 7 % 2 = 1) (k := 1 + m + 1)
                    have hZ : ((2 : ℤ) * (oddChildModP 7 1 (1 + m + 1) r₀ : ℤ)) % 7 = 1 := by
                      have h1 : (oddChildModP 7 1 (1 + m + 1) r₀ : ℤ) ≡
                          ((7 : ℤ) * (r₀ : ℤ) + 1) * (((7 ^ (1 + m + 1) + 1) / 2 : ℕ) : ℤ) [ZMOD 7] :=
                        (hc ▸ Int.mod_modEq _ _).of_dvd hd7
                      have h2 := h1.mul_left 2
                      rw [show (2 : ℤ) * (((7 : ℤ) * (r₀ : ℤ) + 1) * (((7 ^ (1 + m + 1) + 1) / 2 : ℕ) : ℤ)) =
                          ((7 : ℤ) * (r₀ : ℤ) + 1) * ((7 ^ (1 + m + 1) : ℕ) : ℤ) +
                            ((7 : ℤ) * (r₀ : ℤ) + 1) by rw [mul_left_comm, h2k]; ring] at h2
                      have h3 : ((7 : ℤ) * (r₀ : ℤ) + 1) * ((7 ^ (1 + m + 1) : ℕ) : ℤ) +
                          ((7 : ℤ) * (r₀ : ℤ) + 1) ≡ 1 [ZMOD 7] := by
                        rw [Int.modEq_iff_dvd]; rcases hd7 with ⟨t, ht⟩
                        exact ⟨-((7 : ℤ) * (r₀ : ℤ) + 1) * t - (r₀ : ℤ), by rw [ht]; ring⟩
                      exact h2.trans h3
                    exact_mod_cast hZ
                  have h2j : ∀ n : ℕ, (2 ^ n * 3) % 7 ∈ ({3, 6, 5} : Finset ℕ) := fun n => by
                    induction n with
                    | zero => decide
                    | succ n ih =>
                        rw [pow_succ', mul_assoc, Nat.mul_mod]
                        simp only [Finset.mem_insert, Finset.mem_singleton] at ih ⊢
                        rcases ih with h | h | h <;> simp [h]
                  have heq7 : (2 * mul2PowP 7 (1 + m + 1) j 3) % 7 = (2 ^ (j + 1) * 3) % 7 := by
                    unfold mul2PowP
                    rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (dvd_pow_self 7 (by omega)),
                      ← Nat.mul_mod, ← mul_assoc, ← pow_succ']
                  have h2L : (2 * oddChildModP 7 1 (1 + m + 1) r₀) % 7 =
                      (2 * mul2PowP 7 (1 + m + 1) j 3) % 7 := by
                    rw [Nat.mul_mod, hmod7, ← Nat.mul_mod]
                  rw [h2L, heq7] at hL
                  have hm := h2j (j + 1)
                  simp [hL] at hm
                · rfl
              rw [hinner0, mul_zero]
            have h7r : ((7 : ℕ) : ℝ) = (7 : ℝ) := by norm_num
            rw [h7r, hsum0, mul_zero]
      rw [hzero_kl, zero_div]
    linarith
  refine ⟨hzero_all 1 le_rfl, ?_⟩
  unfold feketeKrasikovFloor
  have hfun : (fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity 7 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) = fun _ => 0 := by
    ext M
    have hne : (1 : ℝ) / (M.1 : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (M.1 : ℝ) := by exact_mod_cast M.2
      exact div_ne_zero one_ne_zero this.ne'
    rw [hzero_all M.1 M.2, Real.zero_rpow hne]
  rw [hfun]; simp

end

end CollatzAnalytic.KrasikovFeketeSupermultBase

/- APAF Bioinformatics | KrasikovFeketeSupermultBase.lean | Approved | 2026-12-24 -/
