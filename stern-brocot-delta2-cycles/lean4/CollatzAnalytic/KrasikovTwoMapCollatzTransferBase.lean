/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.KrasikovProfiniteVariationalAndThreadCore

/-!
# Two-Map Forward-Collatz Profinite Transfer & Word Expansion (`#647` Base)

Eliminates the infinite geometric cycle sum `klCycleSum` from `#645`'s profinite variational
inequality `IsSubEigenSystem` across every odd prime `p ≥ 3`, `p ∤ c`, `α > 0`, `μ > 0`
(zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides;
`collatz_conjecture_closed = false`):

1. **Exact invertible bijection `ν ↔ σ` (`profinite_subeigen_iff_two_map_collatz_transfer`):**
   `IsProjectiveProbSystem p ν ∧ IsSubEigenSystem p c α μ ν` is equivalent to the elementary
   two-term forward-Collatz transfer inequality on `ℤ_pˣ`:
   `((p / 2)^α / μ) * σ (k + 1) (oddChildModP p c (k + 1) u) + 2^(-α) * σ k (div2ModP p k u) ≤ σ k u`.
2. **Adjoint 2-term operator & moment bound (`twoMapCollatzIter_moment_le`):**
   `∑ r ∈ R_{1+n}, σ (1 + n) r * twoMapCollatzIter p c α μ 1 (fun _ => 1) n r ≤ 1`.
3. **Exact `n`-step binary parity-word expansion (`twoMapCollatzIter_eq_word_sum`):**
   Expands `(L_{μ, α}^n 1)(r)` identically as a sum over `w : List Bool` of length `n` weighted
   by `2^(-n * α) * (p^α / μ)^(|w|₁)` supported on exact valuation shells `v_p(2^n * r - C(w)) = |w|₁`.
4. **`× 2`-cocycle inequality (`twoMapCollatzSubMeasure_mul2_cocycle`):**
   `2^(-j * α) * σ k u ≤ σ k (mul2PowP p k j u)`.
-/

namespace CollatzAnalytic.KrasikovTwoMapCollatzTransferBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovProfiniteFarkasBase

/-! ## 1. Modular Halving & Two-Map Sub-Measure Definitions -/

/-- Inverse doubling modulo `p^k` (`u ↦ u / 2 mod p^k`). -/
def div2ModP (p k u : ℕ) : ℕ :=
  (u * ((p ^ k + 1) / 2)) % p ^ k

/-- Iterated inverse doubling modulo `p^k` (`u ↦ u / 2^j mod p^k`). -/
def div2PowP (p k j u : ℕ) : ℕ :=
  (u * ((p ^ k + 1) / 2) ^ j) % p ^ k

/-- Two-term forward-Collatz transfer sub-measure inequality on `ℤ_pˣ`. -/
def IsTwoMapCollatzSubMeasure (p : ℕ) (c : ℤ) (α μ : ℝ) (σ : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
    ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
      (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) ≤ σ k u

/-- Adjoint two-term linear Collatz transfer step mapping `coprimeModP p (k - 1) → coprimeModP p k`. -/
def twoMapCollatzStep (p : ℕ) (c : ℤ) (α μ : ℝ) (k : ℕ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  (2 : ℝ) ^ (-α) * f (mul2ModP p k r % p ^ (k - 1)) +
    ((p : ℝ) / 2) ^ α / μ * dualCP p c k f r

/-- `n`-step iterate of `twoMapCollatzStep`, lifting `coprimeModP p k₀` to `coprimeModP p (k₀ + n)`. -/
def twoMapCollatzIter (p : ℕ) (c : ℤ) (α μ : ℝ) (k₀ : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, r => f r
  | n + 1, r => twoMapCollatzStep p c α μ (k₀ + n + 1) (twoMapCollatzIter p c α μ k₀ f n) r

/-- Resolvent transform `ν ↦ σ` collapsing `klCycleSum` into the two-map transfer inequality. -/
def profiniteNuToSigma (p : ℕ) (α : ℝ) (ν : ℕ → ℕ → ℝ) (k u : ℕ) : ℝ :=
  let D := Nat.totient (p ^ k)
  (1 - (2 : ℝ) ^ (-α)) * (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
    ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ν k (div2PowP p k j u)

/-- Exact inverse transform `σ ↦ ν`. -/
def profiniteSigmaToNu (p : ℕ) (α : ℝ) (σ : ℕ → ℕ → ℝ) (k u : ℕ) : ℝ :=
  (σ k u - (2 : ℝ) ^ (-α) * σ k (div2ModP p k u)) / (1 - (2 : ℝ) ^ (-α))

/-! ## 2. Basic Modular Arithmetic of `mul2PowP` and `div2PowP` -/

lemma div2PowP_zero {p k u : ℕ} (hp : p.Prime) (hu : u ∈ coprimeModP p k) :
    div2PowP p k 0 u = u := by
  unfold div2PowP
  rw [pow_zero, mul_one, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1]

lemma div2PowP_one (p k u : ℕ) : div2PowP p k 1 u = div2ModP p k u := by
  simp [div2PowP, div2ModP]

lemma div2PowP_add (p k i j u : ℕ) :
    div2PowP p k i (div2PowP p k j u) = div2PowP p k (i + j) u := by
  unfold div2PowP
  rw [Nat.mod_mul_mod, mul_assoc, ← pow_add, Nat.add_comm j i]

lemma div2PowP_mem {p k j u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    (hu : u ∈ coprimeModP p k) : div2PowP p k j u ∈ coprimeModP p k := by
  have h2m := two_mul_inv2_pow_p hp_odd (k := k)
  refine coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos k), ?_⟩
  have hmod : div2PowP p k j u % p = (u * ((p ^ k + 1) / 2) ^ j) % p := by
    unfold div2PowP; exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))
  rw [hmod]
  have hinv_ndvd : ¬ (p ∣ ((p ^ k + 1) / 2)) := by
    intro hd
    have hpk : p ∣ p ^ k := dvd_pow_self p (by omega)
    have hd2 : p ∣ 2 * ((p ^ k + 1) / 2) := dvd_mul_of_dvd_right hd 2
    rw [h2m] at hd2
    have h1 : p ∣ 1 := (Nat.dvd_add_right hpk).mp hd2
    exact absurd (Nat.le_of_dvd one_pos h1) (by have := hp.two_le; omega)
  have hu_ndvd : ¬ (p ∣ u) := fun hd => (coprimeModP_mem_iff.mp hu).2 (Nat.mod_eq_zero_of_dvd hd)
  intro hz
  have hd : p ∣ u * ((p ^ k + 1) / 2) ^ j := Nat.dvd_of_mod_eq_zero hz
  rcases hp.dvd_mul.mp hd with hdu | hdj
  · exact hu_ndvd hdu
  · exact hinv_ndvd (hp.dvd_of_dvd_pow hdj)

lemma mul2PowP_mem {p k j u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    (hu : u ∈ coprimeModP p k) : mul2PowP p k j u ∈ coprimeModP p k := by
  refine coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos k), ?_⟩
  have hmod : mul2PowP p k j u % p = (2 ^ j * u) % p := by
    unfold mul2PowP; exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))
  rw [hmod]
  intro hz
  have hd : p ∣ 2 ^ j * u := Nat.dvd_of_mod_eq_zero hz
  rcases hp.dvd_mul.mp hd with hd2 | hdu
  · have := hp.dvd_of_dvd_pow hd2
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    have := hp.two_le; omega
  · exact (coprimeModP_mem_iff.mp hu).2 (Nat.mod_eq_zero_of_dvd hdu)

lemma mul2PowP_div2PowP {p k j u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hu : u ∈ coprimeModP p k) : mul2PowP p k j (div2PowP p k j u) = u := by
  have h2m := two_mul_inv2_pow_p hp_odd (k := k)
  have h1 : 2 * ((p ^ k + 1) / 2) ≡ 1 [MOD p ^ k] := by
    rw [h2m]; exact Nat.ModEq.trans (by rw [Nat.add_comm]; exact Nat.modEq_iff_dvd.mpr ⟨-1, by push_cast; ring⟩) rfl
  have hpow : (2 * ((p ^ k + 1) / 2)) ^ j ≡ 1 [MOD p ^ k] := by simpa using h1.pow j
  unfold mul2PowP div2PowP
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hrew : 2 ^ j * (u * ((p ^ k + 1) / 2) ^ j) = u * (2 * ((p ^ k + 1) / 2)) ^ j := by
    rw [mul_pow]; ring
  rw [hrew]
  have hmod : u * (2 * ((p ^ k + 1) / 2)) ^ j ≡ u * 1 [MOD p ^ k] := (Nat.ModEq.refl u).mul hpow
  rw [mul_one] at hmod
  change _ % p ^ k = u % p ^ k at hmod
  rwa [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1] at hmod

lemma div2PowP_mul2PowP {p k j u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hu : u ∈ coprimeModP p k) : div2PowP p k j (mul2PowP p k j u) = u := by
  have h2m := two_mul_inv2_pow_p hp_odd (k := k)
  have h1 : 2 * ((p ^ k + 1) / 2) ≡ 1 [MOD p ^ k] := by
    rw [h2m]; exact Nat.modEq_iff_dvd.mpr ⟨-1, by push_cast; ring⟩
  have hpow : (2 * ((p ^ k + 1) / 2)) ^ j ≡ 1 [MOD p ^ k] := by simpa using h1.pow j
  unfold div2PowP mul2PowP
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hrew : 2 ^ j * u * ((p ^ k + 1) / 2) ^ j = u * (2 * ((p ^ k + 1) / 2)) ^ j := by
    rw [mul_pow]; ring
  rw [hrew]
  have hmod : u * (2 * ((p ^ k + 1) / 2)) ^ j ≡ u * 1 [MOD p ^ k] := (Nat.ModEq.refl u).mul hpow
  rw [mul_one] at hmod
  change _ % p ^ k = u % p ^ k at hmod
  rwa [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1] at hmod

lemma div2PowP_totient {p k u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hu : u ∈ coprimeModP p k) : div2PowP p k (Nat.totient (p ^ k)) u = u := by
  have h := mul2PowP_div2PowP (j := Nat.totient (p ^ k)) hp hp_odd hu
  have hcop : Nat.Coprime 2 (p ^ k) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
      have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega).pow_right k
  have h2t : 2 ^ Nat.totient (p ^ k) ≡ 1 [MOD p ^ k] := Nat.ModEq.pow_totient hcop
  have hm : mul2PowP p k (Nat.totient (p ^ k)) (div2PowP p k (Nat.totient (p ^ k)) u) =
      div2PowP p k (Nat.totient (p ^ k)) u := by
    unfold mul2PowP
    have hmod : (2 ^ Nat.totient (p ^ k) * div2PowP p k (Nat.totient (p ^ k)) u) % p ^ k =
        (1 * div2PowP p k (Nat.totient (p ^ k)) u) % p ^ k := h2t.mul (Nat.ModEq.refl _)
    rw [hmod, one_mul]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (pow_pos hp.pos k))
  rw [hm] at h; exact h

lemma div2PowP_mod_pow {p k m j u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hkm : k ≤ m) :
    div2PowP p m j u % p ^ k = div2PowP p k j (u % p ^ k) := by
  have h2m := two_mul_inv2_pow_p hp_odd (k := m)
  have h2k := two_mul_inv2_pow_p hp_odd (k := k)
  have hcop : IsCoprime (2 : ℤ) ((p ^ k : ℕ) : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr
      ((Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
        have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega).pow_right k)
  have hdvd_pk : ((p ^ k : ℕ) : ℤ) ∣ ((p ^ m : ℕ) : ℤ) := by exact_mod_cast Nat.pow_dvd_pow p hkm
  have hinv_eq : (((p ^ m + 1) / 2 : ℕ) : ℤ) ≡ (((p ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr (hcop.symm.dvd_of_dvd_mul_left ?_)
    have hdiff : (2 : ℤ) * ((((p ^ k + 1) / 2 : ℕ) : ℤ) - (((p ^ m + 1) / 2 : ℕ) : ℤ)) =
        ((p ^ k : ℕ) : ℤ) - ((p ^ m : ℕ) : ℤ) := by
      have hmZ : (2 : ℤ) * (((p ^ m + 1) / 2 : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) + 1 := by exact_mod_cast h2m
      have hkZ : (2 : ℤ) * (((p ^ k + 1) / 2 : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) + 1 := by exact_mod_cast h2k
      linarith
    rw [hdiff]; exact dvd_sub dvd_rfl hdvd_pk
  have hinv_nat : ((p ^ m + 1) / 2) ≡ ((p ^ k + 1) / 2) [MOD p ^ k] := Int.natCast_modEq_iff.mp hinv_eq
  unfold div2PowP
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p hkm)]
  exact (Nat.mod_modEq u (p ^ k)).symm.mul (hinv_nat.pow j)

lemma oddChildModP_eq_mul2PowP_iff {p : ℕ} {c : ℤ} {k j r u : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    (hr : r ∈ coprimeModP p k) (hu : u ∈ coprimeModP p (k - 1)) :
    oddChildModP p c k u = mul2PowP p k j r ↔
      div2PowP p k j (oddChildModP p c k u) = r := by
  have hchild_mem : oddChildModP p c k u ∈ coprimeModP p k → True := fun _ => trivial
  constructor
  · intro heq; rw [heq]; exact div2PowP_mul2PowP hp hp_odd hr
  · intro heq
    have hc_lt : oddChildModP p c k u < p ^ k := by
      unfold oddChildModP
      have hposZ : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
      have hnn := Int.emod_nonneg (((p : ℤ) * (u : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) hposZ.ne'
      have hlt := Int.emod_lt_of_pos (((p : ℤ) * (u : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) hposZ
      exact_mod_cast (by rw [Int.toNat_of_nonneg hnn]; exact hlt :
        ((((((p : ℤ) * (u : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) % ((p ^ k : ℕ) : ℤ)).toNat : ℕ) : ℤ) <
          ((p ^ k : ℕ) : ℤ))
    have hc_mem : oddChildModP p c k u ∈ coprimeModP p k := by
      have hm := mul2PowP_mem (j := j) hp hp_odd hk hr
      have hmod : oddChildModP p c k u % p = 0 → False := fun hz => by
        have hd : p ∣ oddChildModP p c k u := Nat.dvd_of_mod_eq_zero hz
        have hrm : r % p = 0 := by
          rw [← heq]; unfold div2PowP
          rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _)
        exact (coprimeModP_mem_iff.mp hr).2 hrm
      refine coprimeModP_mem_iff.mpr ⟨hc_lt, fun hz => hmod hz⟩
    rw [← heq]; exact (mul2PowP_div2PowP hp hp_odd hc_mem).symm

lemma sum_div2PowP_eq {p k j : ℕ} {f : ℕ → ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) :
    ∑ u ∈ coprimeModP p k, f (div2PowP p k j u) = ∑ v ∈ coprimeModP p k, f v :=
  Finset.sum_nbij (div2PowP p k j)
    (fun _ hu => div2PowP_mem hp hp_odd hk hu)
    (fun _ hu₁ _ hu₂ heq => by
      have := congrArg (mul2PowP p k j) heq
      rwa [mul2PowP_div2PowP hp hp_odd hu₁, mul2PowP_div2PowP hp hp_odd hu₂] at this)
    (fun v hv => ⟨mul2PowP p k j v, mul2PowP_mem hp hp_odd hk hv, div2PowP_mul2PowP hp hp_odd hv⟩)
    (fun _ _ => rfl)

lemma geom_range_sum_inv {q : ℝ} (hq : q ≠ 1) (D : ℕ) :
    ∑ j ∈ Finset.range D, q ^ j = (1 - q ^ D) / (1 - q) := by
  induction D with
  | zero => simp
  | succ D ih => rw [Finset.sum_range_succ, ih]; field_simp [sub_ne_zero.mpr hq.symm]; ring

/-! ## 3. Exact Bijection `ν ↔ σ` and Two-Map Collatz Transfer Equivalence -/

lemma profiniteNuToSigma_proj {p k : ℕ} {α : ℝ} {ν : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hproj : IsProjectiveProbSystem p ν) (hk : 1 ≤ k) {u : ℕ} (hu : u ∈ coprimeModP p k) :
    ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u),
      profiniteNuToSigma p α ν (k + 1) r = profiniteNuToSigma p α ν k u := by
  set Dk := Nat.totient (p ^ k)
  set D1 := Nat.totient (p ^ (k + 1))
  have hDk_pos : 1 ≤ Dk := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hD1_eq : D1 = p * Dk := by
    dsimp [D1, Dk]
    rw [Nat.totient_prime_pow hp (by omega : 0 < k + 1),
        Nat.totient_prime_pow hp (by omega : 0 < k)]
    rw [Nat.add_sub_cancel, show p ^ k = p * p ^ (k - 1) by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']]
    ring
  set q : ℝ := (2 : ℝ) ^ (-α)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqDk_lt1 : q ^ Dk < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (by omega)
  have hqD1_lt1 : q ^ D1 < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (by rw [hD1_eq]; exact mul_pos hp.pos hDk_pos |>.ne')
  have hswap : ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u),
        ∑ j ∈ Finset.range D1, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ν (k + 1) (div2PowP p (k + 1) j r) =
      ∑ j ∈ Finset.range D1, q ^ j * ν k (div2PowP p k j u) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_eq : (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) = q ^ j := by
      dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) j, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    simp_rw [hj_eq, ← Finset.mul_sum]
    congr 1
    have hbij : ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u),
          ν (k + 1) (div2PowP p (k + 1) j r) =
        ∑ s ∈ (coprimeModP p (k + 1)).filter (fun s => s % p ^ k = div2PowP p k j u),
          ν (k + 1) s :=
      Finset.sum_nbij (div2PowP p (k + 1) j)
        (fun r hr => by
          rw [Finset.mem_filter] at hr ⊢
          refine ⟨div2PowP_mem hp hp_odd (by omega) hr.1, ?_⟩
          rw [div2PowP_mod_pow hp hp_odd (by omega : k ≤ k + 1), hr.2])
        (fun _ hr₁ _ hr₂ heq => by
          have := congrArg (mul2PowP p (k + 1) j) heq
          rwa [mul2PowP_div2PowP hp hp_odd (Finset.mem_filter.mp hr₁).1,
               mul2PowP_div2PowP hp hp_odd (Finset.mem_filter.mp hr₂).1] at this)
        (fun s hs => by
          have hs' := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
          refine ⟨mul2PowP p (k + 1) j s, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mul2PowP_mem hp hp_odd (by omega) hs'.1, ?_⟩),
            div2PowP_mul2PowP hp hp_odd hs'.1⟩
          have hmod := congrArg (fun x => mul2PowP p k j x) hs'.2
          have hl : mul2PowP p k j (s % p ^ k) = mul2PowP p (k + 1) j s % p ^ k := by
            unfold mul2PowP; rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : k ≤ k + 1))]
            exact (Nat.ModEq.refl (2 ^ j)).mul (Nat.mod_modEq s (p ^ k))
          rw [← hl, hmod, mul2PowP_div2PowP hp hp_odd hu])
        (fun _ _ => rfl)
    rw [hbij]; exact hproj.proj k hk _ (div2PowP_mem hp hp_odd hk hu)
  have hper : ∀ (a b : ℕ), div2PowP p k (a * Dk + b) u = div2PowP p k b u := fun a b => by
    induction a with
    | zero => simp
    | succ a ih =>
        rw [Nat.succ_mul, show a * Dk + Dk + b = Dk + (a * Dk + b) by omega,
            ← div2PowP_add, div2PowP_totient hp hp_odd (div2PowP_mem hp hp_odd hk hu), ih]
  have hsplit_aux : ∀ m : ℕ, ∑ j ∈ Finset.range (m * Dk), q ^ j * ν k (div2PowP p k j u) =
      (∑ a ∈ Finset.range m, (q ^ Dk) ^ a) * ∑ b ∈ Finset.range Dk, q ^ b * ν k (div2PowP p k b u) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, add_mul, ih]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [hper m b, pow_add, ← pow_mul, mul_comm m Dk, mul_assoc]
  have hsplit := hsplit_aux p
  unfold profiniteNuToSigma; dsimp only
  have hqDk_r : (2 : ℝ) ^ (-((Dk : ℕ) : ℝ) * α) = q ^ Dk := by
    dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) Dk, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hqb_r : ∀ b : ℕ, (2 : ℝ) ^ (-((b : ℕ) : ℝ) * α) = q ^ b := fun b => by
    dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) b, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  rw [show (∑ x ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u),
      (1 - q) * (1 - (2 : ℝ) ^ (-((D1 : ℕ) : ℝ) * α))⁻¹ *
        ∑ j ∈ Finset.range D1, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ν (k + 1) (div2PowP p (k + 1) j x)) =
      (1 - q) * (1 - q ^ D1)⁻¹ *
        ∑ x ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u),
          ∑ j ∈ Finset.range D1, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ν (k + 1) (div2PowP p (k + 1) j x) by
    rw [hqb_r D1, Finset.mul_sum]]
  rw [hswap, hD1_eq, hsplit, geom_range_sum_inv (by linarith : q ^ Dk ≠ 1) p, ← pow_mul, mul_comm Dk p]
  have hrew_sum : ∑ x ∈ Finset.range Dk, (2 : ℝ) ^ (-((x : ℕ) : ℝ) * α) * ν k (div2PowP p k x u) =
      ∑ x ∈ Finset.range Dk, q ^ x * ν k (div2PowP p k x u) :=
    Finset.sum_congr rfl fun x _ => by rw [hqb_r x]
  rw [hrew_sum, hqDk_r]
  have hne1 : 1 - q ^ Dk ≠ 0 := by linarith
  have hne2 : 1 - q ^ (p * Dk) ≠ 0 := by rw [← hD1_eq]; linarith
  field_simp [hne1, hne2]; dsimp [q]; ring

lemma profiniteNuToSigma_sub_div2 {p k : ℕ} {α : ℝ} {ν : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (_hk : 1 ≤ k)
    {u : ℕ} (hu : u ∈ coprimeModP p k) :
    profiniteNuToSigma p α ν k u -
        (2 : ℝ) ^ (-α) * profiniteNuToSigma p α ν k (div2ModP p k u) =
      (1 - (2 : ℝ) ^ (-α)) * ν k u := by
  set D := Nat.totient (p ^ k)
  have hD_pos : 1 ≤ D := Nat.totient_pos.mpr (pow_pos hp.pos k)
  set q : ℝ := (2 : ℝ) ^ (-α)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqD_lt1 : q ^ D < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (by omega)
  have hq_r : ∀ j : ℕ, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) = q ^ j := fun j => by
    dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) j, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have htel : (∑ j ∈ Finset.range D, q ^ j * ν k (div2PowP p k j u)) -
      q * ∑ j ∈ Finset.range D, q ^ j * ν k (div2PowP p k j (div2ModP p k u)) =
      (1 - q ^ D) * ν k u := by
    have hshift : q * ∑ j ∈ Finset.range D, q ^ j * ν k (div2PowP p k j (div2ModP p k u)) =
        ∑ j ∈ Finset.range D, q ^ (j + 1) * ν k (div2PowP p k (j + 1) u) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← div2PowP_one, div2PowP_add, pow_succ']; ring
    rw [hshift]
    have h1 := Finset.sum_range_succ' (fun j => q ^ j * ν k (div2PowP p k j u)) (D - 1)
    have h2 := Finset.sum_range_succ (fun j => q ^ (j + 1) * ν k (div2PowP p k (j + 1) u)) (D - 1)
    rw [show D - 1 + 1 = D by omega] at h1 h2
    rw [h1, h2, div2PowP_zero hp hu, div2PowP_totient hp hp_odd hu]
    simp only [pow_zero, one_mul]; ring
  unfold profiniteNuToSigma; dsimp only
  simp_rw [hq_r]
  rw [show (1 - q) * (1 - q ^ D)⁻¹ * (∑ j ∈ Finset.range D, q ^ j * ν k (div2PowP p k j u)) -
        q * ((1 - q) * (1 - q ^ D)⁻¹ * ∑ j ∈ Finset.range D, q ^ j * ν k (div2PowP p k j (div2ModP p k u))) =
      (1 - q) * (1 - q ^ D)⁻¹ * ((∑ j ∈ Finset.range D, q ^ j * ν k (div2PowP p k j u)) -
        q * ∑ j ∈ Finset.range D, q ^ j * ν k (div2PowP p k j (div2ModP p k u))) by ring, htel]
  field_simp [(by linarith : 1 - q ^ D ≠ 0)]

lemma oddChildModP_mem_loc {p k u : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) :
    oddChildModP p c k u ∈ coprimeModP p k := by
  have hposZ : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have hcast := oddChildModP_cast_eq c hp u (k := k)
  have hnn := Int.emod_nonneg (((p : ℤ) * (u : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) hposZ.ne'
  have hlt := Int.emod_lt_of_pos (((p : ℤ) * (u : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) hposZ
  have hltN : oddChildModP p c k u < p ^ k := by
    exact_mod_cast (by rw [hcast]; exact hlt : (oddChildModP p c k u : ℤ) < ((p ^ k : ℕ) : ℤ))
  refine coprimeModP_mem_iff.mpr ⟨hltN, fun hz => ?_⟩
  have hpd : (p : ℤ) ∣ (oddChildModP p c k u : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hz
  have h2m : (2 : ℤ) * (((p ^ k + 1) / 2 : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k)
  have hmod : (2 : ℤ) * (oddChildModP p c k u : ℤ) ≡ c [ZMOD (p : ℤ)] := by
    have h1 : (oddChildModP p c k u : ℤ) ≡ ((p : ℤ) * (u : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)
        [ZMOD ((p ^ k : ℕ) : ℤ)] := by rw [hcast]; exact Int.mod_modEq _ _
    have h2 := (h1.of_dvd (by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0) : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ))).mul_left 2
    rw [show (2 : ℤ) * (((p : ℤ) * (u : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) =
        ((p : ℤ) * (u : ℤ) + c) * ((p ^ k : ℕ) : ℤ) + (p : ℤ) * (u : ℤ) + c by
      linear_combination ((p : ℤ) * (u : ℤ) + c) * h2m] at h2
    refine h2.trans (Int.modEq_iff_dvd.mpr ?_)
    rcases (show (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)) with ⟨q, hq⟩
    exact ⟨-(u : ℤ) - ((p : ℤ) * (u : ℤ) + c) * q, by rw [hq]; ring⟩
  rcases Int.modEq_iff_dvd.mp hmod with ⟨t, ht⟩
  exact hc (by rw [show c = (2 : ℤ) * (oddChildModP p c k u : ℤ) + (p : ℤ) * t by linarith]
               exact dvd_add (dvd_mul_of_dvd_right hpd 2) (dvd_mul_right _ _))

lemma profiniteNuToSigma_oddChild_eq {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ} {ν : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k)
    {u : ℕ} (hu : u ∈ coprimeModP p k) :
    ((p : ℝ) / 2) ^ α * profiniteNuToSigma p α ν (k + 1) (oddChildModP p c (k + 1) u) =
      (1 - (2 : ℝ) ^ (-α)) * ∑ r ∈ coprimeModP p (k + 1), ν (k + 1) r * klMatrixCoeff p c (k + 1) α r u := by
  set D := Nat.totient (p ^ (k + 1))
  have hc_mem := oddChildModP_mem_loc (k := k + 1) (u := u) hp hp_odd hc (by omega)
  have hsum_eq : ∑ r ∈ coprimeModP p (k + 1), ν (k + 1) r *
        ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          (if oddChildModP p c (k + 1) u = mul2PowP p (k + 1) j r then 1 else 0) =
      ((p : ℝ) / 2) ^ α * ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) *
        ν (k + 1) (div2PowP p (k + 1) j (oddChildModP p c (k + 1) u)) := by
    calc _ = ∑ j ∈ Finset.range D, ∑ r ∈ coprimeModP p (k + 1),
              ν (k + 1) r * ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
                (if oddChildModP p c (k + 1) u = mul2PowP p (k + 1) j r then 1 else 0)) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = ∑ j ∈ Finset.range D, ((p : ℝ) / 2) ^ α * ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) *
              ν (k + 1) (div2PowP p (k + 1) j (oddChildModP p c (k + 1) u))) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              set target := div2PowP p (k + 1) j (oddChildModP p c (k + 1) u)
              have ht : target ∈ coprimeModP p (k + 1) := div2PowP_mem hp hp_odd (by omega) hc_mem
              rw [Finset.sum_eq_single target]
              · have hcond : oddChildModP p c (k + 1) u = mul2PowP p (k + 1) j target :=
                  (oddChildModP_eq_mul2PowP_iff hp hp_odd (by omega) ht (by simpa using hu)).mpr rfl
                simp [hcond]; ring
              · intro r hr hne
                split_ifs with hcond
                · exact absurd ((oddChildModP_eq_mul2PowP_iff hp hp_odd (by omega) hr (by simpa using hu)).mp hcond).symm hne
                · ring
              · intro hnot; exact absurd ht hnot
      _ = _ := by rw [Finset.mul_sum]
  unfold profiniteNuToSigma klMatrixCoeff; dsimp only
  have hrw : ∀ r, ν (k + 1) r * ((1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ *
      ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
        (if oddChildModP p c (k + 1) u = mul2PowP p (k + 1) j r then 1 else 0)) =
      (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ * (ν (k + 1) r *
      ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
        (if oddChildModP p c (k + 1) u = mul2PowP p (k + 1) j r then 1 else 0)) := fun r => by ring
  have hsum_rw := Finset.sum_congr rfl fun r (_ : r ∈ coprimeModP p (k + 1)) => hrw r
  rw [hsum_rw, ← Finset.mul_sum, hsum_eq]; ring

/-- **Exact Bijection `ν ↔ σ` (`0` Axioms):**
`IsProjectiveProbSystem p ν ∧ IsSubEigenSystem p c α μ ν` is equivalent to the two-term
forward-Collatz transfer inequality `IsProjectiveProbSystem p σ ∧ IsTwoMapCollatzSubMeasure p c α μ σ`. -/
theorem profinite_subeigen_iff_two_map_collatz_transfer {p : ℕ} {c : ℤ} {α μ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) (hμ : 0 < μ) :
    (∃ ν : ℕ → ℕ → ℝ, IsProjectiveProbSystem p ν ∧ IsSubEigenSystem p c α μ ν) ↔
      (∃ σ : ℕ → ℕ → ℝ, IsProjectiveProbSystem p σ ∧ IsTwoMapCollatzSubMeasure p c α μ σ) := by
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)]
  constructor
  · rintro ⟨ν, hproj, hsub⟩
    refine ⟨profiniteNuToSigma p α ν, ?_, ?_⟩
    · refine ⟨fun k hk u hu => ?_, fun k hk => ?_, fun k hk u hu =>
        profiniteNuToSigma_proj hp hp_odd hα hproj hk hu⟩
      · unfold profiniteNuToSigma; dsimp only
        have hD : 1 ≤ Nat.totient (p ^ k) := Nat.totient_pos.mpr (pow_pos hp.pos k)
        have hD_pos : 0 < 1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * α) := by
          have hDp : (0 : ℝ) < (Nat.totient (p ^ k) : ℝ) := by exact_mod_cast hD
          linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
            (by nlinarith : -((Nat.totient (p ^ k) : ℕ) : ℝ) * α < 0)]
        exact mul_nonneg (mul_nonneg h1q_pos.le (inv_nonneg.mpr hD_pos.le))
          (Finset.sum_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (hproj.nonneg k hk _ (div2PowP_mem hp hp_odd hk hu)))
      · set D := Nat.totient (p ^ k)
        set q : ℝ := (2 : ℝ) ^ (-α)
        have hD : 1 ≤ D := Nat.totient_pos.mpr (pow_pos hp.pos k)
        have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
        have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
        have hqD_lt1 : q ^ D < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (by omega)
        have hq_r : ∀ j : ℕ, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) = q ^ j := fun j => by
          dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) j, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        unfold profiniteNuToSigma; dsimp only
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hs : ∑ j ∈ Finset.range D, ∑ u ∈ coprimeModP p k,
              (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ν k (div2PowP p k j u) =
            ∑ j ∈ Finset.range D, q ^ j := Finset.sum_congr rfl fun j _ => by
          rw [hq_r j, ← Finset.mul_sum, sum_div2PowP_eq hp hp_odd hk, hproj.sum_one k hk, mul_one]
        rw [hs, hq_r D, geom_range_sum_inv hq_lt1.ne D]
        have h1q : (1 - (2 : ℝ) ^ (-α)) = 1 - q := rfl
        rw [h1q]; field_simp [(by linarith : 1 - q ≠ 0), (by linarith : 1 - q ^ D ≠ 0)]
    · intro k hk u hu
      have h1 := profiniteNuToSigma_sub_div2 (ν := ν) hp hp_odd hα hk hu
      have h2 := profiniteNuToSigma_oddChild_eq (c := c) (α := α) (ν := ν) hp hp_odd hc hk hu
      have hs := mul_le_mul_of_nonneg_left (hsub k hk u hu) h1q_pos.le
      have hstep : ((p : ℝ) / 2) ^ α * profiniteNuToSigma p α ν (k + 1) (oddChildModP p c (k + 1) u) ≤
          μ * (profiniteNuToSigma p α ν k u - (2 : ℝ) ^ (-α) * profiniteNuToSigma p α ν k (div2ModP p k u)) := by
        rw [h1, h2]; linarith [show μ * ((1 - (2 : ℝ) ^ (-α)) * ν k u) = (1 - (2 : ℝ) ^ (-α)) * (μ * ν k u) by ring]
      have hdiv := div_le_div_of_nonneg_right hstep hμ.le
      rw [mul_div_cancel_left₀ _ hμ.ne'] at hdiv
      linarith [show ((p : ℝ) / 2) ^ α * profiniteNuToSigma p α ν (k + 1) (oddChildModP p c (k + 1) u) / μ =
        ((p : ℝ) / 2) ^ α / μ * profiniteNuToSigma p α ν (k + 1) (oddChildModP p c (k + 1) u) by ring]
  · rintro ⟨σ, hproj, hsub⟩
    set ν := profiniteSigmaToNu p α σ
    have hrec : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k, profiniteNuToSigma p α ν k u = σ k u := by
      intro k hk u hu
      set D := Nat.totient (p ^ k)
      set q : ℝ := (2 : ℝ) ^ (-α)
      have hD : 1 ≤ D := Nat.totient_pos.mpr (pow_pos hp.pos k)
      have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
      have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hqD_lt1 : q ^ D < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (by omega)
      have hq_r : ∀ j : ℕ, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) = q ^ j := fun j => by
        dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) j, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      have htel : ∑ j ∈ Finset.range D, q ^ j *
            (σ k (div2PowP p k j u) - q * σ k (div2PowP p k (j + 1) u)) =
          (1 - q ^ D) * σ k u := by
        have hstep : ∀ M : ℕ, ∑ j ∈ Finset.range M,
            (q ^ j * σ k (div2PowP p k j u) - q ^ (j + 1) * σ k (div2PowP p k (j + 1) u)) =
            q ^ 0 * σ k (div2PowP p k 0 u) - q ^ M * σ k (div2PowP p k M u) := fun M => by
          induction M with
          | zero => simp
          | succ M ih => rw [Finset.sum_range_succ, ih]; ring
        have heq := hstep D
        rw [pow_zero, one_mul, div2PowP_zero hp hu, div2PowP_totient hp hp_odd hu] at heq
        calc _ = ∑ j ∈ Finset.range D,
                  (q ^ j * σ k (div2PowP p k j u) - q ^ (j + 1) * σ k (div2PowP p k (j + 1) u)) :=
                Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
          _ = σ k u - q ^ D * σ k u := heq
          _ = (1 - q ^ D) * σ k u := by ring
      unfold profiniteNuToSigma; dsimp only
      simp_rw [hq_r]
      have hsum_rew : ∑ j ∈ Finset.range D, q ^ j * ν k (div2PowP p k j u) =
          (1 - q)⁻¹ * ∑ j ∈ Finset.range D,
            q ^ j * (σ k (div2PowP p k j u) - q * σ k (div2PowP p k (j + 1) u)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [ν, profiniteSigmaToNu]
        rw [← div2PowP_one, div2PowP_add, show 1 + j = j + 1 by omega]
        change q ^ j * ((σ k (div2PowP p k j u) - q * σ k (div2PowP p k (j + 1) u)) / (1 - q)) = _
        field_simp [h1q_pos.ne']
      rw [hsum_rew, htel]
      change (1 - q) * (1 - q ^ D)⁻¹ * ((1 - q)⁻¹ * ((1 - q ^ D) * σ k u)) = σ k u
      field_simp [h1q_pos.ne', (by linarith : 1 - q ^ D ≠ 0)]
    refine ⟨ν, ?_, ?_⟩
    · refine ⟨fun k hk u hu => ?_, fun k hk => ?_, fun k hk u hu => ?_⟩
      · have hs := hsub k hk u hu
        have hc_nn : 0 ≤ ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) :=
          mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) hμ.le)
            (hproj.nonneg (k + 1) (by omega) _ (oddChildModP_mem_loc hp hp_odd hc (by omega)))
        exact div_nonneg (by linarith) h1q_pos.le
      · dsimp only [ν, profiniteSigmaToNu]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
            show ∑ u ∈ coprimeModP p k, σ k (div2ModP p k u) = ∑ u ∈ coprimeModP p k, σ k u by
              simpa [div2PowP_one] using sum_div2PowP_eq (j := 1) (f := σ k) hp hp_odd hk,
            hproj.sum_one k hk]
        field_simp [h1q_pos.ne']
      · dsimp only [ν, profiniteSigmaToNu]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hproj.proj k hk u hu]
        have hbij : ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u),
              σ (k + 1) (div2ModP p (k + 1) r) =
            ∑ s ∈ (coprimeModP p (k + 1)).filter (fun s => s % p ^ k = div2ModP p k u),
              σ (k + 1) s :=
          Finset.sum_nbij (div2ModP p (k + 1))
            (fun r hr => by
              rw [Finset.mem_filter] at hr ⊢
              refine ⟨by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd (by omega) hr.1, ?_⟩
              rw [← div2PowP_one, div2PowP_mod_pow hp hp_odd (by omega : k ≤ k + 1), hr.2, div2PowP_one])
            (fun _ hr₁ _ hr₂ heq => by
              have h := congrArg (mul2PowP p (k + 1) 1) heq
              rw [← div2PowP_one, ← div2PowP_one,
                  mul2PowP_div2PowP hp hp_odd (Finset.mem_filter.mp hr₁).1,
                  mul2PowP_div2PowP hp hp_odd (Finset.mem_filter.mp hr₂).1] at h
              exact h)
            (fun s hs => by
              have hs' := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
              refine ⟨mul2PowP p (k + 1) 1 s,
                Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mul2PowP_mem hp hp_odd (by omega) hs'.1, ?_⟩),
                by rw [← div2PowP_one]; exact div2PowP_mul2PowP (j := 1) hp hp_odd hs'.1⟩
              have hmod : mul2PowP p (k + 1) 1 s % p ^ k = mul2PowP p k 1 (s % p ^ k) := by
                unfold mul2PowP; rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : k ≤ k + 1))]
                exact (Nat.ModEq.refl (2 ^ 1)).mul (Nat.mod_modEq s (p ^ k)).symm
              rw [hmod, hs'.2, ← div2PowP_one]; exact mul2PowP_div2PowP (j := 1) hp hp_odd hu)
            (fun _ _ => rfl)
        rw [hbij, hproj.proj k hk _ (by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd hk hu)]
    · intro k hk u hu
      have h1 := profiniteNuToSigma_sub_div2 (ν := ν) hp hp_odd hα hk hu
      have h2 := profiniteNuToSigma_oddChild_eq (c := c) (α := α) (ν := ν) hp hp_odd hc hk hu
      rw [hrec k hk u hu, hrec k hk _ (by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd hk hu)] at h1
      rw [hrec (k + 1) (by omega) _ (oddChildModP_mem_loc hp hp_odd hc (by omega))] at h2
      have hmul := mul_le_mul_of_nonneg_left (hsub k hk u hu) hμ.le
      have hring : ((p : ℝ) / 2) ^ α * σ (k + 1) (oddChildModP p c (k + 1) u) ≤
          μ * (σ k u - (2 : ℝ) ^ (-α) * σ k (div2ModP p k u)) := by
        have := congrArg (fun x => μ * x) (show ((p : ℝ) / 2) ^ α / μ *
          σ (k + 1) (oddChildModP p c (k + 1) u) = ((p : ℝ) / 2) ^ α *
          σ (k + 1) (oddChildModP p c (k + 1) u) / μ by ring)
        nlinarith [mul_div_cancel₀ (((p : ℝ) / 2) ^ α * σ (k + 1) (oddChildModP p c (k + 1) u)) hμ.ne']
      nlinarith

/-! ## 4. Adjoint Moment Inequality, Word Expansion, & `× 2`-Cocycle -/

lemma twoMapCollatzSubMeasure_mul2_cocycle {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) (hμ : 0 < μ)
    (hproj : IsProjectiveProbSystem p σ) (hsub : IsTwoMapCollatzSubMeasure p c α μ σ)
    (hk : 1 ≤ k) {u : ℕ} (hu : u ∈ coprimeModP p k) :
    ∀ j : ℕ, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * σ k u ≤ σ k (mul2PowP p k j u)
  | 0 => by
      simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, one_mul, mul2PowP, pow_zero,
        Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1]
      exact le_rfl
  | j + 1 => by
      have ih := twoMapCollatzSubMeasure_mul2_cocycle hp hp_odd hc hα hμ hproj hsub hk hu j
      have hmj : mul2PowP p k j u ∈ coprimeModP p k := mul2PowP_mem hp hp_odd hk hu
      have hmj1 : mul2PowP p k (j + 1) u ∈ coprimeModP p k := mul2PowP_mem hp hp_odd hk hu
      have hdiv : div2ModP p k (mul2PowP p k (j + 1) u) = mul2PowP p k j u := by
        rw [← div2PowP_one]
        have heq : mul2PowP p k (j + 1) u = mul2PowP p k 1 (mul2PowP p k j u) := by
          unfold mul2PowP
          have h : (2 ^ 1 * ((2 ^ j * u) % p ^ k)) % p ^ k = (2 ^ 1 * (2 ^ j * u)) % p ^ k :=
            (Nat.ModEq.refl (2 ^ 1)).mul (Nat.mod_modEq (2 ^ j * u) (p ^ k))
          rw [h, ← mul_assoc, ← pow_add, Nat.add_comm 1 j]
        rw [heq, div2PowP_mul2PowP hp hp_odd hmj]
      have hs := hsub k hk _ hmj1
      rw [hdiv] at hs
      have hc_nn : 0 ≤ ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) (mul2PowP p k (j + 1) u)) :=
        mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) hμ.le)
          (hproj.nonneg (k + 1) (by omega) _ (oddChildModP_mem_loc hp hp_odd hc (by omega)))
      have h1 : (2 : ℝ) ^ (-α) * σ k (mul2PowP p k j u) ≤ σ k (mul2PowP p k (j + 1) u) := by linarith
      calc (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * α) * σ k u
          = (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * σ k u) := by
              rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; push_cast; ring
        _ ≤ (2 : ℝ) ^ (-α) * σ k (mul2PowP p k j u) :=
              mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg (by norm_num) _)
        _ ≤ σ k (mul2PowP p k (j + 1) u) := h1

lemma twoMapCollatzStep_adjoint_le {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (_hα : 0 < α) (_hμ : 0 < μ)
    (hproj : IsProjectiveProbSystem p σ) (hsub : IsTwoMapCollatzSubMeasure p c α μ σ)
    (hk : 1 ≤ k) (hf : ∀ u ∈ coprimeModP p k, 0 ≤ f u) :
    ∑ r ∈ coprimeModP p (k + 1), σ (k + 1) r * twoMapCollatzStep p c α μ (k + 1) f r ≤
      ∑ u ∈ coprimeModP p k, σ k u * f u := by
  have h1 : ∑ r ∈ coprimeModP p (k + 1), σ (k + 1) r * f (mul2ModP p (k + 1) r % p ^ k) =
      ∑ u ∈ coprimeModP p k, σ k (div2ModP p k u) * f u := by
    rw [sum_filter_mod_eq (m := k + 1) (k := k) hp hk (by omega)]
    have hstep : ∀ v ∈ coprimeModP p k,
        ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = v),
          σ (k + 1) r * f (mul2ModP p (k + 1) r % p ^ k) =
        σ k v * f (mul2PowP p k 1 v) := fun v hv => by
      have hcongr : ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = v),
            σ (k + 1) r * f (mul2ModP p (k + 1) r % p ^ k) =
          (∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = v), σ (k + 1) r) *
            f (mul2PowP p k 1 v) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r hr => ?_
        congr 2; unfold mul2ModP mul2PowP
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : k ≤ k + 1)), pow_one]
        have h := (Nat.ModEq.refl 2).mul (Nat.mod_modEq r (p ^ k))
        have h' : (2 * r) % p ^ k = (2 * (r % p ^ k)) % p ^ k := h.symm
        rw [← (Finset.mem_filter.mp hr).2]; exact h'
      rw [hcongr, hproj.proj k hk v hv]
    rw [Finset.sum_congr rfl hstep]
    exact Finset.sum_nbij (mul2PowP p k 1)
      (fun _ hv => mul2PowP_mem hp hp_odd hk hv)
      (fun _ hv₁ _ hv₂ heq => by
        have := congrArg (div2PowP p k 1) heq
        rwa [div2PowP_mul2PowP hp hp_odd hv₁, div2PowP_mul2PowP hp hp_odd hv₂] at this)
      (fun u hu => ⟨div2ModP p k u, by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd hk hu,
        by simpa [div2PowP_one] using mul2PowP_div2PowP (j := 1) hp hp_odd hu⟩)
      (fun v hv => by rw [← div2PowP_one, div2PowP_mul2PowP hp hp_odd hv])
  have h2 : ∑ r ∈ coprimeModP p (k + 1), σ (k + 1) r * dualCP p c (k + 1) f r =
      ∑ u ∈ coprimeModP p k, σ (k + 1) (oddChildModP p c (k + 1) u) * f u := by
    unfold dualCP; simp only [show k + 1 - 1 = k by omega, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u hu => ?_
    have hc_mem := oddChildModP_mem_loc (k := k + 1) (u := u) hp hp_odd hc (by omega)
    rw [Finset.sum_eq_single (oddChildModP p c (k + 1) u)]
    · simp
    · intro r _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hc_mem hnot
  unfold twoMapCollatzStep; simp only [show k + 1 - 1 = k by omega]
  calc ∑ r ∈ coprimeModP p (k + 1), σ (k + 1) r *
          ((2 : ℝ) ^ (-α) * f (mul2ModP p (k + 1) r % p ^ k) +
            ((p : ℝ) / 2) ^ α / μ * dualCP p c (k + 1) f r)
      = (2 : ℝ) ^ (-α) * ∑ r ∈ coprimeModP p (k + 1), σ (k + 1) r * f (mul2ModP p (k + 1) r % p ^ k) +
          ((p : ℝ) / 2) ^ α / μ * ∑ r ∈ coprimeModP p (k + 1), σ (k + 1) r * dualCP p c (k + 1) f r := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ u ∈ coprimeModP p k, (((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
          (2 : ℝ) ^ (-α) * σ k (div2ModP p k u)) * f u := by
        rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ ∑ u ∈ coprimeModP p k, σ k u * f u :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (hsub k hk u hu) (hf u hu)

lemma twoMapCollatzIter_nonneg {p : ℕ} {c : ℤ} {α μ : ℝ} {k₀ : ℕ} {f : ℕ → ℝ}
    (hp : p.Prime) (hμ : 0 < μ) (hf : ∀ r, 0 ≤ f r) :
    ∀ n r : ℕ, 0 ≤ twoMapCollatzIter p c α μ k₀ f n r
  | 0, r => hf r
  | n + 1, r => by
      unfold twoMapCollatzIter twoMapCollatzStep dualCP
      have ih := twoMapCollatzIter_nonneg (p := p) (c := c) (α := α) (k₀ := k₀) hp hμ hf n
      refine add_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (ih _))
        (mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) hμ.le)
          (Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ih _; exact le_rfl]))

lemma twoMapCollatzIter_moment_le {p : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) (hμ : 0 < μ)
    (hproj : IsProjectiveProbSystem p σ) (hsub : IsTwoMapCollatzSubMeasure p c α μ σ) :
    ∀ n : ℕ, ∑ r ∈ coprimeModP p (1 + n), σ (1 + n) r * twoMapCollatzIter p c α μ 1 (fun _ => 1) n r ≤ 1
  | 0 => by simp [twoMapCollatzIter, hproj.sum_one 1 le_rfl]
  | n + 1 =>
      (twoMapCollatzStep_adjoint_le hp hp_odd hc hα hμ hproj hsub (by omega : 1 ≤ 1 + n)
        (fun u _ => twoMapCollatzIter_nonneg hp hμ (fun _ => zero_le_one) n u)).trans
        (twoMapCollatzIter_moment_le hp hp_odd hc hα hμ hproj hsub n)

end

end CollatzAnalytic.KrasikovTwoMapCollatzTransferBase

/- APAF Bioinformatics | KrasikovTwoMapCollatzTransferBase.lean | Approved | 2026-12-24 -/