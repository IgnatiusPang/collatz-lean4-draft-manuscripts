/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.FixedTotalShellCoarseFibreBase
import Mathlib.Tactic

/-!
# Fixed-Total Shell Bilinear Selected-Block Convolution Base (`SB #766`, File 1)

Unconditional formalisation (no additional axioms beyond Mathlib's standard axioms, zero `sorry`,
zero `native_decide`, zero `maxHeartbeats` overrides) of exact head-tail bilinear convolution on
fixed-total Syracuse shells `U_{p, c, n, s}` for every odd prime `p`, every integer `c` with
`p ∤ c`, and every `1 ≤ k < m ≤ n ≤ s`:

1. **Truncated head residue and slice multiplicity (`headTruncWordResNat`,
   `headSliceMultiplicity`):** exact odd-`c` twist congruence and exact head-tail append
   congruence (`shellWordResNat_append_mod_eq`) matching `shellWordResNat` modulo `p ^ m`.
2. **Punctured coarse-fibre bijection (`puncturedCoarseFibreUnits`,
   `card_puncturedCoarseFibreUnits`, `puncturedCoarseFibre_shift_bij`):** exact cardinality
   `phiPPow p (m - k)` and affine-shift bijection from `unitModPPow p (m - k)` onto
   `puncturedCoarseFibreUnits p k m r` for all `1 ≤ k < m` and `r ∈ unitModPPow p m`.
3. **Exact head-tail Vandermonde bilinear convolution (`hypergeomShellWeight`,
   `shellModProjProbP_eq_head_tail_bilinear`):** expresses `shellModProjProbP p c n m s r` as a
   convex mixture over `sA ∈ Finset.Icc k (s - (n - k))` coupling `headSliceMultiplicity` with the
   tail `shellModProjProbP p c (n - k) (m - k) (s - sA)`.
4. **Universal Artin-primitive `k = 2` exact bijection (`headTruncWordResNat_k2_universal_bijection`,
   `headSliceMultiplicity_k2_eq_one`):** for every Artin-primitive odd prime `p`, every `p ∤ c`,
   and every `m ≥ 2`, `headTruncWordResNat p c m` bijects `posComps 2 (phiPPow p m + 1)` onto
   `unitModPPow p m`.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

open Finset
open scoped BigOperators

/-! ## Section 1: Truncated Head Residue, Twist, and Head-Tail Append Congruence -/

/-- Truncated Syracuse word residue modulo `p ^ m` evaluated with fixed modulus `p ^ m`. -/
def headTruncWordResNat (p : ℕ) (c : ℤ) (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => shellAffineStepNat p c m a (headTruncWordResNat p c m as)

/-- Exact integer multiplicity of head words in `posComps k sA` landing at `z` modulo `p ^ m`. -/
def headSliceMultiplicity (p : ℕ) (c : ℤ) (k m sA z : ℕ) : ℕ :=
  ((posComps k sA).filter (fun u => headTruncWordResNat p c m u = z)).card

/-- Punctured coarse fibre in `unitModPPow p m`: agrees with `r` mod `p ^ k`, differs mod `p ^ (k + 1)`. -/
def puncturedCoarseFibreUnits (p k m r : ℕ) : Finset ℕ :=
  (coarseFibreUnits p k m (r % p ^ k)).filter (fun z => z % p ^ (k + 1) ≠ r % p ^ (k + 1))

/-- Vandermonde hypergeometric head-slice weight on `posComps n s` split at head length `k`. -/
noncomputable def hypergeomShellWeight (n s k sA : ℕ) : ℝ :=
  ((Nat.choose (sA - 1) (k - 1) * Nat.choose (s - sA - 1) (n - k - 1) : ℕ) : ℝ) /
    (Nat.choose (s - 1) (n - 1) : ℝ)

lemma inv2ModPPow_ndvd_p {p m : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 1 ≤ m) :
    ¬ (p ∣ inv2ModPPow p m) := fun hd => by
  have hd_lhs : p ∣ 2 * inv2ModPPow p m := dvd_mul_of_dvd_right hd 2
  rw [two_mul_inv2ModPPow hp_odd m] at hd_lhs
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p (by omega : m ≠ 0))).mp hd_lhs)
lemma inv2ModPPow_isCoprime {p m e : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 1 ≤ m) (s : ℕ) :
    IsCoprime ((inv2ModPPow p m : ℤ) ^ s) ((p : ℤ) ^ e) :=
  Int.isCoprime_iff_nat_coprime.mpr ((univP_cop_pow hp (inv2ModPPow_ndvd_p hp hp_odd hm)).pow_left s)
lemma two_pow_isCoprime_p_pow {p e : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (a : ℕ) :
    IsCoprime ((2 : ℤ) ^ a) ((p : ℤ) ^ e) :=
  Int.isCoprime_iff_nat_coprime.mpr ((univP_cop_pow hp (univP_ndvd_two hp hp_odd)).pow_left a)
lemma headTruncWordResNat_lt {p : ℕ} (hp : p.Prime) (c : ℤ) (m : ℕ) {u : List ℕ} (hu : u ≠ []) :
    headTruncWordResNat p c m u < p ^ m := by
  cases u with | nil => exact absurd rfl hu | cons a _ => exact shellAffineStepNat_lt hp c m a _
lemma headTruncWordResNat_mem_unitModPPow {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {m : ℕ} (hm : 1 ≤ m) {u : List ℕ} (hu : u ≠ []) :
    headTruncWordResNat p c m u ∈ unitModPPow p m := by
  cases u with | nil => exact absurd rfl hu | cons a _ => exact shellAffineStepNat_mem_unitModPPow hp hp_odd hc hm a _

lemma shellAffineStepNat_modEq_of_le {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (c : ℤ) {m n : ℕ} (hmn : m ≤ n) (a z : ℕ) :
    (shellAffineStepNat p c n a z : ℤ) ≡
      ((p : ℤ) * (z : ℤ) + c) * (inv2ModPPow p m : ℤ) ^ a [ZMOD (p ^ m : ℤ)] := by
  have h1 := (two_pow_mul_shellAffineStepNat_modEq hp hp_odd c n a z).of_dvd (univP_int_pow_dvd hmn)
  have h2 := two_pow_mul_shellAffineStepNat_modEq hp hp_odd c m a z
  have hcomb : (2 : ℤ) ^ a * (shellAffineStepNat p c n a z : ℤ) ≡
      (2 : ℤ) ^ a * (((p : ℤ) * (z : ℤ) + c) * (inv2ModPPow p m : ℤ) ^ a) [ZMOD (p ^ m : ℤ)] :=
    (h1.trans h2.symm).trans (by
      unfold shellAffineStepNat; exact (univP_emod_toNat_modEq hp m _).mul_left _)
  exact int_modEq_cancel_left_of_coprime (two_pow_isCoprime_p_pow hp hp_odd a) hcomb

/-- Exact odd-`c` twist congruence for `headTruncWordResNat`. -/
theorem headTruncWordResNat_c_twist_modEq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (c : ℤ) (m : ℕ) (u : List ℕ) :
    (headTruncWordResNat p c m u : ℤ) ≡ c * (headTruncWordResNat p 1 m u : ℤ) [ZMOD (p ^ m : ℤ)] := by
  induction u with
  | nil => simp [headTruncWordResNat]
  | cons a as ih =>
    simp only [headTruncWordResNat]
    have hlhs := two_pow_mul_shellAffineStepNat_modEq hp hp_odd c m a (headTruncWordResNat p c m as)
    have hrhs := (two_pow_mul_shellAffineStepNat_modEq hp hp_odd 1 m a
      (headTruncWordResNat p 1 m as)).mul_left c
    have hcomb : (2 : ℤ) ^ a * (shellAffineStepNat p c m a (headTruncWordResNat p c m as) : ℤ) ≡
        (2 : ℤ) ^ a * (c * (shellAffineStepNat p 1 m a (headTruncWordResNat p 1 m as) : ℤ))
        [ZMOD (p ^ m : ℤ)] :=
      calc _ ≡ (p : ℤ) * (headTruncWordResNat p c m as : ℤ) + c [ZMOD (p ^ m : ℤ)] := hlhs
        _ ≡ (p : ℤ) * (c * (headTruncWordResNat p 1 m as : ℤ)) + c [ZMOD (p ^ m : ℤ)] :=
              (ih.mul_left (p : ℤ)).add_right c
        _ = c * ((p : ℤ) * (headTruncWordResNat p 1 m as : ℤ) + 1) := by ring
        _ ≡ c * ((2 : ℤ) ^ a * (shellAffineStepNat p 1 m a (headTruncWordResNat p 1 m as) : ℤ))
              [ZMOD (p ^ m : ℤ)] := hrhs.symm
        _ = _ := by ring
    exact int_modEq_cancel_left_of_coprime (two_pow_isCoprime_p_pow hp hp_odd a) hcomb

/-- Exact odd-`c` twist invariance of `headSliceMultiplicity`. -/
theorem headSliceMultiplicity_c_twist_conjugacy {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {k m sA z : ℕ} (hk : 1 ≤ k)
    (hz : z ∈ unitModPPow p m) :
    headSliceMultiplicity p c k m sA ((c * (z : ℤ)).emod (p ^ m : ℤ)).toNat =
      headSliceMultiplicity p 1 k m sA z := by
  have hcop : IsCoprime c ((p : ℤ) ^ m) :=
    ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr
      (by simpa using hc)).symm.pow_right
  have hz_lt : z < p ^ m := ((univP_mem_unitModPPow_iff hp).mp hz).1
  have hcz_lt : ((c * (z : ℤ)).emod (p ^ m : ℤ)).toNat < p ^ m := emod_toNat_lt_pow hp m _
  unfold headSliceMultiplicity; congr 1; ext u; simp only [Finset.mem_filter]
  refine and_congr_right fun hu => ?_
  have hne : u ≠ [] := fun h => by
    obtain ⟨hlen, _, _⟩ := (mem_posComps_iff k sA u).mp hu; rw [h] at hlen; simp at hlen; omega
  have htw := headTruncWordResNat_c_twist_modEq hp hp_odd c m u
  have hlt_c := headTruncWordResNat_lt hp c m hne
  have hlt_1 := headTruncWordResNat_lt hp 1 m hne
  constructor
  · intro heq
    have h1 : (headTruncWordResNat p c m u : ℤ) ≡ c * (z : ℤ) [ZMOD (p ^ m : ℤ)] := by
      rw [heq]; exact univP_emod_toNat_modEq hp m (c * (z : ℤ))
    have hnat := Int.natCast_modEq_iff.mp (int_modEq_cancel_left_of_coprime hcop (htw.symm.trans h1))
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt_1, Nat.mod_eq_of_lt hz_lt] using hnat
  · intro heq
    have h1 := (htw.trans (by rw [heq])).trans (univP_emod_toNat_modEq hp m (c * (z : ℤ))).symm
    have hnat := Int.natCast_modEq_iff.mp h1
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt_c, Nat.mod_eq_of_lt hcz_lt] using hnat

private lemma shellWordResNat_append_modEq_gen {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (c : ℤ) (m : ℕ) (u w' : List ℕ) :
    ∀ d : ℕ, d ≤ m → d ≤ u.length + w'.length →
      (shellWordResNat p c (u ++ w') : ℤ) ≡
        (headTruncWordResNat p c m u : ℤ) +
          (p : ℤ) ^ u.length * (inv2ModPPow p m : ℤ) ^ u.sum * (shellWordResNat p c w' : ℤ)
        [ZMOD (p ^ d : ℤ)] := by
  induction u with
  | nil => intro d _ _; simp [headTruncWordResNat]
  | cons a as ih =>
    intro d hd_m hd_len
    cases d with
    | zero => simp [Int.ModEq]
    | succ d' =>
      simp only [List.cons_append, shellWordResNat, headTruncWordResNat, List.length_cons,
        List.sum_cons]
      have hih := ih d' (by omega) (by simp only [List.length_cons] at hd_len; omega)
      have hpm_step : (p : ℤ) * (shellWordResNat p c (as ++ w') : ℤ) ≡
          (p : ℤ) * ((headTruncWordResNat p c m as : ℤ) +
            (p : ℤ) ^ as.length * (inv2ModPPow p m : ℤ) ^ as.sum * (shellWordResNat p c w' : ℤ))
          [ZMOD (p ^ (d' + 1) : ℤ)] := by
        rcases Int.modEq_iff_dvd.mp hih with ⟨q, hq⟩
        exact Int.modEq_iff_dvd.mpr ⟨q, by rw [pow_succ']; linear_combination (p : ℤ) * hq⟩
      have h1 := (shellAffineStepNat_modEq_of_le hp hp_odd c
        (by simp only [List.length_append, List.length_cons] at hd_len ⊢; omega :
          d' + 1 ≤ (as ++ w').length + 1) a (shellWordResNat p c (as ++ w'))).trans
        ((hpm_step.add_right c).mul_right ((inv2ModPPow p (d' + 1) : ℤ) ^ a))
      have hinv_eq : (inv2ModPPow p (d' + 1) : ℤ) ≡ (inv2ModPPow p m : ℤ) [ZMOD (p ^ (d' + 1) : ℤ)] := by
        have hz1 : (2 : ℤ) * (inv2ModPPow p (d' + 1) : ℤ) = (p : ℤ) ^ (d' + 1) + 1 := by exact_mod_cast two_mul_inv2ModPPow hp_odd (d' + 1)
        have hz2 : (2 : ℤ) * (inv2ModPPow p m : ℤ) = (p : ℤ) ^ m + 1 := by exact_mod_cast two_mul_inv2ModPPow hp_odd m
        refine int_modEq_cancel_left_of_coprime (a := (2 : ℤ))
          (Int.isCoprime_iff_nat_coprime.mpr (by simpa using univP_cop_pow hp (univP_ndvd_two hp hp_odd) (n := d' + 1))) ?_
        rw [hz1, hz2]; rcases univP_int_pow_dvd (p := p) hd_m with ⟨q, hq⟩; exact Int.modEq_iff_dvd.mpr ⟨q - 1, by linarith⟩
      have h2 := (shellAffineStepNat_modEq_of_le hp hp_odd c le_rfl a (headTruncWordResNat p c m as)).of_dvd (univP_int_pow_dvd hd_m)
      calc _ ≡ ((p : ℤ) * ((headTruncWordResNat p c m as : ℤ) +
                (p : ℤ) ^ as.length * (inv2ModPPow p m : ℤ) ^ as.sum *
                  (shellWordResNat p c w' : ℤ)) + c) * (inv2ModPPow p (d' + 1) : ℤ) ^ a
              [ZMOD (p ^ (d' + 1) : ℤ)] := h1
        _ ≡ ((p : ℤ) * ((headTruncWordResNat p c m as : ℤ) +
                (p : ℤ) ^ as.length * (inv2ModPPow p m : ℤ) ^ as.sum *
                  (shellWordResNat p c w' : ℤ)) + c) * (inv2ModPPow p m : ℤ) ^ a
              [ZMOD (p ^ (d' + 1) : ℤ)] := (hinv_eq.pow a).mul_left _
        _ = ((p : ℤ) * (headTruncWordResNat p c m as : ℤ) + c) * (inv2ModPPow p m : ℤ) ^ a +
              (p : ℤ) ^ (as.length + 1) * (inv2ModPPow p m : ℤ) ^ (a + as.sum) *
                (shellWordResNat p c w' : ℤ) := by rw [pow_succ, pow_add]; ring
        _ ≡ _ [ZMOD (p ^ (d' + 1) : ℤ)] := h2.symm.add_right _

/-- **Lemma R2.1(1) (Exact Head-Tail Append Congruence):** `shellWordResNat p c (u ++ w') % p ^ m`
depends on `w'` solely through `shellWordResNat p c w' % p ^ (m - k)`. -/
theorem shellWordResNat_append_mod_eq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (c : ℤ) {k m sA : ℕ} {u w' : List ℕ}
    (hkm : k ≤ m) (hmlen : m ≤ u.length + w'.length)
    (hulen : u.length = k) (husum : u.sum = sA) :
    shellWordResNat p c (u ++ w') % p ^ m =
      (((headTruncWordResNat p c m u : ℤ) +
        (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA *
          ((shellWordResNat p c w' % p ^ (m - k) : ℕ) : ℤ)).emod (p ^ m : ℤ)).toNat := by
  have hgen := shellWordResNat_append_modEq_gen hp hp_odd c m u w' m le_rfl hmlen
  rw [hulen, husum] at hgen
  have htail : (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (shellWordResNat p c w' : ℤ) ≡
      (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA *
        ((shellWordResNat p c w' % p ^ (m - k) : ℕ) : ℤ) [ZMOD (p ^ m : ℤ)] := by
    have hmod : (shellWordResNat p c w' : ℤ) ≡
        ((shellWordResNat p c w' % p ^ (m - k) : ℕ) : ℤ) [ZMOD (p ^ (m - k) : ℤ)] :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _).symm
    rcases Int.modEq_iff_dvd.mp hmod with ⟨q, hq⟩
    refine Int.modEq_iff_dvd.mpr ⟨(inv2ModPPow p m : ℤ) ^ sA * q, ?_⟩
    have hpow : (p : ℤ) ^ m = (p : ℤ) ^ k * (p : ℤ) ^ (m - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkm]
    rw [hpow]; linear_combination (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * hq
  have hnat : shellWordResNat p c (u ++ w') ≡
      (((headTruncWordResNat p c m u : ℤ) +
        (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA *
          ((shellWordResNat p c w' % p ^ (m - k) : ℕ) : ℤ)).emod (p ^ m : ℤ)).toNat [MOD p ^ m] :=
    Int.natCast_modEq_iff.mp ((hgen.trans (htail.add_left _)).trans (univP_emod_toNat_modEq hp m _).symm)
  have hlt := emod_toNat_lt_pow hp m
    ((headTruncWordResNat p c m u : ℤ) +
      (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA *
        ((shellWordResNat p c w' % p ^ (m - k) : ℕ) : ℤ))
  change shellWordResNat p c (u ++ w') % p ^ m = _ % p ^ m at hnat
  rwa [Nat.mod_eq_of_lt hlt] at hnat

/-! ## Section 2: Punctured Coarse-Fibre Cardinality and Shift Bijection (Lemma R2.2) -/

/-- Exact punctured coarse-fibre cardinality: `phiPPow p (m - k)`. -/
theorem card_puncturedCoarseFibreUnits {p k m r : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hkm : k < m) (hr : r ∈ unitModPPow p m) :
    (puncturedCoarseFibreUnits p k m r).card = phiPPow p (m - k) := by
  have hr_nd : ¬ (p ∣ r) := ((univP_mem_unitModPPow_iff hp).mp hr).2
  have hrk : r % p ^ k ∈ unitModPPow p k :=
    (univP_mem_unitModPPow_iff hp).mpr ⟨Nat.mod_lt _ (pow_pos hp.pos _), univP_ndvd_mod hk hr_nd⟩
  have hrk1 : r % p ^ (k + 1) ∈ unitModPPow p (k + 1) :=
    (univP_mem_unitModPPow_iff hp).mpr ⟨Nat.mod_lt _ (pow_pos hp.pos _), univP_ndvd_mod (by omega) hr_nd⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := coarseFibreUnits p k m (r % p ^ k))
    (p := fun z => z % p ^ (k + 1) = r % p ^ (k + 1))
  have hsub_eq : (coarseFibreUnits p k m (r % p ^ k)).filter
      (fun z => z % p ^ (k + 1) = r % p ^ (k + 1)) = coarseFibreUnits p (k + 1) m (r % p ^ (k + 1)) := by
    ext z; simp only [coarseFibreUnits, Finset.mem_filter]
    refine ⟨fun ⟨⟨hz, _⟩, hz1⟩ => ⟨hz, hz1⟩, fun ⟨hz, hz1⟩ => ⟨⟨hz, ?_⟩, hz1⟩⟩
    rw [← Nat.mod_mod_of_dvd z (Nat.pow_dvd_pow p (Nat.le_succ k)), hz1,
      Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (Nat.le_succ k))]
  rw [hsub_eq, card_coarseFibreUnits hp hk (by omega : k ≤ m) hrk,
    card_coarseFibreUnits hp (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ m) hrk1] at hpart
  have hpow : p ^ (m - k) = p * p ^ (m - k - 1) := by
    conv_lhs => rw [show m - k = (m - k - 1) + 1 by omega, pow_succ']
  have hsub_m : m - (k + 1) = m - k - 1 := by omega
  have hmul : (p - 1) * p ^ (m - k - 1) + p ^ (m - k - 1) = p * p ^ (m - k - 1) := by
    calc _ = (p - 1 + 1) * p ^ (m - k - 1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hp.pos]
  rw [hsub_m, hpow] at hpart; unfold puncturedCoarseFibreUnits phiPPow
  have hne : ((coarseFibreUnits p k m (r % p ^ k)).filter (fun z => z % p ^ (k + 1) ≠ r % p ^ (k + 1))).card =
      ((coarseFibreUnits p k m (r % p ^ k)).filter (fun z => ¬ z % p ^ (k + 1) = r % p ^ (k + 1))).card := rfl
  rw [hne]; omega

/-- **Lemma R2.2 (Punctured Coarse-Fibre Shift Bijection):**
`y ↦ (r - p ^ k * (inv2ModPPow p m) ^ sA * y) mod p ^ m` bijects `unitModPPow p (m - k)` onto
`puncturedCoarseFibreUnits p k m r` for all `1 ≤ k < m`, `r ∈ unitModPPow p m`, and `sA : ℕ`. -/
theorem puncturedCoarseFibre_shift_bij {p k m r sA : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hk : 1 ≤ k) (hkm : k < m) (hr : r ∈ unitModPPow p m) :
    Set.BijOn
      (fun y : ℕ =>
        (((r : ℤ) - (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ)).emod (p ^ m : ℤ)).toNat)
      (unitModPPow p (m - k) : Set ℕ)
      (puncturedCoarseFibreUnits p k m r : Set ℕ) := by
  set β : ℕ → ℕ := fun y =>
    (((r : ℤ) - (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ)).emod (p ^ m : ℤ)).toNat
  have hr_nd : ¬ (p ∣ r) := ((univP_mem_unitModPPow_iff hp).mp hr).2
  have hmaps : Set.MapsTo β (unitModPPow p (m - k) : Set ℕ)
      (puncturedCoarseFibreUnits p k m r : Set ℕ) := fun y hy => by
    have hy_nd : ¬ (p ∣ y) := ((univP_mem_unitModPPow_iff hp).mp hy).2
    have hz_modEq : (β y : ℤ) ≡
        (r : ℤ) - (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ) [ZMOD (p ^ m : ℤ)] :=
      univP_emod_toNat_modEq hp m _
    have hz_modk : β y ≡ r [MOD p ^ k] := Int.natCast_modEq_iff.mp <|
      (hz_modEq.of_dvd (univP_int_pow_dvd (by omega : k ≤ m))).trans
        (Int.modEq_iff_dvd.mpr ⟨(inv2ModPPow p m : ℤ) ^ sA * (y : ℤ), by ring⟩)
    have hz_nd : ¬ (p ∣ β y) := fun hd => hr_nd (by
      have h1 : β y % p = r % p := hz_modk.of_dvd (dvd_pow_self p (by omega))
      exact Nat.dvd_of_mod_eq_zero (by rw [← h1]; exact Nat.dvd_iff_mod_eq_zero.mp hd))
    have hz_ne : β y % p ^ (k + 1) ≠ r % p ^ (k + 1) := fun heq => by
      have h2 := (Int.natCast_modEq_iff.mpr heq).symm.trans
        (hz_modEq.of_dvd (univP_int_pow_dvd (by omega : k + 1 ≤ m)))
      rcases Int.modEq_iff_dvd.mp h2 with ⟨q, hq⟩
      have hd_p : (p : ℤ) ∣ (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ) := ⟨-q, by
        have hpk_pos : (0 : ℤ) < (p : ℤ) ^ k := by exact_mod_cast pow_pos hp.pos k
        have hpow : (p : ℤ) ^ (k + 1) = (p : ℤ) ^ k * (p : ℤ) := pow_succ (p : ℤ) k
        push_cast at hq
        exact mul_left_cancel₀ hpk_pos.ne' (by rw [hpow] at hq; linarith)⟩
      have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      rcases hprime.dvd_or_dvd hd_p with hd_i | hd_y
      · exact inv2ModPPow_ndvd_p hp hp_odd (by omega)
          (Int.natCast_dvd_natCast.mp (hprime.dvd_of_dvd_pow hd_i))
      · exact hy_nd (Int.natCast_dvd_natCast.mp hd_y)
    rw [Finset.mem_coe, puncturedCoarseFibreUnits, Finset.mem_filter, coarseFibreUnits,
      Finset.mem_filter, univP_mem_unitModPPow_iff hp]
    exact ⟨⟨⟨emod_toNat_lt_pow hp m _, hz_nd⟩, hz_modk⟩, hz_ne⟩
  have hinj : Set.InjOn β (unitModPPow p (m - k) : Set ℕ) := fun y₁ hy₁ y₂ hy₂ heq => by
    have h1 : (β y₁ : ℤ) ≡ (r : ℤ) - (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y₁ : ℤ)
        [ZMOD (p ^ m : ℤ)] := univP_emod_toNat_modEq hp m _
    have h2 : (β y₂ : ℤ) ≡ (r : ℤ) - (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y₂ : ℤ)
        [ZMOD (p ^ m : ℤ)] := univP_emod_toNat_modEq hp m _
    rw [heq] at h1
    rcases Int.modEq_iff_dvd.mp (h1.symm.trans h2) with ⟨q, hq⟩
    have hmod_mk : (inv2ModPPow p m : ℤ) ^ sA * (y₁ : ℤ) ≡
        (inv2ModPPow p m : ℤ) ^ sA * (y₂ : ℤ) [ZMOD (p ^ (m - k) : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-q, by
        have hpk_pos : (0 : ℤ) < (p : ℤ) ^ k := by exact_mod_cast pow_pos hp.pos k
        have hpow : (p : ℤ) ^ m = (p : ℤ) ^ k * (p : ℤ) ^ (m - k) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega : k ≤ m)]
        exact mul_left_cancel₀ hpk_pos.ne' (by rw [hpow] at hq; linarith)⟩
    have hnat : y₁ ≡ y₂ [MOD p ^ (m - k)] := Int.natCast_modEq_iff.mp
      (int_modEq_cancel_left_of_coprime (inv2ModPPow_isCoprime hp hp_odd (by omega) sA) hmod_mk)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt ((univP_mem_unitModPPow_iff hp).mp hy₁).1,
      Nat.mod_eq_of_lt ((univP_mem_unitModPPow_iff hp).mp hy₂).1] using hnat
  have hcard : (puncturedCoarseFibreUnits p k m r).card ≤ (unitModPPow p (m - k)).card := by
    rw [card_puncturedCoarseFibreUnits hp hk hkm hr, card_unitModPPow p (m - k) hp (by omega)]; rfl
  exact ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le _ hmaps hinj hcard⟩

/-! ## Section 3: Exact Head-Tail Bilinear Convolution (Lemma R2.1(2)) -/

/-- Direct `posComps` filter formula for `shellModProjCountP` (`1 ≤ m ≤ n`). -/
lemma shellModProjCountP_eq_filter_posComps {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m s v : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    shellModProjCountP p c n m s v =
      ((posComps n s).filter (fun w => shellWordResNat p c w % p ^ m = v)).card := by
  unfold shellModProjCountP shellCountP
  have hmaps : ∀ w ∈ (posComps n s).filter (fun w => shellWordResNat p c w % p ^ m = v),
      shellWordResNat p c w ∈ (unitModPPow p n).filter (fun r => r % p ^ m = v) := fun w hw => by
    rcases Finset.mem_filter.mp hw with ⟨hw_p, hw_mod⟩
    obtain ⟨hlen, _, _⟩ := (mem_posComps_iff n s w).mp hw_p
    have hne : w ≠ [] := fun h => by rw [h] at hlen; simp at hlen; omega
    exact Finset.mem_filter.mpr ⟨hlen ▸ shellWordResNat_mem_unitModPPow hp hp_odd hc hne, hw_mod⟩
  symm; rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.card_eq_sum_ones]; congr 1; ext w; simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨hw_p, _⟩, hwr⟩ => ⟨hw_p, hwr⟩,
         fun ⟨hw_p, hwr⟩ => ⟨⟨hw_p, by rw [hwr, (Finset.mem_filter.mp hr).2]⟩, hwr⟩⟩

private lemma card_image_append_eq {k sA n s : ℕ} (S : Finset (List ℕ × List ℕ))
    (hS : S ⊆ posComps k sA ×ˢ posComps (n - k) (s - sA)) :
    (S.image (fun q => q.1 ++ q.2)).card = S.card :=
  Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq => by
    have hl₁ := ((mem_posComps_iff k sA q₁.1).mp (Finset.mem_product.mp (hS hq₁)).1).1
    have hl₂ := ((mem_posComps_iff k sA q₂.1).mp (Finset.mem_product.mp (hS hq₂)).1).1
    have h1 : q₁.1 = q₂.1 := by
      have := congrArg (List.take k) heq; rwa [List.take_left' hl₁, List.take_left' hl₂] at this
    exact Prod.ext h1 (List.append_cancel_left (h1 ▸ heq))

/-- **Lemma R2.1(2) (Exact Fixed-Total Shell Head-Tail Bilinear Convolution):**
for every odd prime `p`, every `p ∤ c`, every `1 ≤ k < m ≤ n ≤ s`, and every `r ∈ unitModPPow p m`. -/
theorem shellModProjProbP_eq_head_tail_bilinear {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n m s k r : ℕ}
    (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n) (hns : n ≤ s) (hr : r ∈ unitModPPow p m) :
    shellModProjProbP p c n m s r =
      ∑ sA ∈ Finset.Icc k (s - (n - k)),
        hypergeomShellWeight n s k sA *
          ∑ y ∈ unitModPPow p (m - k),
            (headSliceMultiplicity p c k m sA
              ((((r : ℤ) - (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ)).emod
                (p ^ m : ℤ)).toNat) : ℝ) / (Nat.choose (sA - 1) (k - 1) : ℝ) *
            shellModProjProbP p c (n - k) (m - k) (s - sA) y := by
  have hsum_ge : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) → l.length ≤ l.sum := fun l => by
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hx; have := hx x (List.mem_cons_self ..)
      have := ih fun y hy => hx y (List.mem_cons_of_mem x hy)
      simp only [List.length_cons, List.sum_cons]; omega
  have hcnt_split : shellModProjCountP p c n m s r =
      ∑ sA ∈ Finset.Icc k (s - (n - k)),
        ∑ y ∈ unitModPPow p (m - k),
          headSliceMultiplicity p c k m sA
            ((((r : ℤ) - (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ)).emod
              (p ^ m : ℤ)).toNat) *
          shellModProjCountP p c (n - k) (m - k) (s - sA) y := by
    rw [shellModProjCountP_eq_filter_posComps hp hp_odd hc (by omega) hmn]
    have hbiU : (posComps n s).filter (fun w => shellWordResNat p c w % p ^ m = r) =
        (Finset.Icc k (s - (n - k))).biUnion fun sA =>
          ((posComps k sA ×ˢ posComps (n - k) (s - sA)).filter
            (fun q => shellWordResNat p c (q.1 ++ q.2) % p ^ m = r)).image (fun q => q.1 ++ q.2) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨hw, hres⟩
        obtain ⟨hlen, hpos, hsum⟩ := (mem_posComps_iff n s w).mp hw
        have hut := List.take_append_drop k w
        have hulen : (w.take k).length = k := List.length_take_of_le (by omega)
        have htlen : (w.drop k).length = n - k := by simp [hlen]
        have hupos : ∀ a ∈ w.take k, 1 ≤ a := fun a ha => hpos a (List.mem_of_mem_take ha)
        have htpos : ∀ a ∈ w.drop k, 1 ≤ a := fun a ha => hpos a (List.mem_of_mem_drop ha)
        have hsadd : (w.take k).sum + (w.drop k).sum = s := by rw [← List.sum_append, hut, hsum]
        have huge := by simpa [hulen] using hsum_ge (w.take k) hupos
        have htge := by simpa [htlen] using hsum_ge (w.drop k) htpos
        exact ⟨(w.take k).sum, Finset.mem_Icc.mpr ⟨huge, by omega⟩, (w.take k, w.drop k),
          ⟨⟨(mem_posComps_iff k _ _).mpr ⟨hulen, hupos, rfl⟩,
            (mem_posComps_iff (n - k) _ _).mpr ⟨htlen, htpos, by dsimp only; omega⟩⟩,
           by rwa [hut]⟩, hut⟩
      · rintro ⟨sA, hsA, ⟨u, t⟩, ⟨⟨hu, ht⟩, hres⟩, rfl⟩
        obtain ⟨hulen, hupos, husum⟩ := (mem_posComps_iff k sA u).mp hu
        obtain ⟨htlen, htpos, htsum⟩ := (mem_posComps_iff (n - k) (s - sA) t).mp ht
        have hsA_le : sA ≤ s := by simp only [Finset.mem_Icc] at hsA; omega
        exact ⟨(mem_posComps_iff n s (u ++ t)).mpr ⟨by simp [hulen, htlen]; omega,
          fun a ha => (List.mem_append.mp ha).elim (hupos a) (htpos a),
          by simp [husum, htsum]; omega⟩, hres⟩
    rw [hbiU, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun sA _ => ?_
      rw [card_image_append_eq _ (Finset.filter_subset _ _)]
      have hmaps : ∀ q ∈ (posComps k sA ×ˢ posComps (n - k) (s - sA)).filter
            (fun q => shellWordResNat p c (q.1 ++ q.2) % p ^ m = r),
          shellWordResNat p c q.2 % p ^ (m - k) ∈ unitModPPow p (m - k) := fun q hq => by
        obtain ⟨htlen, _, _⟩ := (mem_posComps_iff (n - k) (s - sA) q.2).mp
          (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
        have hne : q.2 ≠ [] := fun h => by rw [h] at htlen; simp at htlen; omega
        exact (univP_mem_unitModPPow_iff hp).mpr ⟨Nat.mod_lt _ (pow_pos hp.pos _),
          univP_ndvd_mod (by omega)
            ((univP_mem_unitModPPow_iff hp).mp (shellWordResNat_mem_unitModPPow hp hp_odd hc hne)).2⟩
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.card_eq_sum_ones,
        shellModProjCountP_eq_filter_posComps hp hp_odd hc (by omega) (by omega)]
      unfold headSliceMultiplicity; rw [← Finset.card_product]; congr 1; ext ⟨u, t⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hu, ht⟩, hres⟩, hty⟩
        obtain ⟨hulen, _, husum⟩ := (mem_posComps_iff k sA u).mp hu
        obtain ⟨htlen, _, _⟩ := (mem_posComps_iff (n - k) (s - sA) t).mp ht
        have happ := shellWordResNat_append_mod_eq hp hp_odd c (by omega : k ≤ m)
          (by omega : m ≤ u.length + t.length) hulen husum
        rw [hres, hty] at happ
        have hne_u : u ≠ [] := fun h => by rw [h] at hulen; simp at hulen; omega
        have hcong := (univP_emod_toNat_modEq hp m
          ((headTruncWordResNat p c m u : ℤ) +
            (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ))).symm
        rw [← happ] at hcong
        have hd : (headTruncWordResNat p c m u : ℤ) ≡
            (r : ℤ) - (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ) [ZMOD (p ^ m : ℤ)] := by
          rcases Int.modEq_iff_dvd.mp hcong with ⟨q, hq⟩; exact Int.modEq_iff_dvd.mpr ⟨q, by linarith⟩
        have hnat := Int.natCast_modEq_iff.mp (hd.trans (univP_emod_toNat_modEq hp m _).symm)
        have hsh_lt := emod_toNat_lt_pow hp m
          ((r : ℤ) - (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ))
        exact ⟨⟨hu, by simpa [Nat.ModEq, Nat.mod_eq_of_lt (headTruncWordResNat_lt hp c m hne_u),
          Nat.mod_eq_of_lt hsh_lt] using hnat⟩, ⟨ht, hty⟩⟩
      · rintro ⟨⟨hu, hures⟩, ⟨ht, hty⟩⟩
        obtain ⟨hulen, _, husum⟩ := (mem_posComps_iff k sA u).mp hu
        obtain ⟨htlen, _, _⟩ := (mem_posComps_iff (n - k) (s - sA) t).mp ht
        refine ⟨⟨⟨hu, ht⟩, ?_⟩, hty⟩
        rw [shellWordResNat_append_mod_eq hp hp_odd c (by omega : k ≤ m)
          (by omega : m ≤ u.length + t.length) hulen husum, hty, hures]
        have h1 : ((((r : ℤ) - (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ)).emod
            (p ^ m : ℤ)).toNat : ℤ) + (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ) ≡
            (r : ℤ) [ZMOD (p ^ m : ℤ)] :=
          ((univP_emod_toNat_modEq hp m _).add_right _).trans (by ring_nf; rfl)
        have hnat := Int.natCast_modEq_iff.mp ((univP_emod_toNat_modEq hp m _).trans h1)
        have hlt := emod_toNat_lt_pow hp m
          (((((r : ℤ) - (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ)).emod
            (p ^ m : ℤ)).toNat : ℤ) + (p : ℤ) ^ k * (inv2ModPPow p m : ℤ) ^ sA * (y : ℤ))
        change _ % p ^ m = r % p ^ m at hnat
        rwa [Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt ((univP_mem_unitModPPow_iff hp).mp hr).1] at hnat
    · intro s₁ _ s₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro w h1 h2
      rcases Finset.mem_image.mp h1 with ⟨⟨u₁, _⟩, hq₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨⟨u₂, _⟩, hq₂, heq⟩
      have hu₁ := (mem_posComps_iff k s₁ u₁).mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1).1
      have hu₂ := (mem_posComps_iff k s₂ u₂).mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1).1
      have htake : u₂ = u₁ := by
        have := congrArg (List.take k) heq; rwa [List.take_left' hu₂.1, List.take_left' hu₁.1] at this
      exact hne (by rw [← hu₁.2.2, ← hu₂.2.2, htake])
  unfold shellModProjProbP
  rw [hcnt_split, Nat.cast_sum, Finset.sum_div, card_posComps_eq_choose n s (by omega) hns]
  refine Finset.sum_congr rfl fun sA hsA => ?_
  simp only [Finset.mem_Icc] at hsA
  have hcA_pos : (0 : ℝ) < (Nat.choose (sA - 1) (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ sA - 1)
  have hcB_pos : (0 : ℝ) < (Nat.choose (s - sA - 1) (n - k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n - k - 1 ≤ s - sA - 1)
  have hcN_pos : (0 : ℝ) < (Nat.choose (s - 1) (n - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ s - 1)
  rw [Nat.cast_sum, Finset.sum_div, card_posComps_eq_choose (n - k) (s - sA) (by omega) (by omega)]
  unfold hypergeomShellWeight; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by push_cast; field_simp [hcA_pos.ne', hcB_pos.ne', hcN_pos.ne']

/-! ## Section 4: Universal Artin-Primitive `k = 2` Exact Bijection (Lemma R2.3) -/

/-- Exact mod-`p ^ m` congruence for a length-`2` head word `[a, b]`. -/
lemma headTruncWordResNat_two_modEq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (c : ℤ) (m a b : ℕ) :
    (headTruncWordResNat p c m [a, b] : ℤ) ≡
      c * (inv2ModPPow p m : ℤ) ^ a +
        c * (p : ℤ) * (inv2ModPPow p m : ℤ) ^ (a + b) [ZMOD (p ^ m : ℤ)] := by
  unfold headTruncWordResNat
  have hb : (shellAffineStepNat p c m b 0 : ℤ) ≡ c * (inv2ModPPow p m : ℤ) ^ b [ZMOD (p ^ m : ℤ)] := by
    simpa using shellAffineStepNat_modEq_of_le hp hp_odd c (m := m) (n := m) le_rfl b 0
  have ha := shellAffineStepNat_modEq_of_le hp hp_odd c (m := m) (n := m) le_rfl a
    (shellAffineStepNat p c m b 0)
  calc _ ≡ ((p : ℤ) * (shellAffineStepNat p c m b 0 : ℤ) + c) * (inv2ModPPow p m : ℤ) ^ a
          [ZMOD (p ^ m : ℤ)] := ha
    _ ≡ ((p : ℤ) * (c * (inv2ModPPow p m : ℤ) ^ b) + c) * (inv2ModPPow p m : ℤ) ^ a
          [ZMOD (p ^ m : ℤ)] := ((hb.mul_left (p : ℤ)).add_right c).mul_right _
    _ = c * (inv2ModPPow p m : ℤ) ^ a + c * (p : ℤ) * (inv2ModPPow p m : ℤ) ^ (a + b) := by
          rw [pow_add]; ring

/-- **Lemma R2.3 (Universal Artin-Primitive `k = 2` Exact Bijection):**
for every Artin-primitive odd prime `p`, every `p ∤ c`, and every `m ≥ 2`,
`headTruncWordResNat p c m` bijects `posComps 2 (phiPPow p m + 1)` onto `unitModPPow p m`. -/
theorem headTruncWordResNat_k2_universal_bijection {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {m : ℕ} (hm : 2 ≤ m) :
    Set.BijOn (headTruncWordResNat p c m)
      (posComps 2 (phiPPow p m + 1) : Set (List ℕ)) (unitModPPow p m : Set ℕ) := by
  have h2_le : 2 ≤ phiPPow p m := by
    unfold phiPPow; have hp3 : 3 ≤ p := by have := hp.two_le; omega
    exact le_trans (by omega : 2 ≤ p - 1) (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
  have hmaps : Set.MapsTo (headTruncWordResNat p c m)
      (posComps 2 (phiPPow p m + 1) : Set (List ℕ)) (unitModPPow p m : Set ℕ) := fun u hu => by
    obtain ⟨hlen, _, _⟩ := (mem_posComps_iff 2 (phiPPow p m + 1) u).mp hu
    exact headTruncWordResNat_mem_unitModPPow hp hp_odd hc (by omega)
      (fun h => by rw [h] at hlen; simp at hlen)
  have hcop_c : IsCoprime c ((p : ℤ) ^ m) :=
    ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr
      (by simpa using hc)).symm.pow_right
  have hinj : Set.InjOn (headTruncWordResNat p c m)
      (posComps 2 (phiPPow p m + 1) : Set (List ℕ)) := fun u₁ hu₁ u₂ hu₂ heq => by
    obtain ⟨hl₁, hp₁, hs₁⟩ := (mem_posComps_iff 2 (phiPPow p m + 1) u₁).mp hu₁
    obtain ⟨hl₂, hp₂, hs₂⟩ := (mem_posComps_iff 2 (phiPPow p m + 1) u₂).mp hu₂
    cases u₁ with | nil => simp at hl₁ | cons a₁ r₁ =>
    cases r₁ with | nil => simp at hl₁ | cons b₁ r₁' =>
    cases r₁' with | cons _ _ => simp at hl₁ | nil =>
    cases u₂ with | nil => simp at hl₂ | cons a₂ r₂ =>
    cases r₂ with | nil => simp at hl₂ | cons b₂ r₂' =>
    cases r₂' with | cons _ _ => simp at hl₂ | nil =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs₁ hs₂
    have ha1_pos := hp₁ a₁ (List.mem_cons_self ..); have hb1_pos := hp₁ b₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have ha2_pos := hp₂ a₂ (List.mem_cons_self ..); have hb2_pos := hp₂ b₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hc1 := headTruncWordResNat_two_modEq hp hp_odd c m a₁ b₁
    have hc2 := headTruncWordResNat_two_modEq hp hp_odd c m a₂ b₂
    rw [heq, hs₁] at hc1; rw [hs₂] at hc2
    have hinv_eq : c * (inv2ModPPow p m : ℤ) ^ a₁ ≡
        c * (inv2ModPPow p m : ℤ) ^ a₂ [ZMOD (p ^ m : ℤ)] :=
      let ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hc1.symm.trans hc2)
      Int.modEq_iff_dvd.mpr ⟨q, by linarith⟩
    have hinv_cancel := int_modEq_cancel_left_of_coprime hcop_c hinv_eq
    have h2i : (2 : ℤ) * (inv2ModPPow p m : ℤ) ≡ 1 [ZMOD (p ^ m : ℤ)] := Int.modEq_iff_dvd.mpr
      ⟨-1, by
        have hz : (2 : ℤ) * (inv2ModPPow p m : ℤ) = (p : ℤ) ^ m + 1 := by exact_mod_cast two_mul_inv2ModPPow hp_odd m
        linarith⟩
    have h2pow : (2 : ℤ) ^ a₂ ≡ (2 : ℤ) ^ a₁ [ZMOD (p ^ m : ℤ)] :=
      have hL : (2 : ℤ) ^ a₂ ≡ (2 : ℤ) ^ a₁ * (2 : ℤ) ^ a₂ * (inv2ModPPow p m : ℤ) ^ a₁ [ZMOD (p ^ m : ℤ)] := by
        simpa [mul_pow, mul_comm, mul_left_comm, mul_assoc] using (h2i.pow a₁).symm.mul_left ((2 : ℤ) ^ a₂)
      have hR : (2 : ℤ) ^ a₁ * (2 : ℤ) ^ a₂ * (inv2ModPPow p m : ℤ) ^ a₂ ≡ (2 : ℤ) ^ a₁ [ZMOD (p ^ m : ℤ)] := by
        simpa [mul_pow, mul_comm, mul_left_comm, mul_assoc] using (h2i.pow a₂).mul_left ((2 : ℤ) ^ a₁)
      hL.trans ((hinv_cancel.mul_left ((2 : ℤ) ^ a₁ * (2 : ℤ) ^ a₂)).trans hR)
    have ha_eq : a₁ = a₂ := by
      rcases le_total a₂ a₁ with hle | hle
      · have hdiff : (2 : ℤ) ^ a₂ * 1 ≡ (2 : ℤ) ^ a₂ * (2 : ℤ) ^ (a₁ - a₂) [ZMOD (p ^ m : ℤ)] := by
          rw [mul_one, ← pow_add, Nat.add_sub_of_le hle]; exact h2pow
        have hdvd := (order_two_mod_p_pow hp hp_odd hord m (by omega) (a₁ - a₂)).mp <|
          Int.natCast_modEq_iff.mp (int_modEq_cancel_left_of_coprime (two_pow_isCoprime_p_pow hp hp_odd a₂) hdiff).symm
        change phiPPow p m ∣ a₁ - a₂ at hdvd
        by_contra hne; have := Nat.le_of_dvd (by omega) hdvd; omega
      · have hdiff : (2 : ℤ) ^ a₁ * 1 ≡ (2 : ℤ) ^ a₁ * (2 : ℤ) ^ (a₂ - a₁) [ZMOD (p ^ m : ℤ)] := by
          rw [mul_one, ← pow_add, Nat.add_sub_of_le hle]; exact h2pow.symm
        have hdvd := (order_two_mod_p_pow hp hp_odd hord m (by omega) (a₂ - a₁)).mp <|
          Int.natCast_modEq_iff.mp (int_modEq_cancel_left_of_coprime (two_pow_isCoprime_p_pow hp hp_odd a₁) hdiff).symm
        change phiPPow p m ∣ a₂ - a₁ at hdvd
        by_contra hne; have := Nat.le_of_dvd (by omega) hdvd; omega
    have hb_eq : b₁ = b₂ := by omega
    rw [ha_eq, hb_eq]
  have hcard : (unitModPPow p m).card ≤ (posComps 2 (phiPPow p m + 1)).card := by
    rw [card_unitModPPow p m hp (by omega),
      card_posComps_eq_choose 2 (phiPPow p m + 1) (by omega) (by omega)]; simp [phiPPow]
  exact ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le _ hmaps hinj hcard⟩

/-- Immediate consequence of Lemma R2.3: every unit `z ∈ unitModPPow p m` has multiplicity `1`
in the `k = 2, sA = phiPPow p m + 1` head slice. -/
theorem headSliceMultiplicity_k2_eq_one {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {m z : ℕ} (hm : 2 ≤ m) (hz : z ∈ unitModPPow p m) :
    headSliceMultiplicity p c 2 m (phiPPow p m + 1) z = 1 := by
  have hbij := headTruncWordResNat_k2_universal_bijection hp hp_odd hord hc hm
  rcases hbij.surjOn hz with ⟨u, hu, hfu⟩
  unfold headSliceMultiplicity
  have heq : (posComps 2 (phiPPow p m + 1)).filter (fun w => headTruncWordResNat p c m w = z) = {u} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hw, hfw⟩ => hbij.injOn hw hu (hfw.trans hfu.symm), fun h => h ▸ ⟨hu, hfu⟩⟩
  rw [heq, Finset.card_singleton]

end CollatzAnalytic

/- APAF Bioinformatics | FixedTotalShellBilinearSelectedBlockBase.lean | Approved | 2027-01-01 -/
