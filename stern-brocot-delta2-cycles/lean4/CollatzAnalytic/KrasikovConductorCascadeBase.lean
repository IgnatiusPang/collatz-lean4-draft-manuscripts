/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Matrix.Basic
import CollatzAnalytic.KrasikovDirichletConductorShiftBase

/-!
# Exact Conductor-Shift Vanishing, Imprimitive Nilpotency, Haar Rigidity, & Shell Cascade (`#651` Base 3)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) consequences of `KrasikovDirichletConductorShiftBase`:

1. `conductorShiftMatrix_eq_zero_of_cond_le`: exact conductor-shift vanishing
   `cond(ψ) ≤ cond(χ) → C_k(χ, ψ) = 0`.
2. `conductorShiftMatrix_prim_vanishes_on_imprim`: primitive rows vanish on every imprimitive
   column `p ∣ s`.
3. `conductorShiftMatrix_imprim_nilpotent`: the non-trivial imprimitive-to-imprimitive block
   `W(i, j) = C_k(i + 1, p * (j + 1))` on `Fin (D_k - 1)` satisfies `W ^ k = 0`.
4. `primShellEnergy_cascade`: exact weighted and uniform primitive shell energy cascades
   `E_prim(k + 1) ≥ p * m₁^2 * E_prim(k)`, plus `E_prim(2) ≥ 3 * μ^2 * E_prim(1)` at `p = 3, α = 1`.
5. `locally_constant_haar_rigidity`: if `∃ K ≥ 1, ∀ m > K, E_prim(m) = 0`, then
   `σ = haarProbSystem p` and `μ = kirchhoffLamP p α`.
-/

namespace CollatzAnalytic.KrasikovConductorCascadeBase

noncomputable section

open scoped BigOperators Classical
open Complex Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovTwoMapEntropyRigidityBase
open CollatzAnalytic.KrasikovMultiplicativeConvolutionBase
open CollatzAnalytic.KrasikovDirichletConductorShiftBase

/-! ## 1. Exact Conductor-Shift Vanishing -/

/-- Helper: multiplying `u` by `2^{D_{m-1}}` leaves `oddChildModP p c (k + 1) u mod p^m` unchanged. -/
private lemma dlog2_oddChild_mul_eq_mod {p k m u j : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hu : u ∈ coprimeModP p k)
    (hj_dvd : if m = 1 then True else Nat.totient (p ^ (m - 1)) ∣ j) :
    ((dlog2ModP p (k + 1) (oddChildModP p c (k + 1) (mul2PowP p k j u)) : ℤ)) ≡
      (dlog2ModP p (k + 1) (oddChildModP p c (k + 1) u) : ℤ)
      [ZMOD (Nat.totient (p ^ m) : ℤ)] := by
  set u' := mul2PowP p k j u
  have hkid_mod : oddChildModP p c (k + 1) u' % p ^ m = oddChildModP p c (k + 1) u % p ^ m := by
    have h2m : (2 : ℤ) * (oddChildModP p c (k + 1) u' : ℤ) ≡
        (2 : ℤ) * (oddChildModP p c (k + 1) u : ℤ) [ZMOD ((p ^ m : ℕ) : ℤ)] := by
      have hdvd : ((p ^ m : ℕ) : ℤ) ∣ ((p ^ (k + 1) : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow p (by omega : m ≤ k + 1)
      have hcast : ∀ v : ℕ, (2 : ℤ) * (oddChildModP p c (k + 1) v : ℤ) ≡
          (p : ℤ) * (v : ℤ) + c [ZMOD ((p ^ m : ℕ) : ℤ)] := fun v => by
        have h2k : (2 : ℤ) * (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ) = ((p ^ (k + 1) : ℕ) : ℤ) + 1 := by
          exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k + 1)
        have ha : (oddChildModP p c (k + 1) v : ℤ) ≡
            ((p : ℤ) * (v : ℤ) + c) * (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
          rw [oddChildModP_cast_eq c hp v]; exact Int.mod_modEq _ _
        have hb := (ha.mul_left 2).of_dvd hdvd
        rw [show (2 : ℤ) * (((p : ℤ) * (v : ℤ) + c) * (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ)) =
            ((p : ℤ) * (v : ℤ) + c) * ((p ^ (k + 1) : ℕ) : ℤ) + ((p : ℤ) * (v : ℤ) + c) by
          linear_combination ((p : ℤ) * (v : ℤ) + c) * h2k] at hb
        exact hb.trans (Int.modEq_iff_dvd.mpr (dvd_trans hdvd ⟨-((p : ℤ) * (v : ℤ) + c), by ring⟩))
      refine (hcast u').trans (Int.ModEq.trans ?_ (hcast u).symm)
      by_cases hm_eq : m = 1
      · subst hm_eq; rw [pow_one]
        exact Int.modEq_iff_dvd.mpr ⟨(u : ℤ) - (u' : ℤ), by ring⟩
      · rw [if_neg hm_eq] at hj_dvd
        rcases hj_dvd with ⟨q, hq⟩
        have hcop : Nat.Coprime 2 (p ^ (m - 1)) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
            have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega).pow_right (m - 1)
        have h2j : 2 ^ j ≡ 1 [MOD p ^ (m - 1)] := by
          rw [hq, pow_mul]
          simpa only [one_pow] using (Nat.ModEq.pow_totient hcop).pow q
        have hu_mod : u' ≡ u [MOD p ^ (m - 1)] := by
          have hd : p ^ (m - 1) ∣ p ^ k := Nat.pow_dvd_pow p (by omega)
          have hstep : u' ≡ 2 ^ j * u [MOD p ^ (m - 1)] :=
            (Nat.mod_modEq (2 ^ j * u) (p ^ k)).of_dvd hd
          exact hstep.trans (by simpa only [one_mul] using h2j.mul_right u)
        have hZ : (u' : ℤ) ≡ (u : ℤ) [ZMOD ((p ^ (m - 1) : ℕ) : ℤ)] := by exact_mod_cast hu_mod
        rcases Int.modEq_iff_dvd.mp hZ.symm with ⟨w, hw⟩
        exact Int.modEq_iff_dvd.mpr ⟨-w, by
          have hpm : ((p ^ m : ℕ) : ℤ) = (p : ℤ) * ((p ^ (m - 1) : ℕ) : ℤ) := by
            have : p ^ m = p * p ^ (m - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
            exact_mod_cast this
          rw [hpm]; linear_combination -(p : ℤ) * hw⟩
    have hinv_m : (2 : ℤ) * (((p ^ m + 1) / 2 : ℕ) : ℤ) ≡ 1 [ZMOD ((p ^ m : ℕ) : ℤ)] := by
      have : 2 * ((p ^ m + 1) / 2) = p ^ m + 1 := two_mul_inv2_pow_p hp_odd (k := m)
      exact Int.modEq_iff_dvd.mpr ⟨-1, by
        have hZ : (2 : ℤ) * (((p ^ m + 1) / 2 : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) + 1 := by exact_mod_cast this
        linarith⟩
    have hcanc := h2m.mul_left (((p ^ m + 1) / 2 : ℕ) : ℤ)
    have hres : (oddChildModP p c (k + 1) u' : ℤ) ≡ (oddChildModP p c (k + 1) u : ℤ)
        [ZMOD ((p ^ m : ℕ) : ℤ)] := by
      calc (oddChildModP p c (k + 1) u' : ℤ)
          ≡ (1 : ℤ) * (oddChildModP p c (k + 1) u' : ℤ) [ZMOD ((p ^ m : ℕ) : ℤ)] := by simp
        _ ≡ ((2 : ℤ) * (((p ^ m + 1) / 2 : ℕ) : ℤ)) * (oddChildModP p c (k + 1) u' : ℤ)
              [ZMOD ((p ^ m : ℕ) : ℤ)] := hinv_m.symm.mul_right _
        _ = (((p ^ m + 1) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (oddChildModP p c (k + 1) u' : ℤ)) := by ring
        _ ≡ (((p ^ m + 1) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (oddChildModP p c (k + 1) u : ℤ))
              [ZMOD ((p ^ m : ℕ) : ℤ)] := hcanc
        _ = ((2 : ℤ) * (((p ^ m + 1) / 2 : ℕ) : ℤ)) * (oddChildModP p c (k + 1) u : ℤ) := by ring
        _ ≡ (1 : ℤ) * (oddChildModP p c (k + 1) u : ℤ)
              [ZMOD ((p ^ m : ℕ) : ℤ)] := hinv_m.mul_right _
        _ = (oddChildModP p c (k + 1) u : ℤ) := by ring
    exact_mod_cast hres
  set i₁ := dlog2ModP p (k + 1) (oddChildModP p c (k + 1) u')
  set i₂ := dlog2ModP p (k + 1) (oddChildModP p c (k + 1) u)
  have hm1_k := oddChildModP_mem_loc (k := k + 1) (u := u') hp hp_odd hc (by omega)
  have hm2_k := oddChildModP_mem_loc (k := k + 1) (u := u) hp hp_odd hc (by omega)
  have hp1 : 2 ^ i₁ % p ^ m = oddChildModP p c (k + 1) u' % p ^ m := by
    have := pow2ModP_dlog2ModP hp hp_odd hord2 (by omega : 1 ≤ k + 1) hm1_k
    unfold pow2ModP at this
    rw [← this, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : m ≤ k + 1))]
  have hp2 : 2 ^ i₂ % p ^ m = oddChildModP p c (k + 1) u % p ^ m := by
    have := pow2ModP_dlog2ModP hp hp_odd hord2 (by omega : 1 ≤ k + 1) hm2_k
    unfold pow2ModP at this
    rw [← this, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : m ≤ k + 1))]
  have h2eq : 2 ^ i₁ % p ^ m = 2 ^ i₂ % p ^ m := by rw [hp1, hp2, hkid_mod]
  have hord_m : twoOrderP p m = Nat.totient (p ^ m) :=
    orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2 m hm1
  have hdvd_nat : Nat.totient (p ^ m) ∣ (max i₁ i₂ - min i₁ i₂) := by
    rw [← hord_m]; unfold twoOrderP
    refine orderOf_dvd_of_pow_eq_one ?_
    have hz : (2 : ZMod (p ^ m)) ^ i₁ = (2 : ZMod (p ^ m)) ^ i₂ := by
      have hm := (ZMod.natCast_eq_natCast_iff (2 ^ i₁) (2 ^ i₂) (p ^ m)).mpr h2eq
      push_cast at hm; exact hm
    have h2u : IsUnit (2 : ZMod (p ^ m)) := (ZMod.isUnit_iff_coprime 2 (p ^ m)).mpr
      ((Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
        have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega).pow_right m)
    rcases le_total i₁ i₂ with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]
      exact (h2u.pow i₁).mul_left_cancel (by rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hz])
    · rw [max_eq_left hle, min_eq_right hle]
      exact (h2u.pow i₂).mul_left_cancel (by rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hz])
  refine Int.modEq_iff_dvd.mpr ?_
  rcases le_total i₁ i₂ with hle | hle
  · rw [max_eq_right hle, min_eq_left hle] at hdvd_nat; rcases hdvd_nat with ⟨q, hq⟩
    exact ⟨q, by
      have : (i₂ : ℤ) - (i₁ : ℤ) = (Nat.totient (p ^ m) : ℤ) * (q : ℤ) := by
        rw [← Nat.cast_sub hle, hq]; push_cast; ring
      linarith⟩
  · rw [max_eq_left hle, min_eq_right hle] at hdvd_nat; rcases hdvd_nat with ⟨q, hq⟩
    exact ⟨-(q : ℤ), by
      have : (i₁ : ℤ) - (i₂ : ℤ) = (Nat.totient (p ^ m) : ℤ) * (q : ℤ) := by
        rw [← Nat.cast_sub hle, hq]; push_cast; ring
      linarith⟩

private lemma dlog2_pow2ModP_modEq {p k j : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k) :
    (dlog2ModP p k (pow2ModP p k j) : ℤ) ≡ (j : ℤ) [ZMOD (Nat.totient (p ^ k) : ℤ)] := by
  have hpow_mem : pow2ModP p k j ∈ coprimeModP p k := pow2ModP_mem hp hp_odd hk
  have hord : twoOrderP p k = Nat.totient (p ^ k) :=
    orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2 k hk
  set a := dlog2ModP p k (pow2ModP p k j)
  have h1 : (2 : ZMod (p ^ k)) ^ a = (2 : ZMod (p ^ k)) ^ j := by
    have hm := pow2ModP_dlog2ModP hp hp_odd hord2 hk hpow_mem
    have := (ZMod.natCast_eq_natCast_iff (2 ^ a) (2 ^ j) (p ^ k)).mpr hm
    push_cast at this; exact this
  have h2u : IsUnit (2 : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr
    ((Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
      have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega).pow_right k)
  have hdvd : Nat.totient (p ^ k) ∣ (max a j - min a j) := by
    rw [← hord]; unfold twoOrderP
    refine orderOf_dvd_of_pow_eq_one ?_
    rcases le_total a j with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]
      exact (h2u.pow a).mul_left_cancel (by rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, h1])
    · rw [max_eq_left hle, min_eq_right hle]
      exact (h2u.pow j).mul_left_cancel (by rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, h1])
  refine Int.modEq_iff_dvd.mpr ?_
  rcases le_total a j with hle | hle
  · rw [max_eq_right hle, min_eq_left hle] at hdvd; rcases hdvd with ⟨q, hq⟩
    exact ⟨q, by
      have : (j : ℤ) - (a : ℤ) = (Nat.totient (p ^ k) : ℤ) * (q : ℤ) := by
        rw [← Nat.cast_sub hle, hq]; push_cast; ring
      linarith⟩
  · rw [max_eq_left hle, min_eq_right hle] at hdvd; rcases hdvd with ⟨q, hq⟩
    exact ⟨-(q : ℤ), by
      have : (a : ℤ) - (j : ℤ) = (Nat.totient (p ^ k) : ℤ) * (q : ℤ) := by
        rw [← Nat.cast_sub hle, hq]; push_cast; ring
      linarith⟩

/-- **Exact Conductor-Shift Vanishing (`0` Axioms, 5-Line Reindexing Proof).** -/
theorem conductorShiftMatrix_eq_zero_of_cond_le {p k m t s : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (ht0 : 0 < t) (ht : t < Nat.totient (p ^ k))
    (hs_dvd : p ^ (k + 1 - m) ∣ s)
    (ht_ndvd : m = 1 ∨ ¬ (p ^ (k + 1 - m) ∣ t)) :
    conductorShiftMatrix p k c t s = 0 := by
  set j : ℕ := if m = 1 then 1 else Nat.totient (p ^ (m - 1))
  have hDm_rel : Nat.totient (p ^ (k + 1)) = p ^ (k + 1 - m) * Nat.totient (p ^ m) := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < k + 1),
        Nat.totient_prime_pow hp (by omega : 0 < m),
        show k + 1 - 1 = (k + 1 - m) + (m - 1) by omega, pow_add]
    ring
  have hDk1_pos : 0 < Nat.totient (p ^ (k + 1)) := Nat.totient_pos.mpr (pow_pos hp.pos (k + 1))
  have hDk_pos : 0 < Nat.totient (p ^ k) := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hmul_inv : ∀ u ∈ coprimeModP p k,
      dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) (mul2PowP p k j u)) =
        dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) u) := fun u hu => by
    have hjd : if m = 1 then True else Nat.totient (p ^ (m - 1)) ∣ j := by
      by_cases hm : m = 1 <;> simp [j, hm]
    have hmod := dlog2_oddChild_mul_eq_mod hp hp_odd hc hord2 hk hm1 hmk hu hjd
    unfold dirichletCharP
    refine cycRoot_eq_of_modEq hDk1_pos ?_
    rcases hs_dvd with ⟨sq, rfl⟩
    rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨w, hw⟩
    refine Int.modEq_iff_dvd.mpr ⟨-((sq : ℤ) * w), ?_⟩
    have hDmZ : (Nat.totient (p ^ (k + 1)) : ℤ) =
        ((p ^ (k + 1 - m) : ℕ) : ℤ) * (Nat.totient (p ^ m) : ℤ) := by exact_mod_cast hDm_rel
    rw [hDmZ]; push_cast
    linear_combination -((p : ℤ) ^ (k + 1 - m) * (sq : ℤ)) * hw
  have hmul_chi : ∀ u ∈ coprimeModP p k,
      dirichletCharP p k t (mul2PowP p k j u) =
        cycRoot (Nat.totient (p ^ k)) ((t : ℤ) * (j : ℤ)) * dirichletCharP p k t u := fun u hu => by
    have hpow_mem : pow2ModP p k j ∈ coprimeModP p k := pow2ModP_mem hp hp_odd hk
    have hrew : mul2PowP p k j u = (pow2ModP p k j * u) % p ^ k := by
      unfold mul2PowP pow2ModP; rw [Nat.mod_mul_mod]
    rw [hrew, dirichletCharP_mul hp hp_odd hord2 hk hpow_mem hu]
    refine congrArg (· * dirichletCharP p k t u) ?_
    unfold dirichletCharP
    exact cycRoot_eq_of_modEq hDk_pos ((dlog2_pow2ModP_modEq hp hp_odd hord2 hk).mul_left (t : ℤ))
  have hfix : cycRoot (Nat.totient (p ^ k)) ((t : ℤ) * (j : ℤ)) *
      conductorShiftMatrix p k c t s = conductorShiftMatrix p k c t s := by
    unfold conductorShiftMatrix
    set ω := cycRoot (Nat.totient (p ^ k)) ((t : ℤ) * (j : ℤ))
    set D1 := (1 / (Nat.totient (p ^ (k + 1)) : ℂ))
    have hpull : ω * (D1 * ∑ u ∈ coprimeModP p k,
          dirichletCharP p k t u * star (dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) u))) =
        D1 * ∑ u ∈ coprimeModP p k,
          ω * (dirichletCharP p k t u * star (dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) u))) := by
      rw [← mul_assoc, mul_comm ω D1, mul_assoc, Finset.mul_sum]
    rw [hpull]
    refine congrArg (D1 * ·) ?_
    calc ∑ u ∈ coprimeModP p k,
            ω * (dirichletCharP p k t u * star (dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) u)))
        = ∑ u ∈ coprimeModP p k,
              dirichletCharP p k t (mul2PowP p k j u) *
                star (dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) (mul2PowP p k j u))) :=
            Finset.sum_congr rfl fun u hu => by rw [hmul_chi u hu, hmul_inv u hu]; ring
      _ = ∑ v ∈ coprimeModP p k,
            dirichletCharP p k t v * star (dirichletCharP p (k + 1) s (oddChildModP p c (k + 1) v)) :=
            Finset.sum_bij (fun u _ => mul2PowP p k j u)
              (fun u hu => mul2PowP_mem hp hp_odd hk hu)
              (fun u₁ hu₁ u₂ hu₂ he => by
                have := congrArg (div2PowP p k j) he
                rwa [div2PowP_mul2PowP hp hp_odd hu₁, div2PowP_mul2PowP hp hp_odd hu₂] at this)
              (fun v hv => ⟨div2PowP p k j v, div2PowP_mem hp hp_odd hk hv,
                mul2PowP_div2PowP hp hp_odd hv⟩)
              (fun _ _ => rfl)
  have hne1 : cycRoot (Nat.totient (p ^ k)) ((t : ℤ) * (j : ℤ)) ≠ 1 := by
    intro h1
    have hdvd : Nat.totient (p ^ k) ∣ t * j := by exact_mod_cast (cycRoot_eq_one_iff hDk_pos _).mp h1
    by_cases hm_eq : m = 1
    · have hj1 : j = 1 := by simp [j, hm_eq]
      rw [hj1, mul_one] at hdvd; have := Nat.le_of_dvd ht0 hdvd; omega
    · have hj_eq : j = Nat.totient (p ^ (m - 1)) := by simp [j, hm_eq]
      have hnd : ¬ (p ^ (k + 1 - m) ∣ t) := ht_ndvd.resolve_left hm_eq
      have hrel_k : Nat.totient (p ^ k) = p ^ (k + 1 - m) * Nat.totient (p ^ (m - 1)) := by
        rw [Nat.totient_prime_pow hp (by omega : 0 < k),
            Nat.totient_prime_pow hp (by omega : 0 < m - 1),
            show k - 1 = (k + 1 - m) + (m - 1 - 1) by omega, pow_add]; ring
      rw [hj_eq, hrel_k] at hdvd
      have hjm_pos : 0 < Nat.totient (p ^ (m - 1)) := Nat.totient_pos.mpr (pow_pos hp.pos (m - 1))
      exact hnd ((Nat.mul_dvd_mul_iff_right hjm_pos).mp hdvd)
  have hzero : (cycRoot (Nat.totient (p ^ k)) ((t : ℤ) * (j : ℤ)) - 1) *
      conductorShiftMatrix p k c t s = 0 := by linear_combination hfix
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne1)

/-- Corollary 1: primitive row `t` vanishes on every imprimitive column `p ∣ s`. -/
lemma conductorShiftMatrix_prim_vanishes_on_imprim {p k t s : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k)
    (ht : isPrimitiveFreqP p k t) (hs_dvd : p ∣ s) :
    conductorShiftMatrix p k c t s = 0 := by
  have ht0 : 0 < t := by
    unfold isPrimitiveFreqP at ht
    by_cases hk1 : k = 1
    · rw [if_pos hk1] at ht; exact ht.1
    · rw [if_neg hk1] at ht; by_contra hz; exact ht.2 (by simp [show t = 0 by omega])
  have ht_lt : t < Nat.totient (p ^ k) := by
    unfold isPrimitiveFreqP at ht
    by_cases hk1 : k = 1
    · rw [if_pos hk1] at ht; subst hk1; rw [pow_one, Nat.totient_prime hp]; exact ht.2
    · rw [if_neg hk1] at ht; exact ht.1
  have hnd : k = 1 ∨ ¬ (p ^ (k + 1 - k) ∣ t) := by
    by_cases hk1 : k = 1
    · exact Or.inl hk1
    · right; unfold isPrimitiveFreqP at ht; rw [if_neg hk1] at ht
      simpa [show k + 1 - k = 1 by omega] using ht.2
  exact conductorShiftMatrix_eq_zero_of_cond_le (m := k) hp hp_odd hc hord2 hk hk le_rfl
    ht0 ht_lt (by simpa [show k + 1 - k = 1 by omega] using hs_dvd) hnd

/-- **Corollary 2: Strict Nilpotency of the Non-Trivial Imprimitive Block (`(W_imp)^k = 0`).** -/
theorem conductorShiftMatrix_imprim_nilpotent {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k) :
    let Dk := Nat.totient (p ^ k)
    let W : Matrix (Fin (Dk - 1)) (Fin (Dk - 1)) ℂ :=
      fun i j => conductorShiftMatrix p k c (i.val + 1) (p * (j.val + 1))
    W ^ k = 0 := by
  intro Dk W
  have hstep_dvd : ∀ e : ℕ, e < k → ∀ i l : Fin (Dk - 1),
      p ^ e ∣ (l.val + 1) → W i l ≠ 0 → e + 1 < k ∧ p ^ (e + 1) ∣ (i.val + 1) := by
    intro e hek i l hld hne
    have hs_dvd : p ^ (k + 1 - (k - e)) ∣ p * (l.val + 1) := by
      rw [show k + 1 - (k - e) = e + 1 by omega, pow_succ']
      exact Nat.mul_dvd_mul_left p hld
    by_cases hlast : e + 1 = k
    · exfalso; apply hne
      exact conductorShiftMatrix_eq_zero_of_cond_le (m := 1) hp hp_odd hc hord2 hk le_rfl hk
        (by omega) (by omega) (by rwa [show k + 1 - 1 = e + 1 by omega,
          ← show k + 1 - (k - e) = e + 1 by omega]) (Or.inl rfl)
    · refine ⟨by omega, ?_⟩
      by_contra hnd; apply hne
      exact conductorShiftMatrix_eq_zero_of_cond_le (m := k - e) hp hp_odd hc hord2 hk
        (by omega) (by omega) (by omega) (by omega) hs_dvd
        (Or.inr (by rwa [show k + 1 - (k - e) = e + 1 by omega]))
  have hpow_dvd : ∀ n : ℕ, 1 ≤ n → n ≤ k → ∀ i j : Fin (Dk - 1),
      (W ^ n) i j ≠ 0 → n < k ∧ p ^ n ∣ (i.val + 1) := fun n => by
    induction n with
    | zero => intro h; omega
    | succ n ih =>
        intro _ hnk i j hne
        rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
        · rw [pow_one] at hne
          exact hstep_dvd 0 (by omega) i j (by simp) hne
        · rw [pow_succ', Matrix.mul_apply] at hne
          have hex : ∃ l : Fin (Dk - 1), W i l * (W ^ n) l j ≠ 0 := by
            by_contra hall; push_neg at hall
            exact hne (Finset.sum_eq_zero fun l _ => hall l)
          rcases hex with ⟨l, hl⟩
          have ⟨hn_lt, hl_dvd⟩ := ih (by omega) (by omega) l j (right_ne_zero_of_mul hl)
          exact hstep_dvd n hn_lt i l hl_dvd (left_ne_zero_of_mul hl)
  ext i j
  by_contra hne
  exact (Nat.lt_irrefl k) (hpow_dvd k hk le_rfl i j hne).1

/-! ## 2. Bessel Inequality & Exact Primitive Shell Energy Cascade -/

/-- Finite orthonormal-row Bessel inequality: `∑_{t ∈ S} ‖∑_{s ∈ T} U_{t,s} v_s‖² ≤ ∑_{s ∈ T} ‖v_s‖²`. -/
private lemma orthonormal_rows_bessel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (U : α → β → ℂ) (v : β → ℂ)
    (horth : ∀ t₁ ∈ S, ∀ t₂ ∈ S,
      ∑ s ∈ T, U t₁ s * star (U t₂ s) = if t₁ = t₂ then 1 else 0) :
    ∑ t ∈ S, ‖∑ s ∈ T, U t s * v s‖ ^ 2 ≤ ∑ s ∈ T, ‖v s‖ ^ 2 := by
  let c : α → ℂ := fun t => ∑ s ∈ T, U t s * v s
  have hnn : 0 ≤ ∑ s ∈ T, (‖v s - ∑ t ∈ S, c t * star (U t s)‖ ^ 2) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ s ∈ T, ((‖v s - ∑ t ∈ S, c t * star (U t s)‖ ^ 2 : ℝ) : ℂ) =
      (∑ s ∈ T, ((‖v s‖ ^ 2 : ℝ) : ℂ)) - ∑ t ∈ S, ((‖c t‖ ^ 2 : ℝ) : ℂ) := by
    have hns : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
      rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
    simp_rw [hns]
    have hterm : ∀ s ∈ T,
        (v s - ∑ t ∈ S, c t * star (U t s)) * star (v s - ∑ t ∈ S, c t * star (U t s)) =
          v s * star (v s) -
          (∑ t ∈ S, c t * star (U t s * v s)) -
          (∑ t ∈ S, star (c t) * (U t s * v s)) +
          ∑ t₁ ∈ S, ∑ t₂ ∈ S, (c t₁ * star (c t₂)) * (U t₂ s * star (U t₁ s)) := fun s _ => by
      have hstar_sum : star (∑ t ∈ S, c t * star (U t s)) = ∑ t ∈ S, star (c t) * U t s := by
        rw [star_sum]
        exact Finset.sum_congr rfl fun t _ => by rw [star_mul', star_star, mul_comm]
      rw [star_sub, hstar_sum]
      have h1 : (∑ t ∈ S, c t * star (U t s)) * star (v s) = ∑ t ∈ S, c t * star (U t s * v s) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by simp only [star_mul']; ring
      have h2 : v s * ∑ t ∈ S, star (c t) * U t s = ∑ t ∈ S, star (c t) * (U t s * v s) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      have h3 : (∑ t₁ ∈ S, c t₁ * star (U t₁ s)) * (∑ t₂ ∈ S, star (c t₂) * U t₂ s) =
          ∑ t₁ ∈ S, ∑ t₂ ∈ S, (c t₁ * star (c t₂)) * (U t₂ s * star (U t₁ s)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t₂ _ => by ring
      linear_combination -h1 - h2 + h3
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib]
    have hA : ∑ s ∈ T, ∑ t ∈ S, c t * star (U t s * v s) = ∑ t ∈ S, c t * star (c t) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => by
        rw [← Finset.mul_sum]; dsimp [c]; rw [map_sum]
    have hB : ∑ s ∈ T, ∑ t ∈ S, star (c t) * (U t s * v s) = ∑ t ∈ S, c t * star (c t) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => by
        rw [← Finset.mul_sum]; dsimp [c]; ring
    have hC : ∑ s ∈ T, ∑ t₁ ∈ S, ∑ t₂ ∈ S, (c t₁ * star (c t₂)) * (U t₂ s * star (U t₁ s)) =
        ∑ t ∈ S, c t * star (c t) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
      rw [Finset.sum_comm]
      have hin : ∀ t₂ ∈ S, ∑ s ∈ T, (c t₁ * star (c t₂)) * (U t₂ s * star (U t₁ s)) =
          if t₂ = t₁ then c t₁ * star (c t₁) else 0 := fun t₂ ht₂ => by
        rw [← Finset.mul_sum, horth t₂ ht₂ t₁ ht₁]; split_ifs with he
        · subst he; ring
        · ring
      rw [Finset.sum_congr rfl hin]; simp [ht₁]
    rw [hA, hB, hC]; ring
  have hre := congrArg Complex.re hexp
  simp only [Complex.re_sum, Complex.sub_re, Complex.ofReal_re] at hre
  linarith

private lemma conductorShift_vanish_off_prim {p k t s : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k)
    (ht : t ∈ primFreqSetP p k)
    (hs : s ∈ Finset.range (Nat.totient (p ^ (k + 1))) \ primFreqSetP p (k + 1)) :
    conductorShiftMatrix p k c t s = 0 := by
  have ⟨hsr, hnot⟩ := Finset.mem_sdiff.mp hs
  have hdvd : p ∣ s := by
    by_contra hnd; apply hnot
    refine Finset.mem_filter.mpr ⟨hsr, ?_⟩
    unfold isPrimitiveFreqP; rw [ite_eq_right (by omega)]; exact ⟨Finset.mem_range.mp hsr, hnd⟩
  exact conductorShiftMatrix_prim_vanishes_on_imprim hp hp_odd hc hord2 hk
    (Finset.mem_filter.mp ht).2 hdvd

private lemma primShell_conductorShift_orth {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k)
    {t₁ t₂ : ℕ} (ht₁ : t₁ ∈ primFreqSetP p k) (ht₂ : t₂ ∈ primFreqSetP p k) :
    ∑ s ∈ primFreqSetP p (k + 1),
      (((Real.sqrt (p : ℝ) : ℝ) : ℂ) * conductorShiftMatrix p k c t₁ s) *
        star (((Real.sqrt (p : ℝ) : ℝ) : ℂ) * conductorShiftMatrix p k c t₂ s) =
      if t₁ = t₂ then 1 else 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hS_lt : ∀ t ∈ primFreqSetP p k, t < Nat.totient (p ^ k) :=
    fun t ht => Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  have hsub : primFreqSetP p (k + 1) ⊆ Finset.range (Nat.totient (p ^ (k + 1))) :=
    Finset.filter_subset _ _
  have hfull := conductorShiftMatrix_row_orthogonality hp hp_odd hc hord2 hk (hS_lt t₁ ht₁) (hS_lt t₂ ht₂)
  have hsplit := Finset.sum_sdiff hsub
    (f := fun s => conductorShiftMatrix p k c t₁ s * star (conductorShiftMatrix p k c t₂ s))
  have hzero : ∑ s ∈ Finset.range (Nat.totient (p ^ (k + 1))) \ primFreqSetP p (k + 1),
      conductorShiftMatrix p k c t₁ s * star (conductorShiftMatrix p k c t₂ s) = 0 :=
    Finset.sum_eq_zero fun s hs => by
      rw [conductorShift_vanish_off_prim hp hp_odd hc hord2 hk ht₁ hs, zero_mul]
  rw [hzero, zero_add] at hsplit
  have hC_eq := hsplit.trans hfull
  calc _ = (((Real.sqrt (p : ℝ)) ^ 2 : ℝ) : ℂ) *
            ∑ s ∈ primFreqSetP p (k + 1),
              conductorShiftMatrix p k c t₁ s * star (conductorShiftMatrix p k c t₂ s) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by
              rw [star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    _ = ((p : ℝ) : ℂ) * (if t₁ = t₂ then (1 / (p : ℂ)) else 0) := by
          rw [Real.sq_sqrt hp_pos.le, hC_eq]
    _ = if t₁ = t₂ then 1 else 0 := by
          split_ifs with he
          · push_cast; field_simp [show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne_zero]
          · simp

private lemma primShell_row_norm_sq {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hα : 0 < α) (hμ : 0 < μ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hk : 1 ≤ k) {t : ℕ} (ht : t ∈ primFreqSetP p k) :
    ‖∑ s ∈ primFreqSetP p (k + 1),
        (((Real.sqrt (p : ℝ) : ℝ) : ℂ) * conductorShiftMatrix p k c t s) *
          dirichletHatP p (k + 1) (σ (k + 1)) s‖ ^ 2 =
      (μ ^ 2 / (p : ℝ) ^ (2 * α - 1)) *
        ‖(((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2‖ ^ 2 * ‖dirichletHatP p k (σ k) t‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsub : primFreqSetP p (k + 1) ⊆ Finset.range (Nat.totient (p ^ (k + 1))) :=
    Finset.filter_subset _ _
  have hsplit := Finset.sum_sdiff hsub
    (f := fun s => conductorShiftMatrix p k c t s * dirichletHatP p (k + 1) (σ (k + 1)) s)
  have hz : ∑ s ∈ Finset.range (Nat.totient (p ^ (k + 1))) \ primFreqSetP p (k + 1),
      conductorShiftMatrix p k c t s * dirichletHatP p (k + 1) (σ (k + 1)) s = 0 :=
    Finset.sum_eq_zero fun s hs => by
      rw [conductorShift_vanish_off_prim hp hp_odd hc hord2 hk ht hs, zero_mul]
  rw [hz, zero_add] at hsplit
  have hfact1 := (dirichletHat_sigma_eq_mul hp hp_odd hord2 hα hμ heq hk t).2
  have hfact2 := dirichletHat_tau_eq_sum_conductorShift (σ := σ) hp hp_odd hc hord2 hα hμ hk t
  have hfact := hfact1.symm.trans hfact2
  set cSqrt : ℂ := ((Real.sqrt (p : ℝ) : ℝ) : ℂ)
  set cMu : ℂ := ((μ / (p : ℝ) ^ α : ℝ) : ℂ)
  have hsum_eq : ∑ s ∈ primFreqSetP p (k + 1),
      (cSqrt * conductorShiftMatrix p k c t s) *
        dirichletHatP p (k + 1) (σ (k + 1)) s =
      cSqrt * (cMu * ((((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2) *
        dirichletHatP p k (σ k) t) := by
    have hmul_out : ∑ s ∈ primFreqSetP p (k + 1),
        (cSqrt * conductorShiftMatrix p k c t s) *
          dirichletHatP p (k + 1) (σ (k + 1)) s =
        cSqrt * ∑ s ∈ primFreqSetP p (k + 1),
          conductorShiftMatrix p k c t s * dirichletHatP p (k + 1) (σ (k + 1)) s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [hmul_out, hsplit]
    exact congrArg (cSqrt * ·) hfact.symm
  rw [hsum_eq, norm_mul, norm_mul, norm_mul,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_of_nonneg (by positivity : 0 ≤ μ / (p : ℝ) ^ α),
      mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp_pos.le, div_pow]
  have hpp : (p : ℝ) * (μ ^ 2 / ((p : ℝ) ^ α) ^ 2) = μ ^ 2 / (p : ℝ) ^ (2 * α - 1) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ α) 2, ← Real.rpow_mul hp_pos.le,
        show α * (2 : ℕ) = 2 * α by push_cast; ring,
        Real.rpow_sub hp_pos, Real.rpow_one]
    field_simp [hp_pos.ne', (Real.rpow_pos_of_pos hp_pos (2 * α)).ne']
  calc (p : ℝ) * (μ ^ 2 / ((p : ℝ) ^ α) ^ 2 * ‖(((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2‖ ^ 2 *
          ‖dirichletHatP p k (σ k) t‖ ^ 2)
      = ((p : ℝ) * (μ ^ 2 / ((p : ℝ) ^ α) ^ 2)) *
          ‖(((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2‖ ^ 2 * ‖dirichletHatP p k (σ k) t‖ ^ 2 := by ring
    _ = _ := by rw [hpp]

/-- **Weighted & Uniform Primitive Shell Energy Cascade (`0` Axioms).** -/
theorem primShellEnergy_cascade {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hα : 0 < α) (hμ : 0 < μ)
    (heq : ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hk : 1 ≤ k) :
    let m₁ : ℝ := μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α
    (μ ^ 2 / (p : ℝ) ^ (2 * α - 1)) *
      ∑ t ∈ primFreqSetP p k,
        ‖(((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2‖ ^ 2 * ‖dirichletHatP p k (σ k) t‖ ^ 2 ≤
      primShellEnergy p (k + 1) σ ∧
    (p : ℝ) * m₁ ^ 2 * primShellEnergy p k σ ≤ primShellEnergy p (k + 1) σ := by
  intro m₁
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hbessel := orthonormal_rows_bessel (primFreqSetP p k) (primFreqSetP p (k + 1))
    (fun t s => ((Real.sqrt (p : ℝ) : ℝ) : ℂ) * conductorShiftMatrix p k c t s)
    (fun s => dirichletHatP p (k + 1) (σ (k + 1)) s)
    (fun _ ht₁ _ ht₂ => primShell_conductorShift_orth hp hp_odd hc hord2 hk ht₁ ht₂)
  have hw : (μ ^ 2 / (p : ℝ) ^ (2 * α - 1)) *
      ∑ t ∈ primFreqSetP p k,
        ‖(((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2‖ ^ 2 * ‖dirichletHatP p k (σ k) t‖ ^ 2 ≤
      primShellEnergy p (k + 1) σ := by
    rw [Finset.mul_sum]
    have hlhs := Finset.sum_congr rfl fun t ht =>
      (by rw [primShell_row_norm_sq hp hp_odd hc hord2 hα hμ heq hk ht]; ring :
        (μ ^ 2 / (p : ℝ) ^ (2 * α - 1)) *
          (‖(((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2‖ ^ 2 * ‖dirichletHatP p k (σ k) t‖ ^ 2) =
          ‖∑ s ∈ primFreqSetP p (k + 1),
            (((Real.sqrt (p : ℝ) : ℝ) : ℂ) * conductorShiftMatrix p k c t s) *
              dirichletHatP p (k + 1) (σ (k + 1)) s‖ ^ 2)
    rw [hlhs]; exact hbessel
  refine ⟨hw, le_trans ?_ hw⟩
  have hcoef_eq : (p : ℝ) * m₁ ^ 2 = (μ ^ 2 / (p : ℝ) ^ (2 * α - 1)) * ((2 : ℝ) ^ α - 1) ^ 2 := by
    dsimp [m₁]; rw [div_pow, mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ α) 2,
      ← Real.rpow_mul hp_pos.le, show α * (2 : ℕ) = 2 * α by push_cast; ring,
      Real.rpow_sub hp_pos, Real.rpow_one]
    field_simp [hp_pos.ne', (Real.rpow_pos_of_pos hp_pos (2 * α)).ne']
  rw [hcoef_eq, mul_assoc, primShellEnergy, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
  have hlb : (2 : ℝ) ^ α - 1 ≤ ‖(((2 : ℝ) ^ α : ℝ) : ℂ) - dirichletCharP p k t 2‖ := by
    have htri := norm_sub_norm_le (((2 : ℝ) ^ α : ℝ) : ℂ) (dirichletCharP p k t 2)
    rw [Complex.norm_of_nonneg (by linarith), dirichletCharP, cycRoot_norm] at htri
    exact htri
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hlb 2) (sq_nonneg _)

/-- Sharp `p = 3, α = 1` level-1-to-2 boost: `E_prim(2) ≥ 3 * μ² * E_prim(1)`. -/
theorem p3_alpha1_primShellEnergy_boost {c : ℤ} {μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hμ : 0 < μ)
    (heq : ∀ u ∈ coprimeModP 3 1,
      ((3 : ℝ) / 2) ^ (1 : ℝ) / μ * σ 2 (oddChildModP 3 c 2 u) +
        (2 : ℝ) ^ (-(1 : ℝ)) * σ 1 (div2ModP 3 1 u) = σ 1 u) :
    3 * μ ^ 2 * primShellEnergy 3 1 σ ≤ primShellEnergy 3 2 σ := by
  have hord2 : orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) := by
    have hdvd : orderOf (2 : ZMod (3 ^ 2)) ∣ 6 :=
      orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod (3 ^ 2)) ^ 6 = 1)
    have hpos : 0 < orderOf (2 : ZMod (3 ^ 2)) := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hne1 : orderOf (2 : ZMod (3 ^ 2)) ≠ 1 := fun h => by
      have := pow_orderOf_eq_one (2 : ZMod (3 ^ 2)); rw [h] at this; revert this; decide
    have hne2 : orderOf (2 : ZMod (3 ^ 2)) ≠ 2 := fun h => by
      have := pow_orderOf_eq_one (2 : ZMod (3 ^ 2)); rw [h] at this; revert this; decide
    have hne3 : orderOf (2 : ZMod (3 ^ 2)) ≠ 3 := fun h => by
      have := pow_orderOf_eq_one (2 : ZMod (3 ^ 2)); rw [h] at this; revert this; decide
    have hle : orderOf (2 : ZMod (3 ^ 2)) ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    have hmem : orderOf (2 : ZMod (3 ^ 2)) = 6 := by
      have := Nat.dvd_of_mod_eq_zero (Nat.mod_eq_zero_of_dvd hdvd)
      interval_cases orderOf (2 : ZMod (3 ^ 2)) <;> omega
    omega
  have hw := (primShellEnergy_cascade (p := 3) (k := 1) (c := c) (α := 1) (μ := μ)
    (by decide) (by decide) hc hord2 (by norm_num) hμ heq le_rfl).1
  have hset : primFreqSetP 3 1 = {1} := by
    ext t; simp [primFreqSetP, isPrimitiveFreqP, Nat.totient_prime (by decide : Nat.Prime 3)]
    omega
  have hchi2 : dirichletCharP 3 1 1 2 = -1 := by
    rw [dirichletCharP_two_eq (by decide) (by decide) hord2 le_rfl,
        pow_one, Nat.totient_prime (by decide : Nat.Prime 3)]
    unfold cycRoot
    rw [show (3 - 1 : ℕ) = 2 by decide]
    simp only [Nat.cast_one, Int.cast_one, mul_one]
    rw [show -(2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) =
        -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
  rw [hset, Finset.sum_singleton, hchi2] at hw
  have hnorm : ‖(((2 : ℝ) ^ (1 : ℝ) : ℝ) : ℂ) - (-1 : ℂ)‖ ^ 2 = 9 := by norm_num
  rw [hnorm] at hw
  have hE1 : primShellEnergy 3 1 σ = ‖dirichletHatP 3 1 (σ 1) 1‖ ^ 2 := by
    unfold primShellEnergy; rw [hset, Finset.sum_singleton]
  rw [hE1]
  have hcoef : (μ ^ 2 / (3 : ℝ) ^ (2 * (1 : ℝ) - 1)) * 9 = 3 * μ ^ 2 := by norm_num; ring
  calc 3 * μ ^ 2 * ‖dirichletHatP 3 1 (σ 1) 1‖ ^ 2
      = (μ ^ 2 / (3 : ℝ) ^ (2 * (1 : ℝ) - 1)) * (9 * ‖dirichletHatP 3 1 (σ 1) 1‖ ^ 2) := by
          rw [← mul_assoc, hcoef]
    _ ≤ primShellEnergy 3 2 σ := hw

/-- **Locally-Constant Haar Rigidity (`0` Axioms).**
If all primitive shells above level `K` vanish, then `σ = haarProbSystem p` and
`μ = kirchhoffLamP p α`. -/
theorem locally_constant_haar_rigidity {p : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hα : 0 < α) (hμ : 0 < μ) (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    (hloc : ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, K < m → primShellEnergy p m σ = 0) :
    (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k, σ k u = haarProbSystem p k u) ∧
    μ = kirchhoffLamP p α := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hm1_pos : 0 < μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α := by positivity
  obtain ⟨K, hK1, hK⟩ := hloc
  have hE_zero : ∀ m : ℕ, 1 ≤ m → primShellEnergy p m σ = 0 := by
    intro m hm
    by_cases hgt : K < m
    · exact hK m hgt
    · have hdown : ∀ d : ℕ, d ≤ K → primShellEnergy p (K + 1 - d) σ = 0 := fun d => by
        induction d with
        | zero => intro _; exact hK (K + 1) (by omega)
        | succ d ih =>
            intro hdk
            have h1 : 1 ≤ K - d := by omega
            have hcas := (primShellEnergy_cascade hp hp_odd hc hord2 hα hμ (heq (K - d) h1) h1).2
            rw [show K - d + 1 = K + 1 - d by omega, ih (by omega)] at hcas
            have hnn : 0 ≤ primShellEnergy p (K - d) σ :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hcp : 0 < (p : ℝ) * (μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α) ^ 2 := by positivity
            have he0 : primShellEnergy p (K - d) σ = 0 := by nlinarith
            simpa [show K + 1 - (d + 1) = K - d by omega] using he0
      have := hdown (K + 1 - m) (by omega)
      rwa [show K + 1 - (K + 1 - m) = m by omega] at this
  have hhat_prim_zero : ∀ m : ℕ, 1 ≤ m → ∀ t ∈ primFreqSetP p m, dirichletHatP p m (σ m) t = 0 := by
    intro m hm t ht
    have hs := hE_zero m hm
    have hnn : ∀ s ∈ primFreqSetP p m, 0 ≤ ‖dirichletHatP p m (σ m) s‖ ^ 2 := fun _ _ => sq_nonneg _
    have h0 : ‖dirichletHatP p m (σ m) t‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs t ht
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hpull : ∀ k t : ℕ, 1 ≤ k →
      dirichletHatP p (k + 1) (σ (k + 1)) (p * t) = dirichletHatP p k (σ k) t := fun k t hk => by
    unfold dirichletHatP
    have hchar_eq : ∀ r ∈ coprimeModP p (k + 1),
        dirichletCharP p (k + 1) (p * t) r = dirichletCharP p k t (r % p ^ k) := fun r hr => by
      have hrel := totient_prime_pow_succ hp hk
      have hDk_pos : 0 < Nat.totient (p ^ k) := Nat.totient_pos.mpr (pow_pos hp.pos k)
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
  have hhat_zero : ∀ k : ℕ, 1 ≤ k → ∀ t : ℕ, 0 < t → t < Nat.totient (p ^ k) →
      dirichletHatP p k (σ k) t = 0 := fun k => by
    induction k with
    | zero => intro h; omega
    | succ k ih =>
        intro _ t ht0 ht
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · exact hhat_prim_zero 1 le_rfl t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, by
            unfold isPrimitiveFreqP; rw [if_pos rfl]
            rw [pow_one, Nat.totient_prime hp] at ht; exact ⟨ht0, ht⟩⟩)
        · by_cases hpd : p ∣ t
          · rcases hpd with ⟨t', rfl⟩
            rw [hpull k t' hk_pos]
            have hrel := totient_prime_pow_succ hp hk_pos
            exact ih hk_pos t' (Nat.pos_of_mul_pos_left ht0) (by rw [hrel] at ht; nlinarith [hp.pos])
          · exact hhat_prim_zero (k + 1) (by omega) t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, by
              unfold isPrimitiveFreqP; rw [if_neg (by omega)]; exact ⟨ht, hpd⟩⟩)
  have hsig_haar : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k, σ k u = haarProbSystem p k u := by
    intro k hk u hu
    have hinv := dirichlet_fourier_inversion (f := σ k) hp hp_odd hord2 hk hu
    have hD_pos : 0 < Nat.totient (p ^ k) := Nat.totient_pos.mpr (pow_pos hp.pos k)
    have hsum : ∑ s ∈ Finset.range (Nat.totient (p ^ k)),
        dirichletHatP p k (σ k) s * star (dirichletCharP p k s u) = 1 := by
      have honly : ∀ s ∈ Finset.range (Nat.totient (p ^ k)),
          dirichletHatP p k (σ k) s * star (dirichletCharP p k s u) =
            if s = 0 then 1 else 0 := fun s hs => by
        by_cases hs0 : s = 0
        · subst hs0; rw [if_pos rfl]
          unfold dirichletHatP dirichletCharP
          simp only [Nat.cast_zero, zero_mul, cycRoot_zero, mul_one, star_one]
          exact_mod_cast hproj.sum_one k hk
        · rw [if_neg hs0, hhat_zero k hk s (by omega) (Finset.mem_range.mp hs), zero_mul]
      rw [Finset.sum_congr rfl honly]; simp [hD_pos]
    rw [hsum, mul_one] at hinv
    have hreal : σ k u = 1 / (Nat.totient (p ^ k) : ℝ) := by
      have := congrArg Complex.re hinv
      simpa [Complex.div_ofReal_re] using this
    rw [hreal]; unfold haarProbSystem; rw [card_coprimeModP_eq_totient hp hk]
  refine ⟨hsig_haar, ?_⟩
  have h1mem : 1 ∈ coprimeModP p 1 := coprimeModP_mem_iff.mpr ⟨by
    rw [pow_one]; have := hp.two_le; omega, by
    rw [Nat.mod_eq_of_lt (by have := hp.two_le; omega : 1 < p)]; decide⟩
  have he1 := heq 1 le_rfl 1 h1mem
  rw [hsig_haar 2 (by omega) _ (oddChildModP_mem_loc hp hp_odd hc (by omega)),
      hsig_haar 1 le_rfl _ (by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd le_rfl h1mem),
      hsig_haar 1 le_rfl 1 h1mem] at he1
  have hhaar := (haarProbSystem_isExactTwoMapEigenmeasure (c := c) (α := α) hp hp_odd hc hα).2 1 le_rfl 1 h1mem
  have hpos2 : 0 < haarProbSystem p 2 (oddChildModP p c 2 1) := by
    unfold haarProbSystem
    have := (coprimeModP_nonempty hp (by omega : 1 ≤ 2)).card_pos; positivity
  have hcoef_eq : ((p : ℝ) / 2) ^ α / μ = ((p : ℝ) / 2) ^ α / kirchhoffLamP p α := by
    have : ((p : ℝ) / 2) ^ α / μ * haarProbSystem p 2 (oddChildModP p c 2 1) =
        ((p : ℝ) / 2) ^ α / kirchhoffLamP p α * haarProbSystem p 2 (oddChildModP p c 2 1) := by
      linarith
    exact mul_right_cancel₀ hpos2.ne' this
  have hnum_ne : ((p : ℝ) / 2) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by positivity) α).ne'
  have hlam_pos : 0 < kirchhoffLamP p α := by unfold kirchhoffLamP; positivity
  have := congrArg (fun x => x⁻¹) (mul_left_cancel₀ hnum_ne (by
    simpa [div_eq_mul_inv] using hcoef_eq))
  simpa using this

end

end CollatzAnalytic.KrasikovConductorCascadeBase

/- APAF Bioinformatics | KrasikovConductorCascadeBase.lean | Approved | 2026-12-24 -/
