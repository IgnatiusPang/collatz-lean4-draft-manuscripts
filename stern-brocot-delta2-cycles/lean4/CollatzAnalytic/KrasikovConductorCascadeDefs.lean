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

end

end CollatzAnalytic.KrasikovConductorCascadeBase

/- APAF Bioinformatics | KrasikovConductorCascadeDefs.lean | Approved | 2026-12-26 -/
