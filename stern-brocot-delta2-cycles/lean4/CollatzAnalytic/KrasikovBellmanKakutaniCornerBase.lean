/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovBellmanMultiScaleTowerAndSpreadExponentCore

/-!
# Profinite Kakutani Corner Fixed-Point Tower & Linear Density Growth (`#660` Base)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) laws across **all** odd primes `p ≥ 3`,
`p ∤ c`, and `α > 0` (zero `orderOf` hypothesis; covers dead-coset primes such as `p = 7`):

1. `kakutaniCornerModP` (`(p - 2) * y_* ≡ -c [ZMOD p^k]`), `kakutaniCornerModP_mem`,
   and `kakutaniCornerModP_mod_pred`.
2. `oddChildModP_kakutaniCornerModP_eq`: exact self-fixed odd-child lift
   `oddChildModP p c (k + 1) (kakutaniCornerModP p c k) = kakutaniCornerModP p c (k + 1)`.
3. `klCycleSum_kakutaniCorner_ge` and `normalizedSyracuseDensity_kakutaniCorner_ge`:
   `((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) ^ M ≤ normalizedSyracuseDensity p c α M (y_*(M + 1))`.
4. `kakutani_growth_base_gt_one_iff`:
   `1 < p * (1 - 2^{-α}) ↔ log (p / (p - 1)) / log 2 < α`.
-/

namespace CollatzAnalytic.KrasikovBellmanKakutaniCornerBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovGeneralWeightLogRatioBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase

/-! ## 1. Profinite Kakutani Corner Fixed-Point Tower -/

/-- Canonical residue of `-c * (p - 2)⁻¹` modulo `p ^ k`. -/
def kakutaniCornerModP (p : ℕ) (c : ℤ) (k : ℕ) : ℕ :=
  (((-c) * Nat.gcdA (p - 2) (p ^ k)) % ((p ^ k : ℕ) : ℤ)).toNat

lemma coprime_sub_two_pow_p {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (k : ℕ) :
    Nat.Coprime (p - 2) (p ^ k) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hndvd : ¬ p ∣ (p - 2) := by
    intro h
    have h2 : p ∣ 2 := by
      have hsub : p - (p - 2) = 2 := by omega
      rw [← hsub]; exact Nat.dvd_sub (dvd_refl p) h
    have := Nat.le_of_dvd (by norm_num) h2; omega
  exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k

private lemma kakutaniCornerModP_cast_eq {p : ℕ} {c : ℤ} {k : ℕ} (hp : p.Prime) :
    (kakutaniCornerModP p c k : ℤ) = ((-c) * Nat.gcdA (p - 2) (p ^ k)) % ((p ^ k : ℕ) : ℤ) := by
  unfold kakutaniCornerModP
  have hpos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')

lemma kakutaniCornerModP_lt {p : ℕ} {c : ℤ} {k : ℕ} (hp : p.Prime) :
    kakutaniCornerModP p c k < p ^ k := by
  have hpos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have hlt : (kakutaniCornerModP p c k : ℤ) < ((p ^ k : ℕ) : ℤ) := by
    rw [kakutaniCornerModP_cast_eq hp]; exact Int.emod_lt_of_pos _ hpos
  exact_mod_cast hlt

lemma kakutaniCornerModP_congr {p : ℕ} {c : ℤ} {k : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) :
    ((p - 2 : ℕ) : ℤ) * (kakutaniCornerModP p c k : ℤ) ≡ -c [ZMOD ((p ^ k : ℕ) : ℤ)] := by
  have hgcd : (1 : ℤ) = ((p - 2 : ℕ) : ℤ) * Nat.gcdA (p - 2) (p ^ k) +
      ((p ^ k : ℕ) : ℤ) * Nat.gcdB (p - 2) (p ^ k) := by
    have h := Nat.gcd_eq_gcd_ab (p - 2) (p ^ k)
    rwa [(coprime_sub_two_pow_p hp hp_odd k).gcd_eq_one, Nat.cast_one] at h
  have h1 : (kakutaniCornerModP p c k : ℤ) ≡ (-c) * Nat.gcdA (p - 2) (p ^ k)
      [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    rw [kakutaniCornerModP_cast_eq hp]; exact Int.mod_modEq _ _
  have h2 := h1.mul_left ((p - 2 : ℕ) : ℤ)
  have h3 : ((p - 2 : ℕ) : ℤ) * ((-c) * Nat.gcdA (p - 2) (p ^ k)) ≡ -c [ZMOD ((p ^ k : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨(-c) * Nat.gcdB (p - 2) (p ^ k), by linear_combination -c * hgcd⟩
  exact h2.trans h3

lemma kakutaniCornerModP_mem {p : ℕ} {c : ℤ} {k : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) :
    kakutaniCornerModP p c k ∈ coprimeModP p k := by
  refine coprimeModP_mem_iff.mpr ⟨kakutaniCornerModP_lt hp, ?_⟩
  intro hmod
  have hdvd_p : (p : ℤ) ∣ (kakutaniCornerModP p c k : ℤ) := by
    exact_mod_cast Nat.dvd_of_mod_eq_zero hmod
  have hcongr := (kakutaniCornerModP_congr (c := c) (k := k) hp hp_odd).of_dvd
    (show (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0))
  rcases Int.modEq_iff_dvd.mp hcongr with ⟨q, hq⟩
  rcases hdvd_p with ⟨t, ht⟩
  exact hc ⟨-(((p - 2 : ℕ) : ℤ) * t + q), by rw [ht] at hq; linarith⟩

lemma kakutaniCornerModP_mod_pred {p : ℕ} {c : ℤ} {k : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) :
    kakutaniCornerModP p c (k + 1) % p ^ k = kakutaniCornerModP p c k := by
  have h1 := (kakutaniCornerModP_congr (c := c) (k := k + 1) hp hp_odd).of_dvd
    (show ((p ^ k : ℕ) : ℤ) ∣ ((p ^ (k + 1) : ℕ) : ℤ) by
      exact_mod_cast pow_dvd_pow p (Nat.le_succ k))
  have h2 := kakutaniCornerModP_congr (c := c) (k := k) hp hp_odd
  rcases Int.modEq_iff_dvd.mp (h1.trans h2.symm) with ⟨q, hq⟩
  have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) ((p - 2 : ℕ) : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (coprime_sub_two_pow_p hp hp_odd k).symm
  have hdvd : ((p ^ k : ℕ) : ℤ) ∣
      ((kakutaniCornerModP p c k : ℤ) - (kakutaniCornerModP p c (k + 1) : ℤ)) :=
    hcop.dvd_of_dvd_mul_left ⟨q, by linarith⟩
  have hnat : kakutaniCornerModP p c (k + 1) % p ^ k = kakutaniCornerModP p c k % p ^ k :=
    Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd)
  rwa [Nat.mod_eq_of_lt (kakutaniCornerModP_lt hp)] at hnat

/-- **Theorem 1 (`oddChildModP_kakutaniCornerModP_eq`):**
Exact self-fixed odd-child lift across all odd primes `p ≥ 3`, `p ∤ c`, and `k ≥ 1`. -/
theorem oddChildModP_kakutaniCornerModP_eq {p : ℕ} {c : ℤ} {k : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (_hc : ¬ ((p : ℤ) ∣ c)) (_hk : 1 ≤ k) :
    oddChildModP p c (k + 1) (kakutaniCornerModP p c k) = kakutaniCornerModP p c (k + 1) := by
  have h1 := two_mul_oddChildModP_modEq_bm (p := p) (k := k + 1)
    (u := kakutaniCornerModP p c k) (c := c) hp hp_odd
  have hy_mod : (kakutaniCornerModP p c (k + 1) : ℤ) ≡ (kakutaniCornerModP p c k : ℤ)
      [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    refine Int.natCast_modEq_iff.mpr ?_
    change kakutaniCornerModP p c (k + 1) % p ^ k = kakutaniCornerModP p c k % p ^ k
    rw [kakutaniCornerModP_mod_pred hp hp_odd, Nat.mod_eq_of_lt (kakutaniCornerModP_lt hp)]
  have hp_mul : (p : ℤ) * (kakutaniCornerModP p c k : ℤ) ≡
      (p : ℤ) * (kakutaniCornerModP p c (k + 1) : ℤ) [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
    rcases Int.modEq_iff_dvd.mp hy_mod.symm with ⟨q, hq⟩
    refine Int.modEq_iff_dvd.mpr ⟨q, ?_⟩
    have hpow : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
      push_cast; rw [pow_succ']
    calc (p : ℤ) * (kakutaniCornerModP p c (k + 1) : ℤ) -
          (p : ℤ) * (kakutaniCornerModP p c k : ℤ)
        = (p : ℤ) * ((kakutaniCornerModP p c (k + 1) : ℤ) - (kakutaniCornerModP p c k : ℤ)) := by ring
      _ = (p : ℤ) * (((p ^ k : ℕ) : ℤ) * q) := by rw [hq]
      _ = ((p ^ (k + 1) : ℕ) : ℤ) * q := by rw [hpow]; ring
  have hcast_sub : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by
    have := hp.two_le; omega
  have hfix : (p : ℤ) * (kakutaniCornerModP p c (k + 1) : ℤ) + c ≡
      (2 : ℤ) * (kakutaniCornerModP p c (k + 1) : ℤ) [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
    have hc_y := kakutaniCornerModP_congr (c := c) (k := k + 1) hp hp_odd
    rw [hcast_sub] at hc_y
    rcases Int.modEq_iff_dvd.mp hc_y with ⟨q, hq⟩
    exact Int.modEq_iff_dvd.mpr ⟨q, by linarith⟩
  have h2eq : (2 : ℤ) * (oddChildModP p c (k + 1) (kakutaniCornerModP p c k) : ℤ) ≡
      (2 : ℤ) * (kakutaniCornerModP p c (k + 1) : ℤ) [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] :=
    (h1.trans (hp_mul.add_right c)).trans hfix
  rcases Int.modEq_iff_dvd.mp h2eq with ⟨q, hq⟩
  have hcop2 : IsCoprime ((p ^ (k + 1) : ℕ) : ℤ) (2 : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (coprime_two_pow_p hp_odd).symm
  have hdvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣
      ((kakutaniCornerModP p c (k + 1) : ℤ) -
        (oddChildModP p c (k + 1) (kakutaniCornerModP p c k) : ℤ)) :=
    hcop2.dvd_of_dvd_mul_left ⟨q, by linarith⟩
  have hnat : oddChildModP p c (k + 1) (kakutaniCornerModP p c k) % p ^ (k + 1) =
      kakutaniCornerModP p c (k + 1) % p ^ (k + 1) :=
    Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd)
  have hlt_l : oddChildModP p c (k + 1) (kakutaniCornerModP p c k) < p ^ (k + 1) :=
    (coprimeModP_mem_iff.mp (oddChildModP_mem hp hp_odd _hc (by omega))).1
  rwa [Nat.mod_eq_of_lt hlt_l, Nat.mod_eq_of_lt (kakutaniCornerModP_lt hp)] at hnat

/-! ## 2. Theorem 2: Exact Linear Syracuse Density Corner Growth & Phase Threshold -/

lemma klCycleSum_kakutaniCorner_ge {p k : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk : 1 ≤ k) (hα : 0 < α) (hf : ∀ u ∈ coprimeModP p k, 0 ≤ f u) :
    ((p : ℝ) / 2) ^ α * f (kakutaniCornerModP p c k) ≤
      klCycleSum p c (k + 1) α f (kakutaniCornerModP p c (k + 1)) := by
  have hyk := kakutaniCornerModP_mem (c := c) hp hp_odd hc hk
  have hyk1 := kakutaniCornerModP_mem (c := c) hp hp_odd hc (by omega : 1 ≤ k + 1)
  have hrec := klCycleSum_two_map_recurrence (c := c) (f := f) hp hp_odd (by omega : 1 ≤ k + 1) hα hyk1
  have hdual : dualCP p c (k + 1) f (kakutaniCornerModP p c (k + 1)) = f (kakutaniCornerModP p c k) := by
    rw [← oddChildModP_kakutaniCornerModP_eq hp hp_odd hc hk]
    exact dualCP_oddChildModP_eq hp hp_odd hk hyk
  have hnn : 0 ≤ (2 : ℝ) ^ (-α) * klCycleSum p c (k + 1) α f
      (mul2PowP p (k + 1) 1 (kakutaniCornerModP p c (k + 1))) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (klCycleSum_nonneg hp hα (by simpa [show k + 1 - 1 = k by omega] using hf) _)
  rw [hrec, hdual]
  linarith

/-- **Theorem 2a (`normalizedSyracuseDensity_kakutaniCorner_ge`):**
For every odd prime `p ≥ 3`, `p ∤ c`, `α > 0`, and `M : ℕ`,
`(p * (1 - 2^{-α})) ^ M ≤ normalizedSyracuseDensity p c α M (kakutaniCornerModP p c (M + 1))`. -/
theorem normalizedSyracuseDensity_kakutaniCorner_ge {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    ∀ M : ℕ, ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) ^ M ≤
      normalizedSyracuseDensity p c α M (kakutaniCornerModP p c (M + 1)) := by
  have hraw : ∀ M : ℕ, (((p : ℝ) / 2) ^ α) ^ M ≤
      klLiftIter p c α 1 (fun _ => 1) M (kakutaniCornerModP p c (M + 1)) := by
    intro M
    induction M with
    | zero => simp [klLiftIter]
    | succ M ih =>
        have hstep := klCycleSum_kakutaniCorner_ge (c := c) (k := M + 1)
          (f := klLiftIter p c α 1 (fun _ => 1) M) hp hp_odd hc (by omega) hα
          (fun u hu => klLiftIter_nonneg_on hp hα (fun _ _ => by norm_num) M u
            (by simpa [add_comm] using hu))
        have hwo_nn : 0 ≤ ((p : ℝ) / 2) ^ α := Real.rpow_nonneg (by positivity) _
        change (((p : ℝ) / 2) ^ α) ^ (M + 1) ≤
          klCycleSum p c (1 + M + 1) α (klLiftIter p c α 1 (fun _ => 1) M)
            (kakutaniCornerModP p c (M + 1 + 1))
        calc (((p : ℝ) / 2) ^ α) ^ (M + 1)
            = ((p : ℝ) / 2) ^ α * (((p : ℝ) / 2) ^ α) ^ M := by rw [pow_succ']
          _ ≤ ((p : ℝ) / 2) ^ α *
                klLiftIter p c α 1 (fun _ => 1) M (kakutaniCornerModP p c (M + 1)) :=
              mul_le_mul_of_nonneg_left ih hwo_nn
          _ ≤ klCycleSum p c (M + 1 + 1) α (klLiftIter p c α 1 (fun _ => 1) M)
                (kakutaniCornerModP p c (M + 1 + 1)) := hstep
          _ = klCycleSum p c (1 + M + 1) α (klLiftIter p c α 1 (fun _ => 1) M)
                (kakutaniCornerModP p c (M + 1 + 1)) := by rw [add_comm 1 M]
  intro M
  have hlam_pos := kirchhoffLamP_pos hp hα
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)]
  have hbase_eq : ((p : ℝ) / 2) ^ α / kirchhoffLamP p α = (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := by
    have h := half_p_rpow_div_one_sub hp hα
    field_simp [h1q_pos.ne', hlam_pos.ne'] at h ⊢
    linarith
  unfold normalizedSyracuseDensity
  rw [← hbase_eq, div_pow]
  exact div_le_div_of_nonneg_right (hraw M) (pow_nonneg hlam_pos.le M)

/-- **Theorem 2b (`kakutani_growth_base_gt_one_iff`):**
Exact Kakutani corner explosion threshold `s_sing(p) = log_2(p / (p - 1))`. -/
theorem kakutani_growth_base_gt_one_iff {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) :
    1 < (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) ↔
      Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2 < α := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have hneg : (2 : ℝ) ^ (-α) = ((2 : ℝ) ^ α)⁻¹ := Real.rpow_neg (by norm_num) α
  calc 1 < (p : ℝ) * (1 - (2 : ℝ) ^ (-α))
      ↔ (2 : ℝ) ^ (-α) < ((p : ℝ) - 1) / (p : ℝ) := by
          rw [lt_div_iff₀ hp_pos]; constructor <;> intro h <;> linarith
    _ ↔ (p : ℝ) / ((p : ℝ) - 1) < (2 : ℝ) ^ α := by
          rw [hneg]
          have := inv_lt_comm₀ h2a_pos (div_pos hp1_pos hp_pos)
          simpa [inv_div] using this
    _ ↔ Real.log ((p : ℝ) / ((p : ℝ) - 1)) < Real.log ((2 : ℝ) ^ α) :=
          (Real.log_lt_log_iff (div_pos hp_pos hp1_pos) h2a_pos).symm
    _ ↔ Real.log ((p : ℝ) / ((p : ℝ) - 1)) < α * Real.log 2 := by
          rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    _ ↔ Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2 < α :=
          (div_lt_iff₀ hlog2_pos).symm

end

end CollatzAnalytic.KrasikovBellmanKakutaniCornerBase

-- APAF Bioinformatics | KrasikovBellmanKakutaniCornerBase.lean | Approved | 2026-12-25
