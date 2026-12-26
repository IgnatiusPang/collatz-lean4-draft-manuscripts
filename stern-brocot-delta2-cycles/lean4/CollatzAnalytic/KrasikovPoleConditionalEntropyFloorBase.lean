/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovBellmanKakutaniCornerBase
import CollatzAnalytic.KrasikovDoobThermodynamicFreeEnergyBase
import CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase

/-!
# Cramer-Kakutani Pole Pullback & Conditional Digit-Entropy Base (`SB #679` Base)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
foundations across all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, and levels `M : ℕ` (parent level
`1 + M`, child level `1 + M + 1 ≥ 2`, avoiding `Nat` subtraction in statements):

1. **Exact two-map self-similar pullback** for both `normalizedSyracuseDensity` and
   `statSyracuseDensity`, plus exact off-shell `×2`-scaling.
2. **Kakutani pole and off-shell `×2⁻¹` preimage coordinates:** `kakutaniCornerModP p c k`
   (always on-shell; explicit `p = 3, c = 1` value `3^k - 1`, digit `j = 2` lift) and
   `poleHalfModP p c k := div2PowP p k 1 (kakutaniCornerModP p c k)` (always off-shell for all
   odd primes `p ≥ 3`, `p ∤ c`; explicit `p = 3, c = 1` value `(3^k - 1)/2`, digit `j = 1` lift).
3. **Positivity on the pole branch** for all odd primes (including dead-coset `p = 7`), exact
   martingale conditional child probability `condChildProb`, lower bound `1 - 2^{-α}`, and exact
   `×2`-permutation invariance of conditional missing-digit entropy on `poleHalfModP`.
4. **Pure-`Finset` binary-KL data-processing & algebraic Pinsker floors** for
   `missingDigitEntropy`, reusing `#667`'s `binary_kl_ge_two_mul_sq` directly.
-/

namespace CollatzAnalytic.KrasikovPoleConditionalEntropyFloorBase

noncomputable section

open scoped BigOperators Classical
open Real Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanKakutaniCornerBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovDoobThermodynamicFreeEnergyBase
open CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase

/-! ## 1. Exact Two-Map Self-Similar Pullback & Pole Positivity -/

/-- Exact ratio identity `((p / 2)^α) / λ_p(α) = p * (1 - 2^{-α})`. -/
lemma half_p_rpow_div_kirchhoffLamP {p : ℕ} {α : ℝ} (hp : p.Prime) (hα : 0 < α) :
    ((p : ℝ) / 2) ^ α / kirchhoffLamP p α = (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := by linarith
  have hpa_pos : (0 : ℝ) < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp_pos _
  unfold kirchhoffLamP
  rw [Real.div_rpow hp_pos.le (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_sub hp_pos, Real.rpow_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hp_pos.ne', h2a_pos.ne', hpa_pos.ne', (sub_pos.mpr h2a_gt1).ne']

/-- One-step recursion for `normalizedSyracuseDensity`. -/
lemma normalizedSyracuseDensity_succ {p M r : ℕ} {c : ℤ} {α : ℝ} :
    normalizedSyracuseDensity p c α (M + 1) r =
      klCycleSum p c (1 + M + 1) α (normalizedSyracuseDensity p c α M) r /
        kirchhoffLamP p α := by
  unfold normalizedSyracuseDensity
  have hfun : (fun u => klLiftIter p c α 1 (fun _ => 1) M u / (kirchhoffLamP p α) ^ M) =
      fun u => ((kirchhoffLamP p α) ^ M)⁻¹ * klLiftIter p c α 1 (fun _ => 1) M u := by
    funext u; ring
  rw [hfun, klCycleSum_const_mul, pow_succ]
  change klCycleSum p c (1 + M + 1) α (klLiftIter p c α 1 (fun _ => 1) M) r /
      ((kirchhoffLamP p α) ^ M * kirchhoffLamP p α) = _
  field_simp

/-- Two-map self-similar pullback for `klCycleSum / λ_p(α)` on any level `1 + M + 1`. -/
theorem klCycleSum_div_kirchhoffLamP_two_map {p M r : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hr : r ∈ coprimeModP p (1 + M + 1)) :
    klCycleSum p c (1 + M + 1) α f r / kirchhoffLamP p α =
      (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * dualCP p c (1 + M + 1) f r +
        (2 : ℝ) ^ (-α) *
          (klCycleSum p c (1 + M + 1) α f (mul2PowP p (1 + M + 1) 1 r) / kirchhoffLamP p α) := by
  have hrec := klCycleSum_two_map_recurrence (c := c) (f := f) hp hp_odd
    (k := 1 + M + 1) (by omega) hα hr
  rw [hrec, add_div, add_comm, mul_div_right_comm, half_p_rpow_div_kirchhoffLamP hp hα, mul_div_assoc]

/-- Exact two-map self-similar pullback for `normalizedSyracuseDensity`. -/
theorem normalizedSyracuseDensity_two_map_pullback {p M r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hr : r ∈ coprimeModP p (1 + M + 1)) :
    normalizedSyracuseDensity p c α (M + 1) r =
      (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) *
          dualCP p c (1 + M + 1) (normalizedSyracuseDensity p c α M) r +
        (2 : ℝ) ^ (-α) *
          normalizedSyracuseDensity p c α (M + 1) (mul2PowP p (1 + M + 1) 1 r) := by
  rw [normalizedSyracuseDensity_succ, klCycleSum_div_kirchhoffLamP_two_map hp hp_odd hα hr,
      ← normalizedSyracuseDensity_succ]

/-- Exact two-map self-similar pullback for `statSyracuseDensity`. -/
theorem statSyracuseDensity_two_map_pullback {p M r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hr : r ∈ coprimeModP p (1 + M + 1)) :
    statSyracuseDensity p c α (M + 1) r =
      (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) *
          dualCP p c (1 + M + 1) (statSyracuseDensity p c α M) r +
        (2 : ℝ) ^ (-α) *
          statSyracuseDensity p c α (M + 1) (mul2PowP p (1 + M + 1) 1 r) := by
  rw [statSyracuseDensity_succ, klCycleSum_div_kirchhoffLamP_two_map hp hp_odd hα hr,
      ← statSyracuseDensity_succ]

/-- Exact off-shell `×2`-scaling for `statSyracuseDensity`. -/
theorem statSyracuseDensity_off_shell_mul2_eq {p M r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hr : r ∈ coprimeModP p (1 + M + 1))
    (hoff : r ∉ oddChildLevel2Shell p c (1 + M)) :
    statSyracuseDensity p c α (M + 1) r =
      (2 : ℝ) ^ (-α) * statSyracuseDensity p c α (M + 1) (mul2PowP p (1 + M + 1) 1 r) := by
  rw [statSyracuseDensity_two_map_pullback hp hp_odd hα hr,
      dualCP_eq_zero_of_not_mem_shell hp hp_odd hc (B := 1 + M) (by omega) hoff,
      mul_zero, zero_add]

/-- One-step Kakutani corner growth for `statSyracuseDensity` (holds for ALL odd primes,
including dead-coset primes such as `p = 7`). -/
theorem statSyracuseDensity_kakutaniCorner_step_ge {p M : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) *
        statSyracuseDensity p c α M (kakutaniCornerModP p c (1 + M)) ≤
      statSyracuseDensity p c α (M + 1) (kakutaniCornerModP p c (1 + M + 1)) := by
  have hy_k := kakutaniCornerModP_mem (c := c) hp hp_odd hc (k := 1 + M) (by omega)
  have hy_k1 := kakutaniCornerModP_mem (c := c) hp hp_odd hc (k := 1 + M + 1) (by omega)
  have hdual : dualCP p c (1 + M + 1) (statSyracuseDensity p c α M) (kakutaniCornerModP p c (1 + M + 1)) =
      statSyracuseDensity p c α M (kakutaniCornerModP p c (1 + M)) := by
    rw [← oddChildModP_kakutaniCornerModP_eq hp hp_odd hc (k := 1 + M) (by omega)]
    exact dualCP_oddChildModP_eq hp hp_odd (B := 1 + M) (by omega) hy_k
  rw [statSyracuseDensity_two_map_pullback hp hp_odd hα hy_k1, hdual]
  have hnn : 0 ≤ (2 : ℝ) ^ (-α) *
      statSyracuseDensity p c α (M + 1)
        (mul2PowP p (1 + M + 1) 1 (kakutaniCornerModP p c (1 + M + 1))) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (statSyracuseDensity_nonneg_on hp hα (mul2PowP_mem hp hp_odd (by omega) hy_k1))
  linarith

/-- Level-`0` stationary seed mass at the Kakutani corner is uniformly bounded below by `1 - 2^{-α}`. -/
lemma statSeedModP_kakutaniCorner_ge {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    1 - (2 : ℝ) ^ (-α) ≤ statSeedModP p c α (kakutaniCornerModP p c 1) := by
  have hy1 := kakutaniCornerModP_mem (c := c) hp hp_odd hc (k := 1) le_rfl
  have hy2 := kakutaniCornerModP_mem (c := c) hp hp_odd hc (k := 2) (by decide)
  have hmem_fib : kakutaniCornerModP p c 2 ∈ liftFiber p 1 (kakutaniCornerModP p c 1) :=
    mem_liftFiber_iff.mpr ⟨hy2, by simpa [pow_one] using kakutaniCornerModP_mod_pred hp hp_odd (k := 1)⟩
  have hnorm_ge : (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) ≤
      normalizedSyracuseDensity p c α 1 (kakutaniCornerModP p c 2) := by
    simpa [pow_one] using normalizedSyracuseDensity_kakutaniCorner_ge (c := c) hp hp_odd hc hα 1
  have hsum_ge : normalizedSyracuseDensity p c α 1 (kakutaniCornerModP p c 2) ≤
      ∑ j ∈ Finset.range p, normalizedSyracuseDensity p c α 1 (kakutaniCornerModP p c 1 + j * p) := by
    have hfib : ∑ r ∈ liftFiber p 1 (kakutaniCornerModP p c 1), normalizedSyracuseDensity p c α 1 r =
        ∑ j ∈ Finset.range p, normalizedSyracuseDensity p c α 1 (kakutaniCornerModP p c 1 + j * p) := by
      rw [liftFiber_eq_image hp (B := 1) le_rfl hy1, Finset.sum_image (fun j₁ _ j₂ _ heq =>
        Nat.eq_of_mul_eq_mul_right hp.pos (by simpa [pow_one] using Nat.add_left_cancel heq))]
      simp [pow_one]
    rw [← hfib]
    exact Finset.single_le_sum (fun r hr =>
      normalizedSyracuseDensity_nonneg_on hp hα (mem_liftFiber_iff.mp hr).1) hmem_fib
  unfold statSeedModP
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  calc 1 - (2 : ℝ) ^ (-α)
      = (1 / (p : ℝ)) * ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) := by field_simp [hp_pos.ne']
    _ ≤ (1 / (p : ℝ)) * ∑ j ∈ Finset.range p,
          normalizedSyracuseDensity p c α 1 (kakutaniCornerModP p c 1 + j * p) :=
        mul_le_mul_of_nonneg_left (hnorm_ge.trans hsum_ge) (by positivity)

/-- Strict positivity of `statSyracuseDensity` along the Kakutani corner tower for every odd
prime `p ≥ 3` (including dead-coset primes like `p = 7`), `p ∤ c`, `α > 0`, and `M : ℕ`. -/
theorem statSyracuseDensity_kakutaniCorner_pos {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    ∀ M : ℕ, 0 < statSyracuseDensity p c α M (kakutaniCornerModP p c (1 + M)) := by
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  intro M
  induction M with
  | zero =>
      rw [statSyracuseDensity_zero]
      exact lt_of_lt_of_le h1q_pos (statSeedModP_kakutaniCorner_ge hp hp_odd hc hα)
  | succ M ih =>
      exact lt_of_lt_of_le (mul_pos (mul_pos hp_pos h1q_pos) ih)
        (statSyracuseDensity_kakutaniCorner_step_ge hp hp_odd hc hα)

/-! ## 2. Pole & Off-Shell `×2⁻¹` Preimage Coordinates -/

/-- Canonical `×2⁻¹` preimage of the Kakutani corner modulo `p ^ k` (for `p = 3, c = 1`, this is
`-1/2 mod 3^k = (3^k - 1)/2`). -/
def poleHalfModP (p : ℕ) (c : ℤ) (k : ℕ) : ℕ :=
  div2PowP p k 1 (kakutaniCornerModP p c k)

lemma poleHalfModP_mem {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) :
    poleHalfModP p c k ∈ coprimeModP p k :=
  div2PowP_mem hp hp_odd hk (kakutaniCornerModP_mem hp hp_odd hc hk)

lemma mul2PowP_poleHalfModP_eq {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) :
    mul2PowP p k 1 (poleHalfModP p c k) = kakutaniCornerModP p c k :=
  mul2PowP_div2PowP hp hp_odd (kakutaniCornerModP_mem hp hp_odd hc hk)

lemma poleHalfModP_mod_pred {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) :
    poleHalfModP p c (k + 1) % p ^ k = poleHalfModP p c k := by
  have hmem_k1 : poleHalfModP p c (k + 1) ∈ liftFiber p k (poleHalfModP p c (k + 1) % p ^ k) :=
    mem_liftFiber_iff.mpr ⟨poleHalfModP_mem hp hp_odd hc (by omega), rfl⟩
  have hmul := mul2PowP_liftFiber_mem hp hp_odd hk hmem_k1
  rw [mul2PowP_poleHalfModP_eq hp hp_odd hc (by omega)] at hmul
  have hmod : mul2PowP p k 1 (poleHalfModP p c (k + 1) % p ^ k) = kakutaniCornerModP p c k := by
    rw [← (mem_liftFiber_iff.mp hmul).2, kakutaniCornerModP_mod_pred hp hp_odd]
  have hleft_mem : poleHalfModP p c (k + 1) % p ^ k ∈ coprimeModP p k := by
    simpa [show k + 1 - 1 = k by omega] using
      mod_pred_mem_coprimeModP hp (k := k + 1) (by omega) (poleHalfModP_mem hp hp_odd hc (by omega))
  have heq := congrArg (div2PowP p k 1) hmod
  rwa [div2PowP_mul2PowP hp hp_odd hleft_mem] at heq

/-- The Kakutani corner `kakutaniCornerModP p c (k + 1)` always lies on `oddChildLevel2Shell`. -/
theorem kakutaniCornerModP_mem_shell {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) :
    kakutaniCornerModP p c (k + 1) ∈ oddChildLevel2Shell p c k := by
  have himg := (oddChildModP_image_eq_level2_shell (p := p) (k := k) (c := c) hp hp_odd hc hk).1
  rw [← himg]
  exact Finset.mem_image.mpr ⟨kakutaniCornerModP p c k,
    kakutaniCornerModP_mem hp hp_odd hc hk,
    oddChildModP_kakutaniCornerModP_eq hp hp_odd hc hk⟩

/-- The `×2⁻¹` preimage `poleHalfModP p c (k + 1)` is always off-shell for every odd prime
`p ≥ 3`, `p ∤ c`, and `k ≥ 1`. -/
theorem poleHalfModP_not_mem_shell {p k : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) :
    poleHalfModP p c (k + 1) ∉ oddChildLevel2Shell p c k := by
  intro hmem
  have himg := (oddChildModP_image_eq_level2_shell (p := p) (k := k) (c := c) hp hp_odd hc hk).1
  rw [← himg] at hmem
  rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
  have h2w : (2 : ℤ) * (poleHalfModP p c (k + 1) : ℤ) ≡ c [ZMOD (p : ℤ)] := by
    have h1 := (two_mul_oddChildModP_modEq_bm (p := p) (k := k + 1) (u := w) (c := c) hp hp_odd).of_dvd
      (show (p : ℤ) ∣ ((p ^ (k + 1) : ℕ) : ℤ) by exact_mod_cast dvd_pow_self p (by omega : k + 1 ≠ 0))
    rw [hw] at h1
    exact h1.trans (Int.modEq_iff_dvd.mpr ⟨-(w : ℤ), by ring⟩)
  have hmul : (2 : ℤ) * (poleHalfModP p c (k + 1) : ℤ) ≡ (kakutaniCornerModP p c (k + 1) : ℤ)
      [ZMOD (p : ℤ)] := by
    have hm := mul2PowP_poleHalfModP_eq (c := c) hp hp_odd hc (k := k + 1) (by omega)
    have hnat : (2 * poleHalfModP p c (k + 1)) % p ^ (k + 1) = kakutaniCornerModP p c (k + 1) := by
      simpa [mul2PowP, pow_one] using hm
    have hmod_pk : (2 : ℤ) * (poleHalfModP p c (k + 1) : ℤ) ≡
        (kakutaniCornerModP p c (k + 1) : ℤ) [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
      refine Int.natCast_modEq_iff.mpr ?_
      change (2 * poleHalfModP p c (k + 1)) % p ^ (k + 1) = kakutaniCornerModP p c (k + 1) % p ^ (k + 1)
      rw [hnat, Nat.mod_eq_of_lt (kakutaniCornerModP_lt hp)]
    exact hmod_pk.of_dvd (by exact_mod_cast dvd_pow_self p (by omega : k + 1 ≠ 0))
  have hc_y : c ≡ (kakutaniCornerModP p c (k + 1) : ℤ) [ZMOD (p : ℤ)] := h2w.symm.trans hmul
  have hcorner := (kakutaniCornerModP_congr (c := c) (k := k + 1) hp hp_odd).of_dvd
    (show (p : ℤ) ∣ ((p ^ (k + 1) : ℕ) : ℤ) by exact_mod_cast dvd_pow_self p (by omega : k + 1 ≠ 0))
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hcast_sub : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
  rw [hcast_sub] at hcorner
  rcases Int.modEq_iff_dvd.mp ((hc_y.mul_left ((p : ℤ) - 2)).trans hcorner) with ⟨q, hq⟩
  exact hc ⟨c + q, by linarith⟩

/-- Explicit `p = 3, c = 1` pole coordinate: `kakutaniCornerModP 3 1 k = 3 ^ k - 1`
(residue `-1 mod 3^k`, digit `j = 2` lift). -/
theorem kakutaniCornerModP_three_one_eq (k : ℕ) (_hk : 1 ≤ k) :
    kakutaniCornerModP 3 1 k = 3 ^ k - 1 := by
  have hp : Nat.Prime 3 := by decide
  have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  have hcong := kakutaniCornerModP_congr (p := 3) (c := 1) (k := k) hp (by decide)
  have hmodZ : (kakutaniCornerModP 3 1 k : ℤ) ≡ ((3 ^ k - 1 : ℕ) : ℤ) [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
    have h1 : (kakutaniCornerModP 3 1 k : ℤ) ≡ -1 [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
      simpa using hcong
    refine h1.trans (Int.modEq_iff_dvd.mpr ⟨1, ?_⟩)
    rw [Nat.cast_sub hpos]; push_cast; ring
  have hnat := Int.natCast_modEq_iff.mp hmodZ
  change kakutaniCornerModP 3 1 k % 3 ^ k = (3 ^ k - 1) % 3 ^ k at hnat
  rwa [Nat.mod_eq_of_lt (kakutaniCornerModP_lt hp),
       Nat.mod_eq_of_lt (by omega : 3 ^ k - 1 < 3 ^ k)] at hnat

/-- Explicit `p = 3, c = 1` off-shell preimage coordinate: `poleHalfModP 3 1 k = (3 ^ k - 1) / 2`
(residue `-1/2 mod 3^k`, digit `j = 1` lift with `2 * poleHalfModP 3 1 k = 3 ^ k - 1`). -/
theorem poleHalfModP_three_one_eq (k : ℕ) (hk : 1 ≤ k) :
    poleHalfModP 3 1 k = (3 ^ k - 1) / 2 ∧
    poleHalfModP 3 1 (k + 1) = poleHalfModP 3 1 k + 3 ^ k ∧
    kakutaniCornerModP 3 1 (k + 1) = kakutaniCornerModP 3 1 k + 2 * 3 ^ k := by
  have hp : Nat.Prime 3 := by decide
  have hc1 : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by decide
  have hodd_pow : ∀ m : ℕ, 3 ^ m % 2 = 1 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  have hhalf_eq : ∀ m : ℕ, 1 ≤ m → poleHalfModP 3 1 m = (3 ^ m - 1) / 2 := fun m hm => by
    have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    have heven : 2 * ((3 ^ m - 1) / 2) = 3 ^ m - 1 := by have := hodd_pow m; omega
    have hmul := mul2PowP_poleHalfModP_eq (p := 3) (c := 1) (k := m) hp (by decide) hc1 hm
    rw [kakutaniCornerModP_three_one_eq m hm] at hmul
    have hmem_h : (3 ^ m - 1) / 2 ∈ coprimeModP 3 m := by
      refine coprimeModP_mem_iff.mpr ⟨by omega, fun h3 => ?_⟩
      have hd : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega : m ≠ 0)
      have h2m : 3 ∣ 2 * ((3 ^ m - 1) / 2) := (Nat.dvd_of_mod_eq_zero h3).mul_left 2
      rw [heven] at h2m
      have h1 : 3 ∣ 1 := by
        have := Nat.dvd_sub hd h2m
        rwa [show 3 ^ m - (3 ^ m - 1) = 1 by omega] at this
      omega
    have hmul2 : mul2PowP 3 m 1 ((3 ^ m - 1) / 2) = 3 ^ m - 1 := by
      unfold mul2PowP
      rw [pow_one, heven, Nat.mod_eq_of_lt (by omega : 3 ^ m - 1 < 3 ^ m)]
    have hdiv := congrArg (div2PowP 3 m 1) (hmul.trans hmul2.symm)
    rwa [div2PowP_mul2PowP hp (by decide) (poleHalfModP_mem hp (by decide) hc1 hm),
         div2PowP_mul2PowP hp (by decide) hmem_h] at hdiv
  refine ⟨hhalf_eq k hk, ?_, ?_⟩
  · rw [hhalf_eq (k + 1) (by omega), hhalf_eq k hk, pow_succ]
    have := hodd_pow k; have := Nat.one_le_pow k 3 (by decide); omega
  · rw [kakutaniCornerModP_three_one_eq (k + 1) (by omega), kakutaniCornerModP_three_one_eq k hk,
        pow_succ]
    have := Nat.one_le_pow k 3 (by decide); omega

/-! ## 3. Exact Conditional Child Probability & Off-Shell Invariance -/

/-- Exact conditional child probability on `liftFiber p (1 + M) u` for `statSyracuseDensity`. -/
def condChildProb (p : ℕ) (c : ℤ) (α : ℝ) (M u r : ℕ) : ℝ :=
  statSyracuseDensity p c α (M + 1) r /
    ∑ r' ∈ liftFiber p (1 + M) u, statSyracuseDensity p c α (M + 1) r'

/-- Exact martingale denominator identity for `condChildProb`. -/
theorem condChildProb_eq_div_p_mul {p M u r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hu : u ∈ coprimeModP p (1 + M)) :
    condChildProb p c α M u r =
      statSyracuseDensity p c α (M + 1) r / ((p : ℝ) * statSyracuseDensity p c α M u) := by
  unfold condChildProb
  have hm := statSyracuseDensity_martingale (M := M) hp hp_odd hc hα hu
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  congr 1
  field_simp [hp_ne] at hm ⊢
  linarith

lemma condChildProb_nonneg {p M u r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hα : 0 < α) (hr : r ∈ liftFiber p (1 + M) u) :
    0 ≤ condChildProb p c α M u r :=
  div_nonneg (statSyracuseDensity_nonneg_on hp hα (mem_liftFiber_iff.mp hr).1)
    (Finset.sum_nonneg fun _ hr' =>
      statSyracuseDensity_nonneg_on hp hα (mem_liftFiber_iff.mp hr').1)

lemma condChildProb_sum_eq_one {p M u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hu : u ∈ coprimeModP p (1 + M)) (hpos : 0 < statSyracuseDensity p c α M u) :
    ∑ r ∈ liftFiber p (1 + M) u, condChildProb p c α M u r = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hm := statSyracuseDensity_martingale (M := M) hp hp_odd hc hα hu
  have hsum_eq : ∑ r ∈ liftFiber p (1 + M) u, statSyracuseDensity p c α (M + 1) r =
      (p : ℝ) * statSyracuseDensity p c α M u := by
    field_simp [hp_pos.ne'] at hm ⊢; linarith
  unfold condChildProb
  rw [← Finset.sum_div, hsum_eq, div_self (mul_pos hp_pos hpos).ne']

/-- **Exact Kakutani pole conditional bias:** for every odd prime `p ≥ 3`, `p ∤ c`, `α > 0`,
and `M : ℕ` (child level `1 + M + 1 ≥ 2`),
`1 - 2^{-α} ≤ condChildProb p c α M (y_*(1 + M)) (y_*(1 + M + 1))`. -/
theorem condChildProb_kakutaniCorner_ge {p M : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    1 - (2 : ℝ) ^ (-α) ≤
      condChildProb p c α M (kakutaniCornerModP p c (1 + M)) (kakutaniCornerModP p c (1 + M + 1)) := by
  have hy_k := kakutaniCornerModP_mem (c := c) hp hp_odd hc (k := 1 + M) (by omega)
  have hpos := statSyracuseDensity_kakutaniCorner_pos (c := c) hp hp_odd hc hα M
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rw [condChildProb_eq_div_p_mul hp hp_odd hc hα hy_k, le_div_iff₀ (mul_pos hp_pos hpos)]
  have hstep := statSyracuseDensity_kakutaniCorner_step_ge (c := c) (M := M) hp hp_odd hc hα
  linarith

/-- Strict exceedance over the uniform sibling average `1/p` iff `α > log_2(p / (p - 1))`. -/
theorem inv_p_lt_one_sub_two_rpow_neg_iff {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (1 : ℝ) / (p : ℝ) < 1 - (2 : ℝ) ^ (-α) ↔
      Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2 < α := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rw [← kakutani_growth_base_gt_one_iff hp hp_odd, div_lt_iff₀ hp_pos, mul_comm]

/-- Exact `×2`-equivariance of `condChildProb` on any off-shell parent fiber (`1 ≤ M`). -/
theorem condChildProb_off_shell_mul2_eq {p M u r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hM : 1 ≤ M) (hu : u ∈ coprimeModP p (1 + M))
    (hu_off : u ∉ oddChildLevel2Shell p c M) (hr : r ∈ liftFiber p (1 + M) u) :
    condChildProb p c α M u r =
      condChildProb p c α M (mul2PowP p (1 + M) 1 u) (mul2PowP p (1 + M + 1) 1 r) := by
  have hfib_off : ∀ r' ∈ liftFiber p (1 + M) u, r' ∉ oddChildLevel2Shell p c (1 + M) := by
    intro r' hr' hmem
    have hiff := oddChildLevel2Shell_lift_iff (c := c) hp (B := 1 + M) (by omega)
      (mem_liftFiber_iff.mp hr').1
    rw [show 1 + M - 1 = M by omega, (mem_liftFiber_iff.mp hr').2] at hiff
    exact hu_off (hiff.mp hmem)
  have hnum := statSyracuseDensity_off_shell_mul2_eq hp hp_odd hc hα
    (mem_liftFiber_iff.mp hr).1 (hfib_off r hr)
  have hden : ∑ r' ∈ liftFiber p (1 + M) u, statSyracuseDensity p c α (M + 1) r' =
      (2 : ℝ) ^ (-α) *
        ∑ s ∈ liftFiber p (1 + M) (mul2PowP p (1 + M) 1 u), statSyracuseDensity p c α (M + 1) s := by
    have himg := mul2PowP_bij_liftFiber (p := p) (B := 1 + M) (u := u) hp hp_odd (by omega) hu
    rw [← himg, Finset.sum_image (fun r₁ hr₁ r₂ hr₂ heq => by
      have h := congrArg (div2PowP p (1 + M + 1) 1) heq
      rwa [div2PowP_mul2PowP hp hp_odd (mem_liftFiber_iff.mp hr₁).1,
           div2PowP_mul2PowP hp hp_odd (mem_liftFiber_iff.mp hr₂).1] at h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun r' hr' =>
      statSyracuseDensity_off_shell_mul2_eq hp hp_odd hc hα
        (mem_liftFiber_iff.mp hr').1 (hfib_off r' hr')
  unfold condChildProb
  rw [hnum, hden, mul_div_mul_left _ _ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne']

/-- Exact positivity of `statSyracuseDensity` at the off-shell preimage `poleHalfModP` (`1 ≤ M`). -/
theorem statSyracuseDensity_poleHalf_pos {p M : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) (hM : 1 ≤ M) :
    0 < statSyracuseDensity p c α M (poleHalfModP p c (1 + M)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rw [show 1 + (m + 1) = 1 + m + 1 by omega,
      statSyracuseDensity_off_shell_mul2_eq hp hp_odd hc hα
        (poleHalfModP_mem hp hp_odd hc (by omega))
        (poleHalfModP_not_mem_shell hp hp_odd hc (by omega)),
      mul2PowP_poleHalfModP_eq hp hp_odd hc (by omega)]
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (statSyracuseDensity_kakutaniCorner_pos hp hp_odd hc hα (m + 1))

/-- Exact equality of conditional branch weight at `poleHalfModP` and `kakutaniCornerModP`. -/
theorem condChildProb_poleHalf_eq_kakutaniCorner {p M : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) (hM : 1 ≤ M) :
    condChildProb p c α M (poleHalfModP p c (1 + M)) (poleHalfModP p c (1 + M + 1)) =
      condChildProb p c α M (kakutaniCornerModP p c (1 + M)) (kakutaniCornerModP p c (1 + M + 1)) := by
  have hmem_fib : poleHalfModP p c (1 + M + 1) ∈ liftFiber p (1 + M) (poleHalfModP p c (1 + M)) :=
    mem_liftFiber_iff.mpr ⟨poleHalfModP_mem hp hp_odd hc (by omega),
      poleHalfModP_mod_pred hp hp_odd hc (by omega)⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  have hu_off : poleHalfModP p c (1 + (m + 1)) ∉ oddChildLevel2Shell p c (m + 1) := by
    simpa [show 1 + (m + 1) = (m + 1) + 1 by omega] using
      poleHalfModP_not_mem_shell (c := c) hp hp_odd hc (k := m + 1) (by omega)
  have h := condChildProb_off_shell_mul2_eq hp hp_odd hc hα hM
    (poleHalfModP_mem hp hp_odd hc (by omega)) hu_off hmem_fib
  rwa [mul2PowP_poleHalfModP_eq hp hp_odd hc (by omega),
       mul2PowP_poleHalfModP_eq hp hp_odd hc (by omega)] at h

/-! ## 4. Conditional Missing-Digit Entropy, Binary KL Data-Processing & Pinsker -/

/-- Binary KL divergence `kl(a || b) = a log(a/b) + (1 - a) log((1 - a)/(1 - b))`. -/
def binKL (a b : ℝ) : ℝ :=
  a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

/-- Discrete Shannon entropy on a finite set `S` (using Lean's `0 * log 0 = 0`). -/
def finsetEntropy (S : Finset ℕ) (q : ℕ → ℝ) : ℝ :=
  -∑ x ∈ S, q x * Real.log (q x)

/-- Conditional missing-digit entropy `1 - H(p^{1+M+1} | u) / log p` (defined as `1` if a parent
cylinder has zero mass, matching `oracle_w15b.py` `alpha_max_uncond`). -/
def missingDigitEntropy (p : ℕ) (c : ℤ) (α : ℝ) (M u : ℕ) : ℝ :=
  if 0 < statSyracuseDensity p c α M u then
    1 - finsetEntropy (liftFiber p (1 + M) u) (condChildProb p c α M u) / Real.log (p : ℝ)
  else 1

/-- Worst-case conditional missing-digit entropy `α_max(p, c, α, M)` over `coprimeModP p (1 + M)`. -/
def maxMissingDigitEntropy {p : ℕ} (hp : p.Prime) (c : ℤ) (α : ℝ) (M : ℕ) : ℝ :=
  (coprimeModP p (1 + M)).sup' (coprimeModP_nonempty hp (by omega)) (missingDigitEntropy p c α M)

/-- Exact Gibbs inequality: `finsetEntropy S q ≤ log |S|` for any finite probability vector. -/
theorem finsetEntropy_le_log_card {S : Finset ℕ} {q : ℕ → ℝ}
    (hne : S.Nonempty) (hnn : ∀ x ∈ S, 0 ≤ q x) (hsum : ∑ x ∈ S, q x = 1) :
    finsetEntropy S q ≤ Real.log (S.card : ℝ) := by
  have hc_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hne.card_pos
  have hterm : ∀ x ∈ S, -q x * Real.log (q x) ≤
      q x * Real.log (S.card : ℝ) + ((S.card : ℝ)⁻¹ - q x) := fun x hx => by
    rcases eq_or_lt_of_le (hnn x hx) with h0 | hpos
    · rw [← h0]; simp
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hc_pos) hpos)
      rw [Real.log_div (inv_pos.mpr hc_pos).ne' hpos.ne', Real.log_inv] at hlog
      have hm := mul_le_mul_of_nonneg_left hlog hpos.le
      have hsimp : q x * ((S.card : ℝ)⁻¹ / q x - 1) = (S.card : ℝ)⁻¹ - q x := by
        field_simp [hpos.ne']
      linarith
  have hacc := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, hsum, mul_inv_cancel₀ hc_pos.ne', sub_self, add_zero] at hacc
  unfold finsetEntropy
  have heq : ∑ x ∈ S, -q x * Real.log (q x) = -∑ x ∈ S, q x * Real.log (q x) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- Pure-`Finset` binary-KL data-processing inequality: isolating any single coordinate `r₀ ∈ S`
satisfies `binKL (q r₀) (1 / |S|) ≤ log |S| - finsetEntropy S q`. -/
theorem binKL_le_log_card_sub_finsetEntropy {S : Finset ℕ} {q : ℕ → ℝ} {r₀ : ℕ}
    (hcard : 2 ≤ S.card) (hr₀ : r₀ ∈ S)
    (hnn : ∀ x ∈ S, 0 ≤ q x) (hsum : ∑ x ∈ S, q x = 1) :
    binKL (q r₀) (1 / (S.card : ℝ)) ≤ Real.log (S.card : ℝ) - finsetEntropy S q := by
  set n : ℝ := (S.card : ℝ)
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hcard
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hq0_nn : 0 ≤ q r₀ := hnn r₀ hr₀
  set S' := S.erase r₀
  have hS'_card : (S'.card : ℝ) = n - 1 := by
    have : S'.card = S.card - 1 := Finset.card_erase_of_mem hr₀
    rw [this, Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
  have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hr₀]; omega)
  have hS'_sum : ∑ x ∈ S', q x = 1 - q r₀ := by
    have := Finset.add_sum_erase S q hr₀
    linarith
  have h1q_nn : 0 ≤ 1 - q r₀ := hS'_sum ▸ Finset.sum_nonneg fun x hx =>
    hnn x (Finset.mem_of_mem_erase hx)
  have hrest : (1 - q r₀) * Real.log ((1 - q r₀) / (n - 1)) ≤ ∑ x ∈ S', q x * Real.log (q x) := by
    rcases eq_or_lt_of_le h1q_nn with h0 | h1q_pos
    · rw [← h0, zero_mul]
      have hz : ∀ x ∈ S', q x = 0 := fun x hx => by
        have hle := Finset.single_le_sum (fun y hy => hnn y (Finset.mem_of_mem_erase hy)) hx
        linarith [hnn x (Finset.mem_of_mem_erase hx)]
      exact (Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_mul]).symm.le
    · let q' : ℕ → ℝ := fun x => q x / (1 - q r₀)
      have hq'_nn : ∀ x ∈ S', 0 ≤ q' x := fun x hx =>
        div_nonneg (hnn x (Finset.mem_of_mem_erase hx)) h1q_pos.le
      have hq'_sum : ∑ x ∈ S', q' x = 1 := by
        dsimp [q']; rw [← Finset.sum_div, hS'_sum, div_self h1q_pos.ne']
      have hgibbs := finsetEntropy_le_log_card hS'_ne hq'_nn hq'_sum
      unfold finsetEntropy at hgibbs
      rw [hS'_card] at hgibbs
      have hsplit : ∑ x ∈ S', q' x * Real.log (q' x) =
          (∑ x ∈ S', q x * Real.log (q x)) / (1 - q r₀) - Real.log (1 - q r₀) := by
        have hterm : ∀ x ∈ S', q' x * Real.log (q' x) =
            q x * Real.log (q x) / (1 - q r₀) - q' x * Real.log (1 - q r₀) := fun x hx => by
          rcases eq_or_lt_of_le (hnn x (Finset.mem_of_mem_erase hx)) with hzx | hpx
          · simp [q', ← hzx]
          · dsimp [q']; rw [Real.log_div hpx.ne' h1q_pos.ne']; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div,
            ← Finset.sum_mul, hq'_sum, one_mul]
      rw [hsplit] at hgibbs
      have hm := mul_le_mul_of_nonneg_left (by linarith :
        Real.log (1 - q r₀) - Real.log (n - 1) ≤ (∑ x ∈ S', q x * Real.log (q x)) / (1 - q r₀))
        h1q_pos.le
      rw [mul_div_cancel₀ _ h1q_pos.ne', ← Real.log_div h1q_pos.ne' hn1_pos.ne'] at hm
      exact hm
  have hrhs_eq : Real.log n - finsetEntropy S q =
      Real.log n + q r₀ * Real.log (q r₀) + ∑ x ∈ S', q x * Real.log (q x) := by
    unfold finsetEntropy
    rw [sub_neg_eq_add, ← Finset.add_sum_erase S (fun x => q x * Real.log (q x)) hr₀]
    ring
  have hlhs_eq : binKL (q r₀) (1 / n) =
      Real.log n + q r₀ * Real.log (q r₀) + (1 - q r₀) * Real.log ((1 - q r₀) / (n - 1)) := by
    unfold binKL
    have h1 : q r₀ * Real.log (q r₀ / (1 / n)) = q r₀ * Real.log (q r₀) + q r₀ * Real.log n := by
      rcases eq_or_lt_of_le hq0_nn with h0 | hp0
      · simp [← h0]
      · rw [div_eq_mul_inv, one_div, inv_inv, Real.log_mul hp0.ne' hn_pos.ne']; ring
    have h2 : (1 - q r₀) * Real.log ((1 - q r₀) / (1 - 1 / n)) =
        (1 - q r₀) * Real.log ((1 - q r₀) / (n - 1)) + (1 - q r₀) * Real.log n := by
      rcases eq_or_lt_of_le h1q_nn with h0 | hp1
      · simp [← h0]
      · have hrew : (1 - q r₀) / (1 - 1 / n) = ((1 - q r₀) / (n - 1)) * n := by
          field_simp [hn_pos.ne', hn1_pos.ne']
        rw [hrew, Real.log_mul (div_pos hp1 hn1_pos).ne' hn_pos.ne']; ring
    rw [h1, h2]; ring
  rw [hlhs_eq, hrhs_eq]
  linarith

/-- Monotonicity of `t ↦ binKL t b` on `[b, 1]` for every `b ∈ (0, 1)`. -/
theorem binKL_mono_right {b τ₁ τ₂ : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (h1 : b ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ 1) :
    binKL τ₁ b ≤ binKL τ₂ b := by
  have hcont : ContinuousOn (fun t : ℝ => binKL t b) (Icc b 1) := by
    unfold binKL
    have hmul_log_c : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
    have heq : (fun t : ℝ => t * Real.log (t / b) + (1 - t) * Real.log ((1 - t) / (1 - b))) =
        fun t : ℝ => t * Real.log t - t * Real.log b +
          (1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - b) := by
      funext t
      have ht1 : t * Real.log (t / b) = t * Real.log t - t * Real.log b := by
        by_cases h0 : t = 0
        · simp [h0]
        · rw [Real.log_div h0 hb0.ne']; ring
      have ht2 : (1 - t) * Real.log ((1 - t) / (1 - b)) =
          (1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - b) := by
        by_cases h0 : 1 - t = 0
        · simp [h0]
        · rw [Real.log_div h0 (sub_pos.mpr hb1).ne']; ring
      linarith
    rw [heq]
    exact (((hmul_log_c.sub (continuous_id.mul continuous_const)).add
      (hmul_log_c.comp (continuous_const.sub continuous_id))).sub
      ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
  have hderiv_at : ∀ t ∈ Ioo b 1,
      HasDerivAt (fun x : ℝ => binKL x b)
        (Real.log (t / b) - Real.log ((1 - t) / (1 - b))) t := by
    intro t ht
    have ht0 : 0 < t := lt_trans hb0 ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1b : 0 < 1 - b := sub_pos.mpr hb1
    have hd1 : HasDerivAt (fun x : ℝ => x * Real.log (x / b)) (Real.log (t / b) + 1) t := by
      have h := (hasDerivAt_id t).mul
        (((hasDerivAt_id t).div_const b).log (div_pos ht0 hb0).ne')
      refine h.congr_deriv ?_
      dsimp only [id_eq]
      field_simp [ht0.ne', hb0.ne']
    have hd2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log ((1 - x) / (1 - b)))
        (-(Real.log ((1 - t) / (1 - b)) + 1)) t := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa [Pi.sub_def] using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have h := hsub.mul ((hsub.div_const (1 - b)).log (div_pos h1t h1b).ne')
      refine h.congr_deriv ?_
      field_simp [h1t.ne', h1b.ne']; ring
    have hadd := (hd1.add hd2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    exact hadd.congr_deriv (by ring)
  have hmono : MonotoneOn (fun t : ℝ => binKL t b) (Icc b 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc b 1) hcont ?_ ?_
    · rw [interior_Icc]
      intro t ht
      exact (hderiv_at t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht0 : 0 < t := lt_trans hb0 ht.1
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have h1b : 0 < 1 - b := sub_pos.mpr hb1
      rw [(hderiv_at t ht).deriv]
      have hrat : (1 - t) / (1 - b) ≤ t / b := by
        rw [div_le_div_iff₀ h1b hb0]; nlinarith [ht.1]
      have hlog := Real.log_le_log (div_pos h1t h1b) hrat
      linarith
  exact hmono ⟨h1, h12.trans h2⟩ ⟨h1.trans h12, h2⟩ h12

/-- Universal binary-KL lower bound on `missingDigitEntropy` from a single biased child weight. -/
theorem missingDigitEntropy_ge_binKL_of_child_ge {p M u r₀ : ℕ} {c : ℤ} {α τ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hu : u ∈ coprimeModP p (1 + M)) (hpos : 0 < statSyracuseDensity p c α M u)
    (hr₀ : r₀ ∈ liftFiber p (1 + M) u)
    (hτ_lo : (1 : ℝ) / (p : ℝ) ≤ τ) (hτ_le : τ ≤ condChildProb p c α M u r₀) :
    binKL τ (1 / (p : ℝ)) / Real.log (p : ℝ) ≤ missingDigitEntropy p c α M u := by
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hcard : (liftFiber p (1 + M) u).card = p := liftFiber_card_eq hp (by omega) hu
  have hq_nn : ∀ r ∈ liftFiber p (1 + M) u, 0 ≤ condChildProb p c α M u r :=
    fun _ hr => condChildProb_nonneg hp hα hr
  have hq_sum : ∑ r ∈ liftFiber p (1 + M) u, condChildProb p c α M u r = 1 :=
    condChildProb_sum_eq_one hp hp_odd hc hα hu hpos
  have hq0_le1 : condChildProb p c α M u r₀ ≤ 1 := by
    calc condChildProb p c α M u r₀
        ≤ ∑ r ∈ liftFiber p (1 + M) u, condChildProb p c α M u r :=
          Finset.single_le_sum hq_nn hr₀
      _ = 1 := hq_sum
  have hinv_p_pos : (0 : ℝ) < 1 / (p : ℝ) := div_pos one_pos (by exact_mod_cast hp.pos)
  have hinv_p_lt1 : (1 : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hp.pos)]; exact_mod_cast hp.one_lt
  have hmono := binKL_mono_right hinv_p_pos hinv_p_lt1 hτ_lo hτ_le hq0_le1
  have hdp := binKL_le_log_card_sub_finsetEntropy (S := liftFiber p (1 + M) u)
    (q := condChildProb p c α M u) (r₀ := r₀) (by rw [hcard]; exact hp.two_le) hr₀ hq_nn hq_sum
  rw [hcard] at hdp
  unfold missingDigitEntropy
  rw [ite_eq_left hpos]
  rw [div_le_iff₀ hlogp_pos, sub_mul, one_mul, div_mul_cancel₀ _ hlogp_pos.ne']
  exact hmono.trans hdp

/-- Universal algebraic Pinsker lower bound on `missingDigitEntropy` from a single biased child. -/
theorem missingDigitEntropy_ge_pinsker_of_child_ge {p M u r₀ : ℕ} {c : ℤ} {α τ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hu : u ∈ coprimeModP p (1 + M)) (hpos : 0 < statSyracuseDensity p c α M u)
    (hr₀ : r₀ ∈ liftFiber p (1 + M) u)
    (hτ_lo : (1 : ℝ) / (p : ℝ) ≤ τ) (hτ_le : τ ≤ condChildProb p c α M u r₀) :
    2 * (τ - 1 / (p : ℝ)) ^ 2 / Real.log (p : ℝ) ≤ missingDigitEntropy p c α M u := by
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hinv_p_pos : (0 : ℝ) < 1 / (p : ℝ) := div_pos one_pos (by exact_mod_cast hp.pos)
  have hinv_p_lt1 : (1 : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hp.pos)]; exact_mod_cast hp.one_lt
  have hτ_le1 : τ ≤ 1 := hτ_le.trans (by
    calc condChildProb p c α M u r₀
        ≤ ∑ r ∈ liftFiber p (1 + M) u, condChildProb p c α M u r :=
          Finset.single_le_sum (fun _ hr => condChildProb_nonneg hp hα hr) hr₀
      _ = 1 := condChildProb_sum_eq_one hp hp_odd hc hα hu hpos)
  have hpin := binary_kl_ge_two_mul_sq (by linarith : 0 ≤ τ) hτ_le1 hinv_p_pos hinv_p_lt1
  have hkl := missingDigitEntropy_ge_binKL_of_child_ge hp hp_odd hc hα hu hpos hr₀ hτ_lo hτ_le
  exact (div_le_div_of_nonneg_right hpin hlogp_pos.le).trans hkl

/-- Exact `×2`-permutation equality of `missingDigitEntropy` for any off-shell parent (`1 ≤ M`). -/
theorem missingDigitEntropy_off_shell_mul2_eq {p M u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hM : 1 ≤ M) (hu : u ∈ coprimeModP p (1 + M)) (hu_off : u ∉ oddChildLevel2Shell p c M)
    (hpos : 0 < statSyracuseDensity p c α M u) :
    missingDigitEntropy p c α M u = missingDigitEntropy p c α M (mul2PowP p (1 + M) 1 u) := by
  have hpos_m : 0 < statSyracuseDensity p c α M (mul2PowP p (1 + M) 1 u) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    have hu_off' : u ∉ oddChildLevel2Shell p c (1 + m) := by simpa [add_comm] using hu_off
    have heq := statSyracuseDensity_off_shell_mul2_eq hp hp_odd hc hα
      (by simpa [add_comm] using hu) hu_off'
    have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
    change 0 < statSyracuseDensity p c α (m + 1) u at hpos
    change 0 < statSyracuseDensity p c α (m + 1) (mul2PowP p (1 + m + 1) 1 u)
    rw [heq] at hpos
    exact pos_of_mul_pos_right hpos h2a_pos.le
  have hent : finsetEntropy (liftFiber p (1 + M) u) (condChildProb p c α M u) =
      finsetEntropy (liftFiber p (1 + M) (mul2PowP p (1 + M) 1 u))
        (condChildProb p c α M (mul2PowP p (1 + M) 1 u)) := by
    unfold finsetEntropy
    congr 1
    have himg := mul2PowP_bij_liftFiber (p := p) (B := 1 + M) (u := u) hp hp_odd (by omega) hu
    rw [← himg, Finset.sum_image (fun r₁ hr₁ r₂ hr₂ heq => by
      have h := congrArg (div2PowP p (1 + M + 1) 1) heq
      rwa [div2PowP_mul2PowP hp hp_odd (mem_liftFiber_iff.mp hr₁).1,
           div2PowP_mul2PowP hp hp_odd (mem_liftFiber_iff.mp hr₂).1] at h)]
    exact Finset.sum_congr rfl fun r hr => by
      rw [condChildProb_off_shell_mul2_eq hp hp_odd hc hα hM hu hu_off hr]
  unfold missingDigitEntropy
  rw [ite_eq_left hpos, ite_eq_left hpos_m, hent]

end

end CollatzAnalytic.KrasikovPoleConditionalEntropyFloorBase

-- APAF Bioinformatics | KrasikovPoleConditionalEntropyFloorBase.lean | Approved | 2026-12-26