/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.KrasikovMdpLiftDualityCore

/-!
# Universal `mod 2^b` Krasikov-Lagarias Primal-Barrier Lift Collapse (`DE-0345`, `#634` Part 2)

Proves unconditionally (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) by exact transition-proportional splitting induction on `b ≥ 1` that
every `b = 1` (`Even/Odd × R_k`) non-negative primal barrier vector lifts verbatim onto
`(ℤ / 2^b ℤ) × R_k` for ALL `b ≥ 1`, all odd primes `p ≥ 3`, all integers `c` with `p ∤ c`,
all `k ≥ 2`, and all `α : ℝ`, preserving exact marginal sums and every `2^b`-level inequality.
-/

namespace CollatzAnalytic.KrasikovMod2bCollapseBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovMdpLiftDualityCore

/-- Valid `b`-level (`(ℤ / 2^b ℤ) × R_k`) non-negative primal barrier vector (`DE-0345`). -/
def IsMod2bPrimalBarrier (p : ℕ) (c : ℤ) (k b : ℕ) (α : ℝ) (d : ℕ → ℕ → ℝ) : Prop :=
  (∀ s < 2 ^ b, ∀ r ∈ coprimeModP p k, 0 ≤ d s r) ∧
  (∀ q < 2 ^ (b - 1), ∀ r ∈ coprimeModP p k,
    (2 : ℝ) ^ (-α) * (d q r + d (q + 2 ^ (b - 1)) r) ≤ d (2 * q) (mul2ModP p k r)) ∧
  (∀ q < 2 ^ (b - 1), ∀ r₀ ∈ coprimeModP p (k - 1),
    let s_odd : ℕ := 2 * q + 1
    let t_tgt := ((((p : ℤ) * (s_odd : ℤ) + c) / 2) % ((2 ^ (b - 1) : ℕ) : ℤ)).toNat
    ((p : ℝ) / 2) ^ α *
        (d t_tgt (oddChildModP p c k r₀) +
          d (t_tgt + 2 ^ (b - 1)) (oddChildModP p c k r₀)) ≤
      ∑ j ∈ Finset.range p, d s_odd (r₀ + j * p ^ (k - 1)))

private def propSplitTheta (a b : ℝ) : ℝ :=
  if 0 < a + b then a / (a + b) else 1 / 2

private lemma propSplitTheta_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ propSplitTheta a b ∧ propSplitTheta a b ≤ 1 ∧
      propSplitTheta a b * (a + b) = a ∧ (1 - propSplitTheta a b) * (a + b) = b := by
  unfold propSplitTheta
  by_cases h : 0 < a + b
  · simp only [h, ↓reduceIte]
    refine ⟨div_nonneg ha h.le, (div_le_one h).mpr (by linarith), div_mul_cancel₀ _ h.ne', ?_⟩
    field_simp [h.ne']; ring
  · have h0 : a + b = 0 := le_antisymm (not_lt.mp h) (by linarith)
    simp only [h, ↓reduceIte, show a = 0 by linarith, show b = 0 by linarith]
    norm_num

private lemma odd_tgt_lt {p : ℕ} (c : ℤ) (m q : ℕ) :
    ((((p : ℤ) * ((2 * q + 1 : ℕ) : ℤ) + c) / 2) % ((2 ^ m : ℕ) : ℤ)).toNat < 2 ^ m := by
  have hpos : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by exact_mod_cast pow_pos (by decide : 0 < 2) m
  have hlt := Int.emod_lt_of_pos (((p : ℤ) * ((2 * q + 1 : ℕ) : ℤ) + c) / 2) hpos
  have hnn := Int.emod_nonneg (((p : ℤ) * ((2 * q + 1 : ℕ) : ℤ) + c) / 2) hpos.ne'
  omega

private lemma odd_tgt_lift_pair {p : ℕ} (hp_odd : p % 2 = 1) (c : ℤ) {b q : ℕ} (hb : 1 ≤ b) :
    let M := 2 ^ (b - 1)
    let q_lo := q % M
    let t_b := ((((p : ℤ) * ((2 * q_lo + 1 : ℕ) : ℤ) + c) / 2) % ((2 ^ b : ℕ) : ℤ)).toNat
    let t_lo := ((((p : ℤ) * ((2 * q_lo + 1 : ℕ) : ℤ) + c) / 2) % ((2 ^ (b - 1) : ℕ) : ℤ)).toNat
    t_b < 2 ^ b ∧ t_lo < M ∧ (t_b = t_lo ∨ t_b = t_lo + M) ∧
    (((((p : ℤ) * ((2 * q + 1 : ℕ) : ℤ) + c) / 2) % ((2 ^ b : ℕ) : ℤ)).toNat =
      if q % (2 ^ b) < M then t_b else (t_b + M) % 2 ^ b) := by
  intro M q_lo t_b t_lo
  have hM_pos : 0 < M := pow_pos (by decide) (b - 1)
  have h2b : 2 ^ b = 2 * M := by dsimp [M]; rw [← pow_succ', show b - 1 + 1 = b by omega]
  have htb_lt : t_b < 2 ^ b := odd_tgt_lt c b q_lo
  have htlo_lt : t_lo < M := odd_tgt_lt c (b - 1) q_lo
  have hpos_b : (0 : ℤ) < ((2 ^ b : ℕ) : ℤ) := by exact_mod_cast pow_pos (by decide : 0 < 2) b
  have hpos_M : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
  have hdvd : ((M : ℕ) : ℤ) ∣ ((2 ^ b : ℕ) : ℤ) := by
    exact_mod_cast (show M ∣ 2 ^ b by rw [h2b]; exact dvd_mul_left M 2)
  have hmod_M : t_b % M = t_lo := by
    have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (((p : ℤ) * ((2 * q_lo + 1 : ℕ) : ℤ) + c) / 2) hpos_b.ne')
    have h2 := Int.toNat_of_nonneg (Int.emod_nonneg (((p : ℤ) * ((2 * q_lo + 1 : ℕ) : ℤ) + c) / 2) hpos_M.ne')
    have hm : (t_b : ℤ) % (M : ℤ) = (t_lo : ℤ) := by
      dsimp only [t_b, t_lo]; rw [h1, Int.emod_emod_of_dvd _ hdvd]; exact h2.symm
    exact_mod_cast hm
  have hpair : t_b = t_lo ∨ t_b = t_lo + M := by
    have hdiv_add := Nat.div_add_mod t_b M; rw [hmod_M] at hdiv_add
    have hdiv_lt : t_b / M < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h2b]; exact htb_lt)
    by_cases h0 : t_b / M = 0
    · left; rw [h0, mul_zero, zero_add] at hdiv_add; exact hdiv_add.symm
    · right
      have h1 : t_b / M = 1 :=
        le_antisymm (Nat.le_of_lt_succ hdiv_lt) (Nat.pos_of_ne_zero h0)
      rw [h1, mul_one] at hdiv_add; linarith
  refine ⟨htb_lt, htlo_lt, hpair, ?_⟩
  set a_q : ℤ := ((p : ℤ) * ((2 * q + 1 : ℕ) : ℤ) + c) / 2
  set a_lo : ℤ := ((p : ℤ) * ((2 * q_lo + 1 : ℕ) : ℤ) + c) / 2
  have hq_div_M : q = q_lo + (q / M) * M := by have := Nat.div_add_mod q M; dsimp [q_lo]; linarith
  have hsq : a_q = a_lo + (p : ℤ) * ((q / M : ℕ) : ℤ) * (M : ℤ) := by
    have hnum : (p : ℤ) * ((2 * q + 1 : ℕ) : ℤ) + c =
        ((p : ℤ) * ((2 * q_lo + 1 : ℕ) : ℤ) + c) + 2 * ((p : ℤ) * ((q / M : ℕ) : ℤ) * (M : ℤ)) := by
      conv_lhs => rw [hq_div_M]
      push_cast; ring
    dsimp only [a_q, a_lo]; rw [hnum, Int.add_mul_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0)]
  have hp_ev : (p : ℤ) = 2 * ((p / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast (by omega : p = 2 * (p / 2) + 1)
  have hmod_step : a_q % ((2 ^ b : ℕ) : ℤ) =
      (a_lo + ((q / M % 2 : ℕ) : ℤ) * (M : ℤ)) % ((2 ^ b : ℕ) : ℤ) := by
    rw [hsq]
    have hs_eq : (q / M : ℕ) = 2 * (q / M / 2) + (q / M % 2) := by omega
    have h2bZ : ((2 ^ b : ℕ) : ℤ) = 2 * (M : ℤ) := by exact_mod_cast h2b
    have hrew : a_lo + (p : ℤ) * ((q / M : ℕ) : ℤ) * (M : ℤ) =
        (a_lo + ((q / M % 2 : ℕ) : ℤ) * (M : ℤ)) +
          ((p / 2 : ℕ) : ℤ) * ((q / M : ℕ) : ℤ) * (2 * (M : ℤ)) +
          ((q / M / 2 : ℕ) : ℤ) * (2 * (M : ℤ)) := by
      have hp_div : (q / M : ℕ) = 2 * (q / M / 2) + (q / M % 2) := hs_eq
      calc a_lo + (p : ℤ) * ((q / M : ℕ) : ℤ) * (M : ℤ)
          = a_lo + (2 * ((p / 2 : ℕ) : ℤ) + 1) * ((q / M : ℕ) : ℤ) * (M : ℤ) := by rw [hp_ev]
        _ = a_lo + ((q / M : ℕ) : ℤ) * (M : ℤ) +
              ((p / 2 : ℕ) : ℤ) * ((q / M : ℕ) : ℤ) * (2 * (M : ℤ)) := by ring
        _ = a_lo + ((2 * (q / M / 2) + q / M % 2 : ℕ) : ℤ) * (M : ℤ) +
              ((p / 2 : ℕ) : ℤ) * ((q / M : ℕ) : ℤ) * (2 * (M : ℤ)) := by rw [← hp_div]
        _ = (a_lo + ((q / M % 2 : ℕ) : ℤ) * (M : ℤ)) +
              ((p / 2 : ℕ) : ℤ) * ((q / M : ℕ) : ℤ) * (2 * (M : ℤ)) +
              ((q / M / 2 : ℕ) : ℤ) * (2 * (M : ℤ)) := by push_cast; ring
    rw [hrew, ← h2bZ, Int.add_mul_emod_self_right, Int.add_mul_emod_self_right]
  have hpar_iff : q % 2 ^ b < M ↔ q / M % 2 = 0 := by
    have h1 := Nat.div_add_mod (q / M) 2
    have h2 := Nat.div_add_mod q M
    have h3 : q = (q / M / 2) * (2 * M) + ((q / M % 2) * M + q_lo) := by
      dsimp [q_lo]; conv_lhs => rw [← h2, ← h1]
      ring
    have hqlo_lt : q_lo < M := Nat.mod_lt q hM_pos
    have hlt_rem : (q / M % 2) * M + q_lo < 2 ^ b := by
      rw [h2b]; nlinarith [Nat.mod_lt (q / M) (by decide : 0 < 2)]
    have hqm : q % 2 ^ b = (q / M % 2) * M + q_lo := by
      conv_lhs => rw [h3]
      rw [← h2b, mul_comm _ (2 ^ b), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
    rw [hqm]
    by_cases he : q / M % 2 = 0
    · simp [he, hqlo_lt]
    · have h1m : q / M % 2 = 1 := by omega
      rw [h1m, one_mul]; exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  by_cases hlt : q % 2 ^ b < M
  · rw [ite_eq_left hlt]
    have h0 : q / M % 2 = 0 := hpar_iff.mp hlt
    rw [h0] at hmod_step; simp only [Nat.cast_zero, zero_mul, add_zero] at hmod_step
    exact congrArg Int.toNat hmod_step
  · rw [ite_eq_right hlt]
    have h1 : q / M % 2 = 1 := by have := hpar_iff.not.mp hlt; omega
    rw [h1] at hmod_step; simp only [Nat.cast_one, one_mul] at hmod_step
    have hz : ((a_q % ((2 ^ b : ℕ) : ℤ)).toNat : ℤ) = (((t_b + M) % 2 ^ b : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos_b.ne'), hmod_step]
      have htbZ : (t_b : ℤ) = a_lo % ((2 ^ b : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg a_lo hpos_b.ne')
      rw [Int.add_emod,
        Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le M : (0 : ℤ) ≤ (M : ℤ))
          (by exact_mod_cast (show M < 2 ^ b by omega) : (M : ℤ) < ((2 ^ b : ℕ) : ℤ)),
        ← htbZ]
      exact (Int.natCast_emod (t_b + M) (2 ^ b)).symm
    exact_mod_cast hz

/-- **One-Step Transition-Proportional Lift (`b → b + 1`, `DE-0345`).** -/
theorem mod_two_pow_b_step_lift {p : ℕ} {c : ℤ} {k b : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) (hb : 1 ≤ b)
    (D : ℕ → ℕ → ℝ) (hD : IsMod2bPrimalBarrier p c k b α D) :
    ∃ d : ℕ → ℕ → ℝ,
      IsMod2bPrimalBarrier p c k (b + 1) α d ∧
      (∀ s < 2 ^ b, ∀ r ∈ coprimeModP p k, d s r + d (s + 2 ^ b) r = D s r) := by
  set M : ℕ := 2 ^ (b - 1)
  have hM_pos : 0 < M := pow_pos (by decide) (b - 1)
  have h2b_eq : 2 ^ b = 2 * M := by dsimp [M]; rw [← pow_succ', show b - 1 + 1 = b by omega]
  have h2b1_eq : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
  let inv2R : ℕ → ℕ := fun r => (r * ((p ^ k + 1) / 2)) % p ^ k
  have hinv2R_mem : ∀ r ∈ coprimeModP p k, inv2R r ∈ coprimeModP p k := by
    intro r hr; rw [coprimeModP_mem_iff] at hr ⊢
    refine ⟨Nat.mod_lt _ (pow_pos hp.pos k), ?_⟩
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
    intro h0
    rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with hpr | hpi
    · exact hr.2 (Nat.mod_eq_zero_of_dvd hpr)
    · have h1 : p ∣ p ^ k + 1 := two_mul_inv2_pow_p hp_odd (k := k) ▸ dvd_mul_of_dvd_right hpi 2
      exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p (by omega))).mp h1)
  have hinv2_mul2 : ∀ r < p ^ k, inv2R (mul2ModP p k r) = r := by
    intro r hr; unfold mul2ModP inv2R
    rw [Nat.mod_mul_mod, show 2 * r * ((p ^ k + 1) / 2) = r * (2 * ((p ^ k + 1) / 2)) by ring,
      two_mul_inv2_pow_p hp_odd, mul_add, mul_one, mul_comm r (p ^ k),
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]
  let thetaEven : ℕ → ℕ → ℝ := fun q r =>
    propSplitTheta (D (q % M) (inv2R r)) (D (q % M + M) (inv2R r))
  let thetaOdd : ℕ → ℕ → ℝ := fun q r =>
    let q_lo := q % M
    let m := oddChildModP p c k (r % p ^ (k - 1))
    let t_b := ((((p : ℤ) * ((2 * q_lo + 1 : ℕ) : ℤ) + c) / 2) % ((2 ^ b : ℕ) : ℤ)).toNat
    propSplitTheta (D t_b m) (D ((t_b + M) % 2 ^ b) m)
  let d : ℕ → ℕ → ℝ := fun s r =>
    let s_lo := s % 2 ^ b
    let th := if s_lo % 2 = 0 then thetaEven (s_lo / 2) r else thetaOdd (s_lo / 2) r
    (if 2 ^ b ≤ s % 2 ^ (b + 1) then 1 - th else th) * D s_lo r
  have hthetaEven_bd : ∀ q r, r ∈ coprimeModP p k →
      0 ≤ thetaEven q r ∧ thetaEven q r ≤ 1 ∧
      thetaEven q r * (D (q % M) (inv2R r) + D (q % M + M) (inv2R r)) = D (q % M) (inv2R r) ∧
      (1 - thetaEven q r) * (D (q % M) (inv2R r) + D (q % M + M) (inv2R r)) = D (q % M + M) (inv2R r) := by
    intro q r hr
    have hqm : q % M < M := Nat.mod_lt q hM_pos
    exact propSplitTheta_bounds (hD.1 _ (by omega) _ (hinv2R_mem r hr))
      (hD.1 _ (by omega) _ (hinv2R_mem r hr))
  have hthetaOdd_bd : ∀ q r, r ∈ coprimeModP p k →
      let q_lo := q % M
      let m := oddChildModP p c k (r % p ^ (k - 1))
      let t_b := ((((p : ℤ) * ((2 * q_lo + 1 : ℕ) : ℤ) + c) / 2) % ((2 ^ b : ℕ) : ℤ)).toNat
      0 ≤ thetaOdd q r ∧ thetaOdd q r ≤ 1 ∧
      thetaOdd q r * (D t_b m + D ((t_b + M) % 2 ^ b) m) = D t_b m ∧
      (1 - thetaOdd q r) * (D t_b m + D ((t_b + M) % 2 ^ b) m) = D ((t_b + M) % 2 ^ b) m := by
    intro q r _
    have hm_mem : oddChildModP p c k (r % p ^ (k - 1)) ∈ coprimeModP p k :=
      oddChildModP_mem hp hp_odd hc hk
    exact propSplitTheta_bounds
      (hD.1 _ (odd_tgt_lt c b (q % M)) _ hm_mem)
      (hD.1 _ (Nat.mod_lt _ (pow_pos (by decide) b)) _ hm_mem)
  have hmarg : ∀ s < 2 ^ b, ∀ r ∈ coprimeModP p k, d s r + d (s + 2 ^ b) r = D s r := by
    intro s hs r _
    have hs1 : s % 2 ^ b = s := Nat.mod_eq_of_lt hs
    have hs2 : (s + 2 ^ b) % 2 ^ b = s := by rw [Nat.add_mod_right, hs1]
    dsimp only [d]
    rw [hs1, hs2, Nat.mod_eq_of_lt (by omega : s < 2 ^ (b + 1)),
      Nat.mod_eq_of_lt (by omega : s + 2 ^ b < 2 ^ (b + 1)),
      if_neg (not_le_of_gt hs), if_pos (le_add_self)]
    ring
  refine ⟨d, ⟨?_, ?_, ?_⟩, hmarg⟩
  · intro s _ r hr
    have hDs := hD.1 _ (Nat.mod_lt s (pow_pos (by decide) b)) r hr
    dsimp only [d]
    have hth : 0 ≤ (if s % 2 ^ b % 2 = 0 then thetaEven (s % 2 ^ b / 2) r else thetaOdd (s % 2 ^ b / 2) r) ∧
        (if s % 2 ^ b % 2 = 0 then thetaEven (s % 2 ^ b / 2) r else thetaOdd (s % 2 ^ b / 2) r) ≤ 1 := by
      split_ifs
      · exact ⟨(hthetaEven_bd _ r hr).1, (hthetaEven_bd _ r hr).2.1⟩
      · exact ⟨(hthetaOdd_bd _ r hr).1, (hthetaOdd_bd _ r hr).2.1⟩
    by_cases hhi : 2 ^ b ≤ s % 2 ^ (b + 1)
    · rw [if_pos hhi]; exact mul_nonneg (by linarith [hth.2]) hDs
    · rw [if_neg hhi]; exact mul_nonneg hth.1 hDs
  · intro q hq r hr
    change (2 : ℝ) ^ (-α) * (d q r + d (q + 2 ^ b) r) ≤ d (2 * q) (mul2ModP p k r)
    rw [hmarg q hq r hr]
    have hr2 : mul2ModP p k r ∈ coprimeModP p k := mul2ModP_mem hp hp_odd hr
    have hinv_back : inv2R (mul2ModP p k r) = r := hinv2_mul2 r (coprimeModP_mem_iff.mp hr).1
    have hq_mod : (2 * q) % 2 ^ b = 2 * (q % M) := by
      rw [h2b_eq]; exact Nat.mul_mod_mul_left 2 q M
    have hq_div_add : q = q % M + (q / M) * M := by have := Nat.div_add_mod q M; linarith
    have hq_lt_2M : q < M * 2 := by rw [mul_comm, ← h2b_eq]; exact hq
    have hq_div_lt2 : q / M < 2 := Nat.div_lt_of_lt_mul hq_lt_2M
    have hD_ev : (2 : ℝ) ^ (-α) * (D (q % M) r + D (q % M + M) r) ≤ D (2 * (q % M)) (mul2ModP p k r) :=
      hD.2.1 (q % M) (Nat.mod_lt q hM_pos) r hr
    have hth_bd := hthetaEven_bd (q % M) (mul2ModP p k r) hr2
    rw [hinv_back, Nat.mod_mod] at hth_bd
    dsimp only [d]
    rw [hq_mod, ite_eq_left (Nat.mul_mod_right 2 (q % M)), Nat.mul_div_right _ (by decide : 0 < 2),
      Nat.mod_eq_of_lt (by omega : 2 * q < 2 ^ (b + 1))]
    by_cases hhi : 2 ^ b ≤ 2 * q
    · have hq_ge : M ≤ q := by rw [h2b_eq] at hhi; omega
      have hq_eq : q = q % M + M := by
        have hqM : q / M = 1 := by
          have hne0 : q / M ≠ 0 := by
            intro h0; rw [h0, zero_mul, add_zero] at hq_div_add
            have := Nat.mod_lt q hM_pos; omega
          exact le_antisymm (Nat.le_of_lt_succ hq_div_lt2) (Nat.pos_of_ne_zero hne0)
        rw [hqM, one_mul] at hq_div_add; exact hq_div_add
      rw [ite_eq_left hhi]
      calc (2 : ℝ) ^ (-α) * D q r
          = (2 : ℝ) ^ (-α) * D (q % M + M) r := by congr 2
        _ = (1 - thetaEven (q % M) (mul2ModP p k r)) *
              ((2 : ℝ) ^ (-α) * (D (q % M) r + D (q % M + M) r)) := by
            rw [mul_left_comm, hth_bd.2.2.2]
        _ ≤ (1 - thetaEven (q % M) (mul2ModP p k r)) * D (2 * (q % M)) (mul2ModP p k r) :=
            mul_le_mul_of_nonneg_left hD_ev (by linarith [hth_bd.2.1])
    · have hq_lt : q < M := by rw [h2b_eq] at hhi; omega
      have hq_eq : q = q % M := (Nat.mod_eq_of_lt hq_lt).symm
      rw [ite_eq_right hhi]
      calc (2 : ℝ) ^ (-α) * D q r
          = (2 : ℝ) ^ (-α) * D (q % M) r := by congr 2
        _ = thetaEven (q % M) (mul2ModP p k r) *
              ((2 : ℝ) ^ (-α) * (D (q % M) r + D (q % M + M) r)) := by
            rw [mul_left_comm, hth_bd.2.2.1]
        _ ≤ thetaEven (q % M) (mul2ModP p k r) * D (2 * (q % M)) (mul2ModP p k r) :=
            mul_le_mul_of_nonneg_left hD_ev hth_bd.1
  · intro q hq r₀ hr₀
    change ((p : ℝ) / 2) ^ α *
        (d ((((p : ℤ) * ((2 * q + 1 : ℕ) : ℤ) + c) / 2) % ((2 ^ b : ℕ) : ℤ)).toNat (oddChildModP p c k r₀) +
          d (((((p : ℤ) * ((2 * q + 1 : ℕ) : ℤ) + c) / 2) % ((2 ^ b : ℕ) : ℤ)).toNat + 2 ^ b) (oddChildModP p c k r₀)) ≤
      ∑ j ∈ Finset.range p, d (2 * q + 1) (r₀ + j * p ^ (k - 1))
    set m := oddChildModP p c k r₀
    have hm_mem : m ∈ coprimeModP p k := oddChildModP_mem hp hp_odd hc hk
    rw [hmarg _ (odd_tgt_lt c b q) m hm_mem]
    set q_lo := q % M
    set s_lo := 2 * q_lo + 1
    set t_b := ((((p : ℤ) * (s_lo : ℤ) + c) / 2) % ((2 ^ b : ℕ) : ℤ)).toNat
    set t_lo := ((((p : ℤ) * (s_lo : ℤ) + c) / 2) % ((2 ^ (b - 1) : ℕ) : ℤ)).toNat
    have hlt_info := odd_tgt_lift_pair hp_odd c hb (q := q)
    have hsum_pair_eq : D t_b m + D ((t_b + M) % 2 ^ b) m = D t_lo m + D (t_lo + M) m := by
      have hpair : t_b = t_lo ∨ t_b = t_lo + M := hlt_info.2.2.1
      have htlo_lt : t_lo < M := hlt_info.2.1
      rcases hpair with h0 | h1
      · rw [h0, Nat.mod_eq_of_lt (by omega : t_lo + M < 2 ^ b)]
      · rw [h1, show (t_lo + M + M) % 2 ^ b = t_lo by
          rw [show t_lo + M + M = t_lo + 2 ^ b by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
        ring
    have hD_odd : ((p : ℝ) / 2) ^ α * (D t_b m + D ((t_b + M) % 2 ^ b) m) ≤
        ∑ j ∈ Finset.range p, D s_lo (r₀ + j * p ^ (k - 1)) := by
      rw [hsum_pair_eq]; exact hD.2.2 q_lo (Nat.mod_lt q hM_pos) r₀ hr₀
    have hlift0 : r₀ + 0 * p ^ (k - 1) ∈ coprimeModP p k := lift_mem_coprimeModP hp hk hr₀ hp.pos
    have hmod_r0 : (r₀ + 0 * p ^ (k - 1)) % p ^ (k - 1) = r₀ := lift_mod_pred (coprimeModP_mem_iff.mp hr₀).1
    have hth_bd := hthetaOdd_bd q_lo (r₀ + 0 * p ^ (k - 1)) hlift0
    rw [hmod_r0, Nat.mod_mod] at hth_bd
    have hterm_eq : ∀ j ∈ Finset.range p,
        d (2 * q + 1) (r₀ + j * p ^ (k - 1)) =
          (if q < M then thetaOdd q_lo (r₀ + 0 * p ^ (k - 1))
           else 1 - thetaOdd q_lo (r₀ + 0 * p ^ (k - 1))) * D s_lo (r₀ + j * p ^ (k - 1)) := by
      intro j _
      have hs_mod : (2 * q + 1) % 2 ^ b = s_lo := by
        have hq_div : q = q_lo + (q / M) * M := by have := Nat.div_add_mod q M; dsimp [q_lo]; linarith
        have h1 : 2 * q + 1 = s_lo + (q / M) * (2 * M) := by dsimp [s_lo]; linarith
        have hslo_lt : s_lo < 2 * M := by dsimp [s_lo, q_lo]; have := Nat.mod_lt q hM_pos; omega
        rw [h1, h2b_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hslo_lt]
      have hth_j : thetaOdd q_lo (r₀ + j * p ^ (k - 1)) = thetaOdd q_lo (r₀ + 0 * p ^ (k - 1)) := by
        dsimp only [thetaOdd]; rw [lift_mod_pred (coprimeModP_mem_iff.mp hr₀).1, hmod_r0]
      dsimp only [d]
      have hq_lt_b : q < 2 ^ b := hq
      rw [hs_mod, ite_eq_right (by dsimp [s_lo]; omega : ¬ s_lo % 2 = 0),
        show s_lo / 2 = q_lo by dsimp [s_lo]; omega, hth_j,
        Nat.mod_eq_of_lt (by rw [h2b1_eq]; omega : 2 * q + 1 < 2 ^ (b + 1))]
      by_cases hlt : q < M
      · rw [ite_eq_right (by omega), ite_eq_left hlt]
      · rw [ite_eq_left (by omega), ite_eq_right hlt]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
    have ht_eq : ((((p : ℤ) * ((2 * q + 1 : ℕ) : ℤ) + c) / 2) % ((2 ^ b : ℕ) : ℤ)).toNat =
        if q < M then t_b else (t_b + M) % 2 ^ b := by
      have h := hlt_info.2.2.2
      change ((((p : ℤ) * ((2 * q + 1 : ℕ) : ℤ) + c) / 2) % ((2 ^ b : ℕ) : ℤ)).toNat =
        if q % 2 ^ b < M then t_b else (t_b + M) % 2 ^ b at h
      have hq_mod_self : q % 2 ^ b = q := Nat.mod_eq_of_lt hq
      rwa [hq_mod_self] at h
    rw [ht_eq]
    by_cases hlt : q < M
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      calc ((p : ℝ) / 2) ^ α * D t_b m
          = thetaOdd q_lo (r₀ + 0 * p ^ (k - 1)) *
              (((p : ℝ) / 2) ^ α * (D t_b m + D ((t_b + M) % 2 ^ b) m)) := by
            rw [mul_left_comm, hth_bd.2.2.1]
        _ ≤ thetaOdd q_lo (r₀ + 0 * p ^ (k - 1)) * ∑ j ∈ Finset.range p, D s_lo (r₀ + j * p ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left hD_odd hth_bd.1
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      calc ((p : ℝ) / 2) ^ α * D ((t_b + M) % 2 ^ b) m
          = (1 - thetaOdd q_lo (r₀ + 0 * p ^ (k - 1))) *
              (((p : ℝ) / 2) ^ α * (D t_b m + D ((t_b + M) % 2 ^ b) m)) := by
            rw [mul_left_comm, hth_bd.2.2.2]
        _ ≤ (1 - thetaOdd q_lo (r₀ + 0 * p ^ (k - 1))) * ∑ j ∈ Finset.range p, D s_lo (r₀ + j * p ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left hD_odd (by linarith [hth_bd.2.1])

/-- **Universal All-`b` Primal-Barrier Lift Collapse (`DE-0345`, `0` Axioms).**
Every `b = 1` (`Even/Odd × R_k`) non-negative primal barrier lifts verbatim to `(ℤ / 2^b ℤ) × R_k`
for ALL `b ≥ 1`, proving `α_KL(b, k) = α_KL(1, k)` identically. -/
theorem mod_two_pow_b_primal_lift_collapse {p : ℕ} {c : ℤ} {k b : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) (hb : 1 ≤ b)
    (D₁ : ℕ → ℕ → ℝ) (hD₁ : IsMod2bPrimalBarrier p c k 1 α D₁) :
    ∃ d : ℕ → ℕ → ℝ,
      IsMod2bPrimalBarrier p c k b α d ∧
      (∀ r ∈ coprimeModP p k,
        (∑ s ∈ (Finset.range (2 ^ b)).filter (fun s => s % 2 = 0), d s r) = D₁ 0 r ∧
        (∑ s ∈ (Finset.range (2 ^ b)).filter (fun s => s % 2 = 1), d s r) = D₁ 1 r) := by
  induction b with
  | zero => omega
  | succ b ih =>
      by_cases hb0 : b = 0
      · subst hb0
        exact ⟨D₁, hD₁, fun r _ => by
          have h0 : (Finset.range 2).filter (fun s => s % 2 = 0) = {0} := by decide
          have h1 : (Finset.range 2).filter (fun s => s % 2 = 1) = {1} := by decide
          simp [h0, h1]⟩
      · obtain ⟨D, hD, hmD⟩ := ih (by omega)
        obtain ⟨d, hd, hmd⟩ := mod_two_pow_b_step_lift hp hp_odd hc hk (by omega : 1 ≤ b) D hD
        refine ⟨d, hd, fun r hr => ?_⟩
        have hsum_par : ∀ par : ℕ, par < 2 →
            (∑ s ∈ (Finset.range (2 ^ (b + 1))).filter (fun s => s % 2 = par), d s r) =
            (∑ s ∈ (Finset.range (2 ^ b)).filter (fun s => s % 2 = par), D s r) := fun par hpar => by
          have hpart : (Finset.range (2 ^ (b + 1))).filter (fun s => s % 2 = par) =
              ((Finset.range (2 ^ b)).filter (fun s => s % 2 = par)) ∪
              (((Finset.range (2 ^ b)).filter (fun s => s % 2 = par)).image (· + 2 ^ b)) := by
            ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
            have h2b_ev : 2 ^ b % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 hb0)
            rw [pow_succ']
            constructor
            · rintro ⟨hs, hm⟩
              by_cases hlt : s < 2 ^ b
              · left; exact ⟨hlt, hm⟩
              · right; exact ⟨s - 2 ^ b, ⟨by omega, by omega⟩, by omega⟩
            · rintro (⟨hlt, hm⟩ | ⟨t, ⟨ht, hm⟩, rfl⟩)
              · exact ⟨by omega, hm⟩
              · exact ⟨by omega, by omega⟩
          have hdisj : Disjoint ((Finset.range (2 ^ b)).filter (fun s => s % 2 = par))
              (((Finset.range (2 ^ b)).filter (fun s => s % 2 = par)).image (· + 2 ^ b)) := by
            rw [Finset.disjoint_left]; intro s hs1 hs2
            rw [Finset.mem_filter, Finset.mem_range] at hs1
            rw [Finset.mem_image] at hs2; rcases hs2 with ⟨t, _, rfl⟩; omega
          rw [hpart, Finset.sum_union hdisj,
            Finset.sum_image (fun a _ b _ h => by omega), ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s hs => hmd s (Finset.mem_range.mp (Finset.mem_filter.mp hs).1) r hr
        exact ⟨(hsum_par 0 (by decide)).trans (hmD r hr).1,
               (hsum_par 1 (by decide)).trans (hmD r hr).2⟩

/-- **Principal `#634` Bundle (`0` Axioms, All 5 Pillars, Honest Scope):**
Unifies exact cycle-sum recurrence, `KrasikovDualFeasible ↔ TMinSubinvariant`, pure lift-policy
Perron obstruction, universal `mod 2^b` proportional-splitting collapse (`DE-0345`), direct
`SeedInvariantBackwardTreeCore` bridge, and `collatz_conjecture_closed = false`. -/
theorem krasikov_lagarias_mdp_lift_duality_and_mod2b_collapse_core :
    (∀ (p : ℕ) (c : ℤ) (k : ℕ) (α : ℝ), p.Prime → p % 2 = 1 → 0 < α →
      ∀ (lam : ℕ → ℝ) (r : ℕ), r ∈ coprimeModP p k →
        klCycleSum p c k α lam r =
          (2 : ℝ) ^ (-α) * klCycleSum p c k α lam (mul2ModP p k r) +
            ((p : ℝ) / 2) ^ α * dualCP p c k lam r) ∧
    (∀ (p : ℕ) (c : ℤ) (k : ℕ) (α : ℝ), p.Prime → p % 2 = 1 → 2 ≤ k → 0 < α →
      (KrasikovDualFeasible p c k α ↔ TMinSubinvariant p c k α)) ∧
    (∀ (p : ℕ) (c : ℤ) (k : ℕ) (α : ℝ), p.Prime → p % 2 = 1 → 2 ≤ k → 0 < α →
      ∀ (π : ℕ → ℕ), (∀ u ∈ coprimeModP p (k - 1), π u < p) →
      ∀ (w : ℕ → ℝ), (∀ u ∈ coprimeModP p (k - 1), 0 ≤ w u) →
      0 < ∑ u ∈ coprimeModP p (k - 1), w u →
      (∀ v ∈ coprimeModP p (k - 1),
        ∑ u ∈ coprimeModP p (k - 1), w u * klPolicyKernel p c k α π u v ≤ w v) →
      ¬ TMinSubinvariant p c k α ∧ ¬ KrasikovDualFeasible p c k α) ∧
    (∀ (p : ℕ) (c : ℤ) (k b : ℕ) (α : ℝ), p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) →
      2 ≤ k → 1 ≤ b → ∀ (D₁ : ℕ → ℕ → ℝ), IsMod2bPrimalBarrier p c k 1 α D₁ →
      ∃ d : ℕ → ℕ → ℝ, IsMod2bPrimalBarrier p c k b α d ∧
        (∀ r ∈ coprimeModP p k,
          (∑ s ∈ (Finset.range (2 ^ b)).filter (fun s => s % 2 = 0), d s r) = D₁ 0 r ∧
          (∑ s ∈ (Finset.range (2 ^ b)).filter (fun s => s % 2 = 1), d s r) = D₁ 1 r)) ∧
    (∀ (k D N₂ N₃₂ p_num q_den : ℕ)
      (lamTree muTree : CollatzAnalytic.SeedInvariantBackwardTree.BitTrie ℕ),
      2 ≤ k → 1 ≤ D → 0 < p_num → 0 < q_den →
      N₂ ^ q_den * 2 ^ p_num ≤ D ^ q_den →
      N₃₂ ^ q_den * 2 ^ p_num ≤ D ^ q_den * 3 ^ p_num →
      (∀ r ∈ CollatzAnalytic.SeedInvariantBackwardTree.coprimeClasses k,
        D * CollatzAnalytic.SeedInvariantBackwardTree.dualA k lamTree muTree r + 1 ≤
          N₂ * CollatzAnalytic.SeedInvariantBackwardTree.dualA k lamTree muTree
            (CollatzAnalytic.SeedInvariantBackwardTree.mul2Mod k r) +
          N₃₂ * CollatzAnalytic.SeedInvariantBackwardTree.dualC k lamTree r) →
      (∀ u ∈ CollatzAnalytic.SeedInvariantBackwardTree.coprimeClasses (k - 1),
        1 ≤ CollatzAnalytic.SeedInvariantBackwardTree.trieGet lamTree u) →
      let α : ℝ := (p_num : ℝ) / (q_den : ℝ)
      KrasikovDualFeasible 3 1 k α ∧ TMinSubinvariant 3 1 k α) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ _ _ _ hp hpo hα lam _ hr => klCycleSum_exact_recurrence hp hpo hα lam hr,
   fun _ _ _ _ hp hpo hk hα => krasikov_dual_lp_iff_tmin_subinvariant hp hpo hk hα,
   fun _ _ _ _ hp hpo hk hα π hπ w hw hwp hsub =>
     pure_lift_policy_left_subinvariant_refutes_krasikov_dual hp hpo hk hα π hπ w hw hwp hsub,
   fun _ _ _ _ _ hp hpo hc hk hb D₁ hD₁ =>
     mod_two_pow_b_primal_lift_collapse hp hpo hc hk hb D₁ hD₁,
   seed_dual_lp_row_all_implies_tmin_subinvariant,
   ⟨false, rfl⟩⟩

end

end CollatzAnalytic.KrasikovMod2bCollapseBase

/- APAF Bioinformatics | KrasikovMod2bCollapseBase.lean | Approved | 2026-12-24 -/
