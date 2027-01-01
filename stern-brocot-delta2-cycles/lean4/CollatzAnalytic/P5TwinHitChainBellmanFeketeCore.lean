/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.P5TwinHitChainBellmanCertData
import CollatzAnalytic.P5TwinFourChainAndFeketeCertBase

/-!
# Level-`B = 6` Hit-Chain Bellman Fekete Floor & `α_max < 9/7` for `p = 5` `p5_twin` (`SB #762`)

Unconditional, zero-axiom formalisation (zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` / `maxRecDepth` overrides; zero `MeasureTheory`, zero `Padic`, zero legacy
`#613`/`#614`/`#689` hubs):

1. **Rational lower brackets for `z^t` and `(5/2)^s_*`:**
   `(p5QPowLo t : ℝ) / 10000 ≤ (twinWeightW 5) ^ t` for all `t ≤ 8`, and
   `18150 / 10000 < ((5 : ℝ) / 2) ^ (twinRootS 5)` via the exact twin-root identity
   `((5 : ℝ) / 2) ^ (twinRootS 5) = 5 * (1 - twinWeightW 5)`.
2. **Mod-25 chain & mod-`15625` hit-index transport:**
   lifts the 2,500-leaf balanced `B = 6` certificate (`P5TwinHitChainBellmanCertData`) to a
   strictly positive weight `p5B6Val` on all `12,500` units in `coprimeModP 5 6`.
3. **Discrete maximum-principle sub-eigenvector inequality (`p5_twin_b6_subeig`):**
   without expanding any cycle sums, proves directly via `klCycleSum_exact_recurrence` and
   `Finset.exists_min_image` that for every `w ∈ coprimeModP 5 7`,
   `(632 / 1000 : ℝ) * p5B6Val (w % 5 ^ 6) ≤ klCycleSum 5 1 7 (twinRootS 5) p5B6Val w`.
4. **Sharp level-`B = 6` Fekete floor & worst-cylinder exponent (`p5_twin_fekete_ge_632_div_1000`,
   `p5_twin_alpha_max_lt_nine_sevenths`):** doubles `SB #755`'s floor (`316/1000 -> 632/1000`) via
   exact comparison prefactor `C = (a_lo * d_lo) / (a_hi * (632/1000)^5) > 0`, bounding the
   worst-cylinder exponent `d_cyl(5, s_*(5)) = 1 - log_5 ρ_* < 9/7` (`2.625x` rational excess cut
   `3/4 -> 2/7`; `2.51057x` direct log excess `0.715786 -> 0.285109`), giving an upper bound on
   pointwise upper local dimensions via positive level-1 seed comparison (not a formalised `=`).
5. **Four-regime separation, non-vacuity witnesses, & principal `SB #762` bundle.**

Attribution: extends `SB #754`/`#755` (`P5TwinFourChainAndFeketeCertBase`), adopts the
Feng-Feng (`arXiv:2103.01700`) certified block-floor pipeline on the mod-`25` four-chain
Bellman operator, and credits `rStation` `collatz_489`/`collatz_491` (`cassian_mahler`).
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

noncomputable section

open scoped BigOperators Classical
open Filter Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.TwinRootElementaryBoundsBase
open CollatzAnalytic.P5TwinHitChainBellmanCertData

/-! ## 1. Rational Lower Brackets for `twinWeightW 5 ^ t` and `(5 / 2) ^ (twinRootS 5)` -/

/-- Sound `D = 10000`-scaled lower bound on `(twinWeightW 5) ^ t` for all `t : ℕ` (`0` for `t ≥ 9`). -/
lemma p5QPowLo_le_twinWeightW_pow (t : ℕ) :
    (p5QPowLo t : ℝ) / 10000 ≤ (twinWeightW 5) ^ t := by
  by_cases ht : t ≤ 8
  · have hz : (6368 / 10000 : ℝ) ≤ twinWeightW 5 := p5_twin_z_star_bracket.1.le
    have hpow : (6368 / 10000 : ℝ) ^ t ≤ (twinWeightW 5) ^ t :=
      pow_le_pow_left₀ (by norm_num) hz t
    refine le_trans ?_ hpow
    interval_cases t <;> norm_num [p5QPowLo]
  · have hzero : p5QPowLo t = 0 := by
      unfold p5QPowLo
      cases t with | zero => omega | succ t1 =>
      cases t1 with | zero => omega | succ t2 =>
      cases t2 with | zero => omega | succ t3 =>
      cases t3 with | zero => omega | succ t4 =>
      cases t4 with | zero => omega | succ t5 =>
      cases t5 with | zero => omega | succ t6 =>
      cases t6 with | zero => omega | succ t7 =>
      cases t7 with | zero => omega | succ t8 =>
      cases t8 with | zero => omega | succ t9 => rfl
    rw [hzero]; simp only [Nat.cast_zero, zero_div]
    exact pow_nonneg (lt_trans (by norm_num) p5_twin_z_star_bracket.1).le t

/-- Exact twin-root identity and lower bound `18150 / 10000 < (5 / 2) ^ (twinRootS 5)`. -/
lemma p5_five_div_two_pow_twinRootS_gt :
    ((5 : ℝ) / 2) ^ (twinRootS 5) = 5 * (1 - twinWeightW 5) ∧
    (18150 / 10000 : ℝ) < ((5 : ℝ) / 2) ^ (twinRootS 5) := by
  have hs := twinRoot_spec (p := 5) (by decide)
  have hlam : kirchhoffLamP 5 (twinRootS 5) = 1 :=
    p5_twin_kirchhoff_lam_eq_one_and_not_tmin.1
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ (twinRootS 5) := Real.rpow_pos_of_pos (by norm_num) _
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ (twinRootS 5) := Real.one_lt_rpow (by norm_num) hs.1
  have h5_sub : (5 : ℝ) ^ (twinRootS 5 - 1) = (2 : ℝ) ^ (twinRootS 5) - 1 := by
    unfold kirchhoffLamP at hlam
    rw [show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num, div_eq_one_iff_eq (by linarith)] at hlam
    exact hlam
  have h5a : (5 : ℝ) ^ (twinRootS 5) = 5 * ((2 : ℝ) ^ (twinRootS 5) - 1) := by
    have hsplit : (5 : ℝ) ^ (twinRootS 5) = (5 : ℝ) ^ (twinRootS 5 - 1) * 5 := by
      rw [← Real.rpow_add_one (by norm_num : (5 : ℝ) ≠ 0), sub_add_cancel]
    rw [hsplit, h5_sub]; ring
  have heq : ((5 : ℝ) / 2) ^ (twinRootS 5) = 5 * (1 - twinWeightW 5) := by
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) ≤ 2), h5a]
    unfold twinWeightW
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [h2a_pos.ne']
  have hlt : (18150 / 10000 : ℝ) < 5 * (1 - twinWeightW 5) := by
    linarith [p5_twin_z_star_bracket.2]
  exact ⟨heq, heq ▸ hlt⟩

/-! ## 2. Mod-25 Chain Identities & Lifted Level-`B = 6` Sub-Eigenvector `p5B6Val` -/

/-- Full level-`B = 6` (`mod 5^6 = 15625`) real-valued Bellman sub-eigenvector lifted from the
`2,500`-leaf hit-class certificate along the mod-25 doubling chains. Marked `irreducible` so
`isDefEq` never unfolds the `4,096`-leaf certificate tree during `Finset` or `linarith` steps. -/
irreducible_def p5B6Val (r : ℕ) : ℝ :=
  (twinWeightW 5) ^ (p5ChainStep r) *
    (p5B6Weight (p5HitIdx ((2 ^ (p5ChainStep r) * r) % 15625)) : ℝ)

private lemma p5ChainStep_mod_eq (r : ℕ) : p5ChainStep (r % 15625) = p5ChainStep r := by
  unfold p5ChainStep
  rw [Nat.mod_mod_of_dvd r (by decide : 25 ∣ 15625)]

private lemma p5B6Val_mod (r : ℕ) : p5B6Val (r % 15625) = p5B6Val r := by
  rw [p5B6Val_def, p5B6Val_def, p5ChainStep_mod_eq, Nat.mul_mod_mod]

private lemma p5Mod25_hit_iff (r : ℕ) :
    r % 25 ∈ p5Mod25HitSet ↔ (r % 25 = 3 ∨ r % 25 = 8 ∨ r % 25 = 18 ∨ r % 25 = 23) := by
  simp [p5Mod25HitSet]

private lemma p5Mod25_chain_props_fin :
    ∀ x : Fin 25, x.1 % 5 ≠ 0 →
      p5ChainStep x.1 ≤ 7 ∧
      ((2 ^ p5ChainStep x.1 * x.1) % 25 = 3 ∨ (2 ^ p5ChainStep x.1 * x.1) % 25 = 8 ∨
       (2 ^ p5ChainStep x.1 * x.1) % 25 = 18 ∨ (2 ^ p5ChainStep x.1 * x.1) % 25 = 23) ∧
      ((x.1 ≠ 3 ∧ x.1 ≠ 8 ∧ x.1 ≠ 18 ∧ x.1 ≠ 23) →
        1 ≤ p5ChainStep x.1 ∧ p5ChainStep ((2 * x.1) % 25) = p5ChainStep x.1 - 1) ∧
      ((x.1 = 3 ∨ x.1 = 8 ∨ x.1 = 18 ∨ x.1 = 23) →
        p5ChainStep x.1 = 0 ∧ 1 ≤ p5HitLen x.1 ∧ p5HitLen x.1 ≤ 8 ∧
        ((2 ^ p5HitLen x.1 * x.1) % 25 = 3 ∨ (2 ^ p5HitLen x.1 * x.1) % 25 = 8 ∨
         (2 ^ p5HitLen x.1 * x.1) % 25 = 18 ∨ (2 ^ p5HitLen x.1 * x.1) % 25 = 23) ∧
        (∀ j : Fin 8, 1 ≤ j.1 → j.1 < p5HitLen x.1 →
          (2 ^ j.1 * x.1) % 25 ≠ 3 ∧ (2 ^ j.1 * x.1) % 25 ≠ 8 ∧
          (2 ^ j.1 * x.1) % 25 ≠ 18 ∧ (2 ^ j.1 * x.1) % 25 ≠ 23)) := by
  decide

private lemma p5ChainStep_le_seven {r : ℕ} (hr : r % 5 ≠ 0) : p5ChainStep r ≤ 7 := by
  have hx : (r % 25) % 5 ≠ 0 := by rw [Nat.mod_mod_of_dvd r (by decide : 5 ∣ 25)]; exact hr
  have h := (p5Mod25_chain_props_fin ⟨r % 25, Nat.mod_lt _ (by decide)⟩ hx).1
  simpa [p5ChainStep] using h

private lemma p5ChainStep_lands_hit {r : ℕ} (hr : r % 5 ≠ 0) :
    (2 ^ p5ChainStep r * r) % 25 ∈ p5Mod25HitSet := by
  have hx : (r % 25) % 5 ≠ 0 := by rw [Nat.mod_mod_of_dvd r (by decide : 5 ∣ 25)]; exact hr
  have h := (p5Mod25_chain_props_fin ⟨r % 25, Nat.mod_lt _ (by decide)⟩ hx).2.1
  have hstep : p5ChainStep (r % 25) = p5ChainStep r := by simp [p5ChainStep]
  rw [hstep] at h
  rw [p5Mod25_hit_iff]
  simpa only [Nat.mul_mod_mod] using h

private lemma p5HitIdx_lt_and_res {u : ℕ} (hu : u < 15625) (hhit : u % 25 ∈ p5Mod25HitSet) :
    p5HitIdx u < 2500 ∧ p5HitRes (p5HitIdx u / 4) (p5HitIdx u % 4) = u := by
  rw [p5Mod25_hit_iff] at hhit
  rcases hhit with h | h | h | h
  · have hs : p5HitSlot u = 0 := by simp [p5HitSlot, h]
    unfold p5HitIdx p5HitRes; rw [hs]
    have hq : (4 * (u / 25) + 0) / 4 = u / 25 := by omega
    have hr : (4 * (u / 25) + 0) % 4 = 0 := by omega
    exact ⟨by omega, by rw [hq, hr]; simp only; omega⟩
  · have hs : p5HitSlot u = 1 := by simp [p5HitSlot, h]
    unfold p5HitIdx p5HitRes; rw [hs]
    have hq : (4 * (u / 25) + 1) / 4 = u / 25 := by omega
    have hr : (4 * (u / 25) + 1) % 4 = 1 := by omega
    exact ⟨by omega, by rw [hq, hr]; simp only; omega⟩
  · have hs : p5HitSlot u = 2 := by simp [p5HitSlot, h]
    unfold p5HitIdx p5HitRes; rw [hs]
    have hq : (4 * (u / 25) + 2) / 4 = u / 25 := by omega
    have hr : (4 * (u / 25) + 2) % 4 = 2 := by omega
    exact ⟨by omega, by rw [hq, hr]; simp only; omega⟩
  · have hs : p5HitSlot u = 3 := by simp [p5HitSlot, h]
    unfold p5HitIdx p5HitRes; rw [hs]
    have hq : (4 * (u / 25) + 3) / 4 = u / 25 := by omega
    have hr : (4 * (u / 25) + 3) % 4 = 3 := by omega
    exact ⟨by omega, by rw [hq, hr]; simp only; omega⟩

private lemma p5B6Val_pos {r : ℕ} (hr : r % 5 ≠ 0) : 0 < p5B6Val r := by
  rw [p5B6Val_def]
  set h : ℕ := (2 ^ p5ChainStep r * r) % 15625
  have hh_lt : h < 15625 := Nat.mod_lt _ (by decide)
  have hh_hit : h % 25 ∈ p5Mod25HitSet := by
    dsimp only [h]
    rw [Nat.mod_mod_of_dvd _ (by decide : 25 ∣ 15625)]
    exact p5ChainStep_lands_hit hr
  have hidx_lt : p5HitIdx h < 2500 := (p5HitIdx_lt_and_res hh_lt hh_hit).1
  have hw_pos : 0 < p5B6Weight (p5HitIdx h) := (p5B6_hit_cert hidx_lt).1
  have hz_pos : 0 < twinWeightW 5 := lt_trans (by norm_num) p5_twin_z_star_bracket.1
  exact mul_pos (pow_pos hz_pos _) (by exact_mod_cast hw_pos)

private lemma p5B6Val_nonhit_step {r : ℕ} (hr : r % 5 ≠ 0) (hnh : r % 25 ∉ p5Mod25HitSet) :
    p5B6Val r = twinWeightW 5 * p5B6Val (2 * r) := by
  have hx : (r % 25) % 5 ≠ 0 := by rw [Nat.mod_mod_of_dvd r (by decide : 5 ∣ 25)]; exact hr
  rw [p5Mod25_hit_iff] at hnh
  push Not at hnh
  have hpr := (p5Mod25_chain_props_fin ⟨r % 25, Nat.mod_lt _ (by decide)⟩ hx).2.2.1 hnh
  have ht_eq : p5ChainStep (r % 25) = p5ChainStep r := by simp [p5ChainStep]
  have ht2_eq : p5ChainStep (2 * r) = p5ChainStep ((2 * (r % 25)) % 25) := by
    unfold p5ChainStep; rw [Nat.mod_mod, Nat.mul_mod_mod]
  rw [ht_eq] at hpr
  have ht_ge1 : 1 ≤ p5ChainStep r := hpr.1
  have ht2 : p5ChainStep (2 * r) = p5ChainStep r - 1 := ht2_eq.trans hpr.2
  have harg : 2 ^ p5ChainStep (2 * r) * (2 * r) = 2 ^ p5ChainStep r * r := by
    rw [ht2, show 2 ^ (p5ChainStep r - 1) * (2 * r) = (2 ^ (p5ChainStep r - 1) * 2) * r by ring,
      ← pow_succ, Nat.sub_add_cancel ht_ge1]
  rw [p5B6Val_def, p5B6Val_def, harg, ht2, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel ht_ge1]

private lemma p5B6Val_at_hit {u : ℕ} (hu : u < 15625) (hhit : u % 25 ∈ p5Mod25HitSet) :
    p5B6Val u = (p5B6Weight (p5HitIdx u) : ℝ) := by
  have hu5 : u % 5 ≠ 0 := by
    rw [p5Mod25_hit_iff] at hhit; omega
  have hx : (u % 25) % 5 ≠ 0 := by rw [Nat.mod_mod_of_dvd u (by decide : 5 ∣ 25)]; exact hu5
  have h0 : p5ChainStep u = 0 := by
    have h := ((p5Mod25_chain_props_fin ⟨u % 25, Nat.mod_lt _ (by decide)⟩ hx).2.2.2
      ((p5Mod25_hit_iff u).mp hhit)).1
    simpa [p5ChainStep] using h
  rw [p5B6Val_def, h0, pow_zero, pow_zero, one_mul, one_mul, Nat.mod_eq_of_lt hu]

private lemma p5_dualCP_hit_ge_childMin {w : ℕ} (hw : w ∈ coprimeModP 5 7)
    (hhit : w % 25 ∈ p5Mod25HitSet) :
    (p5ChildMinScaled (w % 15625) : ℝ) / 10000 ≤ dualCP 5 1 7 p5B6Val w := by
  have hw_lt : w < 78125 := by simpa using (coprimeModP_mem_iff.mp hw).1
  have hhit_or := (p5Mod25_hit_iff w).mp hhit
  set u : ℕ := w % 15625
  set r₀ : ℕ := ((2 * w - 1) / 5) % 15625
  have h5_dvd : 5 ∣ (2 * w - 1) := by omega
  have hr0_mod5 : r₀ % 5 ≠ 0 := by
    dsimp only [r₀]; rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 15625)]; omega
  have hr0_mem : r₀ ∈ coprimeModP 5 6 := by
    rw [coprimeModP_mem_iff]; exact ⟨by simpa using Nat.mod_lt _ (by decide : 0 < 15625), hr0_mod5⟩
  have hr0_child : oddChildModP 5 1 7 r₀ = w := by
    have hc := oddChildModP_cast_eq (1 : ℤ) (by decide : Nat.Prime 5) r₀ (k := 7)
    have h2inv : (2 : ℤ) * (((5 ^ 7 + 1) / 2 : ℕ) : ℤ) = ((5 ^ 7 : ℕ) : ℤ) + 1 := by
      exact_mod_cast two_mul_inv2_pow_p (by decide : 5 % 2 = 1) (k := 7)
    have h5r0 : (5 : ℤ) * (r₀ : ℤ) + 1 ≡ 2 * (w : ℤ) [ZMOD ((5 ^ 7 : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have hdiv_w : 5 * ((2 * w - 1) / 5) + 1 = 2 * w := by omega
      have hq : (2 * w - 1) / 5 = r₀ + 15625 * (((2 * w - 1) / 5) / 15625) := by
        dsimp only [r₀]; omega
      refine ⟨(((2 * w - 1) / 5) / 15625 : ℕ), ?_⟩
      have hN : 2 * w = (5 * r₀ + 1) + 78125 * (((2 * w - 1) / 5) / 15625) := by omega
      have hZ : (2 : ℤ) * (w : ℤ) = (5 : ℤ) * (r₀ : ℤ) + 1 +
          ((5 ^ 7 : ℕ) : ℤ) * ((((2 * w - 1) / 5) / 15625 : ℕ) : ℤ) := by
        exact_mod_cast hN
      linarith
    have hmul := h5r0.mul_right (((5 ^ 7 + 1) / 2 : ℕ) : ℤ)
    have hrhs : 2 * (w : ℤ) * (((5 ^ 7 + 1) / 2 : ℕ) : ℤ) ≡ (w : ℤ) [ZMOD ((5 ^ 7 : ℕ) : ℤ)] := by
      rw [show 2 * (w : ℤ) * (((5 ^ 7 + 1) / 2 : ℕ) : ℤ) =
        (w : ℤ) * (2 * (((5 ^ 7 + 1) / 2 : ℕ) : ℤ)) by ring, h2inv]
      rw [Int.modEq_iff_dvd]; exact ⟨-(w : ℤ), by ring⟩
    have hfin : (oddChildModP 5 1 7 r₀ : ℤ) ≡ (w : ℤ) [ZMOD ((5 ^ 7 : ℕ) : ℤ)] :=
      (hc ▸ Int.mod_modEq _ _).trans (hmul.trans hrhs)
    have hlt_c : (oddChildModP 5 1 7 r₀ : ℤ) < ((5 ^ 7 : ℕ) : ℤ) := by
      rw [hc]; exact Int.emod_lt_of_pos _ (by norm_num)
    have hlt_w : (w : ℤ) < ((5 ^ 7 : ℕ) : ℤ) := by exact_mod_cast (coprimeModP_mem_iff.mp hw).1
    rw [Int.ModEq, Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt_c,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt_w] at hfin
    exact_mod_cast hfin
  have hsingle : p5B6Val r₀ ≤ dualCP 5 1 7 p5B6Val w := by
    unfold dualCP
    have hr0_mem' : r₀ ∈ coprimeModP 5 (7 - 1) := hr0_mem
    have hterm : p5B6Val r₀ = if oddChildModP 5 1 7 r₀ = w then p5B6Val r₀ else 0 := by
      simp only [hr0_child, ↓reduceIte]
    rw [hterm]
    exact Finset.single_le_sum
      (f := fun x => if oddChildModP 5 1 7 x = w then p5B6Val x else 0)
      (fun x hx => by
        split_ifs
        · exact (p5B6Val_pos (coprimeModP_mem_iff.mp hx).2).le
        · exact le_rfl) hr0_mem'
  refine le_trans ?_ hsingle
  set base : ℕ := ((2 * u - 1) / 5) % 3125
  have hbase_eq : r₀ % 3125 = base := by
    dsimp only [r₀, base, u]
    rw [Nat.mod_mod_of_dvd _ (by decide : 3125 ∣ 15625)]
    omega
  set j : ℕ := r₀ / 3125
  have hj_lt : j < 5 := by dsimp only [j, r₀]; omega
  have hr0_eq : r₀ = base + j * 3125 := by dsimp only [j]; omega
  have hmin_le : p5ChildMinScaled u ≤ p5ChildScaled base j := by
    change min (p5ChildScaled base 0)
      (min (p5ChildScaled base 1)
        (min (p5ChildScaled base 2)
          (min (p5ChildScaled base 3) (p5ChildScaled base 4)))) ≤ p5ChildScaled base j
    interval_cases j <;> simp only [min_le_iff, le_refl, true_or, or_true]
  have hscaled_le : (p5ChildScaled base j : ℝ) / 10000 ≤ p5B6Val r₀ := by
    unfold p5ChildScaled
    rw [p5B6Val_def, ← hr0_eq, Nat.cast_mul, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      (p5QPowLo_le_twinWeightW_pow (p5ChainStep r₀))
      (Nat.cast_nonneg _)
  exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hmin_le) (by norm_num)) hscaled_le

/-! ## 3. Discrete Maximum Principle & Level-`B = 6` Sub-Eigenvector Theorem -/

private lemma klCycleSum_five_nonhit_iter {k : ℕ} {α : ℝ} (hα : 0 < α) (f : ℕ → ℝ)
    {r : ℕ} (hr : r ∈ coprimeModP 5 k) :
    ∀ n : ℕ, (∀ j < n, dualCP 5 1 k f (mul2PowP 5 k j r) = 0) →
      klCycleSum 5 1 k α f r =
        ((2 : ℝ) ^ (-α)) ^ n * klCycleSum 5 1 k α f (mul2PowP 5 k n r)
  | 0, _ => by simp [mul2PowP_zero (coprimeModP_mem_iff.mp hr).1]
  | n + 1, hz => by
      have hrec := klCycleSum_exact_recurrence (p := 5) (c := 1) (by decide) (by decide) hα f hr
      have hz0 : dualCP 5 1 k f r = 0 := by
        simpa only [mul2PowP_zero (coprimeModP_mem_iff.mp hr).1] using hz 0 (by omega)
      rw [hz0, mul_zero, add_zero] at hrec
      have hnext := mul2ModP_mem (by decide : Nat.Prime 5) (by decide) hr
      have ih := klCycleSum_five_nonhit_iter hα f hnext n fun j hj => by
        have h := hz (j + 1) (by omega)
        rwa [mul2PowP_succ] at h
      rw [hrec, ih, ← mul_assoc, ← pow_succ', mul2PowP_succ]

private lemma discrete_max_principle_aux {S : Finset ℕ} (hne : S.Nonempty) (g : ℕ → ℝ)
    (hstep : ∀ w ∈ S, ∃ q : ℝ, ∃ w' ∈ S, 0 < q ∧ q < 1 ∧ q * g w' ≤ g w) :
    ∀ w ∈ S, 0 ≤ g w := by
  obtain ⟨w_min, hw_min_mem, hw_min_le⟩ := Finset.exists_min_image S g hne
  have hg_nonneg : 0 ≤ g w_min := by
    by_contra hneg
    push Not at hneg
    obtain ⟨q, w', hw'_mem, hq0, hq1, hqle⟩ := hstep w_min hw_min_mem
    have hmin_le : g w_min ≤ g w' := hw_min_le w' hw'_mem
    nlinarith
  exact fun w hw => le_trans hg_nonneg (hw_min_le w hw)

private lemma finset_pos_bounds_exists (s : Finset ℕ) (hne : s.Nonempty) (f : ℕ → ℝ)
    (hf : ∀ u ∈ s, 0 < f u) :
    ∃ a_lo a_hi : ℝ, 0 < a_lo ∧ 0 < a_hi ∧
      (∀ u ∈ s, a_lo ≤ f u) ∧ (∀ u ∈ s, f u ≤ a_hi) := by
  refine ⟨s.inf' hne f, s.sup' hne f, (Finset.lt_inf'_iff _).mpr hf, ?_,
    fun u hu => Finset.inf'_le f hu, fun u hu => Finset.le_sup' f hu⟩
  obtain ⟨u, hu⟩ := hne
  exact lt_of_lt_of_le (hf u hu) (Finset.le_sup' f hu)

/-- **Discrete Maximum Principle (`SB #762` Core Inequality):**
For every unit `w ∈ coprimeModP 5 7`,
`(632 / 1000 : ℝ) * p5B6Val (w % 5 ^ 6) ≤ klCycleSum 5 1 7 (twinRootS 5) p5B6Val w`. -/
theorem p5_twin_b6_subeig :
    ∀ w ∈ coprimeModP 5 7,
      (632 / 1000 : ℝ) * p5B6Val (w % 5 ^ 6) ≤ klCycleSum 5 1 7 (twinRootS 5) p5B6Val w := by
  have hs := twinRoot_spec (p := 5) (by decide)
  set α : ℝ := twinRootS 5
  set z : ℝ := twinWeightW 5
  have hz_eq : (2 : ℝ) ^ (-α) = z := rfl
  have hz_pos : 0 < z := lt_trans (by norm_num) p5_twin_z_star_bracket.1
  have hz_lt1 : z < 1 := lt_trans p5_twin_z_star_bracket.2 (by norm_num)
  let g : ℕ → ℝ := fun w => klCycleSum 5 1 7 α p5B6Val w - (632 / 1000 : ℝ) * p5B6Val w
  have hg_all : ∀ w ∈ coprimeModP 5 7, 0 ≤ g w := by
    refine discrete_max_principle_aux (coprimeModP_nonempty (by decide) (by decide)) g ?_
    intro w_min hw_min_mem
    have hw_mod5 : w_min % 5 ≠ 0 := (coprimeModP_mem_iff.mp hw_min_mem).2
    by_cases hhit : w_min % 25 ∈ p5Mod25HitSet
    · -- Hit case: step once via `klCycleSum_exact_recurrence` + `L - 1` zero-`dualCP` steps
      set u : ℕ := w_min % 15625
      have hu_lt : u < 15625 := Nat.mod_lt _ (by decide)
      have hu_mod25 : u % 25 = w_min % 25 := Nat.mod_mod_of_dvd _ (by decide : 25 ∣ 15625)
      have hu_hit : u % 25 ∈ p5Mod25HitSet := hu_mod25.symm ▸ hhit
      have hu_x : (u % 25) % 5 ≠ 0 := by
        rw [Nat.mod_mod_of_dvd u (by decide : 5 ∣ 25), Nat.mod_mod_of_dvd w_min (by decide : 5 ∣ 15625)]
        exact hw_mod5
      have hpr := (p5Mod25_chain_props_fin ⟨u % 25, Nat.mod_lt _ (by decide)⟩ hu_x).2.2.2
        ((p5Mod25_hit_iff u).mp hu_hit)
      set L : ℕ := p5HitLen u
      have hL_eq : p5HitLen (u % 25) = L := by simp [L, p5HitLen]
      rw [hL_eq] at hpr
      have hL_ge1 : 1 ≤ L := hpr.2.1
      have hL_le8 : L ≤ 8 := hpr.2.2.1
      set w1 : ℕ := mul2ModP 5 7 w_min
      set w' : ℕ := mul2PowP 5 7 L w_min
      have hw1_mem : w1 ∈ coprimeModP 5 7 := mul2ModP_mem (by decide) (by decide) hw_min_mem
      have hw'_mem : w' ∈ coprimeModP 5 7 := mul2PowP_mem (by decide) (by decide) hw_min_mem
      have hzero_chain : ∀ j < L - 1, dualCP 5 1 7 p5B6Val (mul2PowP 5 7 j w1) = 0 := by
        intro j hj
        refine dualCP_five_eq_zero_of_not_hit 7 (by decide) p5B6Val _ ?_
        have hstep : mul2PowP 5 7 j w1 = mul2PowP 5 7 (j + 1) w_min := (mul2PowP_succ 5 7 j w_min).symm
        rw [hstep]
        unfold mul2PowP
        rw [Nat.mod_mod_of_dvd _ (by decide : 25 ∣ 5 ^ 7)]
        have hj_ltL : j + 1 < L := Nat.add_lt_of_lt_sub hj
        have hj_lt8 : j + 1 < 8 := lt_of_lt_of_le hj_ltL hL_le8
        have hfin := hpr.2.2.2.2 ⟨j + 1, hj_lt8⟩ (Nat.succ_pos j) hj_ltL
        have hmod_eq : (2 ^ (j + 1) * w_min) % 25 = (2 ^ (j + 1) * (u % 25)) % 25 := by
          rw [hu_mod25, Nat.mul_mod_mod]
        rw [p5Mod25_hit_iff, hmod_eq]; push Not; exact hfin
      have hrec0 := klCycleSum_exact_recurrence (p := 5) (c := 1) (by decide) (by decide)
        hs.1 p5B6Val hw_min_mem
      have hchain := klCycleSum_five_nonhit_iter hs.1 p5B6Val hw1_mem (L - 1) hzero_chain
      have hw'_eq : mul2PowP 5 7 (L - 1) w1 = w' := by
        dsimp only [w1, w']
        rw [← mul2PowP_succ, Nat.sub_add_cancel hL_ge1]
      rw [hw'_eq] at hchain
      have hA_eq : klCycleSum 5 1 7 α p5B6Val w_min =
          z ^ L * klCycleSum 5 1 7 α p5B6Val w' +
            ((5 : ℝ) / 2) ^ α * dualCP 5 1 7 p5B6Val w_min := by
        rw [hrec0, hchain, hz_eq, show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num,
          ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hL_ge1]
      set idx : ℕ := p5HitIdx u
      obtain ⟨hidx_lt, hres_eq⟩ := p5HitIdx_lt_and_res hu_lt hu_hit
      have hcert := p5B6_hit_cert hidx_lt
      dsimp only at hcert
      rw [hres_eq] at hcert
      have hVal_w : p5B6Val w_min = (p5B6Weight idx : ℝ) := by
        rw [← p5B6Val_mod, p5B6Val_at_hit hu_lt hu_hit]
      set unxt : ℕ := (2 ^ L * u) % 15625
      have hunxt_eq : w' % 15625 = unxt := by
        dsimp only [w', unxt, u, mul2PowP]
        rw [Nat.mod_mod_of_dvd _ (by decide : 15625 ∣ 5 ^ 7), Nat.mul_mod_mod]
      have hunxt_hit : unxt % 25 ∈ p5Mod25HitSet := by
        dsimp only [unxt]
        rw [Nat.mod_mod_of_dvd _ (by decide : 25 ∣ 15625)]
        simpa only [Nat.mul_mod_mod] using (p5Mod25_hit_iff _).mpr hpr.2.2.2.1
      have hVal_w' : p5B6Val w' = (p5B6Weight (p5HitIdx unxt) : ℝ) := by
        rw [← p5B6Val_mod, hunxt_eq, p5B6Val_at_hit (Nat.mod_lt _ (by decide)) hunxt_hit]
      have hcert_real : (632 / 1000 : ℝ) * (p5B6Weight idx : ℝ) ≤
          (632 / 1000 : ℝ) * ((p5QPowLo L : ℝ) / 10000) * (p5B6Weight (p5HitIdx unxt) : ℝ) +
            (18150 / 10000 : ℝ) * ((p5ChildMinScaled u : ℝ) / 10000) := by
        have hN : (6320 * 10000 * p5B6Weight idx : ℝ) ≤
            (6320 * p5QPowLo L * p5B6Weight (p5HitIdx unxt) + 18150 * p5ChildMinScaled u : ℝ) := by
          exact_mod_cast hcert.2
        generalize h1 : (p5B6Weight idx : ℝ) = v1 at hN ⊢
        generalize h2 : (p5QPowLo L : ℝ) = qL at hN ⊢
        generalize h3 : (p5B6Weight (p5HitIdx unxt) : ℝ) = v2 at hN ⊢
        generalize h4 : (p5ChildMinScaled u : ℝ) = mc at hN ⊢
        linarith
      have hqpow := p5QPowLo_le_twinWeightW_pow L
      have h52 := p5_five_div_two_pow_twinRootS_gt.2.le
      have hdual := p5_dualCP_hit_ge_childMin hw_min_mem hhit
      have hcomb : (632 / 1000 : ℝ) * p5B6Val w_min ≤
          (632 / 1000 : ℝ) * z ^ L * p5B6Val w' + ((5 : ℝ) / 2) ^ α * dualCP 5 1 7 p5B6Val w_min := by
        rw [hVal_w, hVal_w']
        have ht1 : (632 / 1000 : ℝ) * ((p5QPowLo L : ℝ) / 10000) * (p5B6Weight (p5HitIdx unxt) : ℝ) ≤
            (632 / 1000 : ℝ) * z ^ L * (p5B6Weight (p5HitIdx unxt) : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqpow (by norm_num))
            (Nat.cast_nonneg _)
        have ht2 : (18150 / 10000 : ℝ) * ((p5ChildMinScaled u : ℝ) / 10000) ≤
            ((5 : ℝ) / 2) ^ α * dualCP 5 1 7 p5B6Val w_min :=
          mul_le_mul h52 hdual (by positivity) (by positivity)
        exact le_trans hcert_real (add_le_add ht1 ht2)
      have hg_step : z ^ L * g w' ≤ g w_min := by
        dsimp only [g]; rw [hA_eq]
        generalize h1 : klCycleSum 5 1 7 α p5B6Val w' = A'
        generalize h2 : dualCP 5 1 7 p5B6Val w_min = D0 at hcomb ⊢
        generalize h3 : p5B6Val w_min = V0 at hcomb ⊢
        generalize h4 : p5B6Val w' = V1 at hcomb ⊢
        linarith
      exact ⟨z ^ L, w', hw'_mem, pow_pos hz_pos L, pow_lt_one₀ hz_pos.le hz_lt1 (by omega), hg_step⟩
    · -- Non-hit case: exact scaling `g w_min = z * g (mul2ModP 5 7 w_min)`
      set w1 : ℕ := mul2ModP 5 7 w_min
      have hw1_mem : w1 ∈ coprimeModP 5 7 := mul2ModP_mem (by decide) (by decide) hw_min_mem
      have hrec := klCycleSum_exact_recurrence (p := 5) (c := 1) (by decide) (by decide)
        hs.1 p5B6Val hw_min_mem
      rw [dualCP_five_eq_zero_of_not_hit 7 (by decide) p5B6Val w_min hhit, mul_zero, add_zero] at hrec
      have hval_step : p5B6Val w_min = z * p5B6Val w1 := by
        have h1 := p5B6Val_nonhit_step hw_mod5 hhit
        have h2 : p5B6Val w1 = p5B6Val (2 * w_min) := by
          dsimp only [w1, mul2ModP]
          rw [← p5B6Val_mod ((2 * w_min) % 5 ^ 7), Nat.mod_mod_of_dvd _ (by decide : 15625 ∣ 5 ^ 7),
            p5B6Val_mod]
        rw [h2]; exact h1
      have hg_eq : g w_min = z * g w1 := by
        dsimp only [g]; rw [hrec, hz_eq, hval_step]; ring
      exact ⟨z, w1, hw1_mem, hz_pos, hz_lt1, hg_eq.ge⟩
  intro w hw
  have hgw : 0 ≤ g w := hg_all w hw
  have hmod : p5B6Val (w % 5 ^ 6) = p5B6Val w := by
    simpa [show (5 ^ 6 : ℕ) = 15625 by decide] using p5B6Val_mod w
  rw [hmod]
  dsimp only [g] at hgw
  linarith

/-! ## 4. General `k₀`-Level Sub-Eigenvector Bridge, Fekete Floor `≥ 632/1000`, & `α_max < 9/7` -/

private lemma klLiftIter_add {p : ℕ} {c : ℤ} {α : ℝ} {k₀ : ℕ} (f : ℕ → ℝ) (m : ℕ) :
    ∀ (n r : ℕ), klLiftIter p c α (k₀ + m) (klLiftIter p c α k₀ f m) n r =
      klLiftIter p c α k₀ f (m + n) r
  | 0, _ => rfl
  | n + 1, r => by
      change klCycleSum p c ((k₀ + m) + n + 1) α
          (klLiftIter p c α (k₀ + m) (klLiftIter p c α k₀ f m) n) r =
        klCycleSum p c (k₀ + (m + n) + 1) α (klLiftIter p c α k₀ f (m + n)) r
      rw [show (k₀ + m) + n + 1 = k₀ + (m + n) + 1 by omega]
      exact klCycleSum_congr_on (fun u _ => klLiftIter_add f m n u) r

/-- **Universal `k₀`-Level Sub-Eigenvector Fekete Lower Bound for `p = 5` `p5_twin`:**
For any level `k₀ ≥ 1`, any strictly positive weight `V` on `coprimeModP 5 k₀`, and any
`ρ₀ > 0`, if `ρ₀ * V (w % 5 ^ k₀) ≤ klCycleSum 5 1 (k₀ + 1) (twinRootS 5) V w` for all
`w ∈ coprimeModP 5 (k₀ + 1)`, then `ρ₀ ≤ feketeKrasikovFloor 5 (twinRootS 5)`. -/
theorem p5_twin_fekete_ge_of_level_subeig {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (V : ℕ → ℝ) (ρ₀ : ℝ)
    (hρ_pos : 0 < ρ₀)
    (hV_pos : ∀ u ∈ coprimeModP 5 k₀, 0 < V u)
    (hstep1 : ∀ w ∈ coprimeModP 5 (k₀ + 1),
      ρ₀ * V (w % 5 ^ k₀) ≤ klCycleSum 5 1 (k₀ + 1) (twinRootS 5) V w) :
    ρ₀ ≤ feketeKrasikovFloor 5 (twinRootS 5) := by
  have hs := twinRoot_spec (p := 5) (by decide)
  have hlam : kirchhoffLamP 5 (twinRootS 5) = 1 :=
    p5_twin_kirchhoff_lam_eq_one_and_not_tmin.1
  have h5_ndvd_1 : ¬ ((5 : ℤ) ∣ (1 : ℤ)) := by decide
  set α : ℝ := twinRootS 5
  have hshift : ∀ n s, klLiftIter 5 1 α (k₀ + 1) (klCycleSum 5 1 (k₀ + 1) α V) n s =
      klLiftIter 5 1 α k₀ V (n + 1) s := fun n => by
    induction n with
    | zero => intro _; simp [klLiftIter]
    | succ n ih =>
        intro s
        change klCycleSum 5 1 (k₀ + 1 + n + 1) α _ s = klCycleSum 5 1 (k₀ + (n + 1) + 1) α _ s
        rw [show k₀ + 1 + n + 1 = k₀ + (n + 1) + 1 by omega]
        exact klCycleSum_congr_on (fun u _ => ih u) s
  have hind : ∀ n : ℕ, 1 ≤ n → ∀ r ∈ coprimeModP 5 (k₀ + n),
      ρ₀ ^ n * V (r % 5 ^ k₀) ≤ klLiftIter 5 1 α k₀ V n r := by
    intro n hn; induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => intro r hr; simpa [klLiftIter] using hstep1 r hr
      | succ m' =>
        intro r hr
        have hr' : r ∈ coprimeModP 5 ((k₀ + 1) + (m' + 1)) := by
          simpa [show (k₀ + 1) + (m' + 1) = k₀ + (m' + 1 + 1) by omega] using hr
        have hmono := klLiftIter_mono_on (p := 5) (c := 1) (k₀ := k₀ + 1) (by decide) hs.1
          (f := fun w => ρ₀ * V (w % 5 ^ k₀))
          (g := fun w => klCycleSum 5 1 (k₀ + 1) α V w) hstep1 (m' + 1) r hr'
        rw [klLiftIter_const_mul] at hmono
        have hcompat := klLiftIter_lift_compat (p := 5) (c := 1) (by decide) (by decide)
          h5_ndvd_1 hs.1 (k₀ := k₀) (k₁ := k₀ + 1) hk₀ (by omega) V (m' + 1) hr'
        rw [hcompat, hshift (m' + 1) r] at hmono
        have hrmod_mem : r % 5 ^ (k₀ + (m' + 1)) ∈ coprimeModP 5 (k₀ + (m' + 1)) := by
          rw [coprimeModP_mem_iff] at hr ⊢
          exact ⟨Nat.mod_lt _ (pow_pos (by decide : 0 < 5) _), by
            rw [Nat.mod_mod_of_dvd r (dvd_pow_self 5 (by omega))]; exact hr.2⟩
        have hcomb := (mul_le_mul_of_nonneg_left (ih (by omega) _ hrmod_mem) hρ_pos.le).trans hmono
        rw [Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 5 (by omega : k₀ ≤ k₀ + (m' + 1))),
          show ρ₀ * (ρ₀ ^ (m' + 1) * V (r % 5 ^ k₀)) =
            ρ₀ ^ (m' + 1 + 1) * V (r % 5 ^ k₀) by rw [pow_succ']; ring] at hcomb
        exact hcomb
  have hne := coprimeModP_nonempty (by decide : Nat.Prime 5) hk₀
  obtain ⟨a_lo, a_hi, ha_lo_pos, ha_hi_pos, ha_lo_le, ha_hi_le⟩ :=
    finset_pos_bounds_exists (coprimeModP 5 k₀) hne V hV_pos
  set m₀ : ℕ := k₀ - 1
  have hm₀_eq : 1 + m₀ = k₀ := by omega
  have hd_lo_pos : 0 < minSyracuseDensity 5 1 α m₀ :=
    p5_minSyracuseDensity_pos_all 1 h5_ndvd_1 α hs.1 m₀
  set d_lo : ℝ := minSyracuseDensity 5 1 α m₀
  set C : ℝ := a_lo * d_lo / (a_hi * ρ₀ ^ m₀)
  have hC_pos : 0 < C := by positivity
  have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity 5 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := ⟨1, by
    rintro _ ⟨M, rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg (by decide) hs.1)
      (minSyracuseDensity_le_one (by decide) (by decide) h5_ndvd_1 hs.1) (by positivity)⟩
  have hbound_M : ∀ M : ℕ, k₀ ≤ M →
      C ^ ((1 : ℝ) / (M : ℝ)) * ρ₀ ≤ feketeKrasikovFloor 5 α := fun M hM => by
    set n : ℕ := M - m₀
    have hn_ge1 : 1 ≤ n := by omega
    have hM_eq : m₀ + n = M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hmin_ge : C * ρ₀ ^ M ≤ minSyracuseDensity 5 1 α M := by
      rw [minSyracuseDensity_eq_inf' (by decide : Nat.Prime 5)]
      refine Finset.le_inf' _ _ fun r hr => ?_
      have hrkn : r ∈ coprimeModP 5 (k₀ + n) := by
        simpa [show k₀ + n = 1 + M by omega] using hr
      have hrmod : r % 5 ^ k₀ ∈ coprimeModP 5 k₀ := by
        rw [coprimeModP_mem_iff] at hrkn ⊢
        exact ⟨Nat.mod_lt _ (pow_pos (by decide : 0 < 5) k₀), by
          rw [Nat.mod_mod_of_dvd r (dvd_pow_self 5 (by omega))]; exact hrkn.2⟩
      have hlo : a_lo * ρ₀ ^ n ≤ klLiftIter 5 1 α k₀ V n r := by
        have hinf : a_lo ≤ V (r % 5 ^ k₀) := ha_lo_le (r % 5 ^ k₀) hrmod
        have hmul := mul_le_mul_of_nonneg_left hinf (pow_nonneg hρ_pos.le n)
        rw [mul_comm (ρ₀ ^ n) a_lo] at hmul
        exact hmul.trans (hind n hn_ge1 r hrkn)
      have hhi_u : ∀ u ∈ coprimeModP 5 k₀,
          V u ≤ (a_hi / d_lo) * klLiftIter 5 1 α 1 (fun _ => 1) m₀ u := fun u hu => by
        have h1 : V u ≤ a_hi := ha_hi_le u hu
        have hu' : u ∈ coprimeModP 5 (1 + m₀) := hm₀_eq.symm ▸ hu
        have h2 : d_lo ≤ normalizedSyracuseDensity 5 1 α m₀ u := by
          dsimp only [d_lo]; rw [minSyracuseDensity_eq_inf' (by decide)]
          exact Finset.inf'_le _ hu'
        have hnorm : normalizedSyracuseDensity 5 1 α m₀ u =
            klLiftIter 5 1 α 1 (fun _ => 1) m₀ u := by
          unfold normalizedSyracuseDensity; rw [hlam, one_pow, div_one]
        rw [hnorm] at h2
        rw [show (a_hi / d_lo) * klLiftIter 5 1 α 1 (fun _ => 1) m₀ u =
          a_hi * (klLiftIter 5 1 α 1 (fun _ => 1) m₀ u / d_lo) by ring]
        have hge1 : 1 ≤ klLiftIter 5 1 α 1 (fun _ => 1) m₀ u / d_lo :=
          (one_le_div hd_lo_pos).mpr h2
        have h2' : a_hi * 1 ≤ a_hi * (klLiftIter 5 1 α 1 (fun _ => 1) m₀ u / d_lo) :=
          mul_le_mul_of_nonneg_left hge1 ha_hi_pos.le
        rw [mul_one] at h2'
        exact h1.trans h2'
      have hhi := klLiftIter_mono_on (p := 5) (c := 1) (k₀ := k₀) (by decide) hs.1 hhi_u n r hrkn
      rw [klLiftIter_const_mul] at hhi
      have hadd : klLiftIter 5 1 α k₀ (klLiftIter 5 1 α 1 (fun _ => 1) m₀) n r =
          klLiftIter 5 1 α 1 (fun _ => 1) M r := by
        rw [← hm₀_eq, klLiftIter_add (k₀ := 1) (fun _ => 1) m₀ n r, hM_eq]
      rw [hadd] at hhi
      have hnormM : normalizedSyracuseDensity 5 1 α M r = klLiftIter 5 1 α 1 (fun _ => 1) M r := by
        unfold normalizedSyracuseDensity; rw [hlam, one_pow, div_one]
      rw [hnormM]
      have hpow_split : ρ₀ ^ M = ρ₀ ^ m₀ * ρ₀ ^ n := by rw [← pow_add, hM_eq]
      have hC_eq : C * ρ₀ ^ M = (a_lo * ρ₀ ^ n) * (d_lo / a_hi) := by
        dsimp only [C]; rw [hpow_split]; field_simp [ha_hi_pos.ne', hρ_pos.ne']
      rw [hC_eq]
      have hcomb : a_lo * ρ₀ ^ n ≤ (a_hi / d_lo) * klLiftIter 5 1 α 1 (fun _ => 1) M r :=
        hlo.trans hhi
      have hmul := mul_le_mul_of_nonneg_right hcomb (div_nonneg hd_lo_pos.le ha_hi_pos.le)
      have hrhs_eq : (a_hi / d_lo) * klLiftIter 5 1 α 1 (fun _ => 1) M r * (d_lo / a_hi) =
          klLiftIter 5 1 α 1 (fun _ => 1) M r := by
        field_simp [ha_hi_pos.ne', hd_lo_pos.ne']
      linarith
    have hrp := Real.rpow_le_rpow (by positivity) hmin_ge (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
    rw [Real.mul_rpow hC_pos.le (pow_nonneg hρ_pos.le M), ← Real.rpow_natCast ρ₀ M,
      ← Real.rpow_mul hρ_pos.le, mul_one_div_cancel hM_pos.ne', Real.rpow_one] at hrp
    exact hrp.trans (le_ciSup hbdd ⟨M, by omega⟩)
  have hlhs_t : Tendsto (fun M : ℕ => C ^ ((1 : ℝ) / (M : ℝ)) * ρ₀) atTop (nhds ρ₀) := by
    have hc := (Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp
      tendsto_one_div_atTop_nhds_zero_nat
    rw [Real.rpow_zero] at hc; simpa using hc.mul_const ρ₀
  exact le_of_tendsto_of_tendsto hlhs_t tendsto_const_nhds
    ((eventually_ge_atTop k₀).mono hbound_M)

/-- **Sharp Level-`B = 6` `p5_twin` Fekete Lower Bound (`SB #762` Flagship):**
`632 / 1000 ≤ feketeKrasikovFloor 5 (twinRootS 5)` (and `63 / 100` corollary),
strictly doubling `SB #755`'s certified `316 / 1000` floor. -/
theorem p5_twin_fekete_ge_632_div_1000 :
    (632 / 1000 : ℝ) ≤ feketeKrasikovFloor 5 (twinRootS 5) ∧
    (63 / 100 : ℝ) ≤ feketeKrasikovFloor 5 (twinRootS 5) := by
  have h632 : (632 / 1000 : ℝ) ≤ feketeKrasikovFloor 5 (twinRootS 5) :=
    p5_twin_fekete_ge_of_level_subeig (k₀ := 6) (by decide) p5B6Val (632 / 1000) (by norm_num)
      (fun u hu => p5B6Val_pos (coprimeModP_mem_iff.mp hu).2) p5_twin_b6_subeig
  exact ⟨h632, le_trans (by norm_num) h632⟩

/-- **Sharp Certified Upper Bound on Worst-Cylinder Exponent `d_cyl(5, s_*(5))` (`SB #762`):**
`1 - Real.log (feketeKrasikovFloor 5 (twinRootS 5)) / Real.log 5 < 9 / 7 ≈ 1.2857`
(from `(632 / 1000)^7 > 1 / 25 = 5^(-2)`), cutting rational excess `3/4 -> 2/7` (`2.625x`) and
direct log excess `0.715786 -> 0.285109` (`2.51057x`), giving an upper bound on pointwise upper
local dimensions via positive level-1 seed comparison (not a formalised `=`). -/
theorem p5_twin_alpha_max_lt_nine_sevenths :
    1 - Real.log (feketeKrasikovFloor 5 (twinRootS 5)) / Real.log 5 < (9 / 7 : ℝ) ∧
    1 - Real.log (feketeKrasikovFloor 5 (twinRootS 5)) / Real.log 5 < (13 / 10 : ℝ) := by
  have hge : (632 / 1000 : ℝ) ≤ feketeKrasikovFloor 5 (twinRootS 5) :=
    p5_twin_fekete_ge_632_div_1000.1
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlt_pow : (1 / 25 : ℝ) < (632 / 1000 : ℝ) ^ (7 : ℕ) := by norm_num
  have hlog_ineq : -2 * Real.log 5 < 7 * Real.log (632 / 1000 : ℝ) := by
    have h := Real.log_lt_log (by norm_num) hlt_pow
    rw [Real.log_pow, show (1 / 25 : ℝ) = ((5 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num,
      Real.log_inv, Real.log_pow] at h
    push_cast at h; linarith
  have hlog_mono : Real.log (632 / 1000 : ℝ) ≤ Real.log (feketeKrasikovFloor 5 (twinRootS 5)) :=
    Real.log_le_log (by norm_num) hge
  have hfrac : -(2 / 7 : ℝ) < Real.log (feketeKrasikovFloor 5 (twinRootS 5)) / Real.log 5 := by
    rw [lt_div_iff₀ hlog5_pos]; linarith
  exact ⟨by linarith, by linarith⟩

/-! ## 5. Principal `SB #762` Bundle & Non-Vacuity Witnesses -/

/-- **Principal `SB #762` Theorem Bundle:**
Certifies the level-`B = 6` (`2,500`-leaf balanced tree) hit-chain Bellman sub-eigenvector
floor `632/1000 ≤ feketeKrasikovFloor 5 (twinRootS 5)` and worst-cylinder exponent
`d_cyl(5, s_*(5)) = 1 - log_5 ρ_* < 9/7 < 13/10` (exact comparison prefactor
`C = (min v) m_5 / ((max v) (632/1000)^5) > 0`), retaining diagonal `L^2`-supercriticality
(`1 < cTwoConst 5 (twinWeightW 5)`) and four-regime / dead-coset `p = 7` separation. -/
theorem sb762_p5_twin_hit_chain_bellman_fekete_core :
    (∀ w ∈ coprimeModP 5 7,
      (632 / 1000 : ℝ) * p5B6Val (w % 5 ^ 6) ≤ klCycleSum 5 1 7 (twinRootS 5) p5B6Val w) ∧
    (632 / 1000 : ℝ) ≤ feketeKrasikovFloor 5 (twinRootS 5) ∧
    1 - Real.log (feketeKrasikovFloor 5 (twinRootS 5)) / Real.log 5 < (9 / 7 : ℝ) ∧
    1 - Real.log (feketeKrasikovFloor 5 (twinRootS 5)) / Real.log 5 < (13 / 10 : ℝ) ∧
    1 < cTwoConst 5 (twinWeightW 5) ∧
    (2 < 1 - Real.log (2206 / 13981 : ℝ) / Real.log 5 ∧
     2 < 1 - Real.log (4 / 91 : ℝ) / Real.log 3 ∧
     feketeKrasikovFloor 7 (twinRootS 5) = 0) ∧
    (0 < p5B6Val 11 ∧ 0 < p5B6Val 3) := by
  have hsep := p5_four_regime_and_p7_separation
  exact ⟨p5_twin_b6_subeig,
    p5_twin_fekete_ge_632_div_1000.1,
    p5_twin_alpha_max_lt_nine_sevenths.1,
    p5_twin_alpha_max_lt_nine_sevenths.2,
    p5_c2_twin_gt_one,
    ⟨hsep.2.1.2.2, hsep.2.2.1.2.2, hsep.2.2.2.2⟩,
    ⟨p5B6Val_pos (by decide), p5B6Val_pos (by decide)⟩⟩

end

end CollatzAnalytic

/- APAF Bioinformatics | P5TwinHitChainBellmanFeketeCore.lean | Approved | 2027-01-01 -/
