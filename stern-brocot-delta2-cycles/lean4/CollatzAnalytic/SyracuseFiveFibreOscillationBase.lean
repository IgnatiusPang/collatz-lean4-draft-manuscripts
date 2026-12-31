/- Copyright (c) 2026 Ignatius Pang. SPDX-License-Identifier: Apache-2.0 -/
import CollatzAnalytic.SyracusePrimitive5CharactersBase
import CollatzAnalytic.KrasikovFeketeSupermultBase
import CollatzAnalytic.P5TwinFourChainAndFeketeCertBase
import Mathlib.Tactic

/-!
# Syracuse Five-Element Fibre Oscillation and Universal All-`k` Limit (`SB #757` Pillar 3)

Unconditional, zero-axiom formalisation (zero `maxHeartbeats` or `maxRecDepth` overrides;
zero `MeasureTheory`, zero `Mathlib.NumberTheory.Padics`, zero legacy `#613`/`#614`/`#689` hubs) of:
1. `five_elem_fibre_oscillation_exact`: sharp five-element zero-sum oscillation bound (constant
   `2` versus `1` for `p = 3`, attained at `![1, 1, 0, -1, -1]`).
2. `k1_exact_finite_M_oscillation5`: exact finite-`M` `k = 1` formula (`u = 8`, hit positions
   `[0, 4, 8, 12]`, termwise dominating all 20 units modulo `25`).
3. `universal_all_k_oscillation_limit_gt_one5`: mod-25 doubling 20-cycle from `r = 8` recovers
   `SB #755`'s polynomial `P_5(z) = 1 + z^7 + z^9 + z^14`, with strict lower bounds exceeding
   `4 / (1 + z + z^2 + z^3) > 1` for all `k ≥ 1`, `α > 0`.

Attribution: explicitly credits `rStation` `collatz_489` and `collatz_491` by `cassian_mahler`
for the prose `5x + 1` Kontorovich-Lagarias lower exponent `≥ s_*(5)`.
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

open Finset Filter Topology
open scoped BigOperators
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase

/-! ## Section 1: Definitions -/

/-- Exact `k = 1` maximum normalised 5-adic Syracuse density `s_{2b}^(5)(α) = h_1(8)`. -/
noncomputable def syracuseMaxRowSumS2b5 (α : ℝ) : ℝ :=
  let z := (2 : ℝ) ^ (-α); 5 * (1 - z) * (1 + z ^ 4 + z ^ 8 + z ^ 12) / (1 - z ^ 20)
/-- Exact mod-`25` martingale average floor on `r ≡ 8 (mod 25)` for all `k ≥ 2`,
reusing `SB #755`'s polynomial `P_5(z) = 1 + z^7 + z^9 + z^14`. -/
noncomputable def syracuseMod25LowerBound5 (α : ℝ) : ℝ :=
  let z := (2 : ℝ) ^ (-α)
  20 * (1 - z) * (1 + z ^ 7 + z ^ 9 + z ^ 14) / ((1 + z + z ^ 2 + z ^ 3) * (1 - z ^ 20))
/-- Normalised `k`-step 5-adic Syracuse transfer kernel `K_{k, M}^(5)(r, w)`. -/
noncomputable def syracuseStepKernel5 (k M : ℕ) (α : ℝ) (r w : ℕ) : ℝ :=
  klLiftIter 5 1 α M (fun u => if u = w then 1 else 0) k r / (kirchhoffLamP 5 α) ^ k
/-- Five-element fibre oscillation sum at a single residue `r`. -/
private noncomputable def fibreOscAt5 (k M : ℕ) (α : ℝ) (r : ℕ) : ℝ :=
  ∑ w₀ ∈ coprimeModP 5 (M - 1),
    ((Finset.range 5).sup' (by simp) (fun c => syracuseStepKernel5 k M α r (w₀ + c * 5 ^ (M - 1))) -
     (Finset.range 5).inf' (by simp) (fun c => syracuseStepKernel5 k M α r (w₀ + c * 5 ^ (M - 1))))
/-- Five-element fibre oscillation `Θ_k^(5)(M, α)` over `coprimeModP 5 (M + k)`. -/
noncomputable def syracuseFibreOscTheta5 (k M : ℕ) (α : ℝ) : ℝ :=
  if h : (coprimeModP 5 (M + k)).Nonempty then Finset.sup' (coprimeModP 5 (M + k)) h (fibreOscAt5 k M α) else 0
/-- Safe `sup'` of `normalizedSyracuseDensity 5 1 α k` over `coprimeModP 5 (1 + k)`. -/
noncomputable def maxSyracuseDensity5 (k : ℕ) (α : ℝ) : ℝ :=
  if h : (coprimeModP 5 (1 + k)).Nonempty then (coprimeModP 5 (1 + k)).sup' h (normalizedSyracuseDensity 5 1 α k) else 0

private lemma syracuseFibreOscTheta5_eq_sup' {k M : ℕ} (hk : 1 ≤ M + k) (α : ℝ) :
    syracuseFibreOscTheta5 k M α = Finset.sup' (coprimeModP 5 (M + k)) (coprimeModP_nonempty (by decide) hk) (fibreOscAt5 k M α) :=
  dite_eq_left (coprimeModP_nonempty (by decide) hk)
private lemma maxSyracuseDensity5_eq_sup' (k : ℕ) (α : ℝ) :
    maxSyracuseDensity5 k α = (coprimeModP 5 (1 + k)).sup' (coprimeModP_nonempty (by decide) (by omega)) (normalizedSyracuseDensity 5 1 α k) :=
  dite_eq_left (coprimeModP_nonempty (by decide) (by omega))

/-! ## Section 2: Sharp Five-Element Zero-Sum Oscillation Bound -/

/-- Exact five-element positive-part sum bound, zero-sum oscillation bound (sharp constant `2`
versus `1` for `p = 3`), monotone evaluation, and sharpness witnesses. -/
theorem five_elem_fibre_oscillation_exact :
    (∀ a : Fin 5 → ℝ, ∀ B : ℝ, (∑ i : Fin 5, a i) = 0 → (∀ i, |a i| ≤ B) → (∑ i : Fin 5, max (a i) 0) ≤ 2 * B) ∧
    (∀ c a : Fin 5 → ℝ, ∀ B : ℝ, (∑ i : Fin 5, a i) = 0 → (∀ i, |a i| ≤ B) →
      |∑ i : Fin 5, c i * a i| ≤ 2 * ((Finset.univ.sup' Finset.univ_nonempty c) - (Finset.univ.inf' Finset.univ_nonempty c)) * B) ∧
    (∀ c : Fin 5 → ℝ, c 0 ≥ c 1 → c 1 ≥ c 2 → c 2 ≥ c 3 → c 3 ≥ c 4 →
      |∑ i : Fin 5, c i * (![1, 1, 0, -1, -1] i)| = (c 0 + c 1) - (c 3 + c 4)) ∧
    (let a : Fin 5 → ℝ := ![1, 1, 0, -1, -1]
     (∑ i : Fin 5, a i) = 0 ∧ (∀ i, |a i| ≤ 1) ∧ (∑ i : Fin 5, max (a i) 0) = 2 * 1) ∧
    (let c : Fin 5 → ℝ := ![1, 1, 0, 0, 0]
     let a : Fin 5 → ℝ := ![1, 1, 0, -1, -1]
     |∑ i : Fin 5, c i * a i| = 2 * ((Finset.univ.sup' Finset.univ_nonempty c) - (Finset.univ.inf' Finset.univ_nonempty c)) * 1) := by
  have hpos : ∀ a : Fin 5 → ℝ, ∀ B : ℝ, (∑ i : Fin 5, a i) = 0 → (∀ i, |a i| ≤ B) → (∑ i : Fin 5, max (a i) 0) ≤ 2 * B := fun a B hs hB => by
    let P := (Finset.univ : Finset (Fin 5)).filter (fun i => 0 < a i)
    let N := (Finset.univ : Finset (Fin 5)).filter (fun i => ¬ (0 < a i))
    have hcard : P.card + N.card = 5 := by simpa [P, N] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5))) (p := fun i => 0 < a i)
    have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 5)) (fun i => 0 < a i) a
    have hsumP : ∑ i : Fin 5, max (a i) 0 = ∑ i ∈ P, a i := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 5)) (fun i => 0 < a i)]
      change (∑ i ∈ P, max (a i) 0) + (∑ i ∈ N, max (a i) 0) = _
      rw [Finset.sum_congr rfl fun i hi => max_eq_left (Finset.mem_filter.mp hi).2.le,
        Finset.sum_eq_zero fun i hi => max_eq_right (not_lt.mp (Finset.mem_filter.mp hi).2), add_zero]
    have hBnn : 0 ≤ B := le_trans (abs_nonneg (a 0)) (hB 0)
    have hP_le : ∑ i ∈ P, a i ≤ (P.card : ℝ) * B := by
      calc ∑ i ∈ P, a i ≤ ∑ _i ∈ P, B := Finset.sum_le_sum fun i _ => (abs_le.mp (hB i)).2
        _ = (P.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    have hN_le : ∑ i ∈ P, a i ≤ (N.card : ℝ) * B := by
      have heq : ∑ i ∈ P, a i = ∑ i ∈ N, (-a i) := by rw [Finset.sum_neg_distrib]; change ∑ i ∈ P, a i + ∑ i ∈ N, a i = _ at hsp; linarith
      rw [heq]; calc ∑ i ∈ N, (-a i) ≤ ∑ _i ∈ N, B := Finset.sum_le_sum fun i _ => by linarith [(abs_le.mp (hB i)).1]
        _ = (N.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsumP]; by_cases hP2 : P.card ≤ 2
    · exact hP_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hP2) hBnn)
    · exact hN_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N.card ≤ 2)) hBnn)
  have hside : ∀ c a : Fin 5 → ℝ, ∀ B : ℝ, (∑ i : Fin 5, a i) = 0 → (∀ i, |a i| ≤ B) →
      ∑ i : Fin 5, c i * a i ≤ 2 * ((Finset.univ.sup' Finset.univ_nonempty c) - (Finset.univ.inf' Finset.univ_nonempty c)) * B := fun c a B hs hB => by
    set cm := Finset.univ.inf' Finset.univ_nonempty c; set cM := Finset.univ.sup' Finset.univ_nonempty c
    have hdiff : 0 ≤ cM - cm := sub_nonneg.mpr ((Finset.inf'_le c (Finset.mem_univ (0 : Fin 5))).trans (Finset.le_sup' c (Finset.mem_univ (0 : Fin 5))))
    rw [show ∑ i : Fin 5, c i * a i = ∑ i : Fin 5, (c i - cm) * a i by simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, mul_zero, sub_zero]]
    calc ∑ i : Fin 5, (c i - cm) * a i ≤ ∑ i : Fin 5, (cM - cm) * max (a i) 0 := Finset.sum_le_sum fun i _ => by
            have hl := Finset.inf'_le c (Finset.mem_univ i); have hh := Finset.le_sup' c (Finset.mem_univ i)
            by_cases ha : 0 ≤ a i
            · rw [max_eq_left ha]; exact mul_le_mul_of_nonneg_right (by linarith) ha
            · rw [max_eq_right (by linarith), mul_zero]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      _ = (cM - cm) * ∑ i : Fin 5, max (a i) 0 := by rw [← Finset.mul_sum]
      _ ≤ (cM - cm) * (2 * B) := mul_le_mul_of_nonneg_left (hpos a B hs hB) hdiff
      _ = 2 * (cM - cm) * B := by ring
  refine ⟨hpos, fun c a B hs hB => abs_le.mpr ⟨?_, hside c a B hs hB⟩, fun c h01 h12 h23 h34 => by
      simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show c 0 * 1 + c 1 * 1 + c 2 * 0 + c 3 * (-1) + c 4 * (-1) = (c 0 + c 1) - (c 3 + c 4) by ring, abs_of_nonneg (by linarith)],
    ⟨by simp [Fin.sum_univ_five], fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_five]; norm_num⟩, ?_⟩
  · have hneg := hside c (fun i => -a i) B (by simp [Finset.sum_neg_distrib, hs]) (fun i => by rw [abs_neg]; exact hB i)
    have heq : ∑ i : Fin 5, c i * (-a i) = -∑ i : Fin 5, c i * a i := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  · dsimp only
    have hsup : Finset.univ.sup' Finset.univ_nonempty (![1, 1, 0, 0, 0] : Fin 5 → ℝ) = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun i _ => by fin_cases i <;> norm_num) (le_trans (by norm_num : (1 : ℝ) ≤ (![1, 1, 0, 0, 0] : Fin 5 → ℝ) 0) (Finset.le_sup' _ (Finset.mem_univ 0)))
    have hinf : Finset.univ.inf' Finset.univ_nonempty (![1, 1, 0, 0, 0] : Fin 5 → ℝ) = 0 :=
      le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 2)).trans (by norm_num : (![1, 1, 0, 0, 0] : Fin 5 → ℝ) 2 ≤ 0)) (Finset.le_inf' _ _ fun i _ => by fin_cases i <;> norm_num)
    rw [hsup, hinf]; simp [Fin.sum_univ_five]; norm_num

/-! ## Section 3: Algebraic Solvers and Mod-`5^k` Transfer Helpers -/

private lemma two_rpow_neg_mem_Ioo5 {α : ℝ} (hα : 0 < α) : 0 < (2 : ℝ) ^ (-α) ∧ (2 : ℝ) ^ (-α) < 1 :=
  ⟨Real.rpow_pos_of_pos (by norm_num) _, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩
private lemma telescope_cycle5 (z : ℝ) (D : ℕ) (f a : ℕ → ℝ) (hstep : ∀ j < D, f j = a j + z * f (j + 1)) (hper : f D = f 0) :
    (1 - z ^ D) * f 0 = ∑ j ∈ Finset.range D, z ^ j * a j := by
  have htel : ∀ m ≤ D, f 0 - z ^ m * f m = ∑ j ∈ Finset.range m, z ^ j * a j := fun m hm => by
    induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ← ih (by omega), hstep m (by omega), pow_succ]; ring
  have h := htel D le_rfl; rw [hper] at h; linarith
private lemma two_mul_oddChild5_modEq (k u : ℕ) : (2 : ℤ) * (oddChildModP 5 1 k u : ℤ) ≡ 5 * u + 1 [ZMOD ((5 ^ k : ℕ) : ℤ)] := by
  have h2k : (2 : ℤ) * (((5 ^ k + 1) / 2 : ℕ) : ℤ) = ((5 ^ k : ℕ) : ℤ) + 1 := by exact_mod_cast two_mul_inv2_pow_p (p := 5) (k := k) (by decide)
  have h1 : (2 : ℤ) * (oddChildModP 5 1 k u : ℤ) ≡ 2 * (((5 : ℤ) * u + 1) * (((5 ^ k + 1) / 2 : ℕ) : ℤ)) [ZMOD ((5 ^ k : ℕ) : ℤ)] :=
    (show (oddChildModP 5 1 k u : ℤ) ≡ _ [ZMOD _] by rw [oddChildModP_cast_eq 1 (by decide : Nat.Prime 5) u (k := k)]; exact Int.mod_modEq _ _).mul_left 2
  rw [show (2 : ℤ) * (((5 : ℤ) * u + 1) * (((5 ^ k + 1) / 2 : ℕ) : ℤ)) = ((5 : ℤ) * u + 1) * ((5 ^ k : ℕ) : ℤ) + (5 * u + 1) by rw [mul_left_comm, h2k]; ring] at h1
  exact h1.trans (by rw [Int.modEq_iff_dvd]; exact ⟨-(5 * u + 1), by ring⟩)
private lemma half_5_div_lam5 {α : ℝ} (hα : 0 < α) : ((5 : ℝ) / 2) ^ α / kirchhoffLamP 5 α = 5 * (1 - (2 : ℝ) ^ (-α)) := by
  have h2a : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  unfold kirchhoffLamP; push_cast
  rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_sub (by norm_num : (0 : ℝ) < 5), Real.rpow_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [(by linarith : (0 : ℝ) < (2 : ℝ) ^ α).ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) α).ne', (sub_pos.mpr h2a).ne']
private lemma klCycleSum_div_lam5 {k : ℕ} {α : ℝ} (hα : 0 < α) (f : ℕ → ℝ) (r : ℕ) :
    klCycleSum 5 1 k α f r / kirchhoffLamP 5 α =
      (5 * (1 - (2 : ℝ) ^ (-α)) / (1 - ((2 : ℝ) ^ (-α)) ^ Nat.totient (5 ^ k))) *
        ∑ j ∈ Finset.range (Nat.totient (5 ^ k)), ((2 : ℝ) ^ (-α)) ^ j * dualCP 5 1 k f (mul2PowP 5 k j r) := by
  unfold klCycleSum; dsimp only; set D := Nat.totient (5 ^ k)
  rw [show ((2 : ℝ) ^ (-α)) ^ D = (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring]
  have hsum : ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * (((5 : ℕ) : ℝ) / 2) ^ α * dualCP 5 1 k f (mul2PowP 5 k j r) =
      ((5 : ℝ) / 2) ^ α * ∑ j ∈ Finset.range D, ((2 : ℝ) ^ (-α)) ^ j * dualCP 5 1 k f (mul2PowP 5 k j r) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    have hj_pow : ((2 : ℝ) ^ (-α)) ^ j = (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    rw [hj_pow, show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num]; ring
  rw [hsum, ← half_5_div_lam5 hα]; ring
private lemma p5_klCycleSum_two_map_eq {k : ℕ} {α : ℝ} (hα : 0 < α) {f : ℕ → ℝ} {r : ℕ} (hr : r ∈ coprimeModP 5 k) :
    klCycleSum 5 1 k α f r / kirchhoffLamP 5 α =
      5 * (1 - (2 : ℝ) ^ (-α)) * dualCP 5 1 k f r + (2 : ℝ) ^ (-α) * (klCycleSum 5 1 k α f (mul2PowP 5 k 1 r) / kirchhoffLamP 5 α) := by
  rw [klCycleSum_div_lam5 hα, klCycleSum_div_lam5 hα]; set z := (2 : ℝ) ^ (-α); set D := Nat.totient (5 ^ k)
  have hD : 1 ≤ D := Nat.totient_pos.mpr (pow_pos (by decide) k); have ⟨hz0, hz1⟩ := two_rpow_neg_mem_Ioo5 hα
  have hden : 1 - z ^ D ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by omega))).ne'
  have hshift : z * ∑ j ∈ Finset.range D, z ^ j * dualCP 5 1 k f (mul2PowP 5 k j (mul2PowP 5 k 1 r)) =
      ∑ j ∈ Finset.range D, z ^ (j + 1) * dualCP 5 1 k f (mul2PowP 5 k (j + 1) r) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    have hm : mul2PowP 5 k j (mul2PowP 5 k 1 r) = mul2PowP 5 k (j + 1) r := by unfold mul2PowP; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, pow_one, pow_succ]
    rw [hm, pow_succ', mul_assoc]
  have h1 := Finset.sum_range_succ' (fun j => z ^ j * dualCP 5 1 k f (mul2PowP 5 k j r)) D
  have h2 := Finset.sum_range_succ (fun j => z ^ j * dualCP 5 1 k f (mul2PowP 5 k j r)) D
  rw [mul2PowP_zero (coprimeModP_mem_iff.mp hr).1, pow_zero, one_mul] at h1
  rw [mul2PowP_totient (by decide) (by decide) (coprimeModP_mem_iff.mp hr).1] at h2
  have hrel : (∑ j ∈ Finset.range D, z ^ (j + 1) * dualCP 5 1 k f (mul2PowP 5 k (j + 1) r)) =
      (∑ j ∈ Finset.range D, z ^ j * dualCP 5 1 k f (mul2PowP 5 k j r)) - (1 - z ^ D) * dualCP 5 1 k f r := by linarith
  rw [mul_left_comm z, hshift, hrel]; field_simp [hden]; ring
private lemma p5_normalized_two_map_eq {m r : ℕ} {α : ℝ} (hα : 0 < α) (hr : r ∈ coprimeModP 5 (1 + (m + 1))) :
    normalizedSyracuseDensity 5 1 α (m + 1) r =
      5 * (1 - (2 : ℝ) ^ (-α)) * dualCP 5 1 (1 + (m + 1)) (normalizedSyracuseDensity 5 1 α m) r +
        (2 : ℝ) ^ (-α) * normalizedSyracuseDensity 5 1 α (m + 1) (mul2PowP 5 (1 + (m + 1)) 1 r) := by
  have hstep : ∀ x, normalizedSyracuseDensity 5 1 α (m + 1) x = klCycleSum 5 1 (1 + (m + 1)) α (normalizedSyracuseDensity 5 1 α m) x / kirchhoffLamP 5 α := fun x => by
    unfold normalizedSyracuseDensity; change klCycleSum 5 1 (1 + (m + 1)) α (klLiftIter 5 1 α 1 (fun _ => 1) m) x / (kirchhoffLamP 5 α) ^ (m + 1) = _
    rw [show (fun u => klLiftIter 5 1 α 1 (fun _ => 1) m u / (kirchhoffLamP 5 α) ^ m) = fun u => ((kirchhoffLamP 5 α) ^ m)⁻¹ * klLiftIter 5 1 α 1 (fun _ => 1) m u by funext u; ring,
      klCycleSum_const_mul, pow_succ]; ring
  rw [hstep r, p5_klCycleSum_two_map_eq hα hr, ← hstep]
private lemma syracuseStepKernel5_nonneg {k M : ℕ} {α : ℝ} (hα : 0 < α) (r w : ℕ) (hr : r ∈ coprimeModP 5 (M + k)) :
    0 ≤ syracuseStepKernel5 k M α r w :=
  div_nonneg (klLiftIter_nonneg_on (by decide) hα (fun _ _ => by split_ifs <;> norm_num) k r hr) (pow_nonneg (kirchhoffLamP_pos (by decide) hα).le k)
private lemma klLiftIter_linear_sum5 {k₀ : ℕ} {α : ℝ} (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∀ (k r : ℕ), klLiftIter 5 1 α k₀ (fun u => ∑ w ∈ s, f w u) k r = ∑ w ∈ s, klLiftIter 5 1 α k₀ (f w) k r
  | 0, _ => rfl
  | k + 1, r => by
      change klCycleSum 5 1 (k₀ + k + 1) α (klLiftIter 5 1 α k₀ (fun u => ∑ w ∈ s, f w u) k) r = _
      rw [klCycleSum_congr_on (fun u _ => klLiftIter_linear_sum5 s f k u)]; unfold klCycleSum dualCP
      have hi : ∀ j, (∑ r₀ ∈ coprimeModP 5 (k₀ + k + 1 - 1), if oddChildModP 5 1 (k₀ + k + 1) r₀ = mul2PowP 5 (k₀ + k + 1) j r then ∑ w ∈ s, klLiftIter 5 1 α k₀ (f w) k r₀ else 0) =
          ∑ w ∈ s, ∑ r₀ ∈ coprimeModP 5 (k₀ + k + 1 - 1), if oddChildModP 5 1 (k₀ + k + 1) r₀ = mul2PowP 5 (k₀ + k + 1) j r then klLiftIter 5 1 α k₀ (f w) k r₀ else 0 :=
        fun _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      simp_rw [hi, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_
      change _ = (1 - 2 ^ (-(Nat.totient (5 ^ (k₀ + k + 1)) : ℝ) * α))⁻¹ * ∑ j ∈ Finset.range (Nat.totient (5 ^ (k₀ + k + 1))), (2 : ℝ) ^ (-(j : ℝ) * α) * ((5 : ℝ) / 2) ^ α *
          ∑ r₀ ∈ coprimeModP 5 (k₀ + k + 1 - 1), if oddChildModP 5 1 (k₀ + k + 1) r₀ = mul2PowP 5 (k₀ + k + 1) j r then klLiftIter 5 1 α k₀ (f w) k r₀ else 0
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by push_cast; rfl
private lemma klLiftIter_congr_on5 {k₀ : ℕ} {α : ℝ} {f g : ℕ → ℝ} (hfg : ∀ u ∈ coprimeModP 5 k₀, f u = g u) :
    ∀ k r, r ∈ coprimeModP 5 (k₀ + k) → klLiftIter 5 1 α k₀ f k r = klLiftIter 5 1 α k₀ g k r
  | 0, r, hr => hfg r hr
  | k + 1, r, _ => klCycleSum_congr_on (fun u hu => klLiftIter_congr_on5 hfg k u (by simpa [show k₀ + k + 1 - 1 = k₀ + k by omega] using hu)) r
private lemma syracuseStepKernel5_sum_eq_hk {k M : ℕ} {α : ℝ} (hα : 0 < α) (hM : 2 ≤ M) {r : ℕ} (hr : r ∈ coprimeModP 5 (M + k)) :
    ∑ w ∈ coprimeModP 5 M, syracuseStepKernel5 k M α r w = normalizedSyracuseDensity 5 1 α k (r % 5 ^ (1 + k)) := by
  unfold syracuseStepKernel5; rw [← Finset.sum_div, ← klLiftIter_linear_sum5, klLiftIter_congr_on5 (g := fun _ => 1) (fun u hu => by rw [Finset.sum_ite_eq, ite_eq_left hu]) k r hr]
  unfold normalizedSyracuseDensity; rw [klLiftIter_lift_compat (p := 5) (c := 1) (α := α) (by decide) (by decide) (by decide) hα (k₀ := 1) (k₁ := M) (by decide) (by omega) (fun _ => 1) k hr]
private lemma mod_five_pow_mod_five {n m : ℕ} (hm : 1 ≤ m) : (n % 5 ^ m) % 5 = n % 5 := Nat.mod_mod_of_dvd n (dvd_pow_self 5 (by omega))
private lemma coprimeModP_five_fibre_decomp (M : ℕ) (hM : 2 ≤ M) (f : ℕ → ℝ) :
    ∑ w ∈ coprimeModP 5 M, f w = ∑ w₀ ∈ coprimeModP 5 (M - 1), ∑ c ∈ Finset.range 5, f (w₀ + c * 5 ^ (M - 1)) := by
  have hp : 5 ^ M = 5 * 5 ^ (M - 1) := by conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
  have hd : 5 ∣ 5 ^ (M - 1) := dvd_pow_self 5 (by omega)
  have hbij : coprimeModP 5 M = (coprimeModP 5 (M - 1) ×ˢ Finset.range 5).image (fun p => p.1 + p.2 * 5 ^ (M - 1)) := by
    ext w; simp only [coprimeModP_mem_iff, Finset.mem_image, Finset.mem_product, Finset.mem_range]; constructor
    · intro ⟨hlt, hnd⟩
      exact ⟨(w % 5 ^ (M - 1), w / 5 ^ (M - 1)), ⟨⟨Nat.mod_lt _ (by positivity), by rwa [mod_five_pow_mod_five (by omega)]⟩,
        Nat.div_lt_of_lt_mul (by rwa [hp, mul_comm] at hlt)⟩, by linarith [Nat.div_add_mod w (5 ^ (M - 1))]⟩
    · rintro ⟨⟨w₀, j⟩, ⟨⟨hlt, hnd⟩, hj⟩, rfl⟩
      refine ⟨by rw [hp]; nlinarith, ?_⟩; dsimp only; rcases hd with ⟨t, ht⟩
      rw [ht, Nat.mul_comm j (5 * t), Nat.mul_assoc, Nat.add_mul_mod_self_left]; exact hnd
  rw [hbij, Finset.sum_image]
  · exact Finset.sum_product ..
  · rintro ⟨w₁, j₁⟩ h1 ⟨w₂, j₂⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, coprimeModP_mem_iff, Finset.mem_range] at h1 h2; dsimp only at heq
    have hq : (w₁ + j₁ * 5 ^ (M - 1)) / 5 ^ (M - 1) = (w₂ + j₂ * 5 ^ (M - 1)) / 5 ^ (M - 1) := by rw [heq]
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h1.1.1, Nat.div_eq_of_lt h2.1.1] at hq
    have hj_eq : j₁ = j₂ := by omega
    exact Prod.ext (by rw [hj_eq] at heq; omega) hj_eq
private lemma oddChildModP_five_inj_on {k w₁ w₂ : ℕ} (h1 : w₁ < 5 ^ (k - 1)) (h2 : w₂ < 5 ^ (k - 1)) (hk : 2 ≤ k) (heq : oddChildModP 5 1 k w₁ = oddChildModP 5 1 k w₂) : w₁ = w₂ := by
  have hm1 := two_mul_oddChild5_modEq k w₁; rw [heq] at hm1
  have hm := hm1.symm.trans (two_mul_oddChild5_modEq k w₂); rw [Int.modEq_iff_dvd] at hm; rcases hm with ⟨q, hq⟩
  have hpow : ((5 ^ k : ℕ) : ℤ) = 5 * ((5 ^ (k - 1) : ℕ) : ℤ) := by
    have hnat : 5 ^ k = 5 * 5 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    exact_mod_cast hnat
  rw [hpow] at hq; have hd : (w₂ : ℤ) - (w₁ : ℤ) = ((5 ^ (k - 1) : ℕ) : ℤ) * q := by linarith
  have hw1Z : (w₁ : ℤ) < ((5 ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast h1
  have hw2Z : (w₂ : ℤ) < ((5 ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast h2
  have hq0 : q = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with hn | hp <;> nlinarith
  rw [hq0, mul_zero] at hd; omega
private lemma exists_unique_mul2PowP_mod_5pow {k r s : ℕ} (hk : 1 ≤ k) (hr : r ∈ coprimeModP 5 k) (hs : s ∈ coprimeModP 5 k) :
    ∃! j : ℕ, j < Nat.totient (5 ^ k) ∧ mul2PowP 5 k j r = s := by
  set D := Nat.totient (5 ^ k)
  have hD_eq : D = 4 * 5 ^ (k - 1) := by dsimp only [D]; rw [Nat.totient_prime_pow (by decide : Nat.Prime 5) (by omega)]; ring
  have hinj : Set.InjOn (fun j => mul2PowP 5 k j r) (Finset.range D) := fun j₁ hj₁ j₂ hj₂ heq => by
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hcop_r : Nat.Coprime r (5 ^ k) := ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by rw [Nat.dvd_iff_mod_eq_zero]; exact (coprimeModP_mem_iff.mp hr).2)).symm.pow_right k
    have hord := (two_pow_modEq_iff_order5_dvd k hk j₁ j₂).mp (Nat.ModEq.cancel_right_of_coprime hcop_r.symm heq)
    rw [← hD_eq] at hord; simpa [Nat.ModEq, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] using hord
  have himg : (Finset.range D).image (fun j => mul2PowP 5 k j r) = coprimeModP 5 k :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun _ _ => mul2PowP_mem (by decide) (by decide) hr)
      (by rw [Finset.card_image_of_injOn hinj, Finset.card_range, card_coprimeModP_eq_totient (by decide) hk])
  rcases Finset.mem_image.mp (himg ▸ hs) with ⟨j, hj, hjeq⟩
  exact ⟨j, ⟨Finset.mem_range.mp hj, hjeq⟩, fun j' ⟨hj', hj'eq⟩ => hinj (Finset.mem_range.mpr hj') hj (by dsimp only; rw [hj'eq, hjeq])⟩

/-! ## Section 4: Exact `k = 1` Finite-`M` Fibre Oscillation (`u = 8` Dominates All 20 Units) -/

private def pow2Mod25 : ℕ → ℕ | 0 => 1 | n + 1 => (2 * pow2Mod25 n) % 25
private lemma pow2Mod25_eq (n : ℕ) : pow2Mod25 n = 2 ^ n % 25 := by induction n with | zero => rfl | succ n ih => simp [pow2Mod25, ih, pow_succ', Nat.mul_mod]
private def k1HitQuad5 : ℕ → ℕ × ℕ × ℕ × ℕ
  | 1 => (3, 7, 11, 15)  | 2 => (2, 6, 10, 14)  | 3 => (0, 4, 8, 16)  | 4 => (1, 5, 9, 13)
  | 6 => (3, 7, 15, 19)  | 7 => (2, 6, 10, 18)  | 8 => (0, 4, 8, 12)  | 9 => (1, 9, 13, 17)
  | 11 => (7, 11, 15, 19)| 12 => (2, 6, 14, 18) | 13 => (4, 8, 12, 16)| 14 => (1, 5, 9, 17)
  | 16 => (3, 7, 11, 19) | 17 => (2, 10, 14, 18)| 18 => (0, 8, 12, 16)| 19 => (5, 9, 13, 17)
  | 21 => (3, 11, 15, 19)| 22 => (6, 10, 14, 18)| 23 => (0, 4, 12, 16)| _ => (1, 5, 13, 17)
private def isHit25 (s : ℕ) : Bool := s == 3 || s == 8 || s == 18 || s == 23
private lemma k1HitQuad5_spec_fast : ∀ u ∈ Finset.range 25, u % 5 ≠ 0 →
    let q := k1HitQuad5 u; q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ 4 ≤ q.2.1 ∧ 8 ≤ q.2.2.1 ∧ 12 ≤ q.2.2.2 ∧
      (Finset.range 20).filter (fun j => isHit25 ((pow2Mod25 j * u) % 25)) = {q.1, q.2.1, q.2.2.1, q.2.2.2} := by decide
private lemma k1HitQuad5_spec {u : ℕ} (hu : u ∈ coprimeModP 5 2) :
    let q := k1HitQuad5 u; q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ 4 ≤ q.2.1 ∧ 8 ≤ q.2.2.1 ∧ 12 ≤ q.2.2.2 ∧
      (Finset.range 20).filter (fun j => (2 ^ j * u) % 25 ∈ p5Mod25HitSet) = {q.1, q.2.1, q.2.2.1, q.2.2.2} := by
  have hm := coprimeModP_mem_iff.mp hu; have hf := k1HitQuad5_spec_fast u (Finset.mem_range.mpr (by simpa using hm.1)) hm.2
  have hflt : (Finset.range 20).filter (fun j => (2 ^ j * u) % 25 ∈ p5Mod25HitSet) = (Finset.range 20).filter (fun j => isHit25 ((pow2Mod25 j * u) % 25)) := by
    ext j; simp only [Finset.mem_filter, and_congr_right_iff]; intro _; rw [pow2Mod25_eq, Nat.mod_mul_mod, show p5Mod25HitSet = ({3, 8, 18, 23} : Finset ℕ) by decide]; simp [isHit25, or_assoc]
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hflt.trans hf.2.2.2.2.2.2⟩
private lemma h1_exact_values5 {α : ℝ} (hα : 0 < α) :
    normalizedSyracuseDensity 5 1 α 1 8 = syracuseMaxRowSumS2b5 α ∧ ∀ u ∈ coprimeModP 5 2, normalizedSyracuseDensity 5 1 α 1 u ≤ syracuseMaxRowSumS2b5 α := by
  set z : ℝ := (2 : ℝ) ^ (-α); have ⟨hz0, hz1⟩ := two_rpow_neg_mem_Ioo5 hα
  have hval : ∀ u ∈ coprimeModP 5 2, normalizedSyracuseDensity 5 1 α 1 u =
      (5 * (1 - z) / (1 - z ^ 20)) * ∑ j ∈ (Finset.range 20).filter (fun j => (2 ^ j * u) % 25 ∈ p5Mod25HitSet), z ^ j := fun u _ => by
    unfold normalizedSyracuseDensity; rw [pow_one]; change klCycleSum 5 1 2 α (fun _ => 1) u / kirchhoffLamP 5 α = _
    rw [klCycleSum_div_lam5 hα, show Nat.totient (5 ^ 2) = 20 by decide]; congr 1; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : dualCP 5 1 2 (fun _ => 1) (mul2PowP 5 2 j u) = if (2 ^ j * u) % 25 ∈ p5Mod25HitSet then 1 else 0 := by
      unfold dualCP mul2PowP; rw [show coprimeModP 5 (2 - 1) = ({1, 2, 3, 4} : Finset ℕ) by decide, show (5 ^ 2 : ℕ) = 25 by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
      rw [show oddChildModP 5 1 2 1 = 3 by decide, show oddChildModP 5 1 2 2 = 18 by decide, show oddChildModP 5 1 2 3 = 8 by decide, show oddChildModP 5 1 2 4 = 23 by decide, show p5Mod25HitSet = ({3, 8, 18, 23} : Finset ℕ) by decide]
      set s := (2 ^ j * u) % 25
      by_cases h3 : s = 3 <;> [simp [h3]; by_cases h8 : s = 8 <;> [simp [h8]; by_cases h18 : s = 18 <;> [simp [h18]; by_cases h23 : s = 23 <;> [simp [h23]; simp [Ne.symm h3, Ne.symm h8, Ne.symm h18, Ne.symm h23, h3, h8, h18, h23]]]]]
    rw [hd]; split_ifs <;> ring
  have hsum4 : ∀ u ∈ coprimeModP 5 2, ∑ j ∈ (Finset.range 20).filter (fun j => (2 ^ j * u) % 25 ∈ p5Mod25HitSet), z ^ j =
      z ^ (k1HitQuad5 u).1 + z ^ (k1HitQuad5 u).2.1 + z ^ (k1HitQuad5 u).2.2.1 + z ^ (k1HitQuad5 u).2.2.2 := fun u hu => by
    have ⟨h01, h12, h23, _, _, _, heq⟩ := k1HitQuad5_spec hu
    rw [heq, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega), Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega), Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton]; ring
  refine ⟨by rw [hval 8 (by decide), hsum4 8 (by decide)]; unfold syracuseMaxRowSumS2b5 k1HitQuad5; dsimp only [z]; simp only [pow_zero]; ring, fun u hu => by
    rw [hval u hu, hsum4 u hu]; unfold syracuseMaxRowSumS2b5; dsimp only
    have ⟨_, _, _, hb, hc, hd, _⟩ := k1HitQuad5_spec hu
    have h1 := pow_le_pow_of_le_one hz0.le hz1.le (Nat.zero_le (k1HitQuad5 u).1)
    have h2 := pow_le_pow_of_le_one hz0.le hz1.le hb; have h3 := pow_le_pow_of_le_one hz0.le hz1.le hc
    have h4 := pow_le_pow_of_le_one hz0.le hz1.le hd; rw [pow_zero] at h1
    have hpref : 0 ≤ 5 * (1 - z) / (1 - z ^ 20) := div_nonneg (by linarith) (by linarith [pow_lt_one₀ hz0.le hz1 (by decide : 20 ≠ 0)])
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      z ^ (k1HitQuad5 u).1 + z ^ (k1HitQuad5 u).2.1 + z ^ (k1HitQuad5 u).2.2.1 + z ^ (k1HitQuad5 u).2.2.2 ≤ 1 + z ^ 4 + z ^ 8 + z ^ 12) hpref
    linarith [show 5 * (1 - z) / (1 - z ^ 20) * (1 + z ^ 4 + z ^ 8 + z ^ 12) = 5 * (1 - z) * (1 + z ^ 4 + z ^ 8 + z ^ 12) / (1 - z ^ 20) by ring]⟩

private lemma sup'_mul_eq {s : Finset ℕ} (hs : s.Nonempty) {c : ℝ} (hc : 0 ≤ c) (f : ℕ → ℝ) :
    s.sup' hs (fun x => c * f x) = c * s.sup' hs f := by
  refine le_antisymm (Finset.sup'_le _ _ fun x hx => mul_le_mul_of_nonneg_left (Finset.le_sup' f hx) hc) ?_
  obtain ⟨m, hm, hme⟩ := Finset.exists_mem_eq_sup' hs f; rw [hme]; exact Finset.le_sup' (fun x => c * f x) hm
private lemma inf'_mul_eq {s : Finset ℕ} (hs : s.Nonempty) {c : ℝ} (hc : 0 ≤ c) (f : ℕ → ℝ) :
    s.inf' hs (fun x => c * f x) = c * s.inf' hs f := by
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun x hx => mul_le_mul_of_nonneg_left (Finset.inf'_le f hx) hc)
  obtain ⟨m, hm, hme⟩ := Finset.exists_mem_eq_inf' hs f; rw [hme]; exact Finset.inf'_le (fun x => c * f x) hm

/-- Exact finite-`M` `k = 1` five-element fibre-oscillation identity for all `M ≥ 2` and `α > 0`. -/
theorem k1_exact_finite_M_oscillation5 (M : ℕ) (hM : 2 ≤ M) {α : ℝ} (hα : 0 < α) :
    let z := (2 : ℝ) ^ (-α); let n := 4 * 5 ^ (M - 1)
    syracuseFibreOscTheta5 1 M α = ((1 - z ^ (4 * n)) / (1 + z ^ n + z ^ (2 * n) + z ^ (3 * n) + z ^ (4 * n))) * syracuseMaxRowSumS2b5 α := by
  dsimp only; set z : ℝ := (2 : ℝ) ^ (-α); have ⟨hz0, hz1⟩ := two_rpow_neg_mem_Ioo5 hα
  set n : ℕ := 4 * 5 ^ (M - 1); set D : ℕ := Nat.totient (5 ^ (M + 1))
  have hphiM : Nat.totient (5 ^ M) = n := by dsimp only [n]; rw [Nat.totient_prime_pow (by decide : Nat.Prime 5) (by omega : 0 < M)]; ring
  have hD_eq : D = 5 * n := by dsimp only [D, n]; rw [Nat.totient_prime_pow (by decide : Nat.Prime 5) (by omega : 0 < M + 1), show M + 1 - 1 = (M - 1) + 1 by omega, pow_succ']; ring
  have hpowM : 5 ^ M = 5 * 5 ^ (M - 1) := by conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
  have h2n_mod : 2 ^ n % 5 ^ M = 1 := by simpa [Nat.ModEq, Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega : M ≠ 0) (by decide : 1 < 5))] using (order_two_mod_five_pow M (by omega) n).mpr dvd_rfl
  have hfib_osc : ∀ r ∈ coprimeModP 5 (M + 1), fibreOscAt5 1 M α r =
      ((1 - z ^ (4 * n)) / (1 + z ^ n + z ^ (2 * n) + z ^ (3 * n) + z ^ (4 * n))) * normalizedSyracuseDensity 5 1 α 1 (r % 25) := fun r hr => by
    have hks : ∀ w ∈ coprimeModP 5 M, ∃ j < D, mul2PowP 5 (M + 1) j r = oddChildModP 5 1 (M + 1) w ∧ syracuseStepKernel5 1 M α r w = (5 * (1 - z) / (1 - z ^ D)) * z ^ j := fun w hw => by
      rcases exists_unique_mul2PowP_mod_5pow (by omega : 1 ≤ M + 1) hr (oddChildModP_mem (p := 5) (c := 1) (k := M + 1) (r₀ := w) (by decide) (by decide) (by decide) (by omega)) with ⟨j, ⟨hj, hje⟩, hju⟩
      refine ⟨j, hj, hje, ?_⟩; unfold syracuseStepKernel5; rw [pow_one]
      change klCycleSum 5 1 (M + 1) α (fun u => if u = w then 1 else 0) r / kirchhoffLamP 5 α = _; rw [klCycleSum_div_lam5 hα]; congr 1
      have hd : ∀ s, dualCP 5 1 (M + 1) (fun u => if u = w then 1 else 0) s = if oddChildModP 5 1 (M + 1) w = s then 1 else 0 := fun s => by
        unfold dualCP; rw [show M + 1 - 1 = M by omega, Finset.sum_congr rfl fun r₀ _ => show (if oddChildModP 5 1 (M + 1) r₀ = s then (if r₀ = w then (1 : ℝ) else 0) else 0) =
          if r₀ = w then (if oddChildModP 5 1 (M + 1) w = s then (1 : ℝ) else 0) else 0 by by_cases h : r₀ = w <;> simp [h], Finset.sum_ite_eq', ite_eq_left hw]
      have ht : ∀ i ∈ Finset.range D, z ^ i * dualCP 5 1 (M + 1) (fun u => if u = w then 1 else 0) (mul2PowP 5 (M + 1) i r) = if i = j then z ^ j else 0 := fun i hi => by
        rw [hd]; by_cases hij : i = j
        · subst hij; simp [hje]
        have hne : oddChildModP 5 1 (M + 1) w ≠ mul2PowP 5 (M + 1) i r := fun h => hij (hju i ⟨Finset.mem_range.mp hi, h.symm⟩); simp [hij, hne]
      rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hj)]
    have hterm : ∀ w₀ ∈ coprimeModP 5 (M - 1),
        (Finset.range 5).sup' (by simp) (fun c => syracuseStepKernel5 1 M α r (w₀ + c * 5 ^ (M - 1))) -
        (Finset.range 5).inf' (by simp) (fun c => syracuseStepKernel5 1 M α r (w₀ + c * 5 ^ (M - 1))) =
        ((1 - z ^ (4 * n)) / (1 + z ^ n + z ^ (2 * n) + z ^ (3 * n) + z ^ (4 * n))) * ∑ c ∈ Finset.range 5, syracuseStepKernel5 1 M α r (w₀ + c * 5 ^ (M - 1)) := fun w₀ hw₀ => by
      have hw_mem : ∀ c < 5, w₀ + c * 5 ^ (M - 1) ∈ coprimeModP 5 M := fun c hc => by
        rcases coprimeModP_mem_iff.mp hw₀ with ⟨hlt, hnd⟩; refine coprimeModP_mem_iff.mpr ⟨by rw [hpowM]; nlinarith, ?_⟩
        rcases dvd_pow_self 5 (by omega : M - 1 ≠ 0) with ⟨t, ht⟩; rw [ht, Nat.mul_comm c (5 * t), Nat.mul_assoc, Nat.add_mul_mod_self_left]; exact hnd
      choose jF hjF_spec using (fun c hc => hks _ (hw_mem c (Finset.mem_range.mp hc)))
      let jf : ℕ → ℕ := fun c => if hc : c ∈ Finset.range 5 then jF c hc else 0
      have hjf_lt : ∀ c ∈ Finset.range 5, jf c < D := fun c hc => by dsimp only [jf]; rw [dite_eq_left hc]; exact (hjF_spec c hc).1
      have hjf_eq : ∀ c ∈ Finset.range 5, mul2PowP 5 (M + 1) (jf c) r = oddChildModP 5 1 (M + 1) (w₀ + c * 5 ^ (M - 1)) := fun c hc => by dsimp only [jf]; rw [dite_eq_left hc]; exact (hjF_spec c hc).2.1
      have hjf_ker : ∀ c ∈ Finset.range 5, syracuseStepKernel5 1 M α r (w₀ + c * 5 ^ (M - 1)) = (5 * (1 - z) / (1 - z ^ D)) * z ^ (jf c) := fun c hc => by dsimp only [jf]; rw [dite_eq_left hc]; exact (hjF_spec c hc).2.2
      have hj0_mem : 0 ∈ Finset.range 5 := by decide
      set a := jf 0 % n
      have hmod_child : ∀ c, oddChildModP 5 1 (M + 1) (w₀ + c * 5 ^ (M - 1)) % 5 ^ M = oddChildModP 5 1 (M + 1) w₀ % 5 ^ M := fun c => by
        have hdv : ((5 ^ M : ℕ) : ℤ) ∣ ((5 ^ (M + 1) : ℕ) : ℤ) := by exact_mod_cast Nat.pow_dvd_pow 5 (Nat.le_succ M)
        have hme : (2 : ℤ) * (oddChildModP 5 1 (M + 1) (w₀ + c * 5 ^ (M - 1)) : ℤ) ≡ (2 : ℤ) * (oddChildModP 5 1 (M + 1) w₀ : ℤ) [ZMOD ((5 ^ M : ℕ) : ℤ)] :=
          ((two_mul_oddChild5_modEq (M + 1) _).of_dvd hdv).trans <|
            (show (5 : ℤ) * ((w₀ + c * 5 ^ (M - 1) : ℕ) : ℤ) + 1 ≡ 5 * w₀ + 1 [ZMOD ((5 ^ M : ℕ) : ℤ)] by rw [Int.modEq_iff_dvd]; exact ⟨-(c : ℤ), by push_cast [hpowM]; ring⟩).trans ((two_mul_oddChild5_modEq (M + 1) w₀).of_dvd hdv).symm
        exact Nat.ModEq.cancel_left_of_coprime (coprime_two_pow_p (p := 5) (k := M) (by decide)).symm (by exact_mod_cast hme)
      have hjf_mod : ∀ c ∈ Finset.range 5, jf c % n = a := fun c hc => by
        have hmr : r % 5 ^ M ∈ coprimeModP 5 M := coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (by positivity), by rw [mod_five_pow_mod_five (by omega)]; exact (coprimeModP_mem_iff.mp hr).2⟩
        have hms : oddChildModP 5 1 (M + 1) w₀ % 5 ^ M ∈ coprimeModP 5 M := coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (by positivity), by
          rw [mod_five_pow_mod_five (by omega)]; exact (coprimeModP_mem_iff.mp (oddChildModP_mem (p := 5) (c := 1) (k := M + 1) (r₀ := w₀) (by decide) (by decide) (by decide) (by omega))).2⟩
        have hmred : ∀ i, mul2PowP 5 M (i % n) (r % 5 ^ M) = mul2PowP 5 (M + 1) i r % 5 ^ M := fun i => by
          unfold mul2PowP; rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 5 (Nat.le_succ M)), show (2 ^ (i % n) * (r % 5 ^ M)) % 5 ^ M = (2 ^ (i % n) * r) % 5 ^ M by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]]
          have h2i : (2 ^ i) % 5 ^ M = (2 ^ (i % n)) % 5 ^ M := by
            conv_lhs => rw [← Nat.div_add_mod i n, pow_add, pow_mul]
            rw [Nat.mul_mod, Nat.pow_mod, h2n_mod, one_pow, Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega : M ≠ 0) (by decide : 1 < 5)), one_mul, Nat.mod_mod]
          rw [Nat.mul_mod (2 ^ i) r, h2i, ← Nat.mul_mod]
        rcases exists_unique_mul2PowP_mod_5pow (by omega : 1 ≤ M) hmr hms with ⟨jM, _, hu⟩
        have hc_eq : jf c % n = jM := hu (jf c % n) ⟨hphiM ▸ Nat.mod_lt _ (by positivity), by rw [hmred, hjf_eq c hc, hmod_child c]⟩
        have h0_eq : jf 0 % n = jM := hu (jf 0 % n) ⟨hphiM ▸ Nat.mod_lt _ (by positivity), by rw [hmred, hjf_eq 0 hj0_mem]; simp⟩
        exact hc_eq.trans h0_eq.symm
      have hjf_inj : Set.InjOn jf (Finset.range 5) := fun c₁ hc₁ c₂ hc₂ heq =>
        Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 5 ^ (M - 1)) (Nat.add_left_cancel
          (oddChildModP_five_inj_on (k := M + 1) (coprimeModP_mem_iff.mp (hw_mem c₁ (Finset.mem_range.mp hc₁))).1
            (coprimeModP_mem_iff.mp (hw_mem c₂ (Finset.mem_range.mp hc₂))).1 (by omega) (by rw [← hjf_eq c₁ hc₁, ← hjf_eq c₂ hc₂, heq])))
      have hq_inj : Set.InjOn (fun c => jf c / n) (Finset.range 5) := fun c₁ hc₁ c₂ hc₂ hq => hjf_inj hc₁ hc₂ (by
        dsimp only at hq
        have h1 := Nat.div_add_mod (jf c₁) n; have h2 := Nat.div_add_mod (jf c₂) n; rw [hjf_mod c₁ hc₁] at h1; rw [hjf_mod c₂ hc₂] at h2; rw [← h1, ← h2, hq])
      have hq_img : (Finset.range 5).image (fun c => jf c / n) = Finset.range 5 :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun c hc => Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hD_eq]; exact hjf_lt c hc))) (by rw [Finset.card_image_of_injOn hq_inj])
      have hpref : 0 ≤ 5 * (1 - z) / (1 - z ^ D) := div_nonneg (by linarith) (by linarith [pow_lt_one₀ hz0.le hz1 (by positivity : D ≠ 0)])
      have hsum_z : ∑ c ∈ Finset.range 5, z ^ (jf c) = z ^ a * (1 + z ^ n + z ^ (2 * n) + z ^ (3 * n) + z ^ (4 * n)) := by
        rw [Finset.sum_congr rfl fun c hc => show z ^ (jf c) = z ^ a * (z ^ n) ^ (jf c / n) by rw [← pow_mul, ← pow_add]; congr 1; have := Nat.div_add_mod (jf c) n; rw [hjf_mod c hc] at this; omega, ← Finset.mul_sum]
        have hi : ∑ c ∈ Finset.range 5, (z ^ n) ^ (jf c / n) = ∑ q ∈ Finset.range 5, (z ^ n) ^ q := by conv_rhs => rw [← hq_img]; rw [Finset.sum_image hq_inj]
        rw [hi]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; simp_rw [← pow_mul]; ring
      have hsup_z : (Finset.range 5).sup' (by simp) (fun c => z ^ (jf c)) = z ^ a := by
        refine le_antisymm (Finset.sup'_le _ _ fun c hc => pow_le_pow_of_le_one hz0.le hz1.le (by rw [← hjf_mod c hc]; exact Nat.mod_le _ _)) ?_
        obtain ⟨c0, hc0, hc0q⟩ := Finset.mem_image.mp (hq_img.symm ▸ (by decide : 0 ∈ Finset.range 5))
        have hj0 : jf c0 = a := by have := Nat.div_add_mod (jf c0) n; rw [hc0q, hjf_mod c0 hc0] at this; omega
        exact (le_of_eq (by rw [hj0])).trans (Finset.le_sup' (f := fun c => z ^ (jf c)) hc0)
      have hinf_z : (Finset.range 5).inf' (by simp) (fun c => z ^ (jf c)) = z ^ (a + 4 * n) := by
        refine le_antisymm ?_ (Finset.le_inf' _ _ fun c hc => pow_le_pow_of_le_one hz0.le hz1.le (by
          have hlt : jf c / n < 5 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hD_eq]; exact hjf_lt c hc)
          have := Nat.div_add_mod (jf c) n; rw [hjf_mod c hc] at this; nlinarith))
        obtain ⟨c4, hc4, hc4q⟩ := Finset.mem_image.mp (hq_img.symm ▸ (by decide : 4 ∈ Finset.range 5))
        have hj4 : jf c4 = a + 4 * n := by have := Nat.div_add_mod (jf c4) n; rw [hc4q, hjf_mod c4 hc4] at this; omega
        exact (Finset.inf'_le (f := fun c => z ^ (jf c)) hc4).trans (le_of_eq (by rw [hj4]))
      have hsup_eq : (Finset.range 5).sup' (by simp) (fun c => syracuseStepKernel5 1 M α r (w₀ + c * 5 ^ (M - 1))) = (5 * (1 - z) / (1 - z ^ D)) * z ^ a := by
        rw [Finset.sup'_congr (by simp) rfl hjf_ker, sup'_mul_eq (by simp) hpref, hsup_z]
      have hinf_eq : (Finset.range 5).inf' (by simp) (fun c => syracuseStepKernel5 1 M α r (w₀ + c * 5 ^ (M - 1))) = (5 * (1 - z) / (1 - z ^ D)) * z ^ (a + 4 * n) := by
        rw [Finset.inf'_congr (by simp) rfl hjf_ker, inf'_mul_eq (by simp) hpref, hinf_z]
      rw [hsup_eq, hinf_eq, Finset.sum_congr rfl hjf_ker, ← Finset.mul_sum, hsum_z, ← mul_sub]
      have hdiff_id : z ^ a - z ^ (a + 4 * n) = ((1 - z ^ (4 * n)) / (1 + z ^ n + z ^ (2 * n) + z ^ (3 * n) + z ^ (4 * n))) * (z ^ a * (1 + z ^ n + z ^ (2 * n) + z ^ (3 * n) + z ^ (4 * n))) := by
        rw [pow_add]; field_simp [(by positivity : 0 < 1 + z ^ n + z ^ (2 * n) + z ^ (3 * n) + z ^ (4 * n)).ne']
      rw [hdiff_id]; ring
    unfold fibreOscAt5; rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← coprimeModP_five_fibre_decomp M hM (syracuseStepKernel5 1 M α r), syracuseStepKernel5_sum_eq_hk hα hM hr, show (5 ^ (1 + 1) : ℕ) = 25 by decide]
  rw [syracuseFibreOscTheta5_eq_sup' (by omega : 1 ≤ M + 1)]
  have hfac : 0 ≤ (1 - z ^ (4 * n)) / (1 + z ^ n + z ^ (2 * n) + z ^ (3 * n) + z ^ (4 * n)) := div_nonneg (by linarith [pow_lt_one₀ hz0.le hz1 (by positivity : 4 * n ≠ 0)]) (by positivity)
  have ⟨h1_8, h1_le⟩ := h1_exact_values5 hα
  refine le_antisymm (Finset.sup'_le _ _ fun r hr => by rw [hfib_osc r hr]; exact mul_le_mul_of_nonneg_left (h1_le (r % 25) (coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (by decide), by have := (coprimeModP_mem_iff.mp hr).2; omega⟩)) hfac) ?_
  have h8_mem : (8 : ℕ) ∈ coprimeModP 5 (M + 1) := coprimeModP_mem_iff.mpr ⟨by have := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ M + 1); norm_num at this; omega, by decide⟩
  exact (show ((1 - z ^ (4 * n)) / (1 + z ^ n + z ^ (2 * n) + z ^ (3 * n) + z ^ (4 * n))) * syracuseMaxRowSumS2b5 α = fibreOscAt5 1 M α 8 by
    rw [hfib_osc 8 h8_mem, Nat.mod_eq_of_lt (by decide : 8 < 25), h1_8]).le.trans (Finset.le_sup' (f := fibreOscAt5 1 M α) h8_mem)

/-! ## Section 5: Short-Path Tail Truncation and Mod-`25` Martingale Floor -/

private noncomputable def shortStep5 (J L : ℕ) (α : ℝ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  5 * (1 - (2 : ℝ) ^ (-α)) * ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ (-α)) ^ j * dualCP 5 1 L f (mul2PowP 5 L j r)
private noncomputable def shortIter5 (J M : ℕ) (α : ℝ) (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => g
  | k + 1 => shortStep5 J (M + k + 1) α (shortIter5 J M α g k)
private lemma dualCP_five_le {L : ℕ} (hL : 2 ≤ L) {f : ℕ → ℝ} {B : ℝ} (hf : ∀ u ∈ coprimeModP 5 (L - 1), f u ≤ B) (hB : 0 ≤ B) (s : ℕ) : dualCP 5 1 L f s ≤ B := by
  unfold dualCP; by_cases hex : ∃ r₀ ∈ coprimeModP 5 (L - 1), oddChildModP 5 1 L r₀ = s
  · rcases hex with ⟨r₀, hr₀, hre⟩
    have ht : ∀ r ∈ coprimeModP 5 (L - 1), (if oddChildModP 5 1 L r = s then f r else 0) = if r = r₀ then f r₀ else 0 := fun r hr => by
      by_cases h : r = r₀
      · subst h; simp [hre]
      · have hne : oddChildModP 5 1 L r ≠ s := fun he => h (oddChildModP_five_inj_on (coprimeModP_mem_iff.mp hr).1 (coprimeModP_mem_iff.mp hr₀).1 hL (he.trans hre.symm)); simp [h, hne]
    rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq', ite_eq_left hr₀]; exact hf r₀ hr₀
  · push Not at hex; rw [Finset.sum_eq_zero fun r hr => ite_eq_right (hex r hr)]; exact hB
private lemma geom_eq_div5 {z : ℝ} (hz1 : z < 1) (m : ℕ) : ∑ j ∈ Finset.range m, z ^ j = (1 - z ^ m) / (1 - z) := by
  rw [geom_sum_eq hz1.ne m]; field_simp [(by linarith : 1 - z ≠ 0), (by linarith : z - 1 ≠ 0)]; ring
private lemma shortStep5_tail_le {J L : ℕ} (hL : 2 ≤ L) {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B) (hJD : J < Nat.totient (5 ^ L)) {f : ℕ → ℝ} (hfB : ∀ u ∈ coprimeModP 5 (L - 1), f u ≤ B) (r : ℕ) :
    klCycleSum 5 1 L α f r / kirchhoffLamP 5 α - shortStep5 J L α f r ≤ 5 * B * ((2 : ℝ) ^ (-α)) ^ (J + 1) := by
  set z := (2 : ℝ) ^ (-α); set D := Nat.totient (5 ^ L); have ⟨hz0, hz1⟩ := two_rpow_neg_mem_Ioo5 hα
  have h1z : 0 < 1 - z := by linarith
  have h1zD : 0 < 1 - z ^ D := by linarith [pow_lt_one₀ hz0.le hz1 (by omega : D ≠ 0)]
  have hsub : Finset.range (J + 1) ⊆ Finset.range D := Finset.range_mono (by omega)
  let c : ℕ → ℝ := fun j => z ^ j * dualCP 5 1 L f (mul2PowP 5 L j r)
  have hcB : ∀ j, c j ≤ z ^ j * B := fun _ => mul_le_mul_of_nonneg_left (dualCP_five_le hL hfB hB _) (by positivity)
  rw [klCycleSum_div_lam5 hα]; unfold shortStep5
  change 5 * (1 - z) / (1 - z ^ D) * ∑ j ∈ Finset.range D, c j - 5 * (1 - z) * ∑ j ∈ Finset.range (J + 1), c j ≤ _
  have hsplit : 5 * (1 - z) / (1 - z ^ D) * ∑ j ∈ Finset.range D, c j - 5 * (1 - z) * ∑ j ∈ Finset.range (J + 1), c j =
      (5 * (1 - z) / (1 - z ^ D)) * (z ^ D * (∑ j ∈ Finset.range (J + 1), c j) + ∑ j ∈ (Finset.range D) \ (Finset.range (J + 1)), c j) := by
    rw [show ∑ j ∈ Finset.range D, c j = (∑ j ∈ Finset.range (J + 1), c j) + ∑ j ∈ (Finset.range D) \ (Finset.range (J + 1)), c j from (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)]; field_simp [h1zD.ne']; ring
  have hA : ∑ j ∈ Finset.range (J + 1), c j ≤ (1 - z ^ (J + 1)) / (1 - z) * B := (Finset.sum_le_sum fun j _ => hcB j).trans_eq (by rw [← Finset.sum_mul, geom_eq_div5 hz1 (J + 1)])
  have hT : ∑ j ∈ (Finset.range D) \ (Finset.range (J + 1)), c j ≤ (z ^ (J + 1) - z ^ D) / (1 - z) * B := (Finset.sum_le_sum fun j _ => hcB j).trans_eq (by rw [← Finset.sum_mul, Finset.sum_sdiff_eq_sub hsub, geom_eq_div5 hz1 D, geom_eq_div5 hz1 (J + 1)]; ring)
  rw [hsplit]
  calc _ ≤ (5 * (1 - z) / (1 - z ^ D)) * (z ^ D * ((1 - z ^ (J + 1)) / (1 - z) * B) + (z ^ (J + 1) - z ^ D) / (1 - z) * B) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity)) hT) (div_nonneg (by linarith) h1zD.le)
    _ = 5 * B * z ^ (J + 1) := by field_simp [h1zD.ne', h1z.ne']; ring
private lemma iter_sub_shortIter5_le {J M k : ℕ} {α : ℝ} (hM : 1 ≤ M) (hα : 0 < α) (hJD : J < Nat.totient (5 ^ (M + 1))) {g : ℕ → ℝ} (hg1 : ∀ u ∈ coprimeModP 5 M, g u ≤ 1) :
    ∀ r ∈ coprimeModP 5 (M + k), klLiftIter 5 1 α M g k r / (kirchhoffLamP 5 α) ^ k - shortIter5 J M α g k r ≤ (k : ℝ) * (5 : ℝ) ^ k * ((2 : ℝ) ^ (-α)) ^ (J + 1) := by
  have ⟨hz0, hz1⟩ := two_rpow_neg_mem_Ioo5 hα
  have hsup : ∀ m u, u ∈ coprimeModP 5 (M + m) → klLiftIter 5 1 α M g m u / (kirchhoffLamP 5 α) ^ m ≤ (5 : ℝ) ^ m := fun m => by
    induction m with | zero => intro u hu; simpa [klLiftIter] using hg1 u hu | succ m ihm =>
      intro u _; change klCycleSum 5 1 (M + m + 1) α (klLiftIter 5 1 α M g m) u / (kirchhoffLamP 5 α) ^ (m + 1) ≤ _
      rw [show klCycleSum 5 1 (M + m + 1) α (klLiftIter 5 1 α M g m) u / (kirchhoffLamP 5 α) ^ (m + 1) =
          klCycleSum 5 1 (M + m + 1) α (fun v => ((kirchhoffLamP 5 α) ^ m)⁻¹ * klLiftIter 5 1 α M g m v) u / kirchhoffLamP 5 α by rw [klCycleSum_const_mul, pow_succ]; ring, klCycleSum_div_lam5 hα]
      set D := Nat.totient (5 ^ (M + m + 1)); have h1zD : 0 < 1 - ((2 : ℝ) ^ (-α)) ^ D := by linarith [pow_lt_one₀ hz0.le hz1 (Nat.totient_pos.mpr (pow_pos (by decide : 0 < 5) (M + m + 1))).ne']
      calc _ ≤ (5 * (1 - (2 : ℝ) ^ (-α)) / (1 - ((2 : ℝ) ^ (-α)) ^ D)) * ∑ j ∈ Finset.range D, ((2 : ℝ) ^ (-α)) ^ j * (5 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (dualCP_five_le (by omega) (fun v hv => by simpa [div_eq_inv_mul] using ihm v (by simpa [show M + m + 1 - 1 = M + m by omega] using hv)) (by positivity) _) (by positivity)) (div_nonneg (by linarith) h1zD.le)
        _ = (5 : ℝ) ^ (m + 1) := by rw [← Finset.sum_mul, geom_eq_div5 hz1 D]; field_simp [h1zD.ne', (by linarith : 1 - (2 : ℝ) ^ (-α) ≠ 0)]; ring
  induction k with | zero => intro _ _; simp [klLiftIter, shortIter5] | succ k ihk =>
    intro r _; set T_k : ℕ → ℝ := fun v => klLiftIter 5 1 α M g k v / (kirchhoffLamP 5 α) ^ k
    have hJDk : J < Nat.totient (5 ^ (M + k + 1)) := lt_of_lt_of_le hJD (by rw [Nat.totient_prime_pow (by decide : Nat.Prime 5) (by omega), Nat.totient_prime_pow (by decide : Nat.Prime 5) (by omega)]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega)))
    rw [show klLiftIter 5 1 α M g (k + 1) r / (kirchhoffLamP 5 α) ^ (k + 1) = klCycleSum 5 1 (M + k + 1) α T_k r / kirchhoffLamP 5 α by
      change klCycleSum 5 1 (M + k + 1) α (klLiftIter 5 1 α M g k) r / (kirchhoffLamP 5 α) ^ (k + 1) = _
      rw [show T_k = fun v => ((kirchhoffLamP 5 α) ^ k)⁻¹ * klLiftIter 5 1 α M g k v by funext v; dsimp only [T_k]; ring, klCycleSum_const_mul, pow_succ]; ring]
    change _ - shortStep5 J (M + k + 1) α (shortIter5 J M α g k) r ≤ _
    have htail := shortStep5_tail_le (J := J) (L := M + k + 1) (by omega) hα (by positivity) hJDk (fun v hv => hsup k v (by simpa [show M + k + 1 - 1 = M + k by omega] using hv)) r
    have hlin : shortStep5 J (M + k + 1) α T_k r - shortStep5 J (M + k + 1) α (shortIter5 J M α g k) r ≤ 5 * ((k : ℝ) * (5 : ℝ) ^ k * ((2 : ℝ) ^ (-α)) ^ (J + 1)) := by
      unfold shortStep5; set z := (2 : ℝ) ^ (-α); rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hsub_sum : ∑ j ∈ Finset.range (J + 1), (z ^ j * dualCP 5 1 (M + k + 1) T_k (mul2PowP 5 (M + k + 1) j r) - z ^ j * dualCP 5 1 (M + k + 1) (shortIter5 J M α g k) (mul2PowP 5 (M + k + 1) j r)) ≤
          (∑ j ∈ Finset.range (J + 1), z ^ j) * ((k : ℝ) * (5 : ℝ) ^ k * z ^ (J + 1)) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ => ?_
        rw [← mul_sub, show dualCP 5 1 (M + k + 1) T_k (mul2PowP 5 (M + k + 1) j r) - dualCP 5 1 (M + k + 1) (shortIter5 J M α g k) (mul2PowP 5 (M + k + 1) j r) =
          dualCP 5 1 (M + k + 1) (fun v => T_k v - shortIter5 J M α g k v) (mul2PowP 5 (M + k + 1) j r) by unfold dualCP; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring]
        exact mul_le_mul_of_nonneg_left (dualCP_five_le (by omega) (fun v hv => ihk v (by simpa [show M + k + 1 - 1 = M + k by omega] using hv)) (by positivity) _) (by positivity)
      calc 5 * (1 - z) * _ ≤ 5 * (1 - z) * ((∑ j ∈ Finset.range (J + 1), z ^ j) * ((k : ℝ) * (5 : ℝ) ^ k * z ^ (J + 1))) := mul_le_mul_of_nonneg_left hsub_sum (by linarith)
        _ ≤ 5 * (1 - z) * ((1 / (1 - z)) * ((k : ℝ) * (5 : ℝ) ^ k * z ^ (J + 1))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by rw [geom_eq_div5 hz1]; exact div_le_div_of_nonneg_right (by linarith [pow_pos hz0 (J + 1)]) (by linarith)) (by positivity)) (by linarith)
        _ = _ := by field_simp [(by linarith : 1 - z ≠ 0)]
    linarith [htail, hlin, show ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (-α)) ^ (J + 1) = 5 * (5 : ℝ) ^ k * ((2 : ℝ) ^ (-α)) ^ (J + 1) + 5 * ((k : ℝ) * (5 : ℝ) ^ k * ((2 : ℝ) ^ (-α)) ^ (J + 1)) by push_cast; ring]
private lemma shortIter5_support_zero {J M k r : ℕ} {α : ℝ} (hM : 1 ≤ M) (hr : 2 ^ (k * J) * r < 5 ^ (M - 1)) :
    shortIter5 J M α (fun u => if 5 ^ (M - 1) ≤ u then 1 else 0) k r = 0 := by
  induction k generalizing r with | zero => simp only [shortIter5]; rw [ite_eq_right (by simp at hr; omega)] | succ k ihk =>
    change shortStep5 J (M + k + 1) α (shortIter5 J M α (fun u => if 5 ^ (M - 1) ≤ u then 1 else 0) k) r = 0; unfold shortStep5
    have hsum_zero : ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ (-α)) ^ j * dualCP 5 1 (M + k + 1) (shortIter5 J M α (fun u => if 5 ^ (M - 1) ≤ u then 1 else 0) k) (mul2PowP 5 (M + k + 1) j r) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_; have hj_le : j ≤ J := by have := Finset.mem_range.mp hj; omega
      have h2j_lt : 2 ^ j * r < 5 ^ (M - 1) := lt_of_le_of_lt (Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide) (by nlinarith))) hr
      have h5le : 5 ^ (M - 1) ≤ 5 ^ (M + k) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 5 ^ (M + k + 1) = 5 * 5 ^ (M + k) := pow_succ' 5 (M + k)
      rw [show mul2PowP 5 (M + k + 1) j r = 2 ^ j * r from Nat.mod_eq_of_lt (by omega)]
      suffices hz : dualCP 5 1 (M + k + 1) _ (2 ^ j * r) = 0 by rw [hz, mul_zero]
      refine Finset.sum_eq_zero fun r₀ hr₀ => ?_; split_ifs with heq
      · have hr₀_lt : r₀ < 5 ^ (M + k) := by simpa [show M + k + 1 - 1 = M + k by omega] using (coprimeModP_mem_iff.mp hr₀).1
        have hm := two_mul_oddChild5_modEq (M + k + 1) r₀; rw [heq] at hm
        have hnat_m : (2 * (2 ^ j * r)) % 5 ^ (M + k + 1) = (5 * r₀ + 1) % 5 ^ (M + k + 1) := by exact_mod_cast hm
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat_m
        exact ihk (calc 2 ^ (k * J) * r₀ ≤ 2 ^ (k * J) * (2 ^ j * r) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 ^ (k * J + j) * r := by rw [pow_add]; ring
          _ ≤ 2 ^ ((k + 1) * J) * r := Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith))
          _ < 5 ^ (M - 1) := hr)
      · rfl
    rw [hsum_zero, mul_zero]
private lemma mul2PowP_sum_mod_pow5 (L m : ℕ) (hm : 1 ≤ m) (hLm : m ≤ L) (a b : ℕ) (α : ℝ) (hb : (2 * a) % 5 ^ m = b % 5 ^ m) (hcop_a : a % 5 ≠ 0) :
    ∑ r ∈ (coprimeModP 5 L).filter (fun r => r % 5 ^ m = a % 5 ^ m), normalizedSyracuseDensity 5 1 α (L - 1) (mul2PowP 5 L 1 r) =
    ∑ r ∈ (coprimeModP 5 L).filter (fun r => r % 5 ^ m = b % 5 ^ m), normalizedSyracuseDensity 5 1 α (L - 1) r := by
  have hd : 5 ^ m ∣ 5 ^ L := Nat.pow_dvd_pow 5 hLm; have h2k : 2 * ((5 ^ L + 1) / 2) = 5 ^ L + 1 := two_mul_inv2_pow_p (p := 5) (k := L) (by decide)
  refine Finset.sum_nbij (mul2PowP 5 L 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr; simp only [Finset.mem_filter] at hr ⊢; refine ⟨mul2PowP_mem (by decide) (by decide) hr.1, ?_⟩
    unfold mul2PowP; rw [pow_one, Nat.mod_mod_of_dvd _ hd]; exact (Nat.ModEq.mul_left 2 hr.2).trans hb
  · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_coe, Finset.mem_filter, coprimeModP_mem_iff] at hr₁ hr₂; unfold mul2PowP at heq; rw [pow_one] at heq
    exact (Nat.ModEq.cancel_left_of_coprime (coprime_two_pow_p (p := 5) (k := L) (by decide)).symm heq).eq_of_lt_of_lt hr₁.1.1 hr₂.1.1
  · intro s hs; simp only [Finset.mem_coe, Finset.mem_filter] at hs; let rpre := ((5 ^ L + 1) / 2 * s) % 5 ^ L
    have hrm : rpre % 5 ^ m = a % 5 ^ m := by
      dsimp only [rpre]; rw [Nat.mod_mod_of_dvd _ hd]
      have hm1 : 2 * ((5 ^ L + 1) / 2 * s % 5 ^ m) ≡ 2 * (a % 5 ^ m) [MOD 5 ^ m] :=
        (Nat.ModEq.mul_left 2 (Nat.mod_modEq _ _)).trans (Nat.ModEq.trans (by
          rw [Nat.ModEq, ← mul_assoc, h2k, Nat.add_mul, one_mul, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd s), zero_add, Nat.mod_mod, hs.2, hb])
          (Nat.ModEq.mul_left 2 (Nat.mod_modEq a _)).symm)
      exact (hm1.cancel_left_of_coprime (coprime_two_pow_p (p := 5) (k := m) (by decide)).symm).eq_of_lt_of_lt (Nat.mod_lt _ (by positivity : 0 < 5 ^ m)) (Nat.mod_lt _ (by positivity : 0 < 5 ^ m))
    have h5m : rpre % 5 = a % 5 := by have h5d : 5 ∣ 5 ^ m := dvd_pow_self 5 (by omega); rw [← Nat.mod_mod_of_dvd rpre h5d, hrm, Nat.mod_mod_of_dvd a h5d]
    exact ⟨rpre, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (by positivity), by omega⟩, hrm⟩), by
      unfold mul2PowP; dsimp only [rpre]; rw [pow_one, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, h2k, Nat.add_mul, one_mul, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hs.1).1]⟩

private lemma mod25_hit_filter_eq (m r₀ c : ℕ) (h : ∀ x : ℕ, x < 5 → ((5 * x + 1) % 25 = (2 * r₀) % 25 ↔ x = c)) :
    (coprimeModP 5 m).filter (fun u => (5 * (u % 5) + 1) % 25 = (2 * r₀) % 25) = (coprimeModP 5 m).filter (fun u => u % 5 = c) := by
  ext u; simp only [Finset.mem_filter, and_congr_right_iff]; intro _; exact h (u % 5) (Nat.mod_lt u (by decide))

private lemma mod25_lower_bound_le_max_hk5 {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 0 < α) : syracuseMod25LowerBound5 α ≤ maxSyracuseDensity5 k α := by
  set z := (2 : ℝ) ^ (-α); have ⟨hz0, hz1⟩ := two_rpow_neg_mem_Ioo5 hα
  have hswap : ∀ (m : ℕ) (P : ℕ → Prop) [DecidablePred P],
      ∑ r ∈ (coprimeModP 5 (1 + (m + 1))).filter P, dualCP 5 1 (1 + (m + 1)) (normalizedSyracuseDensity 5 1 α m) r =
      ∑ u ∈ (coprimeModP 5 (1 + m)).filter (fun u => P (oddChildModP 5 1 (1 + (m + 1)) u)), normalizedSyracuseDensity 5 1 α m u := fun m _ _ => by
    unfold dualCP; rw [show 1 + (m + 1) - 1 = 1 + m by omega, Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_ite_eq]; simp [Finset.mem_filter, oddChildModP_mem (p := 5) (c := 1) (k := 1 + (m + 1)) (r₀ := u) (by decide) (by decide) (by decide) (by omega)]
  have havg_mod5 : ∀ m : ℕ, 1 ≤ m → let S3 := ((5 ^ m : ℕ) : ℝ) * (4 / (1 + z + z ^ 2 + z ^ 3))
      (∑ r ∈ (coprimeModP 5 (1 + m)).filter (fun r => r % 5 = 3), normalizedSyracuseDensity 5 1 α m r) = S3 ∧
      (∑ r ∈ (coprimeModP 5 (1 + m)).filter (fun r => r % 5 = 4), normalizedSyracuseDensity 5 1 α m r) = z * S3 ∧
      (∑ r ∈ (coprimeModP 5 (1 + m)).filter (fun r => r % 5 = 2), normalizedSyracuseDensity 5 1 α m r) = z ^ 2 * S3 ∧
      (∑ r ∈ (coprimeModP 5 (1 + m)).filter (fun r => r % 5 = 1), normalizedSyracuseDensity 5 1 α m r) = z ^ 3 * S3 := fun m hm => by
    dsimp only; obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hc5 : ∀ u, oddChildModP 5 1 (1 + (m' + 1)) u % 5 = 3 := fun u => by
      have hz5 : (2 : ℤ) * (oddChildModP 5 1 (1 + (m' + 1)) u : ℤ) ≡ 1 [ZMOD 5] :=
        ((two_mul_oddChild5_modEq (1 + (m' + 1)) u).of_dvd (by exact_mod_cast dvd_pow_self 5 (by omega) : (5 : ℤ) ∣ _)).trans (by rw [Int.modEq_iff_dvd]; exact ⟨-u, by ring⟩)
      have hn5 : (2 * oddChildModP 5 1 (1 + (m' + 1)) u) % 5 = 1 := by exact_mod_cast hz5
      omega
    let S : ℕ → ℝ := fun r₀ => ∑ r ∈ (coprimeModP 5 (1 + (m' + 1))).filter (fun r => r % 5 = r₀), normalizedSyracuseDensity 5 1 α (m' + 1) r
    have hcard : ((coprimeModP 5 (1 + m')).card : ℝ) = (4 / 5 : ℝ) * ((5 ^ (m' + 1) : ℕ) : ℝ) := by
      rw [card_coprimeModP_eq_totient (by decide) (by omega), Nat.totient_prime_pow (by decide : Nat.Prime 5) (by omega)]; simp only [Nat.add_sub_cancel_left]; push_cast; ring
    have hS_step : ∀ r₀ ∈ ({1, 2, 3, 4} : Finset ℕ), S r₀ = (if r₀ = 3 then 4 * (1 - z) * ((5 ^ (m' + 1) : ℕ) : ℝ) else 0) + z * S ((2 * r₀) % 5) := fun r₀ hr₀ => by
      have hm := mul2PowP_sum_mod_pow5 (1 + (m' + 1)) 1 (by decide) (by omega) r₀ ((2 * r₀) % 5) α
        (by simp only [Finset.mem_insert, Finset.mem_singleton] at hr₀; rcases hr₀ with rfl | rfl | rfl | rfl <;> decide)
        (by simp only [Finset.mem_insert, Finset.mem_singleton] at hr₀; rcases hr₀ with rfl | rfl | rfl | rfl <;> decide)
      simp only [Nat.add_sub_cancel_left, pow_one, Nat.mod_mod] at hm
      have hflt_r : (coprimeModP 5 (1 + (m' + 1))).filter (fun r => r % 5 = r₀) = (coprimeModP 5 (1 + (m' + 1))).filter (fun r => r % 5 = r₀ % 5) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr₀; rcases hr₀ with rfl | rfl | rfl | rfl <;> rfl
      dsimp only [S]; rw [Finset.sum_congr rfl fun r hr => p5_normalized_two_map_eq hα (Finset.mem_filter.mp hr).1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hswap m' (fun r => r % 5 = r₀), hflt_r, hm]
      by_cases h3 : r₀ = 3
      · subst h3; rw [show (coprimeModP 5 (1 + m')).filter (fun u => oddChildModP 5 1 (1 + (m' + 1)) u % 5 = 3) = coprimeModP 5 (1 + m') by ext u; simp [hc5 u],
          normalizedSyracuseDensity_avg_eq_one (by decide) (by decide) (by decide) hα, hcard]; simp; ring
      · rw [show (coprimeModP 5 (1 + m')).filter (fun u => oddChildModP 5 1 (1 + (m' + 1)) u % 5 = r₀) = ∅ by ext u; simp [hc5 u, Ne.symm h3], Finset.sum_empty, mul_zero, ite_eq_right h3]
    have e3 : S 3 = 4 * (1 - z) * ((5 ^ (m' + 1) : ℕ) : ℝ) + z * S 1 := by simpa using hS_step 3 (by decide)
    have e1 : S 1 = z * S 2 := by simpa using hS_step 1 (by decide)
    have e2 : S 2 = z * S 4 := by simpa using hS_step 2 (by decide)
    have e4 : S 4 = z * S 3 := by simpa using hS_step 4 (by decide)
    have hfac : (1 - z) * ((1 + z + z ^ 2 + z ^ 3) * S 3 - 4 * ((5 ^ (m' + 1) : ℕ) : ℝ)) = 0 := by linear_combination e3 + z * e1 + z ^ 2 * e2 + z ^ 3 * e4
    have hS3 : S 3 = ((5 ^ (m' + 1) : ℕ) : ℝ) * (4 / (1 + z + z ^ 2 + z ^ 3)) := by
      have : (1 + z + z ^ 2 + z ^ 3) * S 3 = 4 * ((5 ^ (m' + 1) : ℕ) : ℝ) := by linarith [(mul_eq_zero.mp hfac).resolve_left (by linarith)]
      have hden_ne : 1 + z + z ^ 2 + z ^ 3 ≠ 0 := by positivity
      calc S 3 = ((1 + z + z ^ 2 + z ^ 3) * S 3) / (1 + z + z ^ 2 + z ^ 3) := by field_simp [hden_ne]
        _ = ((5 ^ (m' + 1) : ℕ) : ℝ) * (4 / (1 + z + z ^ 2 + z ^ 3)) := by rw [this]; ring
    change S 3 = _ ∧ S 4 = _ ∧ S 2 = _ ∧ S 1 = _
    exact ⟨hS3, by rw [e4, hS3], by rw [e2, e4, hS3]; ring, by rw [e1, e2, e4, hS3]; ring⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hc25 : ∀ u, (2 * (oddChildModP 5 1 (1 + (k' + 2)) u % 25)) % 25 = (5 * (u % 5) + 1) % 25 := fun u => by
    have hnat : (2 * oddChildModP 5 1 (1 + (k' + 2)) u) % 25 = (5 * u + 1) % 25 := by exact_mod_cast (two_mul_oddChild5_modEq (1 + (k' + 2)) u).of_dvd (by exact_mod_cast (by simpa using Nat.pow_dvd_pow 5 (by omega : 2 ≤ 1 + (k' + 2)) : 25 ∣ 5 ^ (1 + (k' + 2))) : (25 : ℤ) ∣ _)
    omega
  set S3 : ℝ := ((5 ^ (k' + 1) : ℕ) : ℝ) * (4 / (1 + z + z ^ 2 + z ^ 3))
  have ⟨hA3, hA4, hA2, hA1⟩ := havg_mod5 (k' + 1) (by omega)
  let F25 : ℕ → ℝ := fun r₀ => ∑ r ∈ (coprimeModP 5 (1 + (k' + 2))).filter (fun r => r % 25 = r₀), normalizedSyracuseDensity 5 1 α (k' + 2) r
  have hF_step : ∀ r₀ ∈ coprimeModP 5 2, F25 r₀ = 5 * (1 - z) *
      (if r₀ = 8 then S3 else if r₀ = 3 then z ^ 3 * S3 else if r₀ = 23 then z * S3 else if r₀ = 18 then z ^ 2 * S3 else 0) + z * F25 ((2 * r₀) % 25) := fun r₀ hr₀ => by
    have hm := mul2PowP_sum_mod_pow5 (1 + (k' + 2)) 2 (by decide) (by omega) r₀ ((2 * r₀) % 25) α (by simp [show (5 ^ 2 : ℕ) = 25 by decide]) (coprimeModP_mem_iff.mp hr₀).2
    have hr0_lt : r₀ < 25 := by simpa [show (5 ^ 2 : ℕ) = 25 by decide] using (coprimeModP_mem_iff.mp hr₀).1
    have hsum_eq : ∑ r ∈ (coprimeModP 5 (1 + (k' + 2))).filter (fun r => r % 25 = r₀), normalizedSyracuseDensity 5 1 α (k' + 2) (mul2PowP 5 (1 + (k' + 2)) 1 r) = F25 ((2 * r₀) % 25) := by
      simp only [Nat.add_sub_cancel_left] at hm; dsimp only [F25]
      rw [show (coprimeModP 5 (1 + (k' + 2))).filter (fun r => r % 25 = r₀) = (coprimeModP 5 (1 + (k' + 2))).filter (fun r => r % 5 ^ 2 = r₀ % 5 ^ 2) by rw [show (5 ^ 2 : ℕ) = 25 by decide, Nat.mod_eq_of_lt hr0_lt],
        hm, show (coprimeModP 5 (1 + (k' + 2))).filter (fun r => r % 5 ^ 2 = (2 * r₀) % 25 % 5 ^ 2) = (coprimeModP 5 (1 + (k' + 2))).filter (fun r => r % 25 = (2 * r₀) % 25) by rw [show (5 ^ 2 : ℕ) = 25 by decide, Nat.mod_mod]]
    have hdual_eq : ∑ u ∈ (coprimeModP 5 (1 + (k' + 1))).filter (fun u => oddChildModP 5 1 (1 + (k' + 2)) u % 25 = r₀), normalizedSyracuseDensity 5 1 α (k' + 1) u =
        if r₀ = 8 then S3 else if r₀ = 3 then z ^ 3 * S3 else if r₀ = 23 then z * S3 else if r₀ = 18 then z ^ 2 * S3 else 0 := by
      rw [show (coprimeModP 5 (1 + (k' + 1))).filter (fun u => oddChildModP 5 1 (1 + (k' + 2)) u % 25 = r₀) = (coprimeModP 5 (1 + (k' + 1))).filter (fun u => (5 * (u % 5) + 1) % 25 = (2 * r₀) % 25) by
        ext u; simp only [Finset.mem_filter, and_congr_right_iff]; intro _; rw [← hc25 u]; have := Nat.mod_lt (oddChildModP 5 1 (1 + (k' + 2)) u) (by decide : 0 < 25); constructor <;> intro h <;> omega]
      by_cases h8 : r₀ = 8 <;> [ (subst h8; rw [mod25_hit_filter_eq _ 8 3 (by decide)]; simp [hA3, S3]);
        by_cases h3 : r₀ = 3 <;> [ (subst h3; rw [mod25_hit_filter_eq _ 3 1 (by decide)]; simp [hA1, S3]);
          by_cases h23 : r₀ = 23 <;> [ (subst h23; rw [mod25_hit_filter_eq _ 23 4 (by decide)]; simp [hA4, S3]);
            by_cases h18 : r₀ = 18 <;> [ (subst h18; rw [mod25_hit_filter_eq _ 18 2 (by decide)]; simp [hA2, S3]);
              (rw [show (coprimeModP 5 (1 + (k' + 1))).filter (fun u => (5 * (u % 5) + 1) % 25 = (2 * r₀) % 25) = ∅ by
                ext u; simp only [Finset.mem_filter, coprimeModP_mem_iff, Finset.notMem_empty, iff_false, not_and]; intro ⟨_, _⟩; have := Nat.mod_lt u (by decide : 0 < 5); interval_cases (u % 5) <;> omega, Finset.sum_empty]; simp [h8, h3, h23, h18])]]]]
    calc F25 r₀ = 5 * (1 - z) * ∑ r ∈ (coprimeModP 5 (1 + (k' + 2))).filter (fun r => r % 25 = r₀), dualCP 5 1 (1 + (k' + 2)) (normalizedSyracuseDensity 5 1 α (k' + 1)) r +
            z * ∑ r ∈ (coprimeModP 5 (1 + (k' + 2))).filter (fun r => r % 25 = r₀), normalizedSyracuseDensity 5 1 α (k' + 2) (mul2PowP 5 (1 + (k' + 2)) 1 r) := by
          dsimp only [F25]; rw [Finset.sum_congr rfl fun r hr => p5_normalized_two_map_eq hα (Finset.mem_filter.mp hr).1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [hsum_eq, hswap (k' + 1) (fun r => r % 25 = r₀), hdual_eq]
  let aF : ℕ → ℝ := fun j => 5 * (1 - z) * (if (pow2Mod25 j * 8) % 25 = 8 then S3 else if (pow2Mod25 j * 8) % 25 = 3 then z ^ 3 * S3 else if (pow2Mod25 j * 8) % 25 = 23 then z * S3 else if (pow2Mod25 j * 8) % 25 = 18 then z ^ 2 * S3 else 0)
  have htel := telescope_cycle5 z 20 (fun j => F25 ((pow2Mod25 j * 8) % 25)) aF (fun j _ => by
    have hmem : (pow2Mod25 j * 8) % 25 ∈ coprimeModP 5 2 := coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (by decide), by
      have hm5 : ((pow2Mod25 j * 8) % 25) % 5 = (2 ^ (j + 3)) % 5 := by
        rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25), pow2Mod25_eq, Nat.mul_mod,
          Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25), ← Nat.mul_mod, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
      intro hd; have h5p : 5 ∣ 2 ^ (j + 3) := by omega
      exact (by decide : ¬ (5 ∣ 2)) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5p)⟩
    have hnext : (2 * ((pow2Mod25 j * 8) % 25)) % 25 = (pow2Mod25 (j + 1) * 8) % 25 := by simp only [pow2Mod25]; omega
    simpa only [aF, hnext] using hF_step ((pow2Mod25 j * 8) % 25) hmem) (by congr 1)
  have hsum20 : ∑ j ∈ Finset.range 20, z ^ j * aF j = 5 * (1 - z) * (1 + z ^ 7 + z ^ 9 + z ^ 14) * S3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, aF, pow2Mod25]; norm_num; ring
  have hF8 : F25 8 = ((5 ^ (k' + 1) : ℕ) : ℝ) * syracuseMod25LowerBound5 α := by
    have h1z4 : 1 + z + z ^ 2 + z ^ 3 ≠ 0 := by positivity
    have h1z20 : 1 - z ^ 20 ≠ 0 := by linarith [pow_lt_one₀ hz0.le hz1 (by decide : 20 ≠ 0)]
    have heq : (1 - z ^ 20) * F25 8 = 5 * (1 - z) * (1 + z ^ 7 + z ^ 9 + z ^ 14) * S3 := by rw [← hsum20]; simpa [pow2Mod25] using htel
    unfold syracuseMod25LowerBound5; dsimp only [S3] at heq ⊢
    rw [show ((5 ^ (k' + 1) : ℕ) : ℝ) * (20 * (1 - z) * (1 + z ^ 7 + z ^ 9 + z ^ 14) / ((1 + z + z ^ 2 + z ^ 3) * (1 - z ^ 20))) =
      (((5 ^ (k' + 1) : ℕ) : ℝ) * (20 * (1 - z) * (1 + z ^ 7 + z ^ 9 + z ^ 14))) / ((1 + z + z ^ 2 + z ^ 3) * (1 - z ^ 20)) by ring]
    refine eq_div_of_mul_eq (mul_ne_zero h1z4 h1z20) ?_
    have hm := congrArg ((1 + z + z ^ 2 + z ^ 3) * ·) heq; field_simp [h1z4] at hm; linarith
  have hcard8 : ((coprimeModP 5 (1 + (k' + 2))).filter (fun r => r % 25 = 8)).card = 5 ^ (k' + 1) := by
    have hpow : 5 ^ (1 + (k' + 2)) = 25 * 5 ^ (k' + 1) := by rw [show 1 + (k' + 2) = 2 + (k' + 1) by omega, pow_add]; norm_num
    rw [show (coprimeModP 5 (1 + (k' + 2))).filter (fun r => r % 25 = 8) = (Finset.range (5 ^ (k' + 1))).image (fun t => 8 + 25 * t) by
      ext r; simp only [Finset.mem_filter, coprimeModP_mem_iff, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨⟨hl, _⟩, h25⟩ => ⟨r / 25, by rw [hpow] at hl; omega, by omega⟩, fun ⟨t, ht, hr⟩ => by subst hr; exact ⟨⟨by rw [hpow]; omega, by omega⟩, by omega⟩⟩,
      Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  rw [maxSyracuseDensity5_eq_sup']; refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < ((5 ^ (k' + 1) : ℕ) : ℝ)); rw [← hF8]
  calc F25 8 ≤ ∑ _r ∈ (coprimeModP 5 (1 + (k' + 2))).filter (fun r => r % 25 = 8), _ := Finset.sum_le_sum fun _ hr => Finset.le_sup' _ (Finset.mem_filter.mp hr).1
    _ = _ := by rw [Finset.sum_const, hcard8, nsmul_eq_mul]

/-! ## Section 6: Universal All-`k` Fibre-Oscillation Limit Theorem -/

private lemma four_over_phi4_lt_s2b5_alg (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    4 / (1 + z + z ^ 2 + z ^ 3) < 5 * (1 - z) * (1 + z ^ 4 + z ^ 8 + z ^ 12) / (1 - z ^ 20) := by
  have h1z20 : 0 < 1 - z ^ 20 := by linarith [pow_lt_one₀ hz0.le hz1 (by decide : 20 ≠ 0)]
  rw [div_lt_div_iff₀ (by positivity : 0 < 1 + z + z ^ 2 + z ^ 3) h1z20]
  have hfac : 5 * (1 - z) * (1 + z ^ 4 + z ^ 8 + z ^ 12) * (1 + z + z ^ 2 + z ^ 3) - 4 * (1 - z ^ 20) = (1 - z ^ 4) ^ 2 * (1 + 2 * z ^ 4 + 3 * z ^ 8 + 4 * z ^ 12) := by ring
  linarith [hfac, mul_pos (sq_pos_of_pos (by linarith [pow_lt_one₀ hz0.le hz1 (by decide : 4 ≠ 0)] : 0 < 1 - z ^ 4)) (by positivity : 0 < 1 + 2 * z ^ 4 + 3 * z ^ 8 + 4 * z ^ 12)]
private lemma four_over_phi4_lt_mod25_alg (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    4 / (1 + z + z ^ 2 + z ^ 3) < 20 * (1 - z) * (1 + z ^ 7 + z ^ 9 + z ^ 14) / ((1 + z + z ^ 2 + z ^ 3) * (1 - z ^ 20)) := by
  have hden : 0 < 1 + z + z ^ 2 + z ^ 3 := by positivity
  have h1z20 : 0 < 1 - z ^ 20 := by linarith [pow_lt_one₀ hz0.le hz1 (by decide : 20 ≠ 0)]
  rw [div_lt_div_iff₀ hden (mul_pos hden h1z20)]
  have hfac : 5 * (1 - z) * (1 + z ^ 7 + z ^ 9 + z ^ 14) - (1 - z ^ 20) =
      (1 - z) ^ 2 * (4 - z ^ 5 - 2 * z ^ 6 + 3 * z + 2 * z ^ 2 + z ^ 3 + 2 * z ^ 7 + z ^ 8 +
        5 * z ^ 9 + 4 * z ^ 10 + 3 * z ^ 11 + 2 * z ^ 12 + z ^ 13 + 5 * z ^ 14 + 4 * z ^ 15 + 3 * z ^ 16 + 2 * z ^ 17 + z ^ 18) := by ring
  have h4 : 1 ≤ 4 - z ^ 5 - 2 * z ^ 6 := by linarith [pow_le_one₀ hz0.le hz1.le (n := 5), pow_le_one₀ hz0.le hz1.le (n := 6)]
  have hpos : 0 < 5 * (1 - z) * (1 + z ^ 7 + z ^ 9 + z ^ 14) - (1 - z ^ 20) := by rw [hfac]; exact mul_pos (sq_pos_of_pos (by linarith : 0 < 1 - z)) (by positivity)
  nlinarith

/-- Universal all-`k` five-element fibre-oscillation limit theorem strictly exceeding
`4 / (1 + z + z^2 + z^3) > 1` for all `k ≥ 1` and `α > 0`. -/
theorem universal_all_k_oscillation_limit_gt_one5 (k : ℕ) (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) :
    (∀ M : ℕ, 2 ≤ M → syracuseFibreOscTheta5 k M α ≤ maxSyracuseDensity5 k α) ∧
    Tendsto (fun M : ℕ => syracuseFibreOscTheta5 k M α) atTop (nhds (maxSyracuseDensity5 k α)) ∧
    (k = 1 → maxSyracuseDensity5 1 α = syracuseMaxRowSumS2b5 α ∧ 4 / (1 + (2 : ℝ) ^ (-α) + ((2 : ℝ) ^ (-α)) ^ 2 + ((2 : ℝ) ^ (-α)) ^ 3) < syracuseMaxRowSumS2b5 α) ∧
    (2 ≤ k → syracuseMod25LowerBound5 α ≤ maxSyracuseDensity5 k α ∧ 4 / (1 + (2 : ℝ) ^ (-α) + ((2 : ℝ) ^ (-α)) ^ 2 + ((2 : ℝ) ^ (-α)) ^ 3) < syracuseMod25LowerBound5 α) ∧
    1 < 4 / (1 + (2 : ℝ) ^ (-α) + ((2 : ℝ) ^ (-α)) ^ 2 + ((2 : ℝ) ^ (-α)) ^ 3) := by
  set z := (2 : ℝ) ^ (-α); have ⟨hz0, hz1⟩ := two_rpow_neg_mem_Ioo5 hα
  have hle_max : ∀ M : ℕ, 2 ≤ M → syracuseFibreOscTheta5 k M α ≤ maxSyracuseDensity5 k α := fun M hM => by
    rw [syracuseFibreOscTheta5_eq_sup' (by omega : 1 ≤ M + k), maxSyracuseDensity5_eq_sup']
    refine Finset.sup'_le _ _ fun r hr => ?_
    have hmod_r : r % 5 ^ (1 + k) ∈ coprimeModP 5 (1 + k) := coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (by positivity), by rw [mod_five_pow_mod_five (by omega)]; exact (coprimeModP_mem_iff.mp hr).2⟩
    refine le_trans ?_ (Finset.le_sup' _ hmod_r); rw [← syracuseStepKernel5_sum_eq_hk hα hM hr, coprimeModP_five_fibre_decomp M hM]
    refine Finset.sum_le_sum fun w₀ _ => ?_
    have hnn : ∀ c ∈ Finset.range 5, 0 ≤ syracuseStepKernel5 k M α r (w₀ + c * 5 ^ (M - 1)) := fun _ _ => syracuseStepKernel5_nonneg hα r _ hr
    exact le_trans (sub_le_self _ (Finset.le_inf' _ _ hnn)) (Finset.sup'_le _ _ fun c hc => Finset.single_le_sum hnn hc)
  have htend : Tendsto (fun M : ℕ => syracuseFibreOscTheta5 k M α) atTop (nhds (maxSyracuseDensity5 k α)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    rcases Finset.exists_mem_eq_sup' (coprimeModP_nonempty (p := 5) (by decide) (by omega : 1 ≤ 1 + k)) (normalizedSyracuseDensity 5 1 α k) with ⟨u, hu_mem, hu_eq⟩
    have hmax_eq : maxSyracuseDensity5 k α = normalizedSyracuseDensity 5 1 α k u := by rw [maxSyracuseDensity5_eq_sup', hu_eq]
    have hlim_z : Tendsto (fun J : ℕ => 2 * (k : ℝ) * (5 : ℝ) ^ k * z ^ (J + 1)) atTop (nhds 0) := by
      simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hz0.le hz1).comp (tendsto_add_atTop_nat 1)).const_mul (2 * (k : ℝ) * (5 : ℝ) ^ k)
    rcases Metric.tendsto_atTop.mp hlim_z ε hε with ⟨J, hJ⟩
    have hJ_lt : 2 * (k : ℝ) * (5 : ℝ) ^ k * z ^ (J + 1) < ε := by have := hJ J le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    refine ⟨max 2 (J + 2 + k * J + u), fun M hM => ?_⟩
    have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hM; have hMbig : J + 2 + k * J + u ≤ M := le_trans (le_max_right _ _) hM
    have hJD : J < Nat.totient (5 ^ (M + 1)) := by rw [Nat.totient_prime_pow (by decide : Nat.Prime 5) (by omega : 0 < M + 1), Nat.add_sub_cancel]; have h5M : M < 5 ^ M := Nat.lt_pow_self (a := 5) (by decide : 1 < 5); omega
    have hu_lt : 2 ^ (k * J) * u < 5 ^ (M - 1) := calc 2 ^ (k * J) * u < 2 ^ (k * J) * 5 ^ u := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_self (a := 5) (by decide : 1 < 5)) (by positivity)
      _ ≤ 5 ^ (k * J) * 5 ^ u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 5) _)
      _ = 5 ^ (k * J + u) := (pow_add 5 (k * J) u).symm
      _ ≤ 5 ^ (M - 1) := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega)
    have hu_in : u ∈ coprimeModP 5 (M + k) := coprimeModP_mem_iff.mpr ⟨lt_of_lt_of_le (coprimeModP_mem_iff.mp hu_mem).1 (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega)), (coprimeModP_mem_iff.mp hu_mem).2⟩
    let gTail : ℕ → ℝ := fun w => if 5 ^ (M - 1) ≤ w then 1 else 0
    have htail_val : klLiftIter 5 1 α M gTail k u / (kirchhoffLamP 5 α) ^ k ≤ (k : ℝ) * (5 : ℝ) ^ k * z ^ (J + 1) := by
      have hs0 := shortIter5_support_zero (J := J) (M := M) (k := k) (r := u) (α := α) (by omega) hu_lt
      have hsub := iter_sub_shortIter5_le (J := J) (M := M) (k := k) (α := α) (by omega) hα hJD (g := gTail) (fun _ _ => by dsimp only [gTail]; split_ifs <;> norm_num) u hu_in
      rw [show (fun u => if 5 ^ (M - 1) ≤ u then (1 : ℝ) else 0) = gTail from rfl] at hs0; rw [hs0, sub_zero] at hsub; exact hsub
    have hsum_hi : ∑ w₀ ∈ coprimeModP 5 (M - 1), ∑ c ∈ Finset.Ico 1 5, syracuseStepKernel5 k M α u (w₀ + c * 5 ^ (M - 1)) ≤ klLiftIter 5 1 α M gTail k u / (kirchhoffLamP 5 α) ^ k := by
      have hstep_eq : ∀ w ∈ coprimeModP 5 M, (if 5 ^ (M - 1) ≤ w then klLiftIter 5 1 α M (fun v => if v = w then (1 : ℝ) else 0) k u else 0) = klLiftIter 5 1 α M (fun v => if 5 ^ (M - 1) ≤ w ∧ v = w then (1 : ℝ) else 0) k u := fun w _ => by
        by_cases hw : 5 ^ (M - 1) ≤ w
        · simp [hw]
        · rw [ite_eq_right hw, klLiftIter_congr_on5 (g := fun _ => (0 : ℝ) * 1) (fun _ _ => by simp [hw]) k u hu_in, klLiftIter_const_mul, zero_mul]
      have hlin : ∑ w ∈ coprimeModP 5 M, (if 5 ^ (M - 1) ≤ w then syracuseStepKernel5 k M α u w else 0) = klLiftIter 5 1 α M gTail k u / (kirchhoffLamP 5 α) ^ k := by
        unfold syracuseStepKernel5
        have hdiv_ite : ∀ w ∈ coprimeModP 5 M, (if 5 ^ (M - 1) ≤ w then klLiftIter 5 1 α M (fun v => if v = w then (1 : ℝ) else 0) k u / (kirchhoffLamP 5 α) ^ k else 0) = (if 5 ^ (M - 1) ≤ w then klLiftIter 5 1 α M (fun v => if v = w then (1 : ℝ) else 0) k u else 0) / (kirchhoffLamP 5 α) ^ k := fun w _ => by by_cases h : 5 ^ (M - 1) ≤ w <;> simp [h]
        rw [Finset.sum_congr rfl hdiv_ite, ← Finset.sum_div, Finset.sum_congr rfl hstep_eq, ← klLiftIter_linear_sum5,
          klLiftIter_congr_on5 (g := gTail) (fun v hv => by
            rw [Finset.sum_congr rfl fun w _ => show (if 5 ^ (M - 1) ≤ w ∧ v = w then (1 : ℝ) else 0) = if w = v then gTail v else 0 by
              dsimp only [gTail]; by_cases hw : w = v
              · subst hw; by_cases hge : 5 ^ (M - 1) ≤ w <;> simp [hge]
              · simp [hw, Ne.symm hw], Finset.sum_ite_eq', ite_eq_left hv]) k u hu_in]
      rw [← hlin, coprimeModP_five_fibre_decomp M hM2]; refine Finset.sum_le_sum fun w₀ _ => ?_
      rw [show Finset.range 5 = insert 0 (Finset.Ico 1 5) by decide, Finset.sum_insert (by decide : 0 ∉ Finset.Ico 1 5), Finset.sum_congr rfl fun c hc => ite_eq_left (le_trans (Nat.le_mul_of_pos_left _ (Finset.mem_Ico.mp hc).1) (Nat.le_add_left _ _))]
      have h0nn : 0 ≤ (if 5 ^ (M - 1) ≤ w₀ + 0 * 5 ^ (M - 1) then syracuseStepKernel5 k M α u (w₀ + 0 * 5 ^ (M - 1)) else 0) := by
        by_cases h0 : 5 ^ (M - 1) ≤ w₀ + 0 * 5 ^ (M - 1) <;> [exact (ite_eq_left h0).symm ▸ syracuseStepKernel5_nonneg hα u _ hu_in; exact (ite_eq_right h0).symm ▸ le_rfl]
      linarith only [h0nn]
    have hlow : normalizedSyracuseDensity 5 1 α k u - 2 * ((k : ℝ) * (5 : ℝ) ^ k * z ^ (J + 1)) ≤ syracuseFibreOscTheta5 k M α := by
      rw [syracuseFibreOscTheta5_eq_sup' (by omega : 1 ≤ M + k)]
      have htot := syracuseStepKernel5_sum_eq_hk hα hM2 hu_in; rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu_mem).1, coprimeModP_five_fibre_decomp M hM2] at htot
      have h1 : ∑ w₀ ∈ coprimeModP 5 (M - 1), (syracuseStepKernel5 k M α u (w₀ + 0 * 5 ^ (M - 1)) - syracuseStepKernel5 k M α u (w₀ + 1 * 5 ^ (M - 1))) ≤ fibreOscAt5 k M α u :=
        Finset.sum_le_sum fun w₀ _ => sub_le_sub (Finset.le_sup' (f := fun c => syracuseStepKernel5 k M α u (w₀ + c * 5 ^ (M - 1))) (by decide : 0 ∈ Finset.range 5)) (Finset.inf'_le (f := fun c => syracuseStepKernel5 k M α u (w₀ + c * 5 ^ (M - 1))) (by decide : 1 ∈ Finset.range 5))
      have h2 : normalizedSyracuseDensity 5 1 α k u - 2 * ∑ w₀ ∈ coprimeModP 5 (M - 1), ∑ c ∈ Finset.Ico 1 5, syracuseStepKernel5 k M α u (w₀ + c * 5 ^ (M - 1)) ≤
          ∑ w₀ ∈ coprimeModP 5 (M - 1), (syracuseStepKernel5 k M α u (w₀ + 0 * 5 ^ (M - 1)) - syracuseStepKernel5 k M α u (w₀ + 1 * 5 ^ (M - 1))) := by
        rw [← htot, Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun w₀ _ => ?_
        rw [show Finset.range 5 = insert 0 (Finset.Ico 1 5) by decide, Finset.sum_insert (by decide : 0 ∉ Finset.Ico 1 5)]
        have h1_le := Finset.single_le_sum (f := fun c => syracuseStepKernel5 k M α u (w₀ + c * 5 ^ (M - 1))) (fun _ _ => syracuseStepKernel5_nonneg hα u _ hu_in) (by decide : 1 ∈ Finset.Ico 1 5); linarith only [h1_le]
      linarith only [Finset.le_sup' (f := fibreOscAt5 k M α) hu_in, h1, h2, hsum_hi, htail_val]
    rw [Real.dist_eq, hmax_eq, abs_lt]; exact ⟨by linarith only [hlow, hJ_lt, hmax_eq], by linarith only [hle_max M hM2, hε, hmax_eq]⟩
  have hk1 : k = 1 → maxSyracuseDensity5 1 α = syracuseMaxRowSumS2b5 α ∧ 4 / (1 + z + z ^ 2 + z ^ 3) < syracuseMaxRowSumS2b5 α := fun _ =>
    ⟨by have ⟨h1_8, h1_le⟩ := h1_exact_values5 hα; rw [maxSyracuseDensity5_eq_sup']
        exact le_antisymm (Finset.sup'_le _ _ fun u hu => h1_le u hu) (by rw [← h1_8]; exact Finset.le_sup' (f := normalizedSyracuseDensity 5 1 α 1) (coprimeModP_mem_iff.mpr ⟨by norm_num, by decide⟩)),
     four_over_phi4_lt_s2b5_alg z hz0 hz1⟩
  have hk2_part : 2 ≤ k → syracuseMod25LowerBound5 α ≤ maxSyracuseDensity5 k α ∧ 4 / (1 + z + z ^ 2 + z ^ 3) < syracuseMod25LowerBound5 α := fun hk2 =>
    ⟨mod25_lower_bound_le_max_hk5 hk2 hα, four_over_phi4_lt_mod25_alg z hz0 hz1⟩
  have hlt4 : 1 + z + z ^ 2 + z ^ 3 < 4 := by linarith [pow_lt_one₀ hz0.le hz1 (by decide : 2 ≠ 0), pow_lt_one₀ hz0.le hz1 (by decide : 3 ≠ 0)]
  exact ⟨hle_max, htend, hk1, hk2_part, (one_lt_div (by positivity)).mpr hlt4⟩

end CollatzAnalytic
/-! APAF Bioinformatics | SyracuseFiveFibreOscillationBase.lean | Approved | 2026-12-31 -/
