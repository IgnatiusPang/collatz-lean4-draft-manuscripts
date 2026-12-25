/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
import CollatzAnalytic.KrasikovNegativeMomentElevationAndBootstrapCore

/-!
# Ultrametric Tree-Doubling & Convex Domination Base (`#669` Base 1)

Pure-`Finset` unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats`; zero `MeasureTheory`; `collatz_conjecture_closed = false`) base module for `#669`:
1. **Theorem 1 (`K-R1`):** mirror `statSyracuseDensity_step_ratio_upper_one_step` and exact
   `[2/7, 11/7]` Tree-Doubling monotonicity on `p = 3, α = 1` for all `3 ∤ c` and `M : ℕ`.
2. **Theorem 2 (`K-R2`):** universal all-odd-prime ultrametric ball convex domination via
   `ConvexOn.map_sum_le`, unifying `RH_q` (uniform `RH_{3/2}` on `p = 3, α = 1`), `A_{1+1/q}`,
   `A_∞`, and `L log L`.
-/

namespace CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase
noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KrasikovNegativeMomentElevationAndBootstrapCore
open CollatzAnalytic.KirchhoffOperatorNilpotencyBase
open CollatzAnalytic.KirchhoffOperatorNilpotencyCore
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase

/-! ## 0. Shared Helpers -/

lemma mod_pow_mem_coprimeModP {p m n r : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (hr : r ∈ coprimeModP p n) : r % p ^ m ∈ coprimeModP p m :=
  coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos _), by
    rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega : m ≠ 0))]; exact (coprimeModP_mem_iff.mp hr).2⟩

private lemma mul2PowP_mod_eq_of_ball {p M k r₀ r j : ℕ} (hkM : k ≤ M + 1)
    (hmodk : r % p ^ (1 + k) = r₀ % p ^ (1 + k)) :
    mul2PowP p (1 + (M + 1)) j r % p ^ (1 + k) = mul2PowP p (1 + (M + 1)) j r₀ % p ^ (1 + k) := by
  unfold mul2PowP; have hd := Nat.pow_dvd_pow p (by omega : 1 + k ≤ 1 + (M + 1))
  rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd, Nat.mul_mod, hmodk, ← Nat.mul_mod]

private lemma mul2PowP_shell_iff_of_ball {p M k r₀ r j : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk1 : 1 ≤ k) (hkM : k ≤ M + 1)
    (hr : r ∈ coprimeModP p (1 + (M + 1))) (hr₀ : r₀ ∈ coprimeModP p (1 + (M + 1)))
    (hmodk : r % p ^ (1 + k) = r₀ % p ^ (1 + k)) :
    mul2PowP p (1 + (M + 1)) j r ∈ oddChildLevel2Shell p c (1 + M) ↔
      mul2PowP p (1 + (M + 1)) j r₀ ∈ oddChildLevel2Shell p c (1 + M) := by
  have hs := mul2PowP_mod_eq_of_ball (j := j) hkM hmodk
  have hd1 : p ∣ p ^ (1 + k) := dvd_pow_self p (by omega)
  have hd2 : p ^ 2 ∣ p ^ (1 + k) := Nat.pow_dvd_pow p (by omega)
  simp only [oddChildLevel2Shell, Finset.mem_filter]
  rw [← Nat.mod_mod_of_dvd (mul2PowP _ _ j r) hd1, ← Nat.mod_mod_of_dvd (mul2PowP _ _ j r₀) hd1,
      ← Nat.mod_mod_of_dvd (mul2PowP _ _ j r) hd2, ← Nat.mod_mod_of_dvd (mul2PowP _ _ j r₀) hd2, hs]
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨mul2PowP_mem hp hp_odd (by omega) hr₀, h1, h2⟩,
         fun ⟨_, h1, h2⟩ => ⟨mul2PowP_mem hp hp_odd (by omega) hr, h1, h2⟩⟩

/-! ## 1. Theorem 1 (`K-R1`): Exact `[2/7, 11/7]` Tree-Doubling (`p = 3, α = 1`) -/

/-- Mirror of `statSyracuseDensity_step_ratio_lower_one_step` for upper step ratios. -/
theorem statSyracuseDensity_step_ratio_upper_one_step {p B k : ℕ} {c : ℤ} {α c_hi : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hk : 1 ≤ k) (hα : 0 < α)
    (hhi : ∀ w ∈ coprimeModP p (B + k),
      statSyracuseDensity p c α (B + k - 1) w ≤ c_hi * statSyracuseDensity p c α (B - 1) (w % p ^ B)) :
    ∀ r ∈ coprimeModP p (B + 1 + k),
      statSyracuseDensity p c α (B + k) r ≤ c_hi * statSyracuseDensity p c α B (r % p ^ (B + 1)) := by
  intro r hr; have hlam_pos := kirchhoffLamP_pos hp hα
  have hr' : r ∈ coprimeModP p (B + k + 1) := by simpa [show B + 1 + k = B + k + 1 by omega] using hr
  have hmono := klCycleSum_mono (c := c) (k := B + k + 1) hp hα
    (fun w hw => hhi w (by simpa [show B + k + 1 - 1 = B + k by omega] using hw)) r
  rw [klCycleSum_const_mul, klCycleSum_lift_compat hp hp_odd hc hB (by omega : B + 1 < B + k + 1) hα
    (statSyracuseDensity p c α (B - 1)) hr'] at hmono
  have hL := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 1) (r := r % p ^ (B + 1))
  have hR := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B + k - 1) (r := r)
  rw [show B - 1 + 1 = B by omega, show 1 + (B - 1) + 1 = B + 1 by omega] at hL
  rw [show B + k - 1 + 1 = B + k by omega, show 1 + (B + k - 1) + 1 = B + k + 1 by omega] at hR
  have hL' : klCycleSum p c (B + 1) α (statSyracuseDensity p c α (B - 1)) (r % p ^ (B + 1)) =
      kirchhoffLamP p α * statSyracuseDensity p c α B (r % p ^ (B + 1)) := by
    rw [hL]; field_simp [hlam_pos.ne']
  have hR' : klCycleSum p c (B + k + 1) α (statSyracuseDensity p c α (B + k - 1)) r =
      kirchhoffLamP p α * statSyracuseDensity p c α (B + k) r := by
    rw [hR]; field_simp [hlam_pos.ne']
  rw [hL', hR'] at hmono
  have hmul : kirchhoffLamP p α * statSyracuseDensity p c α (B + k) r ≤
      kirchhoffLamP p α * (c_hi * statSyracuseDensity p c α B (r % p ^ (B + 1))) := by linarith
  exact le_of_mul_le_mul_left hmul hlam_pos

private lemma kirchhoffWeight_one_level1_eq {y : ℕ} (hy : y ∈ coprimeModP 3 1) :
    kirchhoffWeight 1 1 y = if y = 1 then (2 / 3 : ℝ) else (4 / 3 : ℝ) := by
  have h12 : y = 1 ∨ y = 2 := by simpa [show coprimeModP 3 1 = {1, 2} by decide] using hy
  rw [kirchhoffWeight_pos_one_eq_two_div_21_towerEigVec 1 le_rfl y]
  rcases h12 with rfl | rfl <;> simp [towerEigVec, towerBaseV1,
    CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase.modThreeFibreAvg] <;> norm_num

private lemma kirchhoffWeight_one_level2_eq {y : ℕ} (hy : y ∈ coprimeModP 3 2) :
    kirchhoffWeight 1 2 y = if y = 1 then 16 / 21 else if y = 2 then 32 / 21
      else if y = 4 then 22 / 21 else if y = 5 then 8 / 21 else if y = 7 then 4 / 21 else 44 / 21 := by
  have hs : y ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) := by simpa [show coprimeModP 3 2 = {1, 2, 4, 5, 7, 8} by decide] using hy
  rw [kirchhoffWeight_pos_one_eq_two_div_21_towerEigVec 2 (by decide) y, towerEigVec_succ_eq (k := 1) le_rfl y]
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, towerRHS, towerEigVec,
    towerBaseV1, CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase.modThreeFibreAvg]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma inv_mod_three_pow_exists {c : ℤ} {k r : ℕ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hr : r ∈ coprimeModP 3 k) (hk : 1 ≤ k) :
    ∃ y ∈ coprimeModP 3 k, mulModThreePow c k y = r := by
  have hcop : Nat.Coprime c.natAbs (3 ^ k) :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr fun hd => hc (Int.natCast_dvd.mpr hd)).symm.pow_right k
  have hbez := Nat.gcd_eq_gcd_ab c.natAbs (3 ^ k); rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  let cinv : ℤ := if 0 ≤ c then Nat.gcdA c.natAbs (3 ^ k) else -Nat.gcdA c.natAbs (3 ^ k)
  have hc_cinv : c * cinv ≡ 1 [ZMOD (3 : ℤ) ^ k] := Int.modEq_iff_dvd.mpr ⟨Nat.gcdB c.natAbs (3 ^ k), by
    by_cases h0 : 0 ≤ c
    · simp only [cinv, ite_eq_left h0]; push_cast at hbez; rw [abs_of_nonneg h0] at hbez; linarith
    · simp only [cinv, ite_eq_right h0]; push_cast at hbez; rw [abs_of_neg (lt_of_not_ge h0)] at hbez; linarith⟩
  have hpos : (0 : ℤ) < (3 : ℤ) ^ k := pow_pos (by norm_num) _
  let y : ℕ := ((cinv * (r : ℤ)) % (3 : ℤ) ^ k).toNat
  have hyz : (y : ℤ) = (cinv * (r : ℤ)) % (3 : ℤ) ^ k := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have h1 : (c * (y : ℤ)) % (3 : ℤ) ^ k = (r : ℤ) := by
    have hm1 : c * (y : ℤ) ≡ c * (cinv * (r : ℤ)) [ZMOD (3 : ℤ) ^ k] :=
      (by rw [hyz]; exact Int.mod_modEq _ _ : (y : ℤ) ≡ _ [ZMOD _]).mul_left c
    have heq := hm1.trans (by simpa [mul_assoc, one_mul] using hc_cinv.mul_right (r : ℤ))
    change (c * (y : ℤ)) % (3 : ℤ) ^ k = (r : ℤ) % (3 : ℤ) ^ k at heq
    rwa [Int.emod_eq_of_lt (Int.natCast_nonneg r) (by exact_mod_cast (coprimeModP_mem_iff.mp hr).1)] at heq
  have hy3 : y % 3 ≠ 0 := fun h0 => (coprimeModP_mem_iff.mp hr).2 (by exact_mod_cast (show (r : ℤ) % 3 = 0 by
    rw [← h1, Int.emod_emod_of_dvd _ (dvd_pow_self 3 (by omega))]
    obtain ⟨t, ht⟩ : (3 : ℤ) ∣ (y : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero h0
    rw [ht, show c * (3 * t) = 3 * (c * t) by ring, Int.mul_emod_right]))
  exact ⟨y, coprimeModP_mem_iff.mpr ⟨by exact_mod_cast (hyz.symm ▸ Int.emod_lt_of_pos _ hpos), hy3⟩,
    by unfold mulModThreePow intModThreePow; rw [h1, Int.toNat_natCast]⟩

/-- Exact level-`0` seed bounds `2/3 ≤ h₀(u) ≤ 4/3` for all `3 ∤ c`. -/
theorem statSyracuseDensity_three_one_seed_bounds {c : ℤ} {u : ℕ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hu : u ∈ coprimeModP 3 1) :
    (2 / 3 : ℝ) ≤ statSyracuseDensity 3 c 1 0 u ∧ statSyracuseDensity 3 c 1 0 u ≤ (4 / 3 : ℝ) := by
  rw [statSyracuseDensity_three_one_eq_kirchhoffWeight hc hu]
  obtain ⟨y, hy, hmul⟩ := inv_mod_three_pow_exists hc hu le_rfl
  rw [← hmul, kirchhoffWeight_odd_c_conjugacy le_rfl (by omega) y, kirchhoffWeight_one_level1_eq hy]
  split_ifs <;> norm_num

/-- **Theorem 1 (`K-R1`):** Exact `[2/7, 11/7]` Tree-Doubling monotonicity (`p = 3, α = 1`). -/
theorem statSyracuseDensity_three_one_tree_doubling_sandwich {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) :
    ∀ M : ℕ, ∀ r ∈ coprimeModP 3 (1 + M + 1),
      (2 / 7 : ℝ) * statSyracuseDensity 3 c 1 M (r % 3 ^ (1 + M)) ≤ statSyracuseDensity 3 c 1 (M + 1) r ∧
      statSyracuseDensity 3 c 1 (M + 1) r ≤ (11 / 7 : ℝ) * statSyracuseDensity 3 c 1 M (r % 3 ^ (1 + M)) := by
  have hp : Nat.Prime 3 := by decide
  have hp_odd : (3 : ℕ) % 2 = 1 := by decide
  intro M; induction M with
  | zero =>
      intro r hr; have hr2 : r ∈ coprimeModP 3 2 := hr
      have hrm : r % 3 ∈ coprimeModP 3 1 := by simpa using mod_pow_mem_coprimeModP hp le_rfl hr2
      have heq1 : statSyracuseDensity 3 c 1 1 r = kirchhoffWeight c 2 r :=
        statSyracuseDensity_three_one_eq_kirchhoffWeight hc hr2
      have heq0 : statSyracuseDensity 3 c 1 0 (r % 3) = kirchhoffWeight c 1 (r % 3) :=
        statSyracuseDensity_three_one_eq_kirchhoffWeight hc hrm
      simp only [add_zero, pow_one, heq1, heq0]
      obtain ⟨y, hy, hmul⟩ := inv_mod_three_pow_exists hc hr2 (by decide)
      have hmul_mod : mulModThreePow c 1 (y % 3) = r % 3 := by
        have h1 : (c * (y : ℤ)) % (3 : ℤ) ^ 2 = (r : ℤ) := by
          have hm : (mulModThreePow c 2 y : ℤ) = (r : ℤ) := congrArg Nat.cast hmul
          unfold mulModThreePow intModThreePow at hm
          rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))] at hm
        have h2 : (c * ((y % 3 : ℕ) : ℤ)) % 3 = (r : ℤ) % 3 := by
          rw [← h1, Int.emod_emod_of_dvd _ (by norm_num : (3 : ℤ) ∣ (3 : ℤ) ^ 2)]
          rw [Int.natCast_emod, show ((3 : ℕ) : ℤ) = (3 : ℤ) by rfl,
              Int.mul_emod c ((y : ℤ) % 3) 3, Int.emod_emod, ← Int.mul_emod]
        unfold mulModThreePow intModThreePow
        rw [pow_one, h2, show (r : ℤ) % 3 = ((r % 3 : ℕ) : ℤ) from (Int.natCast_emod r 3).symm, Int.toNat_natCast]
      have hy1 : y % 3 ∈ coprimeModP 3 1 := by simpa using mod_pow_mem_coprimeModP hp le_rfl hy
      rw [← hmul_mod, ← hmul, kirchhoffWeight_odd_c_conjugacy (by decide : 1 ≤ 2) (by omega) y,
          kirchhoffWeight_odd_c_conjugacy le_rfl (by omega) (y % 3),
          kirchhoffWeight_one_level2_eq hy, kirchhoffWeight_one_level1_eq hy1]
      have hs : y ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) := by
        simpa [show coprimeModP 3 2 = {1, 2, 4, 5, 7, 8} by decide] using hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  | succ M ih =>
      intro r hr
      have hlo := statSyracuseDensity_step_ratio_lower_one_step (p := 3) (B := 1 + M) (k := 1)
        (c := c) (α := 1) (c_lo := 2 / 7) hp hp_odd hc (by omega) le_rfl one_pos
        (fun w hw => by
          have := (ih w (by simpa [show 1 + M + 1 = 1 + M + 1 by rfl] using hw)).1
          simpa [show 1 + M + 1 - 1 = M + 1 by omega, show 1 + M - 1 = M by omega] using this)
        r (by simpa [show 1 + M + 1 + 1 = 1 + (M + 1) + 1 by omega] using hr)
      have hhi := statSyracuseDensity_step_ratio_upper_one_step (p := 3) (B := 1 + M) (k := 1)
        (c := c) (α := 1) (c_hi := 11 / 7) hp hp_odd hc (by omega) le_rfl one_pos
        (fun w hw => by
          have := (ih w (by simpa [show 1 + M + 1 = 1 + M + 1 by rfl] using hw)).2
          simpa [show 1 + M + 1 - 1 = M + 1 by omega, show 1 + M - 1 = M by omega] using this)
        r (by simpa [show 1 + M + 1 + 1 = 1 + (M + 1) + 1 by omega] using hr)
      simp only [show 1 + M = M + 1 by omega] at hlo hhi
      have hcomm : M + 1 + 1 = 1 + (M + 1) := by omega
      rw [show r % 3 ^ (M + 1 + 1) = r % 3 ^ (1 + (M + 1)) by rw [hcomm]] at hlo hhi
      exact ⟨hlo, hhi⟩

/-! ## 2. Theorem 2 (`K-R2`): Universal All-Odd-Prime Ultrametric Ball Convex Domination -/

/-- Exact `p`-adic ultrametric ball `B_k(r₀) = {r ∈ C_{1+M} | r ≡ r₀ (mod p^{1+k})}`. -/
def padicBallModP (p M k r₀ : ℕ) : Finset ℕ :=
  (coprimeModP p (1 + M)).filter (fun r => r % p ^ (1 + k) = r₀ % p ^ (1 + k))

/-- Uniform mean over `padicBallModP p M k r₀`. -/
def ballMeanModP (p M k r₀ : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ r ∈ padicBallModP p M k r₀, f r) / ((padicBallModP p M k r₀).card : ℝ)

lemma mem_padicBallModP_iff {p M k r₀ r : ℕ} :
    r ∈ padicBallModP p M k r₀ ↔ r ∈ coprimeModP p (1 + M) ∧ r % p ^ (1 + k) = r₀ % p ^ (1 + k) := by
  simp [padicBallModP]

lemma padicBallModP_self_singleton {p k r : ℕ} (hr : r ∈ coprimeModP p (1 + k)) :
    padicBallModP p k k r = {r} := by
  ext x; simp only [mem_padicBallModP_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hm, h⟩ => by rwa [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hm).1,
      Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr).1] at h, fun h => by subst h; exact ⟨hr, rfl⟩⟩

lemma padicBallModP_card_eq {p M k r₀ : ℕ} (hp : p.Prime) (hkM : k ≤ M)
    (hr₀ : r₀ ∈ coprimeModP p (1 + M)) : (padicBallModP p M k r₀).card = p ^ (M - k) := by
  have hp_eq : p ^ (1 + M) = p ^ (1 + k) * p ^ (M - k) := by rw [← pow_add]; congr 1; omega
  have hbase_lt := Nat.mod_lt r₀ (pow_pos hp.pos (1 + k))
  have hbij := Finset.card_bij (s := Finset.range (p ^ (M - k))) (t := padicBallModP p M k r₀)
    (fun t _ => r₀ % p ^ (1 + k) + t * p ^ (1 + k))
    (fun t ht => by
      have ht_le : t + 1 ≤ p ^ (M - k) := Finset.mem_range.mp ht
      have hmk : (r₀ % p ^ (1 + k) + t * p ^ (1 + k)) % p ^ (1 + k) = r₀ % p ^ (1 + k) := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
      have hlt : r₀ % p ^ (1 + k) + t * p ^ (1 + k) < p ^ (1 + M) := calc
        r₀ % p ^ (1 + k) + t * p ^ (1 + k) < p ^ (1 + k) + t * p ^ (1 + k) := Nat.add_lt_add_right hbase_lt _
        _ = (t + 1) * p ^ (1 + k) := by ring
        _ ≤ p ^ (M - k) * p ^ (1 + k) := Nat.mul_le_mul_right _ ht_le
        _ = p ^ (1 + M) := by rw [hp_eq, mul_comm]
      refine mem_padicBallModP_iff.mpr ⟨coprimeModP_mem_iff.mpr ⟨hlt, ?_⟩, hmk⟩
      rw [← Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : 1 + k ≠ 0)), hmk,
          Nat.mod_mod_of_dvd r₀ (dvd_pow_self p (by omega : 1 + k ≠ 0))]
      exact (coprimeModP_mem_iff.mp hr₀).2)
    (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (Nat.add_left_cancel heq))
    (fun r hr => by
      rcases mem_padicBallModP_iff.mp hr with ⟨hrm, hmk⟩
      exact ⟨r / p ^ (1 + k), Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr
        (by have := (coprimeModP_mem_iff.mp hrm).1; rw [hp_eq] at this; linarith)),
        by have := Nat.mod_add_div r (p ^ (1 + k)); rw [hmk] at this; linarith⟩)
  rw [← hbij, Finset.card_range]

lemma padicBallModP_nonempty {p M k r₀ : ℕ} (hp : p.Prime) (hkM : k ≤ M)
    (hr₀ : r₀ ∈ coprimeModP p (1 + M)) : (padicBallModP p M k r₀).Nonempty := by
  rw [← Finset.card_pos, padicBallModP_card_eq hp hkM hr₀]; exact pow_pos hp.pos _

lemma padicBallModP_split_children {p M k r₀ : ℕ} (hp : p.Prime) (hk : k < M)
    (hr₀ : r₀ ∈ coprimeModP p (1 + M)) :
    let kids := (Finset.range p).image (fun j => r₀ % p ^ (1 + k) + j * p ^ (1 + k))
    (∀ w ∈ kids, w ∈ coprimeModP p (1 + M) ∧ w % p ^ (1 + k) = r₀ % p ^ (1 + k)) ∧
    Set.PairwiseDisjoint (kids : Set ℕ) (fun w => padicBallModP p M (k + 1) w) ∧
    padicBallModP p M k r₀ = kids.biUnion (fun w => padicBallModP p M (k + 1) w) := by
  intro kids
  have hlt_k1 : ∀ j, j < p → r₀ % p ^ (1 + k) + j * p ^ (1 + k) < p ^ (1 + (k + 1)) := fun j hj => calc
    r₀ % p ^ (1 + k) + j * p ^ (1 + k) < p ^ (1 + k) + j * p ^ (1 + k) :=
      Nat.add_lt_add_right (Nat.mod_lt r₀ (pow_pos hp.pos (1 + k))) _
    _ = (j + 1) * p ^ (1 + k) := by ring
    _ ≤ p * p ^ (1 + k) := Nat.mul_le_mul_right _ hj
    _ = p ^ (1 + (k + 1)) := by rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ']
  have hkids : ∀ w ∈ kids, w ∈ coprimeModP p (1 + M) ∧ w % p ^ (1 + k) = r₀ % p ^ (1 + k) := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
    have hmk : (r₀ % p ^ (1 + k) + j * p ^ (1 + k)) % p ^ (1 + k) = r₀ % p ^ (1 + k) := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
    refine ⟨coprimeModP_mem_iff.mpr ⟨(hlt_k1 j (Finset.mem_range.mp hj)).trans_le
      (Nat.pow_le_pow_right hp.pos (by omega)), ?_⟩, hmk⟩
    rw [← Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : 1 + k ≠ 0)), hmk,
        Nat.mod_mod_of_dvd r₀ (dvd_pow_self p (by omega : 1 + k ≠ 0))]
    exact (coprimeModP_mem_iff.mp hr₀).2
  have hdisj : Set.PairwiseDisjoint (kids : Set ℕ) (fun w => padicBallModP p M (k + 1) w) := by
    intro w₁ hw₁ w₂ hw₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro r h1 h2
    rcases Finset.mem_image.mp hw₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨j₂, hj₂, rfl⟩
    have heq := (mem_padicBallModP_iff.mp h1).2.symm.trans (mem_padicBallModP_iff.mp h2).2
    rw [Nat.mod_eq_of_lt (hlt_k1 j₁ (Finset.mem_range.mp hj₁)),
        Nat.mod_eq_of_lt (hlt_k1 j₂ (Finset.mem_range.mp hj₂))] at heq
    exact hne heq
  refine ⟨hkids, hdisj, ?_⟩; ext r; simp only [mem_padicBallModP_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hrm, hmk⟩; set j := (r % p ^ (1 + (k + 1))) / p ^ (1 + k)
    have hpow_sp : p ^ (1 + (k + 1)) = p ^ (1 + k) * p := by rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ]
    have hj_lt : j < p := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr
      (by
        have hlt := Nat.mod_lt r (pow_pos hp.pos (1 + (k + 1)))
        calc r % p ^ (1 + (k + 1)) < p ^ (1 + (k + 1)) := hlt
          _ = p * p ^ (1 + k) := by rw [hpow_sp, mul_comm])
    have hw_eq : r₀ % p ^ (1 + k) + j * p ^ (1 + k) = r % p ^ (1 + (k + 1)) := by
      have hd := Nat.mod_add_div (r % p ^ (1 + (k + 1))) (p ^ (1 + k))
      rw [Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : 1 + k ≤ 1 + (k + 1))), hmk] at hd
      rw [mul_comm j, hd]
    exact ⟨_, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩, hrm, by rw [hw_eq, Nat.mod_mod]⟩
  · rintro ⟨w, hw, hrm, hmk1⟩; refine ⟨hrm, ?_⟩
    have h := congrArg (· % p ^ (1 + k)) hmk1
    rwa [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : 1 + k ≤ 1 + (k + 1))),
         Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : 1 + k ≤ 1 + (k + 1))),
         (hkids w hw).2] at h

/-- Exact martingale conservation on every ultrametric ball `padicBallModP p M k r₀`. -/
theorem statSyracuseDensity_ballMean_eq {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    ∀ M k r₀ : ℕ, k ≤ M → r₀ ∈ coprimeModP p (1 + M) →
      ballMeanModP p M k r₀ (statSyracuseDensity p c α M) =
        statSyracuseDensity p c α k (r₀ % p ^ (1 + k)) := by
  intro M k r₀ hkM hr₀
  have hsum : ∀ d r₁, r₁ ∈ coprimeModP p (1 + (k + d)) →
      ∑ r ∈ padicBallModP p (k + d) k r₁, statSyracuseDensity p c α (k + d) r =
        ((p ^ d : ℕ) : ℝ) * statSyracuseDensity p c α k (r₁ % p ^ (1 + k)) := by
    intro d; induction d with
    | zero =>
        intro r₁ hr₁; simp only [add_zero, pow_zero, Nat.cast_one, one_mul] at hr₁ ⊢
        rw [padicBallModP_self_singleton hr₁, Finset.sum_singleton,
            Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr₁).1]
    | succ d ih =>
        intro r₁ hr₁
        have hpart : padicBallModP p (k + (d + 1)) k r₁ =
            (padicBallModP p (k + d) k r₁).biUnion (fun u => liftFiber p (1 + (k + d)) u) := by
          ext r; simp only [mem_padicBallModP_iff, Finset.mem_biUnion, mem_liftFiber_iff,
            show 1 + (k + (d + 1)) = (1 + (k + d)) + 1 by omega]
          exact ⟨fun ⟨hrm, hmk⟩ => ⟨r % p ^ (1 + (k + d)),
              ⟨mod_pow_mem_coprimeModP hp (by omega) hrm,
                by rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega)), hmk]⟩, hrm, rfl⟩,
            fun ⟨_, ⟨_, huk⟩, hrm, hru⟩ =>
              ⟨hrm, by rw [← Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : 1 + k ≤ 1 + (k + d))), hru, huk]⟩⟩
        have hdisj : Set.PairwiseDisjoint (padicBallModP p (k + d) k r₁ : Set ℕ)
            (fun u => liftFiber p (1 + (k + d)) u) := fun _ _ _ _ hne =>
          Finset.disjoint_left.mpr fun _ h1 h2 => hne ((mem_liftFiber_iff.mp h1).2.symm.trans (mem_liftFiber_iff.mp h2).2)
        have hfib : ∀ u ∈ padicBallModP p (k + d) k r₁,
            ∑ r ∈ liftFiber p (1 + (k + d)) u, statSyracuseDensity p c α (k + (d + 1)) r =
              (p : ℝ) * statSyracuseDensity p c α (k + d) u := fun u hu => by
          have hm := statSyracuseDensity_martingale (M := k + d) hp hp_odd hc hα (mem_padicBallModP_iff.mp hu).1
          rw [show k + (d + 1) = (k + d) + 1 by omega]
          have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
          field_simp [this] at hm ⊢; linarith
        rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_congr rfl hfib, ← Finset.mul_sum]
        have hbeq : padicBallModP p (k + d) k r₁ = padicBallModP p (k + d) k (r₁ % p ^ (1 + (k + d))) := by
          ext r; simp [mem_padicBallModP_iff, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : 1 + k ≤ 1 + (k + d)))]
        rw [hbeq, ih _ (mod_pow_mem_coprimeModP hp (by omega) hr₁),
            Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : 1 + k ≤ 1 + (k + d))), pow_succ]
        push_cast; ring
  have heqM : M = k + (M - k) := by omega
  unfold ballMeanModP; rw [padicBallModP_card_eq hp hkM hr₀]
  have hs := hsum (M - k) r₀ (by simpa [← heqM] using hr₀); simp only [← heqM] at hs
  rw [hs, mul_div_cancel_left₀ _ (by exact_mod_cast (pow_pos hp.pos (M - k)).ne')]

private lemma ball_oddChild_bij {p M k r₀ j : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk1 : 1 ≤ k) (hkM : k ≤ M) (hr₀ : r₀ ∈ coprimeModP p (1 + (M + 1)))
    (hs₀ : mul2PowP p (1 + (M + 1)) j r₀ ∈ oddChildLevel2Shell p c (1 + M)) :
    ∃ w₀ ∈ coprimeModP p (1 + M), ∀ f : ℕ → ℝ,
      ∑ r ∈ padicBallModP p (M + 1) k r₀, dualCP p c (1 + (M + 1)) f (mul2PowP p (1 + (M + 1)) j r) =
        ∑ w ∈ padicBallModP p M (k - 1) w₀, f w := by
  set B := 1 + M; have hBs : 1 + (M + 1) = B + 1 := by omega
  have himg := (oddChildModP_image_eq_level2_shell (p := p) (k := B) (c := c) hp hp_odd hc (by omega)).1
  have hs0' : mul2PowP p (B + 1) j r₀ ∈ (coprimeModP p B).image (oddChildModP p c (B + 1)) := by
    rw [himg]; simpa [hBs] using hs₀
  rcases Finset.mem_image.mp hs0' with ⟨w₀, hw₀, hchild₀⟩
  refine ⟨w₀, hw₀, fun f => ?_⟩; rw [hBs]
  have hpre : ∀ r ∈ padicBallModP p (M + 1) k r₀,
      ∃ w ∈ padicBallModP p M (k - 1) w₀, oddChildModP p c (B + 1) w = mul2PowP p (B + 1) j r := by
    intro r hr; rcases mem_padicBallModP_iff.mp hr with ⟨hrm, hmk⟩
    have hsr : mul2PowP p (B + 1) j r ∈ (coprimeModP p B).image (oddChildModP p c (B + 1)) := by
      rw [himg]; simpa [hBs] using (mul2PowP_shell_iff_of_ball hp hp_odd hk1 (by omega) hrm hr₀ hmk).mpr hs₀
    rcases Finset.mem_image.mp hsr with ⟨w, hw, hcw⟩
    have hdvd : ((p ^ (1 + k) : ℕ) : ℤ) ∣ ((p ^ (B + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow p (by omega : 1 + k ≤ B + 1)
    have hms := mul2PowP_mod_eq_of_ball (p := p) (M := M) (k := k) (r₀ := r₀) (r := r) (j := j) (by omega) hmk
    have h2eq : (2 : ℤ) * (oddChildModP p c (B + 1) w : ℤ) ≡
        (2 : ℤ) * (oddChildModP p c (B + 1) w₀ : ℤ) [ZMOD ((p ^ (1 + k) : ℕ) : ℤ)] := by
      rw [hcw, hchild₀]
      have hnat : mul2PowP p (B + 1) j r % p ^ (1 + k) = mul2PowP p (B + 1) j r₀ % p ^ (1 + k) := by
        simpa [hBs] using hms
      exact (Int.natCast_modEq_iff.mpr hnat).mul_left 2
    rcases Int.modEq_iff_dvd.mp (((two_mul_oddChildModP_modEq_bm hp hp_odd).of_dvd hdvd).symm.trans
      (h2eq.trans ((two_mul_oddChildModP_modEq_bm hp hp_odd).of_dvd hdvd))) with ⟨t, ht⟩
    have hpow : ((p ^ (1 + k) : ℕ) : ℤ) = (p : ℤ) * ((p ^ (1 + (k - 1)) : ℕ) : ℤ) := by
      exact_mod_cast (show p ^ (1 + k) = p * p ^ (1 + (k - 1)) by rw [← pow_succ']; congr 1; omega)
    have hmul_eq : (p : ℤ) * ((w₀ : ℤ) - (w : ℤ)) = (p : ℤ) * (((p ^ (1 + (k - 1)) : ℕ) : ℤ) * t) := by
      rw [hpow] at ht; linarith
    exact ⟨w, mem_padicBallModP_iff.mpr ⟨hw, by
      have hme := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr
        ⟨t, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) hmul_eq⟩)
      exact hme⟩, hcw⟩
  let φ : ℕ → ℕ := fun r => if hr : r ∈ padicBallModP p (M + 1) k r₀ then (hpre r hr).choose else 0
  have hφ_m : ∀ r ∈ padicBallModP p (M + 1) k r₀, φ r ∈ padicBallModP p M (k - 1) w₀ :=
    fun r hr => by simp only [φ, dite_eq_left hr]; exact (hpre r hr).choose_spec.1
  have hφ_e : ∀ r ∈ padicBallModP p (M + 1) k r₀, oddChildModP p c (B + 1) (φ r) = mul2PowP p (B + 1) j r :=
    fun r hr => by simp only [φ, dite_eq_left hr]; exact (hpre r hr).choose_spec.2
  have hφ_inj : Set.InjOn φ (padicBallModP p (M + 1) k r₀ : Set ℕ) := fun r₁ hr₁ r₂ hr₂ heq => by
    have hd := congrArg (div2PowP p (B + 1) j)
      ((hφ_e r₁ hr₁).symm.trans ((congrArg (oddChildModP p c (B + 1)) heq).trans (hφ_e r₂ hr₂)))
    rwa [div2PowP_mul2PowP hp hp_odd (by simpa [hBs] using (mem_padicBallModP_iff.mp hr₁).1),
         div2PowP_mul2PowP hp hp_odd (by simpa [hBs] using (mem_padicBallModP_iff.mp hr₂).1)] at hd
  have himg_eq : (padicBallModP p (M + 1) k r₀).image φ = padicBallModP p M (k - 1) w₀ :=
    Finset.eq_of_subset_of_card_le
      (fun _ hw => by rcases Finset.mem_image.mp hw with ⟨r, hr, rfl⟩; exact hφ_m r hr)
      (by rw [Finset.card_image_of_injOn hφ_inj, padicBallModP_card_eq hp (by omega) hr₀,
          padicBallModP_card_eq hp (by omega) hw₀]; exact le_of_eq (congrArg (p ^ ·) (by omega)))
  rw [← himg_eq, Finset.sum_image hφ_inj]
  exact Finset.sum_congr rfl fun r hr => by
    rw [← hφ_e r hr, dualCP_oddChildModP_eq hp hp_odd (by omega) (mem_padicBallModP_iff.mp (hφ_m r hr)).1]

/-- **Theorem 2 (`K-R2`):** Universal all-odd-prime 1-step ultrametric ball convex domination. -/
theorem statSyracuseDensity_ultrametric_convex_domination {p M k : ℕ} {c : ℤ} {α : ℝ} {Φ : ℝ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hk1 : 1 ≤ k) (hkM : k ≤ M) (hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) Φ)
    (hpos_M : ∀ r ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p c α M r)
    (hpos_k : ∀ u ∈ coprimeModP p (1 + k), 0 < statSyracuseDensity p c α k u)
    (r₀ : ℕ) (hr₀ : r₀ ∈ coprimeModP p (1 + (M + 1))) :
    ∃ wStar ∈ coprimeModP p (1 + M),
      ballMeanModP p (M + 1) k r₀ (fun r => Φ (statSyracuseDensity p c α (M + 1) r /
        statSyracuseDensity p c α k (r₀ % p ^ (1 + k)))) ≤
      ballMeanModP p M (k - 1) wStar (fun w => Φ (statSyracuseDensity p c α M w /
        statSyracuseDensity p c α (k - 1) (wStar % p ^ (1 + (k - 1))))) := by
  set D := Nat.totient (p ^ (1 + (M + 1)))
  set hM := statSyracuseDensity p c α M; set hkm := statSyracuseDensity p c α (k - 1)
  set hkr := statSyracuseDensity p c α k (r₀ % p ^ (1 + k))
  have hlam_pos := kirchhoffLamP_pos hp hα
  have h2D_pos : 0 < 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := by
    have : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos _)
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by nlinarith : -((D : ℕ) : ℝ) * α < 0)]
  let coeff : ℕ → ℝ := fun j => (kirchhoffLamP p α)⁻¹ *
    ((1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ * ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α))
  have hcp : ∀ j, 0 < coeff j := fun j => by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hlam_p : 0 < kirchhoffLamP p α := hlam_pos
    dsimp only [coeff]; positivity
  have hden_pos : 0 < hkr := hpos_k _ (mod_pow_mem_coprimeModP hp (by omega) hr₀)
  let S : Finset ℕ := (Finset.range D).filter (fun j => mul2PowP p (1 + (M + 1)) j r₀ ∈ oddChildLevel2Shell p c (1 + M))
  have hbj : ∀ j ∈ S, ∃ w₀ ∈ coprimeModP p (1 + M), ∀ f : ℕ → ℝ,
      ∑ r ∈ padicBallModP p (M + 1) k r₀, dualCP p c (1 + (M + 1)) f (mul2PowP p (1 + (M + 1)) j r) =
        ∑ w ∈ padicBallModP p M (k - 1) w₀, f w :=
    fun j hj => ball_oddChild_bij hp hp_odd hc hk1 hkM hr₀ (Finset.mem_filter.mp hj).2
  let wOf : ℕ → ℕ := fun j => if hj : j ∈ S then (hbj j hj).choose else 0
  have hwM : ∀ j ∈ S, wOf j ∈ coprimeModP p (1 + M) := fun j hj => by simp only [wOf, dite_eq_left hj]; exact (hbj j hj).choose_spec.1
  have hwE : ∀ j ∈ S, ∀ f : ℕ → ℝ, ∑ r ∈ padicBallModP p (M + 1) k r₀,
      dualCP p c (1 + (M + 1)) f (mul2PowP p (1 + (M + 1)) j r) = ∑ w ∈ padicBallModP p M (k - 1) (wOf j), f w :=
    fun j hj => by simp only [wOf, dite_eq_left hj]; exact (hbj j hj).choose_spec.2
  have hkm_pos : ∀ j ∈ S, 0 < hkm (wOf j % p ^ (1 + (k - 1))) := fun j hj => by
    have hm := statSyracuseDensity_ballMean_eq hp hp_odd hc hα M (k - 1) (wOf j) (by omega) (hwM j hj)
    change ballMeanModP p M (k - 1) (wOf j) hM = hkm (wOf j % p ^ (1 + (k - 1))) at hm
    rw [← hm]; have hne := padicBallModP_nonempty hp (by omega : k - 1 ≤ M) (hwM j hj)
    exact div_pos (Finset.sum_pos (fun w hw => hpos_M w (mem_padicBallModP_iff.mp hw).1) hne) (by exact_mod_cast hne.card_pos)
  let wt : ℕ → ℝ := fun j => coeff j * hkm (wOf j % p ^ (1 + (k - 1))) / hkr
  have hwt_nn : ∀ j ∈ S, 0 ≤ wt j := fun j hj => div_nonneg (mul_nonneg (hcp j).le (hkm_pos j hj).le) hden_pos.le
  have hcard_pos : (0 : ℝ) < ((padicBallModP p (M + 1) k r₀).card : ℝ) := by
    exact_mod_cast (padicBallModP_nonempty hp (by omega : k ≤ M + 1) hr₀).card_pos
  have hpt_eq : ∀ r ∈ padicBallModP p (M + 1) k r₀,
      statSyracuseDensity p c α (M + 1) r = ∑ j ∈ S, coeff j * dualCP p c (1 + (M + 1)) hM (mul2PowP p (1 + (M + 1)) j r) := by
    intro r hr
    have hsucc : statSyracuseDensity p c α (M + 1) r =
        klCycleSum p c (1 + (M + 1)) α hM r / kirchhoffLamP p α := by
      have h := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := M) (r := r)
      rwa [show 1 + M + 1 = 1 + (M + 1) by omega] at h
    rw [hsucc]; unfold klCycleSum
    rw [div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
    have hsub_eq : ∑ j ∈ S, coeff j * dualCP p c (1 + (M + 1)) hM (mul2PowP p (1 + (M + 1)) j r) =
        ∑ j ∈ Finset.range D, coeff j * dualCP p c (1 + (M + 1)) hM (mul2PowP p (1 + (M + 1)) j r) :=
      Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => by
        have hns := (mul2PowP_shell_iff_of_ball hp hp_odd hk1 (by omega)
          (mem_padicBallModP_iff.mp hr).1 hr₀ (mem_padicBallModP_iff.mp hr).2).not.mpr (fun hm => hnot (Finset.mem_filter.mpr ⟨hj, hm⟩))
        have hd := dualCP_eq_zero_of_not_mem_shell (c := c) (v := hM) hp hp_odd hc (B := 1 + M) (by omega) hns
        rw [show 1 + M + 1 = 1 + (M + 1) by omega] at hd; rw [hd, mul_zero]
    rw [hsub_eq]; exact Finset.sum_congr rfl fun j _ => by dsimp only [coeff]; ring
  have hwt_sum : ∑ j ∈ S, wt j = 1 := by
    have hsb : ∑ r ∈ padicBallModP p (M + 1) k r₀, statSyracuseDensity p c α (M + 1) r =
        hkr * ((padicBallModP p (M + 1) k r₀).card : ℝ) :=
      (div_eq_iff hcard_pos.ne').mp (statSyracuseDensity_ballMean_eq hp hp_odd hc hα (M + 1) k r₀ (by omega) hr₀)
    have hrew : ∑ r ∈ padicBallModP p (M + 1) k r₀, statSyracuseDensity p c α (M + 1) r =
        ∑ j ∈ S, coeff j * (hkm (wOf j % p ^ (1 + (k - 1))) * ((padicBallModP p (M + 1) k r₀).card : ℝ)) := by
      rw [Finset.sum_congr rfl hpt_eq, Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.mul_sum, hwE j hj hM]; congr 1
      have hm := statSyracuseDensity_ballMean_eq hp hp_odd hc hα M (k - 1) (wOf j) (by omega) (hwM j hj)
      unfold ballMeanModP at hm; rw [show (padicBallModP p M (k - 1) (wOf j)).card = (padicBallModP p (M + 1) k r₀).card by
        rw [padicBallModP_card_eq hp (by omega) (hwM j hj), padicBallModP_card_eq hp (by omega) hr₀]; congr 1; omega] at hm
      exact (div_eq_iff hcard_pos.ne').mp hm
    rw [show ∑ j ∈ S, wt j = (∑ j ∈ S, coeff j * (hkm (wOf j % p ^ (1 + (k - 1))) * ((padicBallModP p (M + 1) k r₀).card : ℝ))) /
          (hkr * ((padicBallModP p (M + 1) k r₀).card : ℝ)) by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by dsimp [wt]; field_simp [hcard_pos.ne', hden_pos.ne'],
        ← hrew, hsb, div_self (mul_pos hden_pos hcard_pos).ne']
  have hS_ne : S.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hwt_sum; norm_num at hwt_sum
  have hdu_val : ∀ r ∈ padicBallModP p (M + 1) k r₀, ∀ j ∈ S,
      ∃ w ∈ coprimeModP p (1 + M), oddChildModP p c (1 + (M + 1)) w = mul2PowP p (1 + (M + 1)) j r := fun r hr j hj => by
    have himg := (oddChildModP_image_eq_level2_shell (p := p) (k := 1 + M) (c := c) hp hp_odd hc (by omega)).1
    rw [show 1 + M + 1 = 1 + (M + 1) by omega] at himg
    have hs_r := (mul2PowP_shell_iff_of_ball hp hp_odd hk1 (by omega)
      (mem_padicBallModP_iff.mp hr).1 hr₀ (mem_padicBallModP_iff.mp hr).2).mpr (Finset.mem_filter.mp hj).2
    rw [← himg] at hs_r
    exact Finset.mem_image.mp hs_r
  have hpt_j : ∀ r ∈ padicBallModP p (M + 1) k r₀,
      Φ (statSyracuseDensity p c α (M + 1) r / hkr) ≤
        ∑ j ∈ S, wt j * Φ (dualCP p c (1 + (M + 1)) hM (mul2PowP p (1 + (M + 1)) j r) / hkm (wOf j % p ^ (1 + (k - 1)))) := by
    intro r hr
    have harg : statSyracuseDensity p c α (M + 1) r / hkr =
        ∑ j ∈ S, wt j * (dualCP p c (1 + (M + 1)) hM (mul2PowP p (1 + (M + 1)) j r) / hkm (wOf j % p ^ (1 + (k - 1)))) := by
      rw [hpt_eq r hr, Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj => by
        dsimp only [wt]; field_simp [(hkm_pos j hj).ne', hden_pos.ne']
        exact (mul_div_cancel_right₀ _ (hkm_pos j hj).ne').symm
    rw [harg]
    refine hconv.map_sum_le hwt_nn hwt_sum fun j hj => ?_
    obtain ⟨w, hw, hcw⟩ := hdu_val r hr j hj
    have hd : dualCP p c (1 + (M + 1)) hM (mul2PowP p (1 + (M + 1)) j r) = hM w := by
      rw [← hcw, show 1 + (M + 1) = 1 + M + 1 by omega]
      exact dualCP_oddChildModP_eq hp hp_odd (by omega) hw
    rw [hd]; exact div_pos (hpos_M w hw) (hkm_pos j hj)
  have hsum_le := div_le_div_of_nonneg_right (Finset.sum_le_sum hpt_j) hcard_pos.le
  rw [Finset.sum_comm] at hsum_le
  conv_rhs at hsum_le => rw [Finset.sum_div]
  let val : ℕ → ℝ := fun j => ballMeanModP p M (k - 1) (wOf j) (fun w => Φ (hM w / hkm (wOf j % p ^ (1 + (k - 1)))))
  have hterm : ∀ j ∈ S,
      (∑ r ∈ padicBallModP p (M + 1) k r₀, wt j * Φ (dualCP p c (1 + (M + 1)) hM (mul2PowP p (1 + (M + 1)) j r) /
        hkm (wOf j % p ^ (1 + (k - 1))))) / ((padicBallModP p (M + 1) k r₀).card : ℝ) = wt j * val j := by
    intro j hj; rw [← Finset.mul_sum, mul_div_assoc]; congr 1; dsimp [val, ballMeanModP]
    rw [show (padicBallModP p (M + 1) k r₀).card = (padicBallModP p M (k - 1) (wOf j)).card by
      rw [padicBallModP_card_eq hp (by omega) hr₀, padicBallModP_card_eq hp (by omega) (hwM j hj)]; congr 1; omega]
    congr 1; rw [← hwE j hj (fun w => Φ (hM w / hkm (wOf j % p ^ (1 + (k - 1)))))]
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨w, hw, hcw⟩ := hdu_val r hr j hj
    have hd1 : dualCP p c (1 + (M + 1)) hM (mul2PowP p (1 + (M + 1)) j r) = hM w := by
      rw [← hcw, show 1 + (M + 1) = 1 + M + 1 by omega]
      exact dualCP_oddChildModP_eq hp hp_odd (by omega) hw
    have hd2 : dualCP p c (1 + (M + 1)) (fun w => Φ (hM w / hkm (wOf j % p ^ (1 + (k - 1)))))
        (mul2PowP p (1 + (M + 1)) j r) = Φ (hM w / hkm (wOf j % p ^ (1 + (k - 1)))) := by
      rw [← hcw, show 1 + (M + 1) = 1 + M + 1 by omega]
      exact dualCP_oddChildModP_eq hp hp_odd (by omega) hw
    rw [hd1, hd2]
  have hsum_eq' : ∑ j ∈ S, (∑ r ∈ padicBallModP p (M + 1) k r₀, wt j *
        Φ (dualCP p c (1 + (M + 1)) hM (mul2PowP p (1 + (M + 1)) j r) / hkm (wOf j % p ^ (1 + (k - 1))))) /
        ((padicBallModP p (M + 1) k r₀).card : ℝ) = ∑ j ∈ S, wt j * val j :=
    Finset.sum_congr rfl hterm
  rw [hsum_eq'] at hsum_le
  obtain ⟨jS, hjS, hmax⟩ := Finset.exists_max_image S val hS_ne
  exact ⟨wOf jS, hwM jS hjS, hsum_le.trans ((Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (hmax j hj) (hwt_nn j hj)).trans_eq (by rw [← Finset.sum_mul, hwt_sum, one_mul]))⟩

/-- Unified convex-domination instances for `RH_q`, `A_{1+1/q}`, `A_∞`, and `L log L`. -/
theorem statSyracuseDensity_convex_domination_family :
    (∀ q : ℝ, 1 ≤ q → ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ => x ^ q)) ∧
    (∀ q : ℝ, 0 < q → ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ => x ^ (-q))) ∧
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ => -Real.log x) ∧
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ => x * Real.log x) := by
  refine ⟨fun _ hq => (convexOn_rpow hq).subset Set.Ioi_subset_Ici_self (convex_Ioi 0),
    fun q hq => ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩,
    strictConcaveOn_log_Ioi.concaveOn.neg,
    Real.convexOn_mul_log.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)⟩
  have hlog : -Real.log (a * x + b * y) ≤ a * (-Real.log x) + b * (-Real.log y) := by
    have := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab; simp only [smul_eq_mul] at this; linarith
  have hx_p : 0 < x := hx; have hy_p : 0 < y := hy; have hxy_p : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | hpa
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy_p
    · exact add_pos_of_pos_of_nonneg (mul_pos hpa hx_p) (mul_nonneg hb hy_p.le)
  have hc_exp := convexOn_exp.2 (Set.mem_univ ((-q) * Real.log x)) (Set.mem_univ ((-q) * Real.log y)) ha hb hab
  simp only [smul_eq_mul] at hc_exp
  have hexp : Real.exp ((-q) * Real.log (a * x + b * y)) ≤
      a * Real.exp ((-q) * Real.log x) + b * Real.exp ((-q) * Real.log y) :=
    (Real.exp_le_exp.mpr (by nlinarith : (-q) * Real.log (a * x + b * y) ≤
      a * ((-q) * Real.log x) + b * ((-q) * Real.log y))).trans hc_exp
  simp only [smul_eq_mul]
  rw [Real.rpow_def_of_pos hxy_p, Real.rpow_def_of_pos hx_p, Real.rpow_def_of_pos hy_p,
      mul_comm (Real.log (a * x + b * y)) (-q), mul_comm (Real.log x) (-q), mul_comm (Real.log y) (-q)]
  exact hexp

/-- **Corollary 2a:** Uniform ultrametric Reverse Hölder `RH_{3/2}` on `p = 3, α = 1`. -/
theorem p3_uniform_reverse_holder_three_halves :
    ∃ C_RH : ℝ, 1 ≤ C_RH ∧ ∀ {c : ℤ} {M k r₀ : ℕ},
      ¬ ((3 : ℤ) ∣ c) → k ≤ M → r₀ ∈ coprimeModP 3 (1 + M) →
      ballMeanModP 3 M k r₀ (fun r => (statSyracuseDensity 3 c 1 M r) ^ (3 / 2 : ℝ)) ≤
        C_RH * (statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k))) ^ (3 / 2 : ℝ) := by
  obtain ⟨C32, hC32, hlp⟩ := statSyracuseDensity_three_one_l2_lp_orlicz_bounds.2.1 (q := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨max 1 (2 * (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * C32), le_max_left _ _, fun {c} {M} {k} {r₀} hc hkM hr₀ => ?_⟩
  have hp : Nat.Prime 3 := by decide
  have hconv := statSyracuseDensity_convex_domination_family.1 (3 / 2) (by norm_num)
  have hiter : ∀ m k' r₁ : ℕ, k' ≤ m → r₁ ∈ coprimeModP 3 (1 + m) →
      ballMeanModP 3 m k' r₁ (fun r => (statSyracuseDensity 3 c 1 m r /
        statSyracuseDensity 3 c 1 k' (r₁ % 3 ^ (1 + k'))) ^ (3 / 2 : ℝ)) ≤
        max 1 (2 * (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * C32) := by
    intro m; induction m with
    | zero =>
        intro k' r₁ hk' hr₁
        have hk0 : k' = 0 := Nat.eq_zero_of_le_zero hk'
        subst hk0
        have hsing := padicBallModP_self_singleton hr₁
        unfold ballMeanModP
        change (∑ r ∈ padicBallModP 3 0 0 r₁, (statSyracuseDensity 3 c 1 0 r /
            statSyracuseDensity 3 c 1 0 (r₁ % 3 ^ (1 + 0))) ^ (3 / 2 : ℝ)) /
          ((padicBallModP 3 0 0 r₁).card : ℝ) ≤ max 1 (2 * (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * C32)
        rw [hsing, Finset.sum_singleton, Finset.card_singleton,
          Nat.cast_one, div_one, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr₁).1,
          div_self (statSyracuseDensity_three_one_pos hc hr₁).ne', Real.one_rpow]
        exact le_max_left _ _
    | succ m ih =>
        intro k' r₁ hk' hr₁; by_cases hk0 : k' = 0
        · subst hk0
          have hlo := (statSyracuseDensity_three_one_seed_bounds hc (mod_pow_mem_coprimeModP hp le_rfl hr₁)).1
          have hcb : ((padicBallModP 3 (m + 1) 0 r₁).card : ℝ) = ((coprimeModP 3 (1 + (m + 1))).card : ℝ) / 2 := by
            rw [padicBallModP_card_eq hp (by omega) hr₁, card_coprimeModP_eq_totient hp (by omega),
                Nat.totient_prime_pow hp (by omega : 0 < 1 + (m + 1))]
            push_cast; simp only [show 1 + (m + 1) - 1 = m + 1 by omega]; ring
          refine le_trans ?_ (le_max_right _ _); unfold ballMeanModP; rw [hcb]
          have hsum_le : ∑ r ∈ padicBallModP 3 (m + 1) 0 r₁,
                (statSyracuseDensity 3 c 1 (m + 1) r / statSyracuseDensity 3 c 1 0 (r₁ % 3 ^ 1)) ^ (3 / 2 : ℝ) ≤
              (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * ∑ r ∈ coprimeModP 3 (1 + (m + 1)),
                (statSyracuseDensity 3 c 1 (m + 1) r) ^ (3 / 2 : ℝ) := by
            rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun r hr => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r hr _ =>
                mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) _)
                  (Real.rpow_nonneg (statSyracuseDensity_three_one_pos hc hr).le _))
            have hnn := (statSyracuseDensity_three_one_pos hc (mem_padicBallModP_iff.mp hr).1).le
            simp only [pow_one]; rw [Real.div_rpow hnn (by linarith), div_eq_inv_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnn _)
            rw [← Real.inv_rpow (by linarith : 0 ≤ statSyracuseDensity 3 c 1 0 (r₁ % 3))]
            exact Real.rpow_le_rpow (inv_nonneg.mpr (by linarith))
              (by have := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 3) hlo; norm_num at this; exact this) (by norm_num)
          have hcard_pos : (0 : ℝ) < ((coprimeModP 3 (1 + (m + 1))).card : ℝ) := by
            exact_mod_cast (coprimeModP_nonempty hp (by omega)).card_pos
          have hstep1 : (∑ r ∈ padicBallModP 3 (m + 1) 0 r₁,
                (statSyracuseDensity 3 c 1 (m + 1) r / statSyracuseDensity 3 c 1 0 (r₁ % 3 ^ 1)) ^ (3 / 2 : ℝ)) /
                (((coprimeModP 3 (1 + (m + 1))).card : ℝ) / 2) ≤
              ((3 / 2 : ℝ) ^ (3 / 2 : ℝ) * ∑ r ∈ coprimeModP 3 (1 + (m + 1)),
                (statSyracuseDensity 3 c 1 (m + 1) r) ^ (3 / 2 : ℝ)) / (((coprimeModP 3 (1 + (m + 1))).card : ℝ) / 2) :=
            div_le_div_of_nonneg_right hsum_le (by linarith)
          have hstep2 : ((3 / 2 : ℝ) ^ (3 / 2 : ℝ) * ∑ r ∈ coprimeModP 3 (1 + (m + 1)),
                (statSyracuseDensity 3 c 1 (m + 1) r) ^ (3 / 2 : ℝ)) / (((coprimeModP 3 (1 + (m + 1))).card : ℝ) / 2) =
              2 * (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * ((∑ r ∈ coprimeModP 3 (1 + (m + 1)),
                (statSyracuseDensity 3 c 1 (m + 1) r) ^ (3 / 2 : ℝ)) / ((coprimeModP 3 (1 + (m + 1))).card : ℝ)) := by
            field_simp [hcard_pos.ne']
          exact hstep1.trans (hstep2.le.trans (mul_le_mul_of_nonneg_left (hlp hc) (by positivity)))
        · by_cases hkm : k' = m + 1
          · subst hkm
            have hsing := padicBallModP_self_singleton hr₁
            unfold ballMeanModP
            rw [hsing, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one,
              Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr₁).1,
              div_self (statSyracuseDensity_three_one_pos hc hr₁).ne', Real.one_rpow]
            exact le_max_left _ _
          · obtain ⟨wS, hwS, hdom⟩ := statSyracuseDensity_ultrametric_convex_domination
              (p := 3) (M := m) (k := k') (c := c) (α := 1) hp (by decide) hc one_pos (by omega) (by omega) hconv
              (fun _ hr => statSyracuseDensity_three_one_pos hc hr) (fun _ hu => statSyracuseDensity_three_one_pos hc hu) r₁ hr₁
            exact hdom.trans (ih (k' - 1) wS (by omega) hwS)
  have h1 := hiter M k r₀ hkM hr₀
  have hpk := statSyracuseDensity_three_one_pos (M := k) (r := r₀ % 3 ^ (1 + k)) hc
    (mod_pow_mem_coprimeModP hp (by omega) hr₀)
  have heq : ballMeanModP 3 M k r₀ (fun r => (statSyracuseDensity 3 c 1 M r /
        statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k))) ^ (3 / 2 : ℝ)) =
      ballMeanModP 3 M k r₀ (fun r => (statSyracuseDensity 3 c 1 M r) ^ (3 / 2 : ℝ)) /
        (statSyracuseDensity 3 c 1 k (r₀ % 3 ^ (1 + k))) ^ (3 / 2 : ℝ) := by
    unfold ballMeanModP; rw [div_right_comm]; congr 1; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun r hr =>
      Real.div_rpow (statSyracuseDensity_three_one_pos (M := M) hc (mem_padicBallModP_iff.mp hr).1).le hpk.le (3 / 2 : ℝ)
  rw [heq, div_le_iff₀ (Real.rpow_pos_of_pos hpk _)] at h1; exact h1

end

end CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase

-- APAF Bioinformatics | KrasikovUltrametricTreeDoublingAndConvexDominationBase.lean | Approved | 2026-12-25
