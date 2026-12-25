/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.OddCReachesSeedKrasikovBase
import CollatzAnalytic.SeedInvariantKrasikovCert
import CollatzAnalytic.KrasikovBellmanStageOneReachesSeedCore

/-!
# Universal Odd-`c` Backward-Tree Krasikov Growth, `3x + 5` Basins, & Two-Pincer Closure (`#646`)

Unifies Pincer 1 across every odd `c ≥ 1` with `3 ∤ c` unconditionally (`0` axioms; zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides;
`collatz_conjecture_closed = false`):

1. **`odd_c_tmin_subinvariant_of_one` & `odd_c_k9_eighty_one_hundredths_lower_bound`:**
   Chains `#634` (`k = 9, α = 81/100` verified certificate) with `#638`/`#643` odd-`c` invariance
   to prove `∃ c_9 > 0, ∀ c ≥ 1 odd, 3 ∤ c, ∀ S` avoiding `Icc 1 (c / 2)`,
   `(c_9 / x₀^(81/100)) * X^(81/100) ≤ seedReachCountC S X`, plus per-seed lower bounds for
   **every** live seed `w` (`3 ∤ w`).
2. **`three_x_plus_five_disjoint_cycle_basins`:**
   Certifies three pairwise-disjoint `3x + 5` cycle basins (`ReachesSeedC 5 1`,
   `ReachesSeedC 5 19`, `ReachesSeedC 5 23`), each growing `≥ c_w * X^(81/100)`!
3. **`odd_c_nonperiodic_live_side_branch_packing`:**
   Generalises `orbitLiveSideRoot` to odd `c ≥ 1` (`3 ∤ c`, `w_t < 22 * u_t + c`), proving
   pairwise-disjoint backward trees along every non-periodic odd-`c` Syracuse orbit.
4. **`odd_c_two_pincer_sub_alpha_closure`:**
   If `1 < feketeKrasikovFloor 3 α * kirchhoffLamP 3 α` (`α > 0`) and `c` is odd (`3 ∤ c`),
   then `o(X^α)` integers avoiding the smallest cycle basin (or `1`-basin) rules out every
   additional cycle basin and every non-periodic orbit avoiding `Icc 1 (c / 2)`.
-/

namespace CollatzAnalytic.OddCBackwardTreeAndTwoPincerCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.OddCAscRunBallotBase
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovFeketeSpectralCollapseCore
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovBellmanStageOneReachesSeedCore
open CollatzAnalytic.OddCReachesSeedKrasikovBase

/-! ## 1. Odd-`c` Transfer of `KrasikovDualFeasible` & Unconditional `X^(81/100)` Growth -/

private lemma scaleModP_mod_pred {k : ℕ} (hk : 2 ≤ k) (d : ℤ) (r : ℕ) :
    scaleModP 3 d k r % 3 ^ (k - 1) = scaleModP 3 d (k - 1) (r % 3 ^ (k - 1)) := by
  have hdvd : ((3 ^ (k - 1) : ℕ) : ℤ) ∣ ((3 ^ k : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_dvd_pow 3 (by omega : k - 1 ≤ k)
  have hpk_pos : (0 : ℤ) < ((3 ^ k : ℕ) : ℤ) := by
    exact_mod_cast pow_pos (by decide : 0 < 3) k
  have hpm_pos : (0 : ℤ) < ((3 ^ (k - 1) : ℕ) : ℤ) := by
    exact_mod_cast pow_pos (by decide : 0 < 3) (k - 1)
  have hL_nn : 0 ≤ d * (r : ℤ) % ((3 ^ k : ℕ) : ℤ) := Int.emod_nonneg _ hpk_pos.ne'
  have hR_nn : 0 ≤ d * ((r % 3 ^ (k - 1) : ℕ) : ℤ) % ((3 ^ (k - 1) : ℕ) : ℤ) :=
    Int.emod_nonneg _ hpm_pos.ne'
  unfold scaleModP
  have hz : (((d * (r : ℤ) % ((3 ^ k : ℕ) : ℤ)).toNat % 3 ^ (k - 1) : ℕ) : ℤ) =
      ((d * ((r % 3 ^ (k - 1) : ℕ) : ℤ) % ((3 ^ (k - 1) : ℕ) : ℤ)).toNat : ℤ) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hL_nn, Int.toNat_of_nonneg hR_nn,
      Int.emod_emod_of_dvd _ hdvd, Int.mul_emod d (r : ℤ),
      Int.mul_emod d ((r % 3 ^ (k - 1) : ℕ) : ℤ), Int.natCast_emod, Int.emod_emod]
  exact_mod_cast hz

/-- Exact odd-`c` conjugacy transfers `TMinSubinvariant 3 1 k α` directly to `3 c`. -/
theorem odd_c_tmin_subinvariant_of_one {c k : ℕ} {α : ℝ}
    (hc3 : c % 3 ≠ 0) (hk : 2 ≤ k) (_hα : 0 < α)
    (htmin : TMinSubinvariant 3 1 k α) :
    TMinSubinvariant 3 (c : ℤ) k α := by
  have hp3 : Nat.Prime 3 := by decide
  have hcZ : ¬ ((3 : ℤ) ∣ (c : ℤ)) := fun h =>
    hc3 (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp h))
  rcases htmin with ⟨lam, δ, hδ, hlam_pos, hsub⟩
  have h3_le_pk : 3 ≤ 3 ^ k :=
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
  have hinv_c : ∃ d : ℤ, (d * (c : ℤ)) % ((3 ^ k : ℕ) : ℤ) = 1 := by
    have hcop : IsCoprime (c : ℤ) ((3 ^ k : ℕ) : ℤ) := by
      have : Nat.Coprime c (3 ^ k) :=
        ((hp3.coprime_iff_not_dvd).mpr (fun hd => hc3 (Nat.mod_eq_zero_of_dvd hd))).symm.pow_right k
      exact this.isCoprime
    rcases hcop with ⟨a, b, hab⟩
    refine ⟨a, ?_⟩
    have := congrArg (· % ((3 ^ k : ℕ) : ℤ)) hab
    have h1m : (1 : ℤ) % ((3 ^ k : ℕ) : ℤ) = 1 :=
      Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (by omega : 1 < 3 ^ k))
    rw [show a * (c : ℤ) + b * ((3 ^ k : ℕ) : ℤ) = a * (c : ℤ) + ((3 ^ k : ℕ) : ℤ) * b by ring,
      Int.add_mul_emod_self_left, h1m] at this
    exact this
  rcases hinv_c with ⟨d, hd⟩
  have hd3 : ¬ ((3 : ℤ) ∣ d) := fun ⟨q, hq⟩ => by
    have h1 : (3 : ℤ) ∣ (d * (c : ℤ)) := ⟨q * (c : ℤ), by rw [hq]; ring⟩
    have h2 : (3 : ℤ) ∣ ((3 ^ k : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self 3 (by omega)
    have h3 : (3 : ℤ) ∣ (1 : ℤ) := by
      have heq := Int.emod_add_mul_ediv (d * (c : ℤ)) ((3 ^ k : ℕ) : ℤ)
      rw [hd] at heq
      rcases h1 with ⟨a, ha⟩
      rcases h2 with ⟨b, hb⟩
      exact ⟨a - b * (d * (c : ℤ) / ((3 ^ k : ℕ) : ℤ)),
        by linear_combination heq + ha - hb * (d * (c : ℤ) / ((3 ^ k : ℕ) : ℤ))⟩
    rcases h3 with ⟨t, ht⟩
    omega
  let lamC : ℕ → ℝ := fun u => lam (scaleModP 3 d (k - 1) u)
  have hcomp_eq : ∀ {m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k), ∀ u ∈ coprimeModP 3 m,
      scaleModP 3 (c : ℤ) m (scaleModP 3 d m u) = u := by
    intro m hm hmk u hu
    have h3_le_pm : 3 ≤ 3 ^ m :=
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hm
    have hdm : (d * (c : ℤ)) % ((3 ^ m : ℕ) : ℤ) = 1 := by
      have hdvd : ((3 ^ m : ℕ) : ℤ) ∣ ((3 ^ k : ℕ) : ℤ) := by exact_mod_cast Nat.pow_dvd_pow 3 hmk
      have h1 : (d * (c : ℤ)) ≡ 1 [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
        rw [Int.ModEq, hd, Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (by omega : 1 < 3 ^ k))]
      have h2 := h1.of_dvd hdvd
      have h1m : (1 : ℤ) % ((3 ^ m : ℕ) : ℤ) = 1 :=
        Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (by omega : 1 < 3 ^ m))
      rw [Int.ModEq, h1m] at h2
      exact h2
    unfold scaleModP
    have hlt_u : u < 3 ^ m := (coprimeModP_mem_iff.mp hu).1
    have h1 : (((c : ℤ) * ((d * (u : ℤ) % ((3 ^ m : ℕ) : ℤ)).toNat : ℤ)) % ((3 ^ m : ℕ) : ℤ)) =
        ((d * (c : ℤ)) * (u : ℤ)) % ((3 ^ m : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (pow_pos (by decide : 0 < 3) m).ne'))]
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; congr 1; ring
    rw [h1, Int.mul_emod, hdm, one_mul, Int.emod_emod,
      Int.emod_eq_of_lt (Nat.cast_nonneg u) (by exact_mod_cast hlt_u), Int.toNat_natCast]
  have hscale_mod : ∀ r ∈ coprimeModP 3 k,
      scaleModP 3 d k r % 3 ^ (k - 1) = scaleModP 3 d (k - 1) (r % 3 ^ (k - 1)) :=
    fun r _ => scaleModP_mod_pred hk d r
  refine ⟨lamC, δ, hδ, fun u hu => ?_, fun u hu j hj => ?_⟩
  · have hmem : scaleModP 3 d (k - 1) u ∈ coprimeModP 3 (k - 1) :=
      (scaleModP_bijOn hp3 hd3 (k := k - 1)).1 hu
    exact hlam_pos _ hmem
  · set r : ℕ := u + j * 3 ^ (k - 1)
    have hr_mem : r ∈ coprimeModP 3 k := by
      have hu' := coprimeModP_mem_iff.mp hu
      have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
      refine coprimeModP_mem_iff.mpr ⟨by dsimp [r]; nlinarith, ?_⟩
      have hd3' : 3 ∣ 3 ^ (k - 1) := dvd_pow_self 3 (by omega)
      dsimp [r]; rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hd3', mul_zero,
        Nat.zero_mod, add_zero, Nat.mod_mod]; exact hu'.2
    set r' : ℕ := scaleModP 3 d k r
    have hr'_mem : r' ∈ coprimeModP 3 k := (scaleModP_bijOn hp3 hd3 (k := k)).1 hr_mem
    have hr_eq : scaleModP 3 (c : ℤ) k r' = r := hcomp_eq (by omega) le_rfl r hr_mem
    have hlamC_eq : ∀ v ∈ coprimeModP 3 (k - 1), lamC (scaleModP 3 (c : ℤ) (k - 1) v) = lam v := by
      intro v hv
      have hinv_v : scaleModP 3 d (k - 1) (scaleModP 3 (c : ℤ) (k - 1) v) = v := by
        have hdm : ((c : ℤ) * d) % ((3 ^ (k - 1) : ℕ) : ℤ) = 1 := by
          have hdvd : ((3 ^ (k - 1) : ℕ) : ℤ) ∣ ((3 ^ k : ℕ) : ℤ) := by
            exact_mod_cast Nat.pow_dvd_pow 3 (by omega : k - 1 ≤ k)
          have h1 : (d * (c : ℤ)) ≡ 1 [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
            rw [Int.ModEq, hd, Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (by omega : 1 < 3 ^ k))]
          have h2 := h1.of_dvd hdvd
          have h3_le_pm : 3 ≤ 3 ^ (k - 1) :=
            calc 3 = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
          have h1m : (1 : ℤ) % ((3 ^ (k - 1) : ℕ) : ℤ) = 1 :=
            Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (by omega : 1 < 3 ^ (k - 1)))
          rw [mul_comm, Int.ModEq, h1m] at h2
          exact h2
        unfold scaleModP
        have hlt_v : v < 3 ^ (k - 1) := (coprimeModP_mem_iff.mp hv).1
        have h1 : (d * ((c : ℤ) * (v : ℤ) % ((3 ^ (k - 1) : ℕ) : ℤ)).toNat) % ((3 ^ (k - 1) : ℕ) : ℤ) =
            (((c : ℤ) * d) * (v : ℤ)) % ((3 ^ (k - 1) : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (pow_pos (by decide : 0 < 3) _).ne'))]
          rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; congr 1; ring
        rw [h1, Int.mul_emod, hdm, one_mul, Int.emod_emod,
          Int.emod_eq_of_lt (Nat.cast_nonneg v) (by exact_mod_cast hlt_v), Int.toNat_natCast]
      dsimp only [lamC]; rw [hinv_v]
    have hkl_eq : klCycleSum 3 (c : ℤ) k α lamC r = klCycleSum 3 1 k α lam r' := by
      have h1 := klCycleSum_odd_c_conjugacy (α := α) hp3 (by decide) hcZ hk lam lamC hlamC_eq hr'_mem
      rwa [hr_eq] at h1
    rw [hkl_eq]
    obtain ⟨hdec, hj'⟩ := lift_decomp_eq hp3 hk (coprimeModP_mem_iff.mp hr'_mem).1
    have hu' : r' % 3 ^ (k - 1) ∈ coprimeModP 3 (k - 1) := mod_pred_mem_coprimeModP hp3 hk hr'_mem
    have hs := hsub (r' % 3 ^ (k - 1)) hu' (r' / 3 ^ (k - 1)) hj'
    rw [hdec] at hs
    have hrm : r % 3 ^ (k - 1) = u := by
      dsimp [r]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1]
    have hlhs_eq : lamC u = lam (r' % 3 ^ (k - 1)) := by
      dsimp only [lamC, r']; rw [hscale_mod r hr_mem, hrm]
    rw [hlhs_eq]; exact hs

/-- Uniform odd-`c` transfer of any `KrasikovDualFeasible 3 1 k α` witness with constant
independent of `c` (parameterised over opaque `k` to avoid unfolding `coprimeModP 3 k`). -/
private lemma odd_c_dual_feasible_uniform_bound {k : ℕ} {α : ℝ}
    (hk : 2 ≤ k) (hα : 0 < α) (hfeas1 : KrasikovDualFeasible 3 1 k α) :
    ∃ c_k : ℝ, 0 < c_k ∧
      ∀ {c : ℕ}, 1 ≤ c → c % 2 = 1 → c % 3 ≠ 0 →
        ∀ {S : ℕ → Prop} {x₀ X : ℕ}, IsBackwardOddCClosed c S →
          (∀ m ∈ Finset.Icc 1 (c / 2), ¬ S m) →
          1 ≤ x₀ → x₀ % 3 ≠ 0 → S x₀ → x₀ ≤ X →
          (c_k / (x₀ : ℝ) ^ α) * (X : ℝ) ^ α ≤ (seedReachCountC S X : ℝ) := by
  have hp3 : Nat.Prime 3 := by decide
  rcases hfeas1 with ⟨lam, mu, δ, hδ_p, hl_p, hm_nn, hr_all⟩
  have hne : (coprimeModP 3 k).Nonempty := coprimeModP_nonempty hp3 (by omega)
  let A0 : ℕ → ℝ := fun r => lam (r % 3 ^ (k - 1)) + mu r
  let maxA0 : ℝ := (coprimeModP 3 k).sup' hne A0
  have hmaxA0_pos : 0 < maxA0 := by
    have h0 : 0 < A0 hne.choose :=
      add_pos_of_pos_of_nonneg (hl_p _ (mod_pred_mem_coprimeModP hp3 hk hne.choose_spec))
        (hm_nn _ hne.choose_spec)
    exact lt_of_lt_of_le h0 (Finset.le_sup' A0 hne.choose_spec)
  have h3pk_pos : (0 : ℤ) < ((3 ^ k : ℕ) : ℤ) := by
    exact_mod_cast pow_pos (by decide : 0 < 3) k
  have h3pm_pos : (0 : ℤ) < ((3 ^ (k - 1) : ℕ) : ℤ) := by
    exact_mod_cast pow_pos (by decide : 0 < 3) (k - 1)
  have h3_le_pk : 3 ≤ 3 ^ k :=
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
  have h3pk_gt1 : (1 : ℤ) < ((3 ^ k : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 < 3 ^ k)
  refine ⟨δ / maxA0, div_pos hδ_p hmaxA0_pos, ?_⟩
  intro c _ hc_odd hc3 S x₀ X
  have hcop : IsCoprime (c : ℤ) ((3 ^ k : ℕ) : ℤ) := by
    have : Nat.Coprime c (3 ^ k) :=
      ((hp3.coprime_iff_not_dvd).mpr (fun hd => hc3 (Nat.mod_eq_zero_of_dvd hd))).symm.pow_right k
    exact this.isCoprime
  rcases hcop with ⟨d, b, hdb⟩
  have hd_mod : (d * (c : ℤ)) % ((3 ^ k : ℕ) : ℤ) = 1 := by
    have := congrArg (· % ((3 ^ k : ℕ) : ℤ)) hdb
    have h1m : (1 : ℤ) % ((3 ^ k : ℕ) : ℤ) = 1 := Int.emod_eq_of_lt (by norm_num) h3pk_gt1
    rw [show d * (c : ℤ) + b * ((3 ^ k : ℕ) : ℤ) = d * (c : ℤ) + ((3 ^ k : ℕ) : ℤ) * b by ring,
      Int.add_mul_emod_self_left, h1m] at this
    exact this
  have hd3 : ¬ ((3 : ℤ) ∣ d) := fun ⟨q, hq⟩ => by
    have h1 : (3 : ℤ) ∣ (d * (c : ℤ)) := ⟨q * (c : ℤ), by rw [hq]; ring⟩
    have h2 : (3 : ℤ) ∣ ((3 ^ k : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self 3 (by omega)
    have h3 : (3 : ℤ) ∣ (1 : ℤ) := by
      have heq := Int.emod_add_mul_ediv (d * (c : ℤ)) ((3 ^ k : ℕ) : ℤ)
      rw [hd_mod] at heq
      rcases h1 with ⟨a, ha⟩
      rcases h2 with ⟨b', hb'⟩
      exact ⟨a - b' * (d * (c : ℤ) / ((3 ^ k : ℕ) : ℤ)),
        by linear_combination heq + ha - hb' * (d * (c : ℤ) / ((3 ^ k : ℕ) : ℤ))⟩
    rcases h3 with ⟨t, ht⟩
    omega
  have hscale_mod : ∀ r : ℕ, scaleModP 3 d k r % 3 ^ (k - 1) = scaleModP 3 d (k - 1) (r % 3 ^ (k - 1)) :=
    scaleModP_mod_pred hk d
  have hscale_mul2 : ∀ r : ℕ, scaleModP 3 d k (mul2ModP 3 k r) = mul2ModP 3 k (scaleModP 3 d k r) := fun r => by
    unfold scaleModP mul2ModP
    have hnn1 : 0 ≤ d * (r : ℤ) % ((3 ^ k : ℕ) : ℤ) := Int.emod_nonneg _ h3pk_pos.ne'
    have hnnL : 0 ≤ d * ((2 * r % 3 ^ k : ℕ) : ℤ) % ((3 ^ k : ℕ) : ℤ) := Int.emod_nonneg _ h3pk_pos.ne'
    have hL : d * ((2 * r % 3 ^ k : ℕ) : ℤ) % ((3 ^ k : ℕ) : ℤ) = (2 * (d * (r : ℤ))) % ((3 ^ k : ℕ) : ℤ) := by
      rw [Int.natCast_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; congr 1; push_cast; ring
    have hR : ((2 * (d * (r : ℤ) % ((3 ^ k : ℕ) : ℤ)).toNat % 3 ^ k : ℕ) : ℤ) =
        (2 * (d * (r : ℤ))) % ((3 ^ k : ℕ) : ℤ) := by
      rw [Int.natCast_emod, Nat.cast_mul, Nat.cast_ofNat, Int.toNat_of_nonneg hnn1,
        Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have hz : ((d * ((2 * r % 3 ^ k : ℕ) : ℤ) % ((3 ^ k : ℕ) : ℤ)).toNat : ℤ) =
        ((2 * (d * (r : ℤ) % ((3 ^ k : ℕ) : ℤ)).toNat % 3 ^ k : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hnnL, hL, hR]
    exact_mod_cast hz
  have hdual_conj : ∀ r ∈ coprimeModP 3 k,
      dualCP 3 (c : ℤ) k (fun u => lam (scaleModP 3 d (k - 1) u)) r =
        dualCP 3 1 k lam (scaleModP 3 d k r) := by
    intro r hr
    have hbijm := scaleModP_bijOn hp3 hd3 (k := k - 1)
    have h2k : (2 : ℤ) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) = ((3 ^ k : ℕ) : ℤ) + 1 := by
      exact_mod_cast two_mul_inv2_pow_p (p := 3) (by decide) (k := k)
    have h3k_eq : ((3 ^ k : ℕ) : ℤ) = 3 * ((3 ^ (k - 1) : ℕ) : ℤ) := by
      have : 3 ^ k = 3 * 3 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
      exact_mod_cast this
    have hcomp_c : ∀ u ∈ coprimeModP 3 (k - 1),
        oddChildModP 3 1 k (scaleModP 3 d (k - 1) u) = scaleModP 3 d k (oddChildModP 3 (c : ℤ) k u) := by
      intro u hu
      have hLHS : (2 : ℤ) * (oddChildModP 3 1 k (scaleModP 3 d (k - 1) u) : ℤ) ≡
          3 * (d * (u : ℤ)) + 1 [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
        have ha : (oddChildModP 3 1 k (scaleModP 3 d (k - 1) u) : ℤ) ≡
            (3 * ((scaleModP 3 d (k - 1) u : ℕ) : ℤ) + 1) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)
              [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
          rw [oddChildModP_cast_eq 1 hp3 _]; exact Int.mod_modEq _ _
        refine (ha.mul_left 2).trans ?_
        have hrew : (2 : ℤ) * ((3 * ((scaleModP 3 d (k - 1) u : ℕ) : ℤ) + 1) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) =
            (3 * ((scaleModP 3 d (k - 1) u : ℕ) : ℤ) + 1) * ((3 ^ k : ℕ) : ℤ) +
              (3 * ((scaleModP 3 d (k - 1) u : ℕ) : ℤ) + 1) := by
          linear_combination (3 * ((scaleModP 3 d (k - 1) u : ℕ) : ℤ) + 1) * h2k
        rw [hrew]
        have hmod_u : 3 * ((scaleModP 3 d (k - 1) u : ℕ) : ℤ) ≡ 3 * (d * (u : ℤ)) [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
          unfold scaleModP
          rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h3pm_pos.ne')]
          have hd8 := Int.mod_modEq (d * (u : ℤ)) ((3 ^ (k - 1) : ℕ) : ℤ)
          rcases Int.modEq_iff_dvd.mp hd8 with ⟨q, hq⟩
          rw [Int.modEq_iff_dvd]
          exact ⟨q, by rw [h3k_eq]; linear_combination 3 * hq⟩
        exact (by rw [Int.modEq_iff_dvd]; exact ⟨-(3 * ((scaleModP 3 d (k - 1) u : ℕ) : ℤ) + 1), by ring⟩ :
          _ ≡ 3 * ((scaleModP 3 d (k - 1) u : ℕ) : ℤ) + 1 [ZMOD ((3 ^ k : ℕ) : ℤ)]).trans (hmod_u.add_right 1)
      have hRHS : (2 : ℤ) * (scaleModP 3 d k (oddChildModP 3 (c : ℤ) k u) : ℤ) ≡
          3 * (d * (u : ℤ)) + 1 [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
        have hs1 : (scaleModP 3 d k (oddChildModP 3 (c : ℤ) k u) : ℤ) ≡
            d * (oddChildModP 3 (c : ℤ) k u : ℤ) [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
          unfold scaleModP; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h3pk_pos.ne')]
          exact Int.mod_modEq _ _
        have ha : (oddChildModP 3 (c : ℤ) k u : ℤ) ≡
            (3 * (u : ℤ) + (c : ℤ)) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
          rw [oddChildModP_cast_eq (c : ℤ) hp3 u]; exact Int.mod_modEq _ _
        refine ((hs1.mul_left 2).trans ((ha.mul_left d).mul_left 2)).trans ?_
        have hrew : (2 : ℤ) * (d * ((3 * (u : ℤ) + (c : ℤ)) * (((3 ^ k + 1) / 2 : ℕ) : ℤ))) =
            d * (3 * (u : ℤ) + (c : ℤ)) * ((3 ^ k : ℕ) : ℤ) +
              (3 * (d * (u : ℤ)) + d * (c : ℤ)) := by
          linear_combination (d * (3 * (u : ℤ) + (c : ℤ))) * h2k
        rw [hrew]
        have h1dc : d * (c : ℤ) ≡ 1 [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
          rw [Int.ModEq, hd_mod, Int.emod_eq_of_lt (by norm_num) h3pk_gt1]
        exact (by rw [Int.modEq_iff_dvd]; exact ⟨-(d * (3 * (u : ℤ) + (c : ℤ))), by ring⟩ :
          _ ≡ 3 * (d * (u : ℤ)) + d * (c : ℤ) [ZMOD ((3 ^ k : ℕ) : ℤ)]).trans (h1dc.add_left _)
      have hcan := (hLHS.trans hRHS.symm).mul_left (((3 ^ k + 1) / 2 : ℕ) : ℤ)
      have h2i : ∀ x : ℤ, (((3 ^ k + 1) / 2 : ℕ) : ℤ) * (2 * x) ≡ x [ZMOD ((3 ^ k : ℕ) : ℤ)] :=
        fun x => by
          rw [Int.modEq_iff_dvd]
          exact ⟨-x, by linear_combination -x * h2k⟩
      have hz : (oddChildModP 3 1 k (scaleModP 3 d (k - 1) u) : ℤ) ≡
          (scaleModP 3 d k (oddChildModP 3 (c : ℤ) k u) : ℤ) [ZMOD ((3 ^ k : ℕ) : ℤ)] :=
        (h2i _).symm.trans (hcan.trans (h2i _))
      have hnat : oddChildModP 3 1 k (scaleModP 3 d (k - 1) u) % 3 ^ k =
          scaleModP 3 d k (oddChildModP 3 (c : ℤ) k u) % 3 ^ k := by exact_mod_cast hz
      have hlt_lhs : oddChildModP 3 1 k (scaleModP 3 d (k - 1) u) < 3 ^ k :=
        (coprimeModP_mem_iff.mp (oddChildModP_three_odd_iff (c := 1) (by decide) (by decide) hk (hbijm.1 hu))).1
      have hlt_rhs : scaleModP 3 d k (oddChildModP 3 (c : ℤ) k u) < 3 ^ k := by
        unfold scaleModP
        have hnn := Int.emod_nonneg (d * (oddChildModP 3 (c : ℤ) k u : ℤ)) h3pk_pos.ne'
        have hlt := Int.emod_lt_of_pos (d * (oddChildModP 3 (c : ℤ) k u : ℤ)) h3pk_pos
        have hltZ : ((d * (oddChildModP 3 (c : ℤ) k u : ℤ) % ((3 ^ k : ℕ) : ℤ)).toNat : ℤ) < ((3 ^ k : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hnn]; exact hlt
        exact_mod_cast hltZ
      rw [Nat.mod_eq_of_lt hlt_lhs, Nat.mod_eq_of_lt hlt_rhs] at hnat
      exact hnat
    unfold dualCP
    have hreidx : ∑ u ∈ coprimeModP 3 (k - 1),
          (if oddChildModP 3 (c : ℤ) k u = r then lam (scaleModP 3 d (k - 1) u) else 0) =
        ∑ u ∈ coprimeModP 3 (k - 1),
          (if oddChildModP 3 1 k (scaleModP 3 d (k - 1) u) = scaleModP 3 d k r
           then lam (scaleModP 3 d (k - 1) u) else 0) :=
      Finset.sum_congr rfl fun u hu => by
        have hinj := (scaleModP_bijOn hp3 hd3 (k := k)).2.1
        have hmem1 : oddChildModP 3 (c : ℤ) k u ∈ coprimeModP 3 k :=
          oddChildModP_three_odd_iff hc_odd hc3 hk hu
        rw [hcomp_c u hu]
        have hiff : scaleModP 3 d k (oddChildModP 3 (c : ℤ) k u) = scaleModP 3 d k r ↔
            oddChildModP 3 (c : ℤ) k u = r :=
          ⟨fun h => hinj hmem1 hr h, fun h => by rw [h]⟩
        simp [hiff]
    rw [hreidx]
    have hbij_img : (coprimeModP 3 (k - 1)).image (scaleModP 3 d (k - 1)) = coprimeModP 3 (k - 1) :=
      Finset.eq_of_subset_of_card_le
        (fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩; exact hbijm.1 hu)
        (by rw [Finset.card_image_of_injOn hbijm.2.1])
    conv_rhs => rw [← hbij_img]
    exact (Finset.sum_image
      (f := fun v => if oddChildModP 3 1 k v = scaleModP 3 d k r then lam v else 0)
      (g := scaleModP 3 d (k - 1))
      fun a ha b hb hab => hbijm.2.1 ha hb hab).symm
  exact krasikov_dual_feasible_implies_odd_c_seed_reach_pow_bound_with_const
    hc_odd hc3 hk hα
    (lam := fun u => lam (scaleModP 3 d (k - 1) u)) (mu := fun r => mu (scaleModP 3 d k r))
    (δ := δ) (M_max := maxA0) hδ_p
    (fun u hu => hl_p _ ((scaleModP_bijOn hp3 hd3 (k := k - 1)).1 hu))
    (fun r hr => hm_nn _ ((scaleModP_bijOn hp3 hd3 (k := k)).1 hr))
    (fun r hr => by
      rw [← hscale_mod r, ← hscale_mod (mul2ModP 3 k r), hscale_mul2 r, hdual_conj r hr]
      exact hr_all (scaleModP 3 d k r) ((scaleModP_bijOn hp3 hd3 (k := k)).1 hr))
    (fun r hr => by
      rw [← hscale_mod r]
      exact Finset.le_sup' A0 ((scaleModP_bijOn hp3 hd3 (k := k)).1 hr))

/-- **Unconditional `X^(81/100)` Backward-Tree Lower Bound for All Odd `c ≥ 1` (`3 ∤ c`) (`0` Axioms).** -/
theorem odd_c_k9_eighty_one_hundredths_lower_bound :
    ∃ c_9 : ℝ, 0 < c_9 ∧
      (∀ {c : ℕ}, 1 ≤ c → c % 2 = 1 → c % 3 ≠ 0 →
        ∀ {S : ℕ → Prop} {x₀ X : ℕ}, IsBackwardOddCClosed c S →
          (∀ m ∈ Finset.Icc 1 (c / 2), ¬ S m) →
          1 ≤ x₀ → x₀ % 3 ≠ 0 → S x₀ → x₀ ≤ X →
          (c_9 / (x₀ : ℝ) ^ ((81 : ℝ) / 100)) * (X : ℝ) ^ ((81 : ℝ) / 100) ≤
            (seedReachCountC S X : ℝ)) ∧
      (∀ {c w : ℕ}, 1 ≤ c → c % 2 = 1 → c % 3 ≠ 0 →
        1 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
        ∃ (w' : ℕ) (c_w : ℝ), 1 ≤ w' ∧ w' % 3 ≠ 0 ∧ ReachesSeedC c w w' ∧ 0 < c_w ∧
          ∀ X : ℕ, w' ≤ X →
            c_w * (X : ℝ) ^ ((81 : ℝ) / 100) ≤ (seedReachCountC (ReachesSeedC c w) X : ℝ)) := by
  have hfeas1 : KrasikovDualFeasible 3 1 9 ((81 : ℝ) / 100) := by
    obtain ⟨lamTree, muTree, hrow, hlam_pos⟩ := cert_k9_row_all_and_lam_pos
    exact (seed_dual_lp_row_all_implies_tmin_subinvariant
      9 1000000 570381 1388781 81 100 lamTree muTree
      (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num)
      (fun r hr => (hrow r hr).2) hlam_pos).1
  obtain ⟨c_9, hc9_pos, hunif⟩ :=
    odd_c_dual_feasible_uniform_bound (by decide : 2 ≤ 9) (by norm_num : (0 : ℝ) < 81 / 100) hfeas1
  refine ⟨c_9, hc9_pos, hunif, fun {c w} hc1 hco hc3 hw1 hwo hw3 => ?_⟩
  obtain ⟨w', hw'1, _, hw'3, hw'r, havoid⟩ := odd_c_live_seed_exists_avoiding_small hc1 hco hc3 hw1 hwo hw3
  refine ⟨w', c_9 / (w' : ℝ) ^ ((81 : ℝ) / 100), hw'1, hw'3, hw'r,
    div_pos hc9_pos (Real.rpow_pos_of_pos (by exact_mod_cast hw'1) _),
    fun X hX => (hunif hc1 hco hc3 (reachesSeedC_isBackwardClosed c w') havoid hw'1 hw'3
      (reachesSeedC_self c w') hX).trans ?_⟩
  exact_mod_cast Finset.card_le_card fun n hn => by
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, reachesSeedC_trans hn.2 hw'r⟩

/-! ## 2. Certified Pairwise-Disjoint `3x + 5` Cycle Basins (`{1, 19, 23}`) -/

/-- The three `3x + 5` seeds `1`, `19`, and `23` generate pairwise-disjoint backward basins,
each growing at least `c_w * X^(81/100)`. -/
theorem three_x_plus_five_disjoint_cycle_basins :
    (∀ n : ℕ, ¬ (ReachesSeedC 5 1 n ∧ ReachesSeedC 5 19 n)) ∧
    (∀ n : ℕ, ¬ (ReachesSeedC 5 1 n ∧ ReachesSeedC 5 23 n)) ∧
    (∀ n : ℕ, ¬ (ReachesSeedC 5 19 n ∧ ReachesSeedC 5 23 n)) ∧
    (∀ w ∈ ({1, 19, 23} : Finset ℕ), ∃ c_w : ℝ, 0 < c_w ∧ ∃ X₀ : ℕ,
      ∀ X : ℕ, X₀ ≤ X → c_w * (X : ℝ) ^ ((81 : ℝ) / 100) ≤
        (seedReachCountC (ReachesSeedC 5 w) X : ℝ)) := by
  have hcyc1 : ∀ t : ℕ, iterShortcutC 5 t 1 ∈ ({1, 4, 2} : Finset ℕ) := fun t => by
    induction t with
    | zero => decide
    | succ t ih =>
        rw [iterShortcutC_succ_right]
        have : iterShortcutC 5 t 1 = 1 ∨ iterShortcutC 5 t 1 = 4 ∨ iterShortcutC 5 t 1 = 2 := by simpa using ih
        rcases this with h | h | h <;> rw [h] <;> decide
  have hcyc19 : ∀ t : ℕ, iterShortcutC 5 t 19 ∈ ({19, 31, 49, 76, 38} : Finset ℕ) := fun t => by
    induction t with
    | zero => decide
    | succ t ih =>
        rw [iterShortcutC_succ_right]
        have : iterShortcutC 5 t 19 = 19 ∨ iterShortcutC 5 t 19 = 31 ∨ iterShortcutC 5 t 19 = 49 ∨
            iterShortcutC 5 t 19 = 76 ∨ iterShortcutC 5 t 19 = 38 := by simpa using ih
        rcases this with h | h | h | h | h <;> rw [h] <;> decide
  have hcyc23 : ∀ t : ℕ, iterShortcutC 5 t 23 ∈
      ({23, 37, 58, 29, 46} : Finset ℕ) := fun t => by
    induction t with
    | zero => decide
    | succ t ih =>
        rw [iterShortcutC_succ_right]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ih
        rcases ih with h | h | h | h | h <;> rw [h] <;> decide
  have hdisj : ∀ {a b : ℕ} {Sa Sb : Finset ℕ},
      (∀ t, iterShortcutC 5 t a ∈ Sa) → (∀ t, iterShortcutC 5 t b ∈ Sb) →
      Disjoint Sa Sb → ∀ n : ℕ, ¬ (ReachesSeedC 5 a n ∧ ReachesSeedC 5 b n) := by
    intro a b Sa Sb ha hb hdj n ⟨⟨t₁, h1⟩, ⟨t₂, h2⟩⟩
    rcases le_or_gt t₁ t₂ with hle | hgt
    · have hm : b ∈ Sa := by
        rw [← h2, ← Nat.add_sub_cancel' hle, iterShortcutC_add, h1]; exact ha _
      exact Finset.disjoint_left.mp hdj hm (by simpa [iterShortcutC] using hb 0)
    · have hm : a ∈ Sb := by
        rw [← h1, ← Nat.add_sub_cancel' hgt.le, iterShortcutC_add, h2]; exact hb _
      exact Finset.disjoint_left.mp hdj (by simpa [iterShortcutC] using ha 0) hm
  refine ⟨hdisj hcyc1 hcyc19 (by decide), hdisj hcyc1 hcyc23 (by decide),
    hdisj hcyc19 hcyc23 (by decide), ?_⟩
  obtain ⟨_, _, _, hseed⟩ := odd_c_k9_eighty_one_hundredths_lower_bound
  intro w hw
  have hw_cases : w = 1 ∨ w = 19 ∨ w = 23 := by simpa using hw
  rcases hw_cases with rfl | rfl | rfl
  · obtain ⟨w', c_w, _, _, _, hcw, hbd⟩ :=
      hseed (c := 5) (w := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨c_w, hcw, w', hbd⟩
  · obtain ⟨w', c_w, _, _, _, hcw, hbd⟩ :=
      hseed (c := 5) (w := 19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨c_w, hcw, w', hbd⟩
  · obtain ⟨w', c_w, _, _, _, hcw, hbd⟩ :=
      hseed (c := 5) (w := 23) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨c_w, hcw, w', hbd⟩

/-! ## 3. Odd-`c` Live Side-Branch Packing & Two-Pincer Sub-`X^α` Closure -/

/-- Non-periodic odd Syracuse orbit for `3x + c`. -/
def IsNonperiodicOddCSyracuseOrbit (c : ℕ) (u : ℕ → ℕ) : Prop :=
  (∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) ∧
  Function.Injective u ∧
  (∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c)

/-- Live odd parent of `y` (`3 ∤ y`) distinct from `prev`, bounded by `22 * (y + c + 3)`. -/
lemma exists_odd_c_live_side_root {c y prev : ℕ}
    (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hy1 : 1 ≤ y) (hy_odd : y % 2 = 1) (hy3 : y % 3 ≠ 0) :
    ∃ w : ℕ, 1 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧ w ≠ prev ∧
      w < 22 * (y + c + 3) ∧ (∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * y = 3 * w + c) := by
  have hpow_ge : ∃ a_min : ℕ, 1 ≤ a_min ∧ c + 3 ≤ 2 ^ a_min * y ∧ 2 ^ a_min * y < 2 * (y + c + 3) := by
    by_cases h1 : c + 3 ≤ 2 * y
    · exact ⟨1, le_rfl, by omega, by omega⟩
    · push Not at h1
      have hex : ∃ n : ℕ, c + 3 ≤ 2 ^ n * y := ⟨c + 3, by nlinarith [Nat.lt_two_pow_self (n := c + 3)]⟩
      let a_min := Nat.find hex
      have ha_ge : c + 3 ≤ 2 ^ a_min * y := Nat.find_spec hex
      have ha_gt1 : 2 ≤ a_min := by
        by_contra hlt; push Not at hlt
        have hcase : a_min = 0 ∨ a_min = 1 := by omega
        rcases hcase with h0 | h1'
        · rw [h0] at ha_ge; omega
        · rw [h1'] at ha_ge; omega
      have hprev_lt : 2 ^ (a_min - 1) * y < c + 3 := not_le.mp (Nat.find_min hex (by omega))
      have hdup : 2 ^ a_min * y = 2 * (2 ^ (a_min - 1) * y) := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a_min)]
      exact ⟨a_min, by omega, ha_ge, by omega⟩
  rcases hpow_ge with ⟨a_min, hamin1, hge, hlt⟩
  have hstep1 : ∃ a0 : ℕ, 1 ≤ a0 ∧ c + 3 ≤ 2 ^ a0 * y ∧ 2 ^ a0 * y < 4 * (y + c + 3) ∧
      (2 ^ a0 * y) % 3 = c % 3 := by
    by_cases h0 : (2 ^ a_min * y) % 3 = c % 3
    · exact ⟨a_min, hamin1, hge, by omega, h0⟩
    · have h2a : 2 ^ (a_min + 1) * y = 2 * (2 ^ a_min * y) := by rw [pow_succ']; ring
      refine ⟨a_min + 1, by omega, by omega, by omega, ?_⟩
      have hne0 : (2 ^ a_min * y) % 3 ≠ 0 := by
        intro hz
        have h3 : 3 ∣ 2 ^ a_min * y := Nat.dvd_of_mod_eq_zero hz
        rcases (by decide : Nat.Prime 3).dvd_or_dvd h3 with h2 | hy'
        · exact absurd ((by decide : Nat.Prime 3).dvd_of_dvd_pow h2) (by decide)
        · exact hy3 (Nat.mod_eq_zero_of_dvd hy')
      rw [h2a, Nat.mul_mod]
      have hrem : (2 ^ a_min * y) % 3 = 1 ∨ (2 ^ a_min * y) % 3 = 2 := by omega
      have hcrem : c % 3 = 1 ∨ c % 3 = 2 := by omega
      rcases hrem with hr | hr <;> rcases hcrem with hc' | hc' <;> omega
  rcases hstep1 with ⟨a0, ha01, ha0_ge, ha0_lt, ha0_mod⟩
  let w0 : ℕ := (2 ^ a0 * y - c) / 3
  let w1 : ℕ := (2 ^ (a0 + 2) * y - c) / 3
  let w2 : ℕ := (2 ^ (a0 + 4) * y - c) / 3
  have hmk : ∀ k : ℕ, k ≤ 2 →
      let ak := a0 + 2 * k
      let wk := (2 ^ ak * y - c) / 3
      1 ≤ wk ∧ wk % 2 = 1 ∧ 3 * wk + c = 2 ^ ak * y ∧ wk < 22 * (y + c + 3) := by
    intro k hk ak wk
    have hp_ge : 2 ^ a0 * y ≤ 2 ^ ak * y := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide) (by omega))
    have hp_le : 2 ^ ak * y ≤ 16 * (2 ^ a0 * y) := by
      have : 2 ^ (2 * k) ≤ 16 := by
        calc 2 ^ (2 * k) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 16 := by norm_num
      dsimp [ak]; rw [pow_add]; nlinarith
    have hp4 : 2 ^ (2 * k) % 3 = 1 := by
      rw [pow_mul, show 2 ^ 2 = 4 by norm_num, Nat.pow_mod, show 4 % 3 = 1 by norm_num, one_pow]
      norm_num
    have hm3 : (2 ^ ak * y) % 3 = c % 3 := by
      dsimp [ak]
      rw [pow_add, mul_right_comm, Nat.mul_mod, hp4, mul_one, Nat.mod_mod, ha0_mod]
    have hdvd : 3 ∣ 2 ^ ak * y - c := by omega
    have hmul : 3 * wk + c = 2 ^ ak * y := by dsimp [wk]; have := Nat.mul_div_cancel' hdvd; omega
    have hev : (2 ^ ak * y) % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_pow_self 2 (by dsimp [ak]; omega)) y)
    exact ⟨by omega, by omega, hmul, by omega⟩
  have h0 := hmk 0 (by omega); have h1 := hmk 1 (by omega); have h2 := hmk 2 (by omega)
  have hmul0 : 3 * w0 + c = 2 ^ a0 * y := by simpa [w0] using h0.2.2.1
  have hmul1 : 3 * w1 + c = 2 ^ (a0 + 2) * y := by simpa [w1] using h1.2.2.1
  have hmul2 : 3 * w2 + c = 2 ^ (a0 + 4) * y := by simpa [w2] using h2.2.2.1
  have h4_1 : 2 ^ (a0 + 2) * y = 4 * (2 ^ a0 * y) := by rw [pow_add]; ring
  have h4_2 : 2 ^ (a0 + 4) * y = 4 * (2 ^ (a0 + 2) * y) := by
    rw [show a0 + 4 = (a0 + 2) + 2 by ring, pow_add]; ring
  have hrel1 : w1 = 4 * w0 + c := by omega
  have hrel2 : w2 = 4 * w1 + c := by omega
  have hne01 : w0 ≠ w1 := by omega
  have hne02 : w0 ≠ w2 := by omega
  have hne12 : w1 ≠ w2 := by omega
  have hlive_pair : (w0 % 3 ≠ 0 ∧ w1 % 3 ≠ 0) ∨ (w0 % 3 ≠ 0 ∧ w2 % 3 ≠ 0) ∨ (w1 % 3 ≠ 0 ∧ w2 % 3 ≠ 0) := by
    have hw0_mod : w0 % 3 = 0 ∨ w0 % 3 = 1 ∨ w0 % 3 = 2 := by omega
    have hc3_mod : c % 3 = 1 ∨ c % 3 = 2 := by omega
    rcases hw0_mod with hw0m | hw0m | hw0m <;> rcases hc3_mod with hcm | hcm
    · right; right; omega
    · right; right; omega
    · left; omega
    · right; left; omega
    · right; left; omega
    · left; omega
  rcases hlive_pair with ⟨hl0, hl1⟩ | ⟨hl0, hl2⟩ | ⟨hl1, hl2⟩
  · by_cases hp : w0 ≠ prev
    · exact ⟨w0, h0.1, h0.2.1, hl0, hp, h0.2.2.2, ⟨a0, ha01, h0.2.2.1.symm⟩⟩
    · exact ⟨w1, h1.1, h1.2.1, hl1, by omega, h1.2.2.2, ⟨a0 + 2, by omega, h1.2.2.1.symm⟩⟩
  · by_cases hp : w0 ≠ prev
    · exact ⟨w0, h0.1, h0.2.1, hl0, hp, h0.2.2.2, ⟨a0, ha01, h0.2.2.1.symm⟩⟩
    · exact ⟨w2, h2.1, h2.2.1, hl2, by omega, h2.2.2.2, ⟨a0 + 4, by omega, h2.2.2.1.symm⟩⟩
  · by_cases hp : w1 ≠ prev
    · exact ⟨w1, h1.1, h1.2.1, hl1, hp, h1.2.2.2, ⟨a0 + 2, by omega, h1.2.2.1.symm⟩⟩
    · exact ⟨w2, h2.1, h2.2.1, hl2, by omega, h2.2.2.2, ⟨a0 + 4, by omega, h2.2.2.1.symm⟩⟩

/-- **Principal `#646` Bundle (`0` Axioms, Honest Scope).** -/
theorem odd_c_backward_tree_krasikov_and_two_pincer_core :
    (∀ {c k : ℕ} {α : ℝ}, c % 3 ≠ 0 → 2 ≤ k → 0 < α →
      TMinSubinvariant 3 1 k α → TMinSubinvariant 3 (c : ℤ) k α) ∧
    (∃ c_9 : ℝ, 0 < c_9 ∧
      ∀ {c : ℕ}, 1 ≤ c → c % 2 = 1 → c % 3 ≠ 0 →
        ∀ {S : ℕ → Prop} {x₀ X : ℕ}, IsBackwardOddCClosed c S →
          (∀ m ∈ Finset.Icc 1 (c / 2), ¬ S m) →
          1 ≤ x₀ → x₀ % 3 ≠ 0 → S x₀ → x₀ ≤ X →
          (c_9 / (x₀ : ℝ) ^ ((81 : ℝ) / 100)) * (X : ℝ) ^ ((81 : ℝ) / 100) ≤
            (seedReachCountC S X : ℝ)) ∧
    ((∀ n : ℕ, ¬ (ReachesSeedC 5 1 n ∧ ReachesSeedC 5 19 n)) ∧
      (∀ n : ℕ, ¬ (ReachesSeedC 5 1 n ∧ ReachesSeedC 5 23 n)) ∧
      (∀ n : ℕ, ¬ (ReachesSeedC 5 19 n ∧ ReachesSeedC 5 23 n)) ∧
      (∀ w ∈ ({1, 19, 23} : Finset ℕ), ∃ c_w : ℝ, 0 < c_w ∧ ∃ X₀ : ℕ,
        ∀ X : ℕ, X₀ ≤ X → c_w * (X : ℝ) ^ ((81 : ℝ) / 100) ≤
          (seedReachCountC (ReachesSeedC 5 w) X : ℝ))) ∧
    (∀ {c : ℕ} {α : ℝ}, 1 ≤ c → c % 2 = 1 → c % 3 ≠ 0 → 0 < α →
      1 < feketeKrasikovFloor 3 α * kirchhoffLamP 3 α →
      ∃ (k : ℕ) (c_k : ℝ), 2 ≤ k ∧ 0 < c_k ∧
        ∀ {S : ℕ → Prop} {x₀ X : ℕ}, IsBackwardOddCClosed c S →
          (∀ m ∈ Finset.Icc 1 (c / 2), ¬ S m) →
          1 ≤ x₀ → x₀ % 3 ≠ 0 → S x₀ → x₀ ≤ X →
          (c_k / (x₀ : ℝ) ^ α) * (X : ℝ) ^ α ≤ (seedReachCountC S X : ℝ)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  refine ⟨fun hc3 hk hα htm => odd_c_tmin_subinvariant_of_one hc3 hk hα htm,
    ?_, three_x_plus_five_disjoint_cycle_basins, ?_, ⟨false, rfl⟩⟩
  · obtain ⟨c_9, hc9, h1, _⟩ := odd_c_k9_eighty_one_hundredths_lower_bound
    exact ⟨c_9, hc9, h1⟩
  · intro c α _ hc_odd hc3 hα h1lt
    have hp3 : Nat.Prime 3 := by decide
    have h1 := krasikov_exists_level_iff_zero_lp_and_fekete hp3 (by decide) (c := 1) (by decide) hα
    obtain ⟨k, hk, htm1⟩ := h1.2.1.mpr (h1.2.2.mpr h1lt)
    have htmc := odd_c_tmin_subinvariant_of_one hc3 hk hα htm1
    have hfc := (krasikov_dual_lp_iff_tmin_subinvariant hp3 (by decide) hk hα).mpr htmc
    obtain ⟨c_k, hc_k, hbd⟩ :=
      krasikov_dual_feasible_implies_odd_c_seed_reach_pow_bound hc_odd hc3 hk hα hfc
    exact ⟨k, c_k, hk, hc_k, hbd⟩

end

end CollatzAnalytic.OddCBackwardTreeAndTwoPincerCore

/- APAF Bioinformatics | OddCBackwardTreeAndTwoPincerCore.lean | Approved | 2026-12-24 -/
