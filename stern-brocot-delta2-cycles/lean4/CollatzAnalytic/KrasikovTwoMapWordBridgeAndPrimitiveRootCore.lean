/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import CollatzAnalytic.KrasikovTwoMapWordExpansionBase
import CollatzAnalytic.OddCBackwardTreeAndTwoPincerCore

/-!
# Two-Map Collatz Word Bridge & All-Odd-Prime Primitive-Root Dichotomy (`#647`)

Builds unconditionally (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; `collatz_conjecture_closed = false`) on top of
`KrasikovTwoMapCollatzTransferBase`, `KrasikovTwoMapWordExpansionBase`, `#645`, and `#646`:

1. **`twoMapCollatzIter_gt_one_implies_fekete_gt` & LP-free odd-`c` Stage-1 bridge:**
   Any `n ≥ 1` with `∀ r ∈ coprimeModP p (1 + n), 1 < twoMapCollatzIter p c α μ 1 1 n r`
   forces `μ < feketeKrasikovFloor p α * kirchhoffLamP p α`, and for `p = 3, μ = 1` implies
   `|ReachesSeedC c S X| ≥ (c_k / x₀^α) * X^α` for every odd `c ≥ 1` (`3 ∤ c`) and every
   live odd seed `x₀` avoiding `[1, c / 2]`.
2. **All-odd-prime Artin primitive-root / non-Wieferich positivity theorem
   (`feketeKrasikovFloor_pos_iff_orderOf_two_mod_p_sq`):**
   For every odd prime `p ≥ 3` and every `α > 0`:
   `0 < feketeKrasikovFloor p α ↔ orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`
   (equivalently `orderOf (2 : ZMod p) = p - 1 ∧ (2 : ZMod (p ^ 2)) ^ (p - 1) ≠ 1`),
   paired with an explicit positive closed-form lower bound on `feketeKrasikovFloor p α`.
3. **Certified prime witnesses:** `p ∈ {3, 5, 11, 13}` positive vs. `p ∈ {7, 17, 23, 31}` zero
   (generalising `#638`'s `p = 7` infeasibility to every non-primitive-root or Wieferich prime).
4. **Principal `#647` bundle:** `krasikov_two_map_collatz_transfer_word_bridge_and_primitive_root_core`.
-/

namespace CollatzAnalytic.KrasikovTwoMapWordBridgeAndPrimitiveRootCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovFeketeSpectralCollapseCore
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovProfiniteVariationalAndThreadCore
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapWordExpansionBase
open CollatzAnalytic.OddCReachesSeedKrasikovBase
open CollatzAnalytic.OddCBackwardTreeAndTwoPincerCore

/-! ## 1. LP-Free Two-Map Positivity & Stage-1 Odd-`c` `ReachesSeedC` Bridge -/

/-- If `min_{r ∈ R_{1+n}} (L_{μ, α}^n 1)(r) > 1` for some `n ≥ 1`, then
`μ < feketeKrasikovFloor p α * kirchhoffLamP p α`. -/
theorem twoMapCollatzIter_gt_one_implies_fekete_gt {p : ℕ} {c : ℤ} {α μ : ℝ} {n : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (_hn : 1 ≤ n)
    (hgt : ∀ r ∈ coprimeModP p (1 + n), 1 < twoMapCollatzIter p c α μ 1 (fun _ => 1) n r) :
    μ < feketeKrasikovFloor p α * kirchhoffLamP p α := by
  by_contra hle; push Not at hle
  set μ₀ := feketeKrasikovFloor p α * kirchhoffLamP p α
  obtain ⟨ν, hproj_ν, hsub_ν⟩ := exists_optimal_projective_subeigen_system hp hp_odd hc hα
  have hsub_μ : IsSubEigenSystem p c α μ ν := fun k hk u hu =>
    (hsub_ν k hk u hu).trans (mul_le_mul_of_nonneg_right hle (hproj_ν.nonneg k hk u hu))
  obtain ⟨σ, hproj_σ, hsub_σ⟩ :=
    (profinite_subeigen_iff_two_map_collatz_transfer hp hp_odd hc hα hμ).mp ⟨ν, hproj_ν, hsub_μ⟩
  have hmom := twoMapCollatzIter_moment_le hp hp_odd hc hα hμ hproj_σ hsub_σ n
  have hsum_gt : 1 < ∑ r ∈ coprimeModP p (1 + n),
      σ (1 + n) r * twoMapCollatzIter p c α μ 1 (fun _ => 1) n r := by
    have hge : ∑ r ∈ coprimeModP p (1 + n), σ (1 + n) r ≤
        ∑ r ∈ coprimeModP p (1 + n), σ (1 + n) r * twoMapCollatzIter p c α μ 1 (fun _ => 1) n r :=
      Finset.sum_le_sum fun r hr => by
        have hnn := hproj_σ.nonneg (1 + n) (by omega) r hr
        have h1 := (hgt r hr).le
        nlinarith
    have hne : (coprimeModP p (1 + n)).Nonempty := coprimeModP_nonempty hp (by omega)
    have hex_pos : ∃ r ∈ coprimeModP p (1 + n), 0 < σ (1 + n) r := by
      by_contra hno; push Not at hno
      have hz : ∑ r ∈ coprimeModP p (1 + n), σ (1 + n) r = 0 :=
        Finset.sum_eq_zero fun r hr => le_antisymm (hno r hr) (hproj_σ.nonneg (1 + n) (by omega) r hr)
      linarith [hproj_σ.sum_one (1 + n) (by omega)]
    rcases hex_pos with ⟨r₀, hr₀, hr0_pos⟩
    have hstrict : ∑ r ∈ coprimeModP p (1 + n), σ (1 + n) r <
        ∑ r ∈ coprimeModP p (1 + n), σ (1 + n) r * twoMapCollatzIter p c α μ 1 (fun _ => 1) n r :=
      Finset.sum_lt_sum (fun r hr => by nlinarith [hproj_σ.nonneg (1 + n) (by omega) r hr, hgt r hr])
        ⟨r₀, hr₀, by nlinarith [hgt r₀ hr₀]⟩
    linarith [hproj_σ.sum_one (1 + n) (by omega)]
  linarith

/-- **LP-Free Stage-1 Odd-`c` `ReachesSeedC` Certificate (`p = 3, μ = 1`, `0` Axioms):**
If any `n ≥ 1` satisfies `1 < twoMapCollatzIter 3 1 α 1 1 (fun _ => 1) n r` for all
`r ∈ coprimeModP 3 (1 + n)` (equivalently via the exact binary parity-word sum of `#647`),
then every odd `c ≥ 1` (`3 ∤ c`) enjoys power-law backward-tree growth `X^α` for every live
odd seed avoiding `[1, c / 2]`. -/
theorem twoMapCollatzIter_gt_one_implies_odd_c_reachesSeed {α : ℝ} {n : ℕ}
    (hα : 0 < α) (hn : 1 ≤ n)
    (hgt : ∀ r ∈ coprimeModP 3 (1 + n),
      1 < twoMapCollatzIter 3 1 α 1 1 (fun _ => 1) n r) :
    ∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∃ (k : ℕ) (c_k : ℝ), 2 ≤ k ∧ 0 < c_k ∧
        ∀ {S : ℕ → Prop} {x₀ X : ℕ}, IsBackwardOddCClosed c S →
          (∀ m ∈ Finset.Icc 1 (c / 2), ¬ S m) →
          1 ≤ x₀ → x₀ % 3 ≠ 0 → S x₀ → x₀ ≤ X →
          (c_k / (x₀ : ℝ) ^ α) * (X : ℝ) ^ α ≤ (seedReachCountC S X : ℝ) := by
  have hp3 : Nat.Prime 3 := by decide
  have h1_lt : 1 < feketeKrasikovFloor 3 α * kirchhoffLamP 3 α :=
    twoMapCollatzIter_gt_one_implies_fekete_gt hp3 (by decide) (by decide) hα one_pos hn hgt
  have h4 := krasikov_exists_level_iff_zero_lp_and_fekete (p := 3) (c := 1) hp3 (by decide) (by decide) hα
  obtain ⟨k, hk, htmin1⟩ := h4.2.1.mpr (h4.2.2.mpr h1_lt)
  intro c hc_odd hc3
  have htmin_c : TMinSubinvariant 3 (c : ℤ) k α :=
    odd_c_tmin_subinvariant_of_one hc3 hk hα htmin1
  have hfeas_c : KrasikovDualFeasible 3 (c : ℤ) k α :=
    (krasikov_dual_lp_iff_tmin_subinvariant hp3 (by decide) hk hα).mpr htmin_c
  obtain ⟨c_k, hc_k_pos, hbd⟩ :=
    krasikov_dual_feasible_implies_odd_c_seed_reach_pow_bound hc_odd hc3 hk hα hfeas_c
  exact ⟨k, c_k, hk, hc_k_pos, hbd⟩

/-! ## 2. All-Odd-Prime Artin Primitive-Root / Non-Wieferich Positivity Theorem -/

/-- Exact elementary criterion for `0 < minSyracuseDensity p 1 α 1` (`r = 1..p^2 - 1`). -/
private lemma minSyracuseDensity_one_pos_iff_exists_lift {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) :
    0 < minSyracuseDensity p 1 α 1 ↔
      ∀ r ∈ coprimeModP p 2, ∃ t : ℕ, 1 ≤ t ∧
        (2 : ZMod p) ^ t * (r : ZMod p) = 1 ∧ (2 : ZMod (p ^ 2)) ^ t * (r : ZMod (p ^ 2)) ≠ 1 := by
  have h : Fact p.Prime := ⟨hp⟩
  have h1 : NeZero p := ⟨hp.ne_zero⟩
  have h2 : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  have hlam_pos := kirchhoffLamP_pos hp hα
  have h2m : (2 : ℤ) * (((p ^ 2 + 1) / 2 : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := 2)
  have hcop2 := coprime_two_p_pow hp hp_odd 2
  have hD_pos : 1 ≤ Nat.totient (p ^ 2) := Nat.totient_pos.mpr (pow_pos hp.pos 2)
  have hfac_pos : 0 < (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ 2) : ℕ) : ℝ) * α))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (by
        have hDp : (0 : ℝ) < (Nat.totient (p ^ 2) : ℝ) := by exact_mod_cast hD_pos
        nlinarith)))
  have hp2_pos : (0 : ℝ) < (p : ℝ) / 2 := div_pos (by exact_mod_cast hp.pos) (by norm_num)
  have hkl_pos_iff : ∀ r ∈ coprimeModP p 2,
      0 < klLiftIter p 1 α 1 (fun _ => 1) 1 r ↔
        ∃ j ∈ Finset.range (Nat.totient (p ^ 2)), ∃ u ∈ coprimeModP p 1,
          oddChildModP p 1 2 u = mul2PowP p 2 j r := fun r _ => by
    change 0 < klCycleSum p 1 2 α (fun _ => 1) r ↔ _
    unfold klCycleSum; dsimp only
    constructor
    · intro hpos
      by_contra hno; push Not at hno
      have hs : ∑ j ∈ Finset.range (Nat.totient (p ^ 2)),
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            dualCP p 1 2 (fun _ => 1) (mul2PowP p 2 j r) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hd : dualCP p 1 2 (fun _ => 1) (mul2PowP p 2 j r) = 0 :=
            Finset.sum_eq_zero fun u hu => by simp [hno j hj u hu]
          rw [hd, mul_zero]
      rw [hs, mul_zero] at hpos; linarith
    · rintro ⟨j, hj, u, hu, heq⟩
      have hd1 : (1 : ℝ) ≤ dualCP p 1 2 (fun _ => 1) (mul2PowP p 2 j r) := by
        unfold dualCP
        calc (1 : ℝ) = (if oddChildModP p 1 2 u = mul2PowP p 2 j r then (1 : ℝ) else 0) := by simp [heq]
          _ ≤ _ := Finset.single_le_sum (f := fun v => if oddChildModP p 1 2 v = mul2PowP p 2 j r then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hu
      refine mul_pos hfac_pos (lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun s => (2 : ℝ) ^ (-((s : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
          dualCP p 1 2 (fun _ => 1) (mul2PowP p 2 s r))
        (fun _ _ => mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hp2_pos.le _))
          (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)) hj))
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hp2_pos _)) (by linarith)
  have h2_child_zmod : ∀ u : ℕ,
      (2 : ZMod (p ^ 2)) * (oddChildModP p 1 2 u : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (u : ZMod (p ^ 2)) + 1 := by
    intro u
    have h1 : (oddChildModP p 1 2 u : ℤ) ≡
        ((p : ℤ) * (u : ℤ) + 1) * (((p ^ 2 + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
      rw [oddChildModP_cast_eq 1 hp u]; exact Int.mod_modEq _ _
    have h2 := h1.mul_left 2
    rw [show (2 : ℤ) * (((p : ℤ) * (u : ℤ) + 1) * (((p ^ 2 + 1) / 2 : ℕ) : ℤ)) =
        ((p : ℤ) * (u : ℤ) + 1) * ((p ^ 2 : ℕ) : ℤ) + ((p : ℤ) * (u : ℤ) + 1) by
      linear_combination ((p : ℤ) * (u : ℤ) + 1) * h2m] at h2
    have h3 : (2 : ℤ) * (oddChildModP p 1 2 u : ℤ) ≡ (p : ℤ) * (u : ℤ) + 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)] :=
      h2.trans (Int.modEq_iff_dvd.mpr ⟨-((p : ℤ) * (u : ℤ) + 1), by ring⟩)
    simpa using (ZMod.intCast_eq_intCast_iff _ _ (p ^ 2)).mpr h3
  rw [minSyracuseDensity_eq_inf' hp, Finset.lt_inf'_iff (coprimeModP_nonempty hp (by decide))]
  refine forall₂_congr fun r hr => ?_
  unfold normalizedSyracuseDensity
  rw [div_pos_iff_of_pos_right (pow_pos hlam_pos 1), hkl_pos_iff r hr]
  constructor
  · rintro ⟨j, _, u, hu, heq⟩
    refine ⟨j + 1, by omega, ?_, ?_⟩
    · have hz2 := h2_child_zmod u
      rw [heq] at hz2
      have hm : (mul2PowP p 2 j r : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) ^ j * (r : ZMod (p ^ 2)) := by
        unfold mul2PowP; simp
      rw [hm] at hz2
      have hcast := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) hz2
      rw [map_mul, map_ofNat, map_mul, map_pow, map_ofNat, map_natCast, map_add, map_mul, map_natCast, map_natCast, map_one,
          ZMod.natCast_self, zero_mul, zero_add] at hcast
      have hrew : (2 : ZMod p) ^ (j + 1) * (r : ZMod p) = (2 : ZMod p) * ((2 : ZMod p) ^ j * (r : ZMod p)) := by
        rw [pow_succ']; ring
      rw [hrew]; exact hcast
    · intro h1
      have hz2 := h2_child_zmod u
      rw [heq] at hz2
      have hm : (mul2PowP p 2 j r : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) ^ j * (r : ZMod (p ^ 2)) := by
        unfold mul2PowP; simp
      rw [hm] at hz2
      have hpu : (p : ZMod (p ^ 2)) * (u : ZMod (p ^ 2)) = 0 := by
        have hrew : (2 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) ^ j * (r : ZMod (p ^ 2))) =
            (2 : ZMod (p ^ 2)) ^ (j + 1) * (r : ZMod (p ^ 2)) := by rw [pow_succ']; ring
        rw [hrew, h1] at hz2
        have := congrArg (fun x => x - 1) hz2.symm; simpa using this
      have hd : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) * (u : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp (by simpa using hpu)
      have hdu : (p : ℤ) ∣ (u : ℤ) := by
        rw [show ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) by push_cast; ring] at hd
        exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp hd
      exact (coprimeModP_mem_iff.mp hu).2 (Nat.mod_eq_zero_of_dvd (by exact_mod_cast hdu))
  · rintro ⟨t, ht1, ht_p, ht_p2⟩
    set j : ℕ := (t - 1) % Nat.totient (p ^ 2)
    have hj_mem : j ∈ Finset.range (Nat.totient (p ^ 2)) := Finset.mem_range.mpr (Nat.mod_lt _ hD_pos)
    have h2per : (2 : ZMod (p ^ 2)) ^ (j + 1) = (2 : ZMod (p ^ 2)) ^ t := by
      have h1p : (2 : ZMod (p ^ 2)) ^ Nat.totient (p ^ 2) = 1 := by
        have hnat : ((2 ^ Nat.totient (p ^ 2) : ℕ) : ZMod (p ^ 2)) = ((1 : ℕ) : ZMod (p ^ 2)) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hcop2)
        simpa using hnat
      have ht_eq : t = (t - 1) + 1 := by omega
      have hmod_eq : t - 1 = Nat.totient (p ^ 2) * ((t - 1) / Nat.totient (p ^ 2)) + j :=
        (Nat.div_add_mod (t - 1) (Nat.totient (p ^ 2))).symm
      calc (2 : ZMod (p ^ 2)) ^ (j + 1)
          = (2 : ZMod (p ^ 2)) ^ j * 2 := pow_succ _ j
        _ = (1 : ZMod (p ^ 2)) ^ ((t - 1) / Nat.totient (p ^ 2)) * (2 : ZMod (p ^ 2)) ^ j * 2 := by simp
        _ = (2 : ZMod (p ^ 2)) ^ (Nat.totient (p ^ 2) * ((t - 1) / Nat.totient (p ^ 2)) + j) * 2 := by
              rw [← h1p, ← pow_mul, ← pow_add]
        _ = (2 : ZMod (p ^ 2)) ^ t := by rw [← hmod_eq, ← pow_succ, ← ht_eq]
    have h2j_p : (2 : ZMod p) ^ (j + 1) * (r : ZMod p) = 1 := by
      have hc := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) h2per
      have h2j : (2 : ZMod p) ^ (j + 1) = (2 : ZMod p) ^ t := by
        rw [map_pow, map_pow, map_ofNat] at hc; exact hc
      rw [h2j, ht_p]
    have hd_p : (p : ℤ) ∣ ((2 : ℤ) * ((2 ^ j * r : ℕ) : ℤ) - 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
        push_cast; rw [show (2 : ZMod p) * ((2 : ZMod p) ^ j * (r : ZMod p)) =
          (2 : ZMod p) ^ (j + 1) * (r : ZMod p) by rw [pow_succ']; ring, h2j_p]; simp)
    rcases hd_p with ⟨uZ, huZ⟩
    set u : ℕ := (uZ % (p : ℤ)).toNat
    have hu_eq : (u : ℤ) = uZ % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))
    have hu_lt : u < p := by
      exact_mod_cast (by rw [hu_eq]; exact Int.emod_lt_of_pos uZ (by exact_mod_cast hp.pos) : (u : ℤ) < (p : ℤ))
    have hu_nz : u % p ≠ 0 := by
      intro hz
      have hpu : (p : ℤ) ∣ uZ := by
        have hm := (Int.mod_modEq uZ (p : ℤ)).symm
        rw [← hu_eq] at hm
        have hpd : (p : ℤ) ∣ (u : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hz
        rcases Int.modEq_iff_dvd.mp hm with ⟨q, hq⟩
        exact ⟨(u : ℤ) / p - q, by
          have hd : (p : ℤ) * ((u : ℤ) / p) = (u : ℤ) := by
            rw [mul_comm]; exact Int.ediv_mul_cancel hpd
          linarith⟩
      rcases hpu with ⟨v, hv⟩
      have hd_p2 : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ (j + 1) * (r : ℤ) - 1) :=
        ⟨v, by
          have hz_eq : (2 : ℤ) ^ (j + 1) * (r : ℤ) - 1 = (p : ℤ) * uZ := by
            rw [← huZ]; push_cast; rw [pow_succ']; ring
          rw [hz_eq, hv]; push_cast; ring⟩
      have heq1 : (2 : ZMod (p ^ 2)) ^ (j + 1) * (r : ZMod (p ^ 2)) = 1 := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr hd_p2
        push_cast at this; linear_combination this
      rw [h2per] at heq1; exact ht_p2 heq1
    have hu_mem : u ∈ coprimeModP p 1 := coprimeModP_mem_iff.mpr ⟨by simpa [pow_one] using hu_lt, hu_nz⟩
    refine ⟨j, hj_mem, u, hu_mem, ?_⟩
    have h1 : (2 : ZMod (p ^ 2)) * (oddChildModP p 1 2 u : ZMod (p ^ 2)) =
        (2 : ZMod (p ^ 2)) * (mul2PowP p 2 j r : ZMod (p ^ 2)) := by
      rw [h2_child_zmod u]
      have hpu_mod : (p : ℤ) * (u : ℤ) + 1 ≡ (2 : ℤ) * ((2 ^ j * r : ℕ) : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
        rcases Int.modEq_iff_dvd.mp (show (u : ℤ) ≡ uZ [ZMOD (p : ℤ)] by rw [hu_eq]; exact Int.mod_modEq _ _) with ⟨q, hq⟩
        have hz_eq : (2 : ℤ) * ((2 ^ j * r : ℕ) : ℤ) - 1 = (p : ℤ) * uZ := huZ
        exact Int.modEq_iff_dvd.mpr ⟨q, by
          have h1 : (2 : ℤ) * ((2 ^ j * r : ℕ) : ℤ) - ((p : ℤ) * (u : ℤ) + 1) = (p : ℤ) * (uZ - (u : ℤ)) := by
            linear_combination hz_eq
          rw [h1, hq]; push_cast; ring⟩
      have hm_mod : (mul2PowP p 2 j r : ZMod (p ^ 2)) = ((2 ^ j * r : ℕ) : ZMod (p ^ 2)) := by
        unfold mul2PowP
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq (2 ^ j * r) (p ^ 2))
      rw [hm_mod]
      have := (ZMod.intCast_eq_intCast_iff _ _ (p ^ 2)).mpr hpu_mod
      simpa using this
    have hnat_mod : oddChildModP p 1 2 u % p ^ 2 = mul2PowP p 2 j r % p ^ 2 := by
      have hcopZ : IsCoprime (2 : ℤ) ((p ^ 2 : ℕ) : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop2
      have hdiff : ((p ^ 2 : ℕ) : ℤ) ∣
          (2 : ℤ) * ((mul2PowP p 2 j r : ℤ) - (oddChildModP p 1 2 u : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp (by
          push_cast; linear_combination -h1)
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (hcopZ.symm.dvd_of_dvd_mul_left hdiff))
    have hlt_mul : mul2PowP p 2 j r < p ^ 2 := by unfold mul2PowP; exact Nat.mod_lt _ (pow_pos hp.pos 2)
    rwa [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (oddChildModP_mem_loc hp hp_odd
          (by intro h; have := hp.two_le; have := Int.le_of_dvd one_pos h; omega) (by decide))).1,
         Nat.mod_eq_of_lt hlt_mul] at hnat_mod

/-- **First Complete All-Odd-Prime Artin Primitive-Root / Non-Wieferich Positivity Theorem (`0` Axioms):**
For every odd prime `p ≥ 3` and every `α > 0`,
`0 < feketeKrasikovFloor p α ↔ orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`. -/
theorem feketeKrasikovFloor_pos_iff_orderOf_two_mod_p_sq {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) :
    0 < feketeKrasikovFloor p α ↔ orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) := by
  have h : Fact p.Prime := ⟨hp⟩
  have h1 : NeZero p := ⟨hp.ne_zero⟩
  have h2 : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => by
    have := hp.two_le; have := Int.le_of_dvd one_pos h; omega
  have hcop1 : Nat.Coprime 2 p := by simpa [pow_one] using coprime_two_p_pow hp hp_odd 1
  have hcop2 := coprime_two_p_pow hp hp_odd 2
  have hφ2 : Nat.totient (p ^ 2) = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by decide : 0 < 2)]; simp
  have hpos_iff_m1 : 0 < feketeKrasikovFloor p α ↔ 0 < minSyracuseDensity p 1 α 1 := by
    constructor
    · intro hpos
      by_contra hnp
      have h0 : minSyracuseDensity p 1 α 1 = 0 := le_antisymm (not_lt.mp hnp) (minSyracuseDensity_nonneg hp hα)
      obtain ⟨xstar, hx_mem, _, hx_bds, htend⟩ := exists_realising_padic_thread hp hp_odd hc1 hα
      -- Reuse `#645`'s proof: `minSyracuseDensity 1 = 0` implies `∀ M ≥ 1, minSyracuseDensity M = 0`.
      have hne2 := coprimeModP_nonempty hp (by decide : 1 ≤ 2)
      have hall0 : ∀ M : ℕ, 1 ≤ M → minSyracuseDensity p 1 α M = 0 := by
        intro M hM
        rw [minSyracuseDensity_eq_inf' hp] at h0
        obtain ⟨r₀, hr₀, hr₀_eq⟩ := Finset.exists_mem_eq_inf' hne2 (normalizedSyracuseDensity p 1 α 1)
        rw [hr₀_eq] at h0
        have hfail : ¬ ∀ r ∈ coprimeModP p 2, ∃ t : ℕ, 1 ≤ t ∧
            (2 : ZMod p) ^ t * (r : ZMod p) = 1 ∧ (2 : ZMod (p ^ 2)) ^ t * (r : ZMod (p ^ 2)) ≠ 1 := by
          intro hall
          have hp1 := (minSyracuseDensity_one_pos_iff_exists_lift hp hp_odd hα).mpr hall
          rw [minSyracuseDensity_eq_inf' hp, hr₀_eq] at hp1; linarith
        push Not at hfail
        obtain ⟨r₁, hr₁, hr₁_bad⟩ := hfail
        have hrM : r₁ ∈ coprimeModP p (1 + M) := coprimeModP_mem_iff.mpr
          ⟨lt_of_lt_of_le (coprimeModP_mem_iff.mp hr₁).1 (Nat.pow_le_pow_right hp.pos (by omega)),
           (coprimeModP_mem_iff.mp hr₁).2⟩
        have hkl_zero : klLiftIter p 1 α 1 (fun _ => 1) M r₁ = 0 := by
          cases M with
          | zero => omega
          | succ M' =>
              change klCycleSum p 1 (1 + M' + 1) α (klLiftIter p 1 α 1 (fun _ => 1) M') r₁ = 0
              unfold klCycleSum; dsimp only
              have hs : ∑ j ∈ Finset.range (Nat.totient (p ^ (1 + M' + 1))),
                  (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
                    dualCP p 1 (1 + M' + 1) (klLiftIter p 1 α 1 (fun _ => 1) M')
                      (mul2PowP p (1 + M' + 1) j r₁) = 0 :=
                Finset.sum_eq_zero fun j _ => by
                  have hd0 : dualCP p 1 (1 + M' + 1) (klLiftIter p 1 α 1 (fun _ => 1) M')
                      (mul2PowP p (1 + M' + 1) j r₁) = 0 :=
                    Finset.sum_eq_zero fun s hs_mem => by
                      split_ifs with he
                      · exfalso
                        have h2m : (2 : ℤ) * (((p ^ (1 + M' + 1) + 1) / 2 : ℕ) : ℤ) =
                            ((p ^ (1 + M' + 1) : ℕ) : ℤ) + 1 := by
                          exact_mod_cast two_mul_inv2_pow_p hp_odd (k := 1 + M' + 1)
                        have h1 : (oddChildModP p 1 (1 + M' + 1) s : ℤ) ≡
                            ((p : ℤ) * (s : ℤ) + 1) * (((p ^ (1 + M' + 1) + 1) / 2 : ℕ) : ℤ)
                            [ZMOD ((p ^ (1 + M' + 1) : ℕ) : ℤ)] := by
                          rw [oddChildModP_cast_eq 1 hp s]; exact Int.mod_modEq _ _
                        have hdvd2M : ((p ^ 2 : ℕ) : ℤ) ∣ ((p ^ (1 + M' + 1) : ℕ) : ℤ) := by
                          exact_mod_cast Nat.pow_dvd_pow p (by omega : 2 ≤ 1 + M' + 1)
                        have h2 := (h1.mul_left 2).of_dvd hdvd2M
                        rw [show (2 : ℤ) * (((p : ℤ) * (s : ℤ) + 1) * (((p ^ (1 + M' + 1) + 1) / 2 : ℕ) : ℤ)) =
                            ((p : ℤ) * (s : ℤ) + 1) * ((p ^ (1 + M' + 1) : ℕ) : ℤ) +
                              ((p : ℤ) * (s : ℤ) + 1) by linear_combination ((p : ℤ) * (s : ℤ) + 1) * h2m] at h2
                        have h2' : (2 : ℤ) * (mul2PowP p (1 + M' + 1) j r₁ : ℤ) ≡
                            (p : ℤ) * (s : ℤ) + 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
                          rw [← he]
                          exact h2.trans ((Int.modEq_iff_dvd.mpr ⟨-((p : ℤ) * (s : ℤ) + 1), by ring⟩).of_dvd hdvd2M)
                        have h2_z : (2 : ZMod (p ^ 2)) ^ (j + 1) * (r₁ : ZMod (p ^ 2)) =
                            (p : ZMod (p ^ 2)) * (s : ZMod (p ^ 2)) + 1 := by
                          have hm : (mul2PowP p (1 + M' + 1) j r₁ : ZMod (p ^ 2)) =
                              (2 : ZMod (p ^ 2)) ^ j * (r₁ : ZMod (p ^ 2)) := by
                            have hm0 : mul2PowP p (1 + M' + 1) j r₁ ≡ 2 ^ j * r₁ [MOD p ^ 2] :=
                              (Nat.mod_modEq (2 ^ j * r₁) (p ^ (1 + M' + 1))).of_dvd
                                (Nat.pow_dvd_pow p (by omega : 2 ≤ 1 + M' + 1))
                            have hc := (ZMod.natCast_eq_natCast_iff _ _ (p ^ 2)).mpr hm0
                            simpa using hc
                          have hcz := (ZMod.intCast_eq_intCast_iff _ _ (p ^ 2)).mpr h2'
                          have hrew : (2 : ZMod (p ^ 2)) ^ (j + 1) * (r₁ : ZMod (p ^ 2)) =
                              (2 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) ^ j * (r₁ : ZMod (p ^ 2))) := by
                            rw [pow_succ']; ring
                          rw [hrew, ← hm]; simpa using hcz
                        have h2_p : (2 : ZMod p) ^ (j + 1) * (r₁ : ZMod p) = 1 := by
                          have hc := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) h2_z
                          rw [map_mul, map_pow, map_ofNat, map_natCast, map_add, map_mul, map_natCast, map_natCast, map_one,
                              ZMod.natCast_self, zero_mul, zero_add] at hc
                          exact hc
                        have h2_eq1 := hr₁_bad (j + 1) (by omega) h2_p
                        rw [h2_eq1] at h2_z
                        have hd_p2 : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) * (s : ℤ) :=
                          (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp (by
                            push_cast; linear_combination -h2_z)
                        have hd_p : (p : ℤ) ∣ (s : ℤ) := by
                          rw [show ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) by push_cast; ring] at hd_p2
                          exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp hd_p2
                        exact (coprimeModP_mem_iff.mp hs_mem).2
                          (Nat.mod_eq_zero_of_dvd (by exact_mod_cast hd_p))
                      · rfl
                  rw [hd0, mul_zero]
              rw [hs, mul_zero]
        have hle := minSyracuseDensity_le hp (c := 1) (α := α) (M := M) hrM
        unfold normalizedSyracuseDensity at hle; rw [hkl_zero, zero_div] at hle
        exact le_antisymm hle (minSyracuseDensity_nonneg hp hα)
      have hρ0 : feketeKrasikovFloor p α = 0 :=
        le_antisymm (ciSup_le fun M => by
          rw [hall0 M.1 M.2, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by have := M.2; omega)))]) hpos.le
      linarith
    · intro h1
      have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
          (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) :=
        ⟨1, by rintro _ ⟨M, rfl⟩
               exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
                 (minSyracuseDensity_le_one hp hp_odd hc1 hα) (by positivity)⟩
      exact lt_of_lt_of_le (by simpa using h1) (le_ciSup hbdd ⟨1, le_rfl⟩)
  rw [hpos_iff_m1, minSyracuseDensity_one_pos_iff_exists_lift hp hp_odd hα,
      orderOf_two_mod_p_sq_eq_iff_prim_and_non_wieferich hp hp_odd]
  constructor
  · intro hall
    have hord1 : orderOf (2 : ZMod p) = p - 1 := by
      let u1 : (ZMod p)ˣ := ZMod.unitOfCoprime 2 hcop1
      have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
      have hmem_all : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers u1 := fun x => by
        have hx_mem : (x⁻¹ : (ZMod p)ˣ).val.val ∈ coprimeModP p 2 := by
          refine coprimeModP_mem_iff.mpr ⟨lt_of_lt_of_le (ZMod.val_lt _) (by nlinarith [hp.two_le]), ?_⟩
          have hne0 : (x⁻¹ : (ZMod p)ˣ).val ≠ 0 := Units.ne_zero _
          intro hz
          apply hne0
          have hd := (ZMod.natCast_eq_zero_iff (x⁻¹ : (ZMod p)ˣ).val.val p).mpr (Nat.dvd_of_mod_eq_zero hz)
          rw [ZMod.natCast_zmod_val] at hd; exact hd
        obtain ⟨t, _, ht_p, _⟩ := hall _ hx_mem
        have hval_eq : ((x⁻¹ : (ZMod p)ˣ).val.val : ZMod p) = (x⁻¹ : (ZMod p)ˣ).val := ZMod.natCast_zmod_val _
        rw [hval_eq] at ht_p
        have hu_eq : u1 ^ t * x⁻¹ = 1 := Units.ext (by
          rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one]
          change (2 : ZMod p) ^ t * (x⁻¹ : (ZMod p)ˣ).val = 1
          exact ht_p)
        have hxt : x = u1 ^ t := calc x = 1 * x := (one_mul x).symm
          _ = (u1 ^ t * x⁻¹) * x := by rw [hu_eq]
          _ = u1 ^ t := by simp
        exact ⟨(t : ℤ), by simpa using hxt.symm⟩
      have htop : Subgroup.zpowers u1 = ⊤ := eq_top_iff.mpr fun x _ => hmem_all x
      have hcz := Nat.card_zpowers u1
      rw [htop, Subgroup.card_top, Nat.card_eq_fintype_card, hcard] at hcz
      have hord_u1 : orderOf (2 : ZMod p) = orderOf u1 := by
        have h : orderOf (u1 : ZMod p) = orderOf u1 := orderOf_units
        simpa [u1, ZMod.coe_unitOfCoprime] using h
      rw [hord_u1, hcz]
    refine ⟨hord1, fun hwie => ?_⟩
    set r₀ : ℕ := (p ^ 2 + 1) / 2
    have h2r0 : 2 * r₀ = p ^ 2 + 1 := two_mul_inv2_pow_p hp_odd (k := 2)
    have hr0_mem : r₀ ∈ coprimeModP p 2 := by
      refine coprimeModP_mem_iff.mpr ⟨by have := hp.two_le; nlinarith, fun hz => ?_⟩
      have hpd : p ∣ r₀ := Nat.dvd_of_mod_eq_zero hz
      have hpd2 : p ∣ p ^ 2 + 1 := h2r0 ▸ dvd_mul_of_dvd_right hpd 2
      have := Nat.le_of_dvd one_pos ((Nat.dvd_add_right (dvd_pow_self p (by decide : 2 ≠ 0))).mp hpd2)
      have := hp.two_le; omega
    obtain ⟨t, ht1, ht_p, ht_p2⟩ := hall r₀ hr0_mem
    have h2r0_z2 : (2 : ZMod (p ^ 2)) * (r₀ : ZMod (p ^ 2)) = 1 := by
      have : ((2 * r₀ : ℕ) : ZMod (p ^ 2)) = ((p ^ 2 + 1 : ℕ) : ZMod (p ^ 2)) := congrArg Nat.cast h2r0
      simpa [Nat.cast_add] using this
    have h2r0_z1 : (2 : ZMod p) * (r₀ : ZMod p) = 1 := by
      have hc := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) h2r0_z2
      rw [map_mul, map_ofNat, map_natCast, map_one] at hc; exact hc
    have ht_sub : (2 : ZMod p) ^ (t - 1) = 1 := by
      have hrew : (2 : ZMod p) ^ t * (r₀ : ZMod p) = (2 : ZMod p) ^ (t - 1) * ((2 : ZMod p) * (r₀ : ZMod p)) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
        ring
      rwa [hrew, h2r0_z1, mul_one] at ht_p
    rcases (hord1 ▸ orderOf_dvd_of_pow_eq_one ht_sub) with ⟨q, hq⟩
    have h2sub_p2 : (2 : ZMod (p ^ 2)) ^ (t - 1) = 1 := by rw [hq, pow_mul, hwie, one_pow]
    apply ht_p2
    have hrew : (2 : ZMod (p ^ 2)) ^ t * (r₀ : ZMod (p ^ 2)) =
        (2 : ZMod (p ^ 2)) ^ (t - 1) * ((2 : ZMod (p ^ 2)) * (r₀ : ZMod (p ^ 2))) := by
      have : (2 : ZMod (p ^ 2)) ^ t = (2 : ZMod (p ^ 2)) ^ (t - 1) * 2 := by
        have ht1' : t = (t - 1) + 1 := by omega
        calc (2 : ZMod (p ^ 2)) ^ t = (2 : ZMod (p ^ 2)) ^ ((t - 1) + 1) := by rw [← ht1']
          _ = (2 : ZMod (p ^ 2)) ^ (t - 1) * 2 := pow_succ (2 : ZMod (p ^ 2)) (t - 1)
      rw [this, mul_assoc]
    rw [hrew, h2r0_z2, mul_one, h2sub_p2]
  · rintro ⟨hord1, hnw⟩ r hr
    have hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) :=
      (orderOf_two_mod_p_sq_eq_iff_prim_and_non_wieferich hp hp_odd).mpr ⟨hord1, hnw⟩
    let u2 : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime 2 hcop2
    have hord_u2 : orderOf u2 = p * (p - 1) := by
      have h : orderOf (u2 : ZMod (p ^ 2)) = orderOf u2 := orderOf_units
      have hval : (u2 : ZMod (p ^ 2)) = 2 := by simp [u2, ZMod.coe_unitOfCoprime]
      rw [hval] at h
      exact h.symm.trans hord2
    have hcard_u2 : Nat.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, hφ2]
    have htop : Subgroup.zpowers u2 = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_u2, hcard_u2])
    have hr_cop : Nat.Coprime r (p ^ 2) :=
      ((hp.coprime_iff_not_dvd).mpr (fun hd => (coprimeModP_mem_iff.mp hr).2 (Nat.mod_eq_zero_of_dvd hd))).symm.pow_right 2
    have h1p_cop : Nat.Coprime (1 + p) (p ^ 2) :=
      ((hp.coprime_iff_not_dvd).mpr fun hd => by
        have := Nat.le_of_dvd one_pos ((Nat.dvd_add_left dvd_rfl).mp hd)
        have := hp.two_le; omega).symm.pow_right 2
    let target : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime (1 + p) h1p_cop * (ZMod.unitOfCoprime r hr_cop)⁻¹
    have ht_mem : target ∈ Subgroup.zpowers u2 := by rw [htop]; trivial
    rcases ht_mem with ⟨z, hz⟩
    set D : ℕ := p * (p - 1)
    have hD_pos : 1 ≤ D := mul_pos hp.pos (by have := hp.two_le; omega)
    set t : ℕ := (z % (D : ℤ)).toNat + D
    have hzt : u2 ^ t = target := by
      have hpowD : u2 ^ D = 1 := by rw [← hord_u2]; exact pow_orderOf_eq_one u2
      have h1 : u2 ^ (t : ℤ) = u2 ^ z := by
        have hnn : 0 ≤ z % (D : ℤ) := Int.emod_nonneg z (by exact_mod_cast (by omega : D ≠ 0))
        have ht_eq : (t : ℤ) = z % (D : ℤ) + (D : ℤ) := by
          dsimp [t]; rw [Int.toNat_of_nonneg hnn]
        rw [ht_eq, zpow_add, zpow_natCast, hpowD, mul_one]
        have hdiv := Int.emod_add_mul_ediv z (D : ℤ)
        conv_rhs => rw [← hdiv]
        rw [zpow_add, zpow_mul, zpow_natCast, hpowD, one_zpow, mul_one]
      simpa [zpow_natCast] using h1.trans hz
    have hprod_p2 : (2 : ZMod (p ^ 2)) ^ t * (r : ZMod (p ^ 2)) = (1 + p : ℕ) := by
      have h1 := congrArg (fun x : (ZMod (p ^ 2))ˣ => (x * ZMod.unitOfCoprime r hr_cop).val) hzt
      have hrhs : target * ZMod.unitOfCoprime r hr_cop = ZMod.unitOfCoprime (1 + p) h1p_cop := by
        dsimp [target]; rw [mul_assoc, inv_mul_cancel, mul_one]
      rw [hrhs] at h1
      simp [u2, ZMod.coe_unitOfCoprime] at h1 ⊢; exact h1
    refine ⟨t, by omega, ?_, ?_⟩
    · have hc := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) hprod_p2
      rw [map_mul, map_pow, map_ofNat, map_natCast, map_natCast] at hc
      simpa [Nat.cast_add] using hc
    · rw [hprod_p2]; intro heq
      have h0 : (p : ZMod (p ^ 2)) = 0 := by
        have := congrArg (fun x => x - 1) heq; simpa [Nat.cast_add] using this
      have hd := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp h0
      have := Nat.le_of_dvd hp.pos hd
      have := hp.two_le; nlinarith

/-! ## 3. Quantitative Lower Bound, Certified Prime Instances, & `#647` Bundle -/

/-- Explicit closed-form positive lower bound on `feketeKrasikovFloor p α` for every
non-Wieferich primitive-root odd prime `p`. -/
theorem feketeKrasikovFloor_explicit_lower_bound {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) :
    let D := Nat.totient (p ^ 2)
    ((p : ℝ) / 2) ^ α * (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) /
        ((1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) * kirchhoffLamP p α) ≤
      feketeKrasikovFloor p α := by
  intro D
  have h : Fact p.Prime := ⟨hp⟩
  have h1 : NeZero p := ⟨hp.ne_zero⟩
  have h2 : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hD_pos : 1 ≤ D := Nat.totient_pos.mpr (pow_pos hp.pos 2)
  have hfac_pos : 0 < 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := by
    have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by nlinarith : -((D : ℕ) : ℝ) * α < 0)]
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => by
    have := hp.two_le; have := Int.le_of_dvd one_pos h; omega
  have hcop2 := coprime_two_p_pow hp hp_odd 2
  have hφ2 : D = p * (p - 1) := by dsimp [D]; rw [Nat.totient_prime_pow hp (by decide : 0 < 2)]; simp
  have hp2_pos : (0 : ℝ) < (p : ℝ) / 2 := div_pos (by exact_mod_cast hp.pos) (by norm_num)
  have hne := coprimeModP_nonempty hp (by decide : 1 ≤ 2)
  have hmin1_lb : ((p : ℝ) / 2) ^ α * (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) /
        ((1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) * kirchhoffLamP p α) ≤
      minSyracuseDensity p 1 α 1 := by
    rw [minSyracuseDensity_eq_inf' hp]
    refine (Finset.le_inf'_iff hne _).mpr fun r hr => ?_
    unfold normalizedSyracuseDensity; rw [pow_one, show ((p : ℝ) / 2) ^ α * (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) /
        ((1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) * kirchhoffLamP p α) =
      (((p : ℝ) / 2) ^ α * (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) / (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))) /
        kirchhoffLamP p α by rw [div_div]]
    refine div_le_div_of_nonneg_right ?_ hlam_pos.le
    -- Direct generator witness: `2^t * r = 1 + p` in `(ZMod (p^2))ˣ`, so `j = (t - 1) % D < D` hits `u = 1`.
    let u2 : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime 2 hcop2
    have hord_u2 : orderOf u2 = D := by
      have h : orderOf (u2 : ZMod (p ^ 2)) = orderOf u2 := orderOf_units
      have hval : (u2 : ZMod (p ^ 2)) = 2 := by simp [u2, ZMod.coe_unitOfCoprime]
      rw [hval] at h; rw [hφ2]; exact h.symm.trans hord
    have htop : Subgroup.zpowers u2 = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_u2, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient])
    have hr_cop : Nat.Coprime r (p ^ 2) :=
      ((hp.coprime_iff_not_dvd).mpr (fun hd => (coprimeModP_mem_iff.mp hr).2 (Nat.mod_eq_zero_of_dvd hd))).symm.pow_right 2
    have h1p_cop : Nat.Coprime (1 + p) (p ^ 2) :=
      ((hp.coprime_iff_not_dvd).mpr fun hd => by
        have := Nat.le_of_dvd one_pos ((Nat.dvd_add_left dvd_rfl).mp hd); have := hp.two_le; omega).symm.pow_right 2
    let target : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime (1 + p) h1p_cop * (ZMod.unitOfCoprime r hr_cop)⁻¹
    rcases (show target ∈ Subgroup.zpowers u2 by rw [htop]; trivial) with ⟨z, hz⟩
    set j : ℕ := ((z - 1) % (D : ℤ)).toNat
    have hj_lt : j < D := by
      have hD_neZ : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
      have hD_posZ : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD_pos
      have hnn := Int.emod_nonneg (z - 1) hD_neZ
      have hlt := Int.emod_lt_of_pos (z - 1) hD_posZ
      exact_mod_cast (by rw [Int.toNat_of_nonneg hnn]; exact hlt : (j : ℤ) < (D : ℤ))
    have hpowD : u2 ^ D = 1 := by rw [← hord_u2]; exact pow_orderOf_eq_one u2
    have h2j_eq : (2 : ZMod (p ^ 2)) * (mul2PowP p 2 j r : ZMod (p ^ 2)) = (1 + p : ℕ) := by
      have hz_j : u2 ^ (j + 1) = target := by
        have hD_neZ : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
        have hnn := Int.emod_nonneg (z - 1) hD_neZ
        have h1 : u2 ^ (j : ℤ) = u2 ^ (z - 1) := by
          rw [show (j : ℤ) = (z - 1) % (D : ℤ) from Int.toNat_of_nonneg hnn]
          conv_rhs => rw [← Int.emod_add_mul_ediv (z - 1) (D : ℤ)]
          rw [zpow_add, zpow_mul, zpow_natCast, hpowD, one_zpow, mul_one]
        have h2 : u2 ^ ((j : ℤ) + 1) = u2 ^ z := by rw [zpow_add_one, h1, ← zpow_add_one]; congr 1; ring
        have hcast : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; rfl
        exact_mod_cast hcast.symm ▸ h2.trans hz
      have hprod : (2 : ZMod (p ^ 2)) ^ (j + 1) * (r : ZMod (p ^ 2)) = (1 + p : ℕ) := by
        have h1 := congrArg (fun x : (ZMod (p ^ 2))ˣ => (x * ZMod.unitOfCoprime r hr_cop).val) hz_j
        rw [show target * ZMod.unitOfCoprime r hr_cop = ZMod.unitOfCoprime (1 + p) h1p_cop by
          dsimp [target]; rw [mul_assoc, inv_mul_cancel, mul_one]] at h1
        simp [u2, ZMod.coe_unitOfCoprime] at h1 ⊢; exact h1
      have hm : (mul2PowP p 2 j r : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) ^ j * (r : ZMod (p ^ 2)) := by
        unfold mul2PowP; simp
      rw [hm, ← mul_assoc, ← pow_succ', hprod]
    have hchild1 : oddChildModP p 1 2 1 = mul2PowP p 2 j r := by
      have h2m : (2 : ℤ) * (((p ^ 2 + 1) / 2 : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) + 1 := by
        exact_mod_cast two_mul_inv2_pow_p hp_odd (k := 2)
      have hc_z : (2 : ZMod (p ^ 2)) * (oddChildModP p 1 2 1 : ZMod (p ^ 2)) = (1 + p : ℕ) := by
        have h1 : (oddChildModP p 1 2 1 : ℤ) ≡
            ((p : ℤ) * 1 + 1) * (((p ^ 2 + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
          rw [oddChildModP_cast_eq 1 hp 1]; exact Int.mod_modEq _ _
        have h2 := h1.mul_left 2
        rw [show (2 : ℤ) * (((p : ℤ) * 1 + 1) * (((p ^ 2 + 1) / 2 : ℕ) : ℤ)) =
            ((p : ℤ) + 1) * ((p ^ 2 : ℕ) : ℤ) + ((p : ℤ) + 1) by linear_combination ((p : ℤ) + 1) * h2m] at h2
        have h3_int : (2 : ℤ) * (oddChildModP p 1 2 1 : ℤ) ≡ (p : ℤ) + 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)] :=
          h2.trans (Int.modEq_iff_dvd.mpr ⟨-((p : ℤ) + 1), by push_cast; ring⟩)
        have h3 := (ZMod.intCast_eq_intCast_iff _ _ (p ^ 2)).mpr h3_int
        have h4 : (2 : ZMod (p ^ 2)) * (oddChildModP p 1 2 1 : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) + 1 := by
          push_cast at h3; exact h3
        rw [Nat.cast_add, Nat.cast_one, add_comm]; exact h4
      have hdiff : ((p ^ 2 : ℕ) : ℤ) ∣
          (2 : ℤ) * ((mul2PowP p 2 j r : ℤ) - (oddChildModP p 1 2 1 : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp (by
          push_cast; linear_combination h2j_eq - hc_z)
      have hcopZ : IsCoprime ((p ^ 2 : ℕ) : ℤ) (2 : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by change Nat.Coprime (p ^ 2) 2; exact hcop2.symm)
      have hnat : oddChildModP p 1 2 1 % p ^ 2 = mul2PowP p 2 j r % p ^ 2 :=
        Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr
          (hcopZ.dvd_of_dvd_mul_left hdiff))
      have hlt_c : oddChildModP p 1 2 1 < p ^ 2 :=
        (coprimeModP_mem_iff.mp (oddChildModP_mem_loc (k := 2) hp hp_odd hc1 (by decide))).1
      have hlt_m : mul2PowP p 2 j r < p ^ 2 := by unfold mul2PowP; exact Nat.mod_lt _ (pow_pos hp.pos 2)
      rwa [Nat.mod_eq_of_lt hlt_c, Nat.mod_eq_of_lt hlt_m] at hnat
    have hu1_mem : (1 : ℕ) ∈ coprimeModP p 1 := coprimeModP_mem_iff.mpr
      ⟨by rw [pow_one]; have := hp.two_le; omega, by rw [Nat.mod_eq_of_lt (by have := hp.two_le; omega)]; decide⟩
    have hdual_ge1 : (1 : ℝ) ≤ dualCP p 1 2 (fun _ => 1) (mul2PowP p 2 j r) := by
      unfold dualCP
      calc (1 : ℝ) = (if oddChildModP p 1 2 1 = mul2PowP p 2 j r then (1 : ℝ) else 0) := by simp [hchild1]
        _ ≤ _ := Finset.single_le_sum (f := fun v => if oddChildModP p 1 2 v = mul2PowP p 2 j r then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hu1_mem
    change ((p : ℝ) / 2) ^ α * (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) / (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) ≤
      klCycleSum p 1 2 α (fun _ => 1) r
    unfold klCycleSum; dsimp only
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hfac_pos.le)
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun s => (2 : ℝ) ^ (-((s : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
        dualCP p 1 2 (fun _ => 1) (mul2PowP p 2 s r))
      (fun _ _ => mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hp2_pos.le _))
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)) (Finset.mem_range.mpr hj_lt))
    have h2le : (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have hjD : (j : ℝ) ≤ (D : ℝ) := by exact_mod_cast hj_lt.le
        have hmul := mul_le_mul_of_nonneg_right hjD hα.le
        linarith)
    calc ((p : ℝ) / 2) ^ α * (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)
        = (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * 1 := by ring
      _ ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            dualCP p 1 2 (fun _ => 1) (mul2PowP p 2 j r) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hp2_pos.le _))
            hdual_ge1 zero_le_one (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hp2_pos.le _))
  have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) :=
    ⟨1, by rintro _ ⟨M, rfl⟩
           exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
             (minSyracuseDensity_le_one hp hp_odd hc1 hα) (by positivity)⟩
  have hstep_sup : minSyracuseDensity p 1 α 1 ≤ feketeKrasikovFloor p α := by
    have h1 := le_ciSup hbdd ⟨1, le_rfl⟩
    change minSyracuseDensity p 1 α 1 ^ ((1 : ℝ) / (1 : ℝ)) ≤ feketeKrasikovFloor p α at h1
    simpa only [div_one, Real.rpow_one] using h1
  exact hmin1_lb.trans hstep_sup

/-- **Certified Positive & Zero Prime Instances (`p ∈ {3, 5, 11, 13}` vs. `{7, 17, 23, 31}`, `0` Axioms).** -/
theorem feketeKrasikovFloor_certified_primes {α : ℝ} (hα : 0 < α) :
    (0 < feketeKrasikovFloor 3 α ∧ 0 < feketeKrasikovFloor 5 α ∧
      0 < feketeKrasikovFloor 11 α ∧ 0 < feketeKrasikovFloor 13 α) ∧
    (feketeKrasikovFloor 7 α = 0 ∧ feketeKrasikovFloor 17 α = 0 ∧
      feketeKrasikovFloor 23 α = 0 ∧ feketeKrasikovFloor 31 α = 0) := by
  have hpos_p : ∀ {p : ℕ}, p.Prime → p % 2 = 1 →
      orderOf (2 : ZMod p) = p - 1 → (2 : ZMod (p ^ 2)) ^ (p - 1) ≠ 1 → 0 < feketeKrasikovFloor p α :=
    fun hp hpo h1 h2 => (feketeKrasikovFloor_pos_iff_orderOf_two_mod_p_sq hp hpo hα).mpr
      ((orderOf_two_mod_p_sq_eq_iff_prim_and_non_wieferich hp hpo).mpr ⟨h1, h2⟩)
  have hzero_p : ∀ {p : ℕ}, p.Prime → p % 2 = 1 →
      orderOf (2 : ZMod p) ≠ p - 1 → feketeKrasikovFloor p α = 0 := fun {p} hp hpo hne => by
    have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => by
      have := hp.two_le; have := Int.le_of_dvd one_pos h; omega
    have hbdd_p : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
        (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) :=
      ⟨1, by rintro _ ⟨M, rfl⟩
             exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
               (minSyracuseDensity_le_one hp hpo hc1 hα) (by positivity)⟩
    have hnn : 0 ≤ feketeKrasikovFloor p α := by
      have h1 := le_ciSup hbdd_p ⟨1, le_rfl⟩
      exact le_trans (Real.rpow_nonneg (minSyracuseDensity_nonneg hp hα) _) h1
    by_contra hz
    have hord := (orderOf_two_mod_p_sq_eq_iff_prim_and_non_wieferich hp hpo).mp
      ((feketeKrasikovFloor_pos_iff_orderOf_two_mod_p_sq hp hpo hα).mp (lt_of_le_of_ne hnn (Ne.symm hz)))
    exact hne hord.1
  have hord_eq : ∀ {p : ℕ}, 2 ≤ p → (2 : ZMod p) ^ (p - 1) = 1 →
      (∀ d : ℕ, 1 ≤ d → d < p - 1 → d ∣ (p - 1) → (2 : ZMod p) ^ d ≠ 1) →
      orderOf (2 : ZMod p) = p - 1 := fun {p} hp2 hpow hmin => by
    have hdvd : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < orderOf (2 : ZMod p) := Nat.pos_of_dvd_of_pos hdvd (by omega)
    exact le_antisymm (Nat.le_of_dvd (by omega) hdvd)
      (by by_contra hlt; push Not at hlt; exact hmin _ hpos hlt hdvd (pow_orderOf_eq_one _))
  refine ⟨⟨hpos_p (by decide) (by decide) (hord_eq (by decide) (by decide) (by decide)) (by decide),
           hpos_p (by decide) (by decide) (hord_eq (by decide) (by decide) (by decide)) (by decide),
           hpos_p (by decide) (by decide) (hord_eq (by decide) (by decide) (by decide)) (by decide),
           hpos_p (by decide) (by decide) (hord_eq (by decide) (by decide) (by decide)) (by decide)⟩,
          ⟨hzero_p (by decide) (by decide) (fun h => by
             have hpow : (2 : ZMod 7) ^ 3 = 1 := by decide
             have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hpow)
             rw [h] at hle; omega),
           hzero_p (by decide) (by decide) (fun h => by
             have hpow : (2 : ZMod 17) ^ 8 = 1 := by decide
             have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hpow)
             rw [h] at hle; omega),
           hzero_p (by decide) (by decide) (fun h => by
             have hpow : (2 : ZMod 23) ^ 11 = 1 := by decide
             have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hpow)
             rw [h] at hle; omega),
           hzero_p (by decide) (by decide) (fun h => by
             have hpow : (2 : ZMod 31) ^ 5 = 1 := by decide
             have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hpow)
             rw [h] at hle; omega)⟩⟩

/-- **Principal `#647` Bundle (`0` Axioms, Honest Scope).** -/
theorem krasikov_two_map_collatz_transfer_word_bridge_and_primitive_root_core :
    (∀ (p : ℕ) (c : ℤ) (α μ : ℝ), p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α → 0 < μ →
      ((∃ ν : ℕ → ℕ → ℝ, IsProjectiveProbSystem p ν ∧ IsSubEigenSystem p c α μ ν) ↔
       (∃ σ : ℕ → ℕ → ℝ, IsProjectiveProbSystem p σ ∧ IsTwoMapCollatzSubMeasure p c α μ σ))) ∧
    (∀ (p : ℕ) (c : ℤ) (α μ : ℝ) (n r : ℕ), p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) →
      r ∈ coprimeModP p (1 + n) →
      twoMapCollatzIter p c α μ 1 (fun _ => 1) n r =
        ∑ w : Fin n → Bool,
          (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) * ((p : ℝ) ^ α / μ) ^ wordOnes (List.ofFn w) *
            (if exactWordShell p c (List.ofFn w) r then 1 else 0)) ∧
    (∀ (p : ℕ) (α : ℝ), p.Prime → p % 2 = 1 → 0 < α →
      (0 < feketeKrasikovFloor p α ↔ orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))) ∧
    (∀ (α : ℝ), 0 < α →
      (0 < feketeKrasikovFloor 3 α ∧ 0 < feketeKrasikovFloor 5 α ∧
        0 < feketeKrasikovFloor 11 α ∧ 0 < feketeKrasikovFloor 13 α) ∧
      (feketeKrasikovFloor 7 α = 0 ∧ feketeKrasikovFloor 17 α = 0 ∧
        feketeKrasikovFloor 23 α = 0 ∧ feketeKrasikovFloor 31 α = 0)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ _ _ _ hp hpo hc hα hμ => profinite_subeigen_iff_two_map_collatz_transfer hp hpo hc hα hμ,
   fun _ _ _ _ n r hp hpo hc hr => twoMapCollatzIter_eq_word_sum hp hpo hc n r hr,
   fun _ _ hp hpo hα => feketeKrasikovFloor_pos_iff_orderOf_two_mod_p_sq hp hpo hα,
   fun _ hα => feketeKrasikovFloor_certified_primes hα,
   ⟨false, rfl⟩⟩

end

end CollatzAnalytic.KrasikovTwoMapWordBridgeAndPrimitiveRootCore

/- APAF Bioinformatics | KrasikovTwoMapWordBridgeAndPrimitiveRootCore.lean | Approved | 2026-12-24 -/
