/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
import CollatzAnalytic.DoobMaximalTopShellInjectivityAndLiminfAlphaOneCore
import CollatzSynthesis.StationaryL2PolyBound
import CollatzSynthesis.DoubleExpStationaryLp

/-!
# Exact Equivalence `towerEigVec = 7 * 3^k * syracIterDist` & Unconditional `$L^p$` / Orlicz Bounds (`Track 59A`, `#421`)

Connects the backward-tree Perron eigenvector tower `towerEigVec k` directly to Tao's stationary
forward-Syracuse pushforward distribution `syracIterDist k k` on `ZMod (3 ^ k)`:

1. **`syracIterDist_zero_of_dvd_three` & `towerEigVec_eq_seven_mul_three_pow_syracIterDist`:**
   Proves unconditionally for every `k ≥ 1` and `r : ℕ`:
   `towerEigVec k r = 7 * (3 : ℝ) ^ k * syracIterDist k k (r : ZMod (3 ^ k))`.
2. **`unconditional_towerEigVec_l2_poly_bound`:**
   Imports `CollatzSynthesis.Tier3BClosure.stationary_l2_poly_bound` (`0` premises) to yield
   `coprimeMean k (fun r => (towerEigVec k r) ^ 2) ≤ 1617 * (k + 1) ^ 5` for all `k ≥ 1`.
3. **`unconditional_towerEigVec_lp_uniform_bound` & `unconditional_towerEigVec_orlicz_llogl_uniform_bound` (`#421`):**
   Imports `CollatzSynthesis.Tier3BClosure.unconditional_stationary_lp_uniform_bound` (`0` premises)
   to prove uniform `k`-independent `$L^p$` (`1 < p < 2`) and `$L \log L$` Orlicz boundedness of
   `towerEigVec k` across the entire infinite tower.
-/

namespace CollatzAnalytic.TowerSyracIterDistEquivalenceAndLpMomentCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore
open CollatzSynthesis.Tier3BClosure

/-! ## 1. `3`-Coprimality of `syracIterOffset` & Vanishing of `syracIterDist` on `3 ℤ` -/

private lemma syracIterOffset_not_dvd_three_of_pos {k : ℕ} (hk : 1 ≤ k) :
    ∀ {l : List ℕ}, 1 ≤ l.length →
      (projMod3Pow k 1 hk (syracIterOffset (halfMod3Pow k) l)) ≠ 0 := by
  intro l hl
  have := neZero_three_pow 1
  have : Fact (1 < 3 ^ 1) := ⟨by decide⟩
  cases l with
  | nil => simp at hl
  | cons a l' =>
      rw [syracIterOffset_cons, map_mul, map_pow, projMod3Pow_halfMod3Pow,
        map_add, map_one, map_mul, map_ofNat]
      have h3 : (3 : ZMod (3 ^ 1)) = 0 := by decide
      have hh : halfMod3Pow 1 = 2 := by decide
      rw [h3, hh, zero_mul, add_zero, mul_one]
      have hunit : IsUnit ((2 : ZMod (3 ^ 1)) ^ a) :=
        ((ZMod.isUnit_iff_coprime 2 (3 ^ 1)).mpr (by decide)).pow a
      exact hunit.ne_zero

theorem syracIterDist_zero_of_dvd_three {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    {r : ℕ} (hr : r % 3 = 0) :
    syracIterDist m k (r : ZMod (3 ^ k)) = 0 := by
  rw [syracIterDist_eq_of_le hkm]
  unfold syracIterDist
  have h1 : ∀ l : List ℕ, l.length = k → (∀ a ∈ l, 1 ≤ a) →
      (if syracIterOffset (halfMod3Pow k) l = (r : ZMod (3 ^ k)) then (1 : ℝ) else 0) = 0 := by
    intro l hlen _
    have hne : syracIterOffset (halfMod3Pow k) l ≠ (r : ZMod (3 ^ k)) := by
      intro heq
      have hproj := congrArg (projMod3Pow k 1 hk) heq
      have hr0 : projMod3Pow k 1 hk (r : ZMod (3 ^ k)) = 0 := by
        rw [map_natCast, ← Nat.mod_add_div r 3, hr, zero_add]
        push_cast
        have h3 : (3 : ZMod (3 ^ 1)) = 0 := by decide
        simp [h3]
      rw [hr0] at hproj
      exact syracIterOffset_not_dvd_three_of_pos hk (by omega) hproj
    simp [hne]
  rw [geomRealTupleExpect_congr_len k _ (fun _ => 0) h1]
  have h0 : geomRealTupleExpect k (fun _ => (0 : ℝ) * 1) = 0 := by
    rw [geomRealTupleExpect_mul_left, zero_mul]
  simpa using h0

/-! ## 2. Exact Identity `towerEigVec k r = 7 * 3^k * syracIterDist k k r` -/

private lemma geomRealExpect_shift_split {g : ℕ → ℝ} (B : ℝ) (hg : ∀ a, 1 ≤ a → |g a| ≤ B) :
    geomRealExpect g = (1 / 2 : ℝ) * g 1 + (1 / 2 : ℝ) * geomRealExpect (fun a => g (a + 1)) := by
  unfold geomRealExpect
  have hs : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * g (j + 1)) :=
    summable_geomRealExpect_of_bounded B hg
  rw [hs.tsum_eq_zero_add]
  have h0 : (1 / 2 : ℝ) ^ (0 + 1) * g (0 + 1) = (1 / 2 : ℝ) * g 1 := by simp
  have htail : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1 + 1) * g (j + 1 + 1)) =
      (1 / 2 : ℝ) * ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * g (j + 1 + 1) := by
    rw [← tsum_mul_left]
    refine congrArg tsum (funext fun j => ?_)
    rw [pow_succ']
    ring
  rw [h0, htail]

private lemma geomRealTupleExpect_syracDist_doubling (k r : ℕ) :
    syracIterDist (k + 1) (k + 1) (r : ZMod (3 ^ (k + 1))) -
      (1 / 2 : ℝ) * syracIterDist (k + 1) (k + 1) ((2 * r : ℕ) : ZMod (3 ^ (k + 1))) =
      (1 / 2 : ℝ) * geomRealTupleExpect k (fun l =>
        if halfMod3Pow (k + 1) * (1 + 3 * syracIterOffset (halfMod3Pow (k + 1)) l) =
            (r : ZMod (3 ^ (k + 1)))
        then 1 else 0) := by
  have hrhs_unfold : syracIterDist (k + 1) (k + 1) (r : ZMod (3 ^ (k + 1))) =
      geomRealExpect (fun a => geomRealTupleExpect k (fun l =>
        if syracIterOffset (halfMod3Pow (k + 1)) (a :: l) = (r : ZMod (3 ^ (k + 1)))
        then 1 else 0)) := rfl
  have h2r_unfold : syracIterDist (k + 1) (k + 1) ((2 * r : ℕ) : ZMod (3 ^ (k + 1))) =
      geomRealExpect (fun a => geomRealTupleExpect k (fun l =>
        if syracIterOffset (halfMod3Pow (k + 1)) (a :: l) = ((2 * r : ℕ) : ZMod (3 ^ (k + 1)))
        then 1 else 0)) := rfl
  have hbd : ∀ a : ℕ, 1 ≤ a →
      |geomRealTupleExpect k (fun l =>
        if syracIterOffset (halfMod3Pow (k + 1)) (a :: l) = (r : ZMod (3 ^ (k + 1)))
        then (1 : ℝ) else 0)| ≤ 1 := fun a _ => by
    have hnn : 0 ≤ geomRealTupleExpect k (fun l =>
        if syracIterOffset (halfMod3Pow (k + 1)) (a :: l) = (r : ZMod (3 ^ (k + 1)))
        then (1 : ℝ) else 0) :=
      geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
    have hle : geomRealTupleExpect k (fun l =>
        if syracIterOffset (halfMod3Pow (k + 1)) (a :: l) = (r : ZMod (3 ^ (k + 1)))
        then (1 : ℝ) else 0) ≤ 1 :=
      geomRealTupleExpect_le_const k 1 (by norm_num) _ fun _ _ _ =>
        ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩
    rw [abs_of_nonneg hnn]
    exact hle
  have hsplit := geomRealExpect_shift_split 1 hbd
  have hshift_eq : geomRealExpect (fun a => geomRealTupleExpect k (fun l =>
      if syracIterOffset (halfMod3Pow (k + 1)) ((a + 1) :: l) = (r : ZMod (3 ^ (k + 1)))
      then (1 : ℝ) else 0)) =
      syracIterDist (k + 1) (k + 1) ((2 * r : ℕ) : ZMod (3 ^ (k + 1))) := by
    rw [h2r_unfold]
    congr 1; funext a
    refine geomRealTupleExpect_congr_len k _ _ fun l _ _ => ?_
    have hiff : syracIterOffset (halfMod3Pow (k + 1)) ((a + 1) :: l) = (r : ZMod (3 ^ (k + 1))) ↔
        syracIterOffset (halfMod3Pow (k + 1)) (a :: l) = ((2 * r : ℕ) : ZMod (3 ^ (k + 1))) := by
      simp only [syracIterOffset_cons]
      have hmul2 : (2 : ZMod (3 ^ (k + 1))) * halfMod3Pow (k + 1) = 1 := two_mul_halfMod3Pow (k + 1)
      have hhalf2 : halfMod3Pow (k + 1) * (2 : ZMod (3 ^ (k + 1))) = 1 := by
        rw [mul_comm, hmul2]
      constructor
      · intro h
        have h2 := congrArg (fun z => (2 : ZMod (3 ^ (k + 1))) * z) h
        calc halfMod3Pow (k + 1) ^ a * (1 + 3 * syracIterOffset (halfMod3Pow (k + 1)) l)
            = (2 * halfMod3Pow (k + 1)) *
                (halfMod3Pow (k + 1) ^ a * (1 + 3 * syracIterOffset (halfMod3Pow (k + 1)) l)) := by
              rw [hmul2, one_mul]
          _ = 2 * (halfMod3Pow (k + 1) ^ (a + 1) * (1 + 3 * syracIterOffset (halfMod3Pow (k + 1)) l)) := by
              rw [pow_succ' (halfMod3Pow (k + 1)) a]; ring
          _ = 2 * (r : ZMod (3 ^ (k + 1))) := h2
          _ = ((2 * r : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; ring
      · intro h
        have h2 := congrArg (fun z => halfMod3Pow (k + 1) * z) h
        calc halfMod3Pow (k + 1) ^ (a + 1) * (1 + 3 * syracIterOffset (halfMod3Pow (k + 1)) l)
            = halfMod3Pow (k + 1) *
                (halfMod3Pow (k + 1) ^ a * (1 + 3 * syracIterOffset (halfMod3Pow (k + 1)) l)) := by
              rw [pow_succ' (halfMod3Pow (k + 1)) a, mul_assoc]
          _ = halfMod3Pow (k + 1) * ((2 * r : ℕ) : ZMod (3 ^ (k + 1))) := h2
          _ = (halfMod3Pow (k + 1) * 2) * (r : ZMod (3 ^ (k + 1))) := by push_cast; ring
          _ = (r : ZMod (3 ^ (k + 1))) := by rw [hhalf2, one_mul]
    by_cases hp : syracIterOffset (halfMod3Pow (k + 1)) ((a + 1) :: l) = (r : ZMod (3 ^ (k + 1)))
    · have hq := hiff.mp hp
      simp [hp, hq]
    · have hq : syracIterOffset (halfMod3Pow (k + 1)) (a :: l) ≠ ((2 * r : ℕ) : ZMod (3 ^ (k + 1))) :=
        fun hq => hp (hiff.mpr hq)
      simp only [hp, hq, ↓reduceIte]
  rw [hrhs_unfold, hsplit, hshift_eq]
  have h_a1 : geomRealTupleExpect k (fun l =>
      if syracIterOffset (halfMod3Pow (k + 1)) (1 :: l) = (r : ZMod (3 ^ (k + 1))) then 1 else 0) =
      geomRealTupleExpect k (fun l =>
        if halfMod3Pow (k + 1) * (1 + 3 * syracIterOffset (halfMod3Pow (k + 1)) l) =
            (r : ZMod (3 ^ (k + 1))) then 1 else 0) := by
    refine geomRealTupleExpect_congr_len k _ _ fun l _ _ => ?_
    simp [syracIterOffset_cons]
  rw [h_a1]
  ring

private lemma syracDist_doubling_rhs_eq (k r : ℕ) (hk : 1 ≤ k) :
    7 * (3 : ℝ) ^ (k + 1) *
      ((1 / 2 : ℝ) * geomRealTupleExpect k (fun l =>
        if halfMod3Pow (k + 1) * (1 + 3 * syracIterOffset (halfMod3Pow (k + 1)) l) =
            (r : ZMod (3 ^ (k + 1))) then 1 else 0)) =
      towerRHS (fun x => 7 * (3 : ℝ) ^ k * syracIterDist k k (x : ZMod (3 ^ k))) k r := by
  have := neZero_three_pow k
  have := neZero_three_pow (k + 1)
  have hmod_fn : ∀ x, 7 * (3 : ℝ) ^ k * syracIterDist k k ((x % 3 ^ k : ℕ) : ZMod (3 ^ k)) =
      7 * (3 : ℝ) ^ k * syracIterDist k k (x : ZMod (3 ^ k)) := fun x => by
    have hx : ((x % 3 ^ k : ℕ) : ZMod (3 ^ k)) = (x : ZMod (3 ^ k)) := by
      have hdiv := Nat.div_add_mod x (3 ^ k)
      conv_rhs => rw [← hdiv, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    rw [hx]
  rw [towerRHS_eq_of_mod_three hk hmod_fn]
  have hcond_eq : ∀ l : List ℕ, l.length = k → (∀ a ∈ l, 1 ≤ a) →
      (if halfMod3Pow (k + 1) * (1 + 3 * syracIterOffset (halfMod3Pow (k + 1)) l) =
          (r : ZMod (3 ^ (k + 1))) then (1 : ℝ) else 0) =
      (if r % 9 = 2 ∨ r % 9 = 8 then
        if syracIterOffset (halfMod3Pow k) l = (((2 * r - 1) / 3 : ℕ) : ZMod (3 ^ k)) then 1 else 0
      else 0) := by
    intro l hlen _
    let z : ZMod (3 ^ (k + 1)) := syracIterOffset (halfMod3Pow (k + 1)) l
    let z₀ : ZMod (3 ^ k) := syracIterOffset (halfMod3Pow k) l
    have hproj : projMod3Pow (k + 1) k (Nat.le_succ k) z = z₀ := by
      dsimp [z, z₀]; rw [map_syracIterOffset, projMod3Pow_halfMod3Pow]
    have hz_mod : z.val % 3 ^ k = z₀.val := by
      have h1 := congrArg ZMod.val hproj
      have h2 : (projMod3Pow (k + 1) k (Nat.le_succ k) z).val = z.val % 3 ^ k := by
        conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.val_natCast]
      rw [h2] at h1
      exact h1
    have h3z : (3 : ZMod (3 ^ (k + 1))) * z = ((3 * z₀.val : ℕ) : ZMod (3 ^ (k + 1))) := by
      set zv : ℕ := z.val
      set qz : ℕ := zv / 3 ^ k
      have hdm : 3 ^ k * qz + z₀.val = zv := by
        have h0 := Nat.div_add_mod zv (3 ^ k)
        change 3 ^ k * qz + zv % 3 ^ k = zv at h0
        rwa [hz_mod] at h0
      have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
      have hnat3 : 3 * zv = 3 ^ (k + 1) * qz + 3 * z₀.val := by
        rw [h3p]
        linarith only [hdm]
      calc (3 : ZMod (3 ^ (k + 1))) * z
          = (3 : ZMod (3 ^ (k + 1))) * (zv : ZMod (3 ^ (k + 1))) := by
              change (3 : ZMod (3 ^ (k + 1))) * z = (3 : ZMod (3 ^ (k + 1))) * (z.val : ZMod (3 ^ (k + 1)))
              rw [ZMod.natCast_zmod_val]
        _ = ((3 * zv : ℕ) : ZMod (3 ^ (k + 1))) := by
              rw [show (3 : ZMod (3 ^ (k + 1))) = ((3 : ℕ) : ZMod (3 ^ (k + 1))) by norm_num, ← Nat.cast_mul]
        _ = ((3 ^ (k + 1) * qz + 3 * z₀.val : ℕ) : ZMod (3 ^ (k + 1))) := by
              rw [hnat3]
        _ = ((3 * z₀.val : ℕ) : ZMod (3 ^ (k + 1))) := by
              rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    have heqv : halfMod3Pow (k + 1) * (1 + 3 * z) = (r : ZMod (3 ^ (k + 1))) ↔
        ((1 + 3 * z₀.val : ℕ) : ZMod (3 ^ (k + 1))) = ((2 * r : ℕ) : ZMod (3 ^ (k + 1))) := by
      have hmul2 : (2 : ZMod (3 ^ (k + 1))) * halfMod3Pow (k + 1) = 1 := two_mul_halfMod3Pow (k + 1)
      have hhalf2 : halfMod3Pow (k + 1) * (2 : ZMod (3 ^ (k + 1))) = 1 := by rw [mul_comm, hmul2]
      calc halfMod3Pow (k + 1) * (1 + 3 * z) = (r : ZMod (3 ^ (k + 1)))
          ↔ 1 + 3 * z = ((2 * r : ℕ) : ZMod (3 ^ (k + 1))) := by
            constructor
            · intro h
              have h2 := congrArg (fun x => (2 : ZMod (3 ^ (k + 1))) * x) h
              simpa [← mul_assoc, hmul2, Nat.cast_mul] using h2
            · intro h
              have h2 := congrArg (fun x => halfMod3Pow (k + 1) * x) h
              calc halfMod3Pow (k + 1) * (1 + 3 * z)
                  = halfMod3Pow (k + 1) * ((2 * r : ℕ) : ZMod (3 ^ (k + 1))) := h2
                _ = (halfMod3Pow (k + 1) * 2) * (r : ZMod (3 ^ (k + 1))) := by push_cast; ring
                _ = (r : ZMod (3 ^ (k + 1))) := by rw [hhalf2, one_mul]
        _ ↔ ((1 + 3 * z₀.val : ℕ) : ZMod (3 ^ (k + 1))) = ((2 * r : ℕ) : ZMod (3 ^ (k + 1))) := by
            rw [Nat.cast_add, Nat.cast_one, ← h3z]
    have hz0_lt : z₀.val < 3 ^ k := ZMod.val_lt z₀
    have hlhs_lt : 1 + 3 * z₀.val < 3 ^ (k + 1) := by rw [pow_succ']; omega
    by_cases hcond : r % 9 = 2 ∨ r % 9 = 8
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      let c : ℕ := ((2 * r - 1) / 3) % 3 ^ k
      have hc_lt : c < 3 ^ k := Nat.mod_lt _ (pow_pos (by decide) k)
      have h13c_lt : 1 + 3 * c < 3 ^ (k + 1) := by rw [pow_succ']; omega
      have h2r_zmod : ((2 * r : ℕ) : ZMod (3 ^ (k + 1))) = ((1 + 3 * c : ℕ) : ZMod (3 ^ (k + 1))) := by
        have hdm1 : 2 * r = 1 + 3 * ((2 * r - 1) / 3) := by rcases hcond with h | h <;> omega
        set q : ℕ := ((2 * r - 1) / 3) / 3 ^ k
        have hdm2 : (2 * r - 1) / 3 = 3 ^ k * q + c := (Nat.div_add_mod _ _).symm
        have h2r_nat : 2 * r = 3 ^ (k + 1) * q + (1 + 3 * c) := by
          rw [pow_succ']
          linarith only [hdm1, hdm2]
        rw [h2r_nat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      have hz0_iff : z₀ = (((2 * r - 1) / 3 : ℕ) : ZMod (3 ^ k)) ↔ z₀.val = c := by
        have hcast : (((2 * r - 1) / 3 : ℕ) : ZMod (3 ^ k)) = (c : ZMod (3 ^ k)) := by
          have hdm2 := Nat.div_add_mod ((2 * r - 1) / 3) (3 ^ k)
          conv_lhs => rw [← hdm2, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
        rw [hcast]
        constructor
        · intro h
          have hv := congrArg ZMod.val h
          rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hc_lt] at hv
        · intro h
          rw [← ZMod.natCast_zmod_val z₀, h]
      have hmain_iff : halfMod3Pow (k + 1) * (1 + 3 * z) = (r : ZMod (3 ^ (k + 1))) ↔
          z₀ = (((2 * r - 1) / 3 : ℕ) : ZMod (3 ^ k)) := by
        rw [heqv, h2r_zmod, hz0_iff]
        constructor
        · intro h
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlhs_lt, Nat.mod_eq_of_lt h13c_lt] at hv
          omega
        · intro h; rw [h]
      by_cases hzm : z₀ = (((2 * r - 1) / 3 : ℕ) : ZMod (3 ^ k))
      · have h1 := hmain_iff.mpr hzm
        change (if halfMod3Pow (k + 1) * (1 + 3 * z) = (r : ZMod (3 ^ (k + 1))) then (1 : ℝ) else 0) =
          if z₀ = (((2 * r - 1) / 3 : ℕ) : ZMod (3 ^ k)) then (1 : ℝ) else 0
        simp [h1, hzm]
      · have h1 : halfMod3Pow (k + 1) * (1 + 3 * z) ≠ (r : ZMod (3 ^ (k + 1))) :=
          fun hc => hzm (hmain_iff.mp hc)
        change (if halfMod3Pow (k + 1) * (1 + 3 * z) = (r : ZMod (3 ^ (k + 1))) then (1 : ℝ) else 0) =
          if z₀ = (((2 * r - 1) / 3 : ℕ) : ZMod (3 ^ k)) then (1 : ℝ) else 0
        simp only [h1, hzm, ↓reduceIte]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      have hne : halfMod3Pow (k + 1) * (1 + 3 * z) ≠ (r : ZMod (3 ^ (k + 1))) := by
        intro h
        have h2 := heqv.mp h
        have hv := congrArg ZMod.val h2
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlhs_lt] at hv
        have h9_dvd : 9 ∣ 3 ^ (k + 1) := ⟨3 ^ (k - 1), by
          calc 3 ^ (k + 1) = 3 ^ (2 + (k - 1)) := by congr 1; omega
            _ = 9 * 3 ^ (k - 1) := by rw [pow_add]; norm_num⟩
        have hm9 : (1 + 3 * z₀.val) % 9 = (2 * r) % 9 := by
          have := congrArg (· % 9) hv
          rwa [Nat.mod_mod_of_dvd _ h9_dvd] at this
        have hz0_3 : z₀.val % 3 = 0 := by
          have h9lt : r % 9 < 9 := Nat.mod_lt r (by decide)
          omega
        have hproj1 : projMod3Pow k 1 hk z₀ = 0 := by
          rw [← ZMod.natCast_zmod_val z₀, map_natCast, ← Nat.div_add_mod z₀.val 3, hz0_3, add_zero]
          push_cast
          have h3 : (3 : ZMod (3 ^ 1)) = 0 := by decide
          simp [h3]
        exact syracIterOffset_not_dvd_three_of_pos hk (by omega) hproj1
      change (if halfMod3Pow (k + 1) * (1 + 3 * z) = (r : ZMod (3 ^ (k + 1))) then (1 : ℝ) else 0) = 0
      simp only [hne, ↓reduceIte]
  rw [geomRealTupleExpect_congr_len k _ _ hcond_eq]
  by_cases hcond : r % 9 = 2 ∨ r % 9 = 8
  · have hcond_if : geomRealTupleExpect k (fun l => if r % 9 = 2 ∨ r % 9 = 8 then
        if syracIterOffset (halfMod3Pow k) l = (((2 * r - 1) / 3 : ℕ) : ZMod (3 ^ k)) then (1 : ℝ) else 0
        else 0) = syracIterDist k k (((2 * r - 1) / 3 : ℕ) : ZMod (3 ^ k)) := by
      unfold syracIterDist
      refine geomRealTupleExpect_congr_len k _ _ fun l _ _ => ?_
      simp [hcond]
    rw [hcond_if]
    have hsplit_if : (if r % 9 = 2 ∨ r % 9 = 8 then
        (3 / 2 : ℝ) * (7 * (3 : ℝ) ^ k * syracIterDist k k (((2 * r - 1) / 3 : ℕ) : ZMod (3 ^ k))) else 0) =
        (3 / 2 : ℝ) * (7 * (3 : ℝ) ^ k * syracIterDist k k (((2 * r - 1) / 3 : ℕ) : ZMod (3 ^ k))) := by
      simp [hcond]
    rw [hsplit_if, pow_succ']
    ring
  · have hzero : geomRealTupleExpect k (fun _ => (0 : ℝ)) = 0 := by
      rw [show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring,
        geomRealTupleExpect_mul_left, zero_mul]
    have heq0 : geomRealTupleExpect k (fun l => if r % 9 = 2 ∨ r % 9 = 8 then
        if syracIterOffset (halfMod3Pow k) l = (((2 * r - 1) / 3 : ℕ) : ZMod (3 ^ k)) then (1 : ℝ) else 0
        else 0) = 0 := by
      rw [geomRealTupleExpect_congr_len k _ (fun _ => 0) (fun l _ _ => by simp [hcond]), hzero]
    rw [heq0]
    simp only [mul_zero, hcond, ↓reduceIte]

private lemma syracIterDist_k1_eval (r : ℕ) :
    7 * (3 : ℝ) ^ 1 * syracIterDist 1 1 (r : ZMod (3 ^ 1)) = towerEigVec 1 r := by
  have := neZero_three_pow 1
  have : Fact (1 < 3 ^ 1) := ⟨by decide⟩
  have hdiff : ∀ x : ℕ, 7 * (3 : ℝ) ^ 1 * syracIterDist 1 1 (x : ZMod (3 ^ 1)) -
      (1 / 2 : ℝ) * (7 * (3 : ℝ) ^ 1 * syracIterDist 1 1 ((2 * x : ℕ) : ZMod (3 ^ 1))) =
      if x % 3 = 2 then (21 / 2 : ℝ) else 0 := by
    intro x
    have h0 := geomRealTupleExpect_syracDist_doubling 0 x
    have h2m : (halfMod3Pow 1 * (1 + 3 * syracIterOffset (halfMod3Pow 1) []) = (x : ZMod (3 ^ 1))) ↔
        x % 3 = 2 := by
      simp only [syracIterOffset, mul_zero, add_zero, mul_one]
      have hh : halfMod3Pow 1 = 2 := by decide
      rw [hh, eq_comm]
      have hdm := Nat.div_add_mod x 3
      conv_lhs => rw [← hdm, Nat.cast_add, Nat.cast_mul, show ((3 : ℕ) : ZMod (3 ^ 1)) = 0 by decide,
        zero_mul, zero_add]
      have hx3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hx3 with h | h | h <;> rw [h]
      · constructor <;> intro hc <;> [exfalso; omega]
        revert hc; decide
      · constructor <;> intro hc <;> [exfalso; omega]
        revert hc; decide
      · exact ⟨fun _ => rfl, fun _ => by decide⟩
    have hrhs : geomRealTupleExpect 0 (fun l =>
        if halfMod3Pow 1 * (1 + 3 * syracIterOffset (halfMod3Pow 1) l) = (x : ZMod (3 ^ 1))
        then (1 : ℝ) else 0) = if x % 3 = 2 then 1 else 0 := by
      change (if halfMod3Pow 1 * (1 + 3 * syracIterOffset (halfMod3Pow 1) []) = (x : ZMod (3 ^ 1))
        then (1 : ℝ) else 0) = if x % 3 = 2 then 1 else 0
      by_cases hx2 : x % 3 = 2
      · have hl := h2m.mpr hx2
        simp [hx2, hl]
      · have hl : halfMod3Pow 1 * (1 + 3 * syracIterOffset (halfMod3Pow 1) []) ≠ (x : ZMod (3 ^ 1)) :=
          fun hc => hx2 (h2m.mp hc)
        simp only [hx2, hl, ↓reduceIte]
    have hlin : 7 * (3 : ℝ) ^ 1 * (syracIterDist 1 1 (x : ZMod (3 ^ 1)) -
        (1 / 2 : ℝ) * syracIterDist 1 1 ((2 * x : ℕ) : ZMod (3 ^ 1))) =
        7 * (3 : ℝ) ^ 1 * ((1 / 2 : ℝ) * (if x % 3 = 2 then (1 : ℝ) else 0)) := by
      rw [h0, hrhs]
    calc 7 * (3 : ℝ) ^ 1 * syracIterDist 1 1 (x : ZMod (3 ^ 1)) -
          (1 / 2 : ℝ) * (7 * (3 : ℝ) ^ 1 * syracIterDist 1 1 ((2 * x : ℕ) : ZMod (3 ^ 1)))
        = 7 * (3 : ℝ) ^ 1 * (syracIterDist 1 1 (x : ZMod (3 ^ 1)) -
            (1 / 2 : ℝ) * syracIterDist 1 1 ((2 * x : ℕ) : ZMod (3 ^ 1))) := by ring
      _ = 7 * (3 : ℝ) ^ 1 * ((1 / 2 : ℝ) * (if x % 3 = 2 then (1 : ℝ) else 0)) := hlin
      _ = if x % 3 = 2 then (21 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
  have hv1_diff : ∀ x : ℕ, towerEigVec 1 x - (1 / 2 : ℝ) * towerEigVec 1 (2 * x) =
      if x % 3 = 2 then (21 / 2 : ℝ) else 0 := by
    intro x
    have hx3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hx3 with h0 | h1 | h2
    · have h2x : (2 * x) % 3 = 0 := by omega
      simp [towerEigVec, towerBaseV1, modThreeFibreAvg, h0, h2x]
    · have h2x : (2 * x) % 3 = 2 := by omega
      simp [towerEigVec, towerBaseV1, modThreeFibreAvg, h1, h2x]; norm_num
    · have h2x : (2 * x) % 3 = 1 := by omega
      simp [towerEigVec, towerBaseV1, modThreeFibreAvg, h2, h2x]; norm_num
  by_cases hr3 : r % 3 = 0
  · rw [syracIterDist_zero_of_dvd_three le_rfl le_rfl hr3, mul_zero,
      towerEigVec_zero_of_dvd_three le_rfl hr3]
  · let d : ℕ → ℝ := fun x => 7 * (3 : ℝ) ^ 1 * syracIterDist 1 1 (x : ZMod (3 ^ 1)) - towerEigVec 1 x
    have hd_mod : ∀ x, d (x % 3 ^ 1) = d x := fun x => by
      dsimp [d]
      have hx : ((x % 3 ^ 1 : ℕ) : ZMod (3 ^ 1)) = (x : ZMod (3 ^ 1)) := by
        have hdm := Nat.div_add_mod x (3 ^ 1)
        conv_rhs => rw [← hdm, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      have hv_eq : towerEigVec 1 (x % 3 ^ 1) = towerEigVec 1 x := towerEigVec_mod_eq le_rfl x
      have h3pow : (3 ^ 1 : ℕ) = 3 := by decide
      have hx' : ((x % 3 : ℕ) : ZMod (3 ^ 1)) = (x : ZMod (3 ^ 1)) := by rwa [h3pow] at hx
      have hv_eq' : towerEigVec 1 (x % 3) = towerEigVec 1 x := by rwa [h3pow] at hv_eq
      rw [hx', hv_eq']
    have hd_step : ∀ x, x % 3 ≠ 0 → d x = (1 / 2 : ℝ) * d (2 * x) := fun x _ => by
      dsimp [d]
      have h1 := hdiff x
      have h2 := hv1_diff x
      linarith only [h1, h2]
    exact sub_eq_zero.mp (doubling_fixed_eq_zero le_rfl hd_mod hd_step r hr3)

/-- **Exact Backward-Forward Syracuse Identity (`Track 59A`, `#421`):**
For every `k ≥ 1` and `r : ℕ`, `towerEigVec k r = 7 * (3 : ℝ) ^ k * syracIterDist k k (r : ZMod (3 ^ k))`. -/
theorem towerEigVec_eq_seven_mul_three_pow_syracIterDist :
    ∀ {k : ℕ}, 1 ≤ k → ∀ r : ℕ,
      towerEigVec k r = 7 * (3 : ℝ) ^ k * syracIterDist k k (r : ZMod (3 ^ k))
  | 0, hk, _ => by omega
  | 1, _, r => (syracIterDist_k1_eval r).symm
  | k + 2, _, r => by
      have ih : ∀ x : ℕ, towerEigVec (k + 1) x =
          7 * (3 : ℝ) ^ (k + 1) * syracIterDist (k + 1) (k + 1) (x : ZMod (3 ^ (k + 1))) := fun x =>
        towerEigVec_eq_seven_mul_three_pow_syracIterDist (by omega : 1 ≤ k + 1) x
      by_cases hr3 : r % 3 = 0
      · rw [towerEigVec_zero_of_dvd_three (by omega : 1 ≤ k + 2) hr3,
          syracIterDist_zero_of_dvd_three (by omega : 1 ≤ k + 2) le_rfl hr3, mul_zero]
      · let f : ℕ → ℝ := fun x =>
          7 * (3 : ℝ) ^ (k + 2) * syracIterDist (k + 2) (k + 2) (x : ZMod (3 ^ (k + 2)))
        let d : ℕ → ℝ := fun x => f x - towerEigVec (k + 2) x
        have hd_mod : ∀ x, d (x % 3 ^ (k + 2)) = d x := fun x => by
          dsimp [d, f]
          have hx : ((x % 3 ^ (k + 2) : ℕ) : ZMod (3 ^ (k + 2))) = (x : ZMod (3 ^ (k + 2))) := by
            have hdm := Nat.div_add_mod x (3 ^ (k + 2))
            conv_rhs => rw [← hdm, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
          rw [hx, towerEigVec_mod_eq (by omega : 1 ≤ k + 2)]
        have hf_step : ∀ x : ℕ, f x - (1 / 2 : ℝ) * f (2 * x) =
            towerRHS (towerEigVec (k + 1)) (k + 1) x := fun x => by
          have hdbl := geomRealTupleExpect_syracDist_doubling (k + 1) x
          have hrhs := syracDist_doubling_rhs_eq (k + 1) x (by omega)
          have hfn_eq : (fun y : ℕ => 7 * (3 : ℝ) ^ (k + 1) * syracIterDist (k + 1) (k + 1) (y : ZMod (3 ^ (k + 1)))) =
              towerEigVec (k + 1) := funext fun y => (ih y).symm
          have hrhs' := hrhs.trans (congrArg (fun fn => towerRHS fn (k + 1) x) hfn_eq)
          dsimp [f]
          calc 7 * (3 : ℝ) ^ (k + 2) * syracIterDist (k + 2) (k + 2) (x : ZMod (3 ^ (k + 2))) -
                (1 / 2 : ℝ) * (7 * (3 : ℝ) ^ (k + 2) *
                  syracIterDist (k + 2) (k + 2) ((2 * x : ℕ) : ZMod (3 ^ (k + 2))))
              = 7 * (3 : ℝ) ^ (k + 2) * (syracIterDist (k + 2) (k + 2) (x : ZMod (3 ^ (k + 2))) -
                  (1 / 2 : ℝ) * syracIterDist (k + 2) (k + 2) ((2 * x : ℕ) : ZMod (3 ^ (k + 2)))) := by ring
            _ = towerRHS (towerEigVec (k + 1)) (k + 1) x := by rw [hdbl]; exact hrhs'
        have hd_step : ∀ x : ℕ, x % 3 ≠ 0 → d x = (1 / 2 : ℝ) * d (2 * x) := fun x _ => by
          dsimp [d]
          have h1 := hf_step x
          have h2 := towerEigVec_doubling_eq (by omega : 1 ≤ k + 1) x
          linarith only [h1, h2]
        exact (sub_eq_zero.mp (doubling_fixed_eq_zero (by omega : 1 ≤ k + 2) hd_mod hd_step r hr3)).symm

/-! ## 3. Unconditional Subcritical `$L^p$`, Polynomial `$L^2$`, & Orlicz `$L \log L$` Bounds (`#421`) -/

private lemma coprimeMean_rpow_le_three_halves_zmod_sum {k : ℕ} (hk : 1 ≤ k) (g : ZMod (3 ^ k) → ℝ)
    (hg : ∀ w : ZMod (3 ^ k), 0 ≤ g w) :
    coprimeMean k (fun r => g (r : ZMod (3 ^ k))) ≤
      (3 / 2 : ℝ) * ((1 / (3 : ℝ) ^ k) * ∑ w : ZMod (3 ^ k), g w) := by
  have := neZero_three_pow k
  have hcard : (coprimeClasses k).card = 2 * 3 ^ (k - 1) := coprimeClasses_card hk
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    rw [← pow_succ' 3 (k - 1), show k - 1 + 1 = k by omega]
  have hinj : ∀ r₁ ∈ coprimeClasses k, ∀ r₂ ∈ coprimeClasses k,
      (r₁ : ZMod (3 ^ k)) = (r₂ : ZMod (3 ^ k)) → r₁ = r₂ := fun r₁ h1 r₂ h2 heq => by
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (mem_coprimeClasses_iff.mp h1).1,
      Nat.mod_eq_of_lt (mem_coprimeClasses_iff.mp h2).1] at hv
    exact hv
  have hsum_le : ∑ r ∈ coprimeClasses k, g (r : ZMod (3 ^ k)) ≤ ∑ w : ZMod (3 ^ k), g w := by
    rw [← Finset.sum_image (fun r₁ h1 r₂ h2 => hinj r₁ h1 r₂ h2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ => hg w)
  have hrel : (3 / 2 : ℝ) * (1 / (3 : ℝ) ^ k) = 1 / ((coprimeClasses k).card : ℝ) := by
    rw [hcard]
    have hpowR : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by exact_mod_cast hpow
    rw [hpowR]; push_cast; ring
  unfold coprimeMean
  calc (∑ r ∈ coprimeClasses k, g (r : ZMod (3 ^ k))) / ((coprimeClasses k).card : ℝ)
      = (1 / ((coprimeClasses k).card : ℝ)) * ∑ r ∈ coprimeClasses k, g (r : ZMod (3 ^ k)) := by ring
    _ = ((3 / 2 : ℝ) * (1 / (3 : ℝ) ^ k)) * ∑ r ∈ coprimeClasses k, g (r : ZMod (3 ^ k)) := by rw [hrel]
    _ ≤ ((3 / 2 : ℝ) * (1 / (3 : ℝ) ^ k)) * ∑ w : ZMod (3 ^ k), g w :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (3 / 2 : ℝ) * ((1 / (3 : ℝ) ^ k) * ∑ w : ZMod (3 ^ k), g w) := by ring

/-- **Unconditional Polynomial `$L^2$` Growth (`0` Premises, `Track 59A`):**
There exists `C_L2 > 0` such that `𝔼_k[(v^(k))^2] ≤ C_L2 * (k + 1)^5` for all `k ≥ 1`. -/
theorem unconditional_towerEigVec_l2_poly_bound :
    ∃ C_L2 : ℝ, 0 < C_L2 ∧ ∀ {k : ℕ}, 1 ≤ k →
      coprimeMean k (fun r => (towerEigVec k r) ^ 2) ≤ C_L2 * ((k + 1 : ℕ) : ℝ) ^ 5 := by
  obtain ⟨C₂, hC2_pos, hstat⟩ := CollatzSynthesis.Tier3BClosure.stationary_l2_poly_bound
  refine ⟨(147 / 2 : ℝ) * C₂, by positivity, fun {k} hk => ?_⟩
  have := neZero_three_pow k
  have hsk := hstat k hk
  have hrew : ∀ r : ℕ, (towerEigVec k r) ^ 2 = 49 * ((3 : ℝ) ^ k * syracIterDist k k (r : ZMod (3 ^ k))) ^ 2 := fun r => by
    rw [towerEigVec_eq_seven_mul_three_pow_syracIterDist hk r]; ring
  simp_rw [hrew]
  have hsum := coprimeMean_rpow_le_three_halves_zmod_sum hk
    (fun w : ZMod (3 ^ k) => 49 * ((3 : ℝ) ^ k * syracIterDist k k w) ^ 2) (fun _ => by positivity)
  have hfactor : (1 / (3 : ℝ) ^ k) * ∑ w : ZMod (3 ^ k), 49 * ((3 : ℝ) ^ k * syracIterDist k k w) ^ 2 =
      49 * ((1 / (3 : ℝ) ^ k) * ∑ w : ZMod (3 ^ k), ((3 : ℝ) ^ k * syracIterDist k k w) ^ 2) := by
    rw [← Finset.mul_sum]; ring
  rw [hfactor] at hsum
  calc coprimeMean k (fun r => 49 * ((3 : ℝ) ^ k * syracIterDist k k (r : ZMod (3 ^ k))) ^ 2)
      ≤ (3 / 2 : ℝ) * (49 * (C₂ * ((k + 1 : ℕ) : ℝ) ^ 5)) :=
        hsum.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsk (by norm_num)) (by positivity))
    _ = ((147 / 2 : ℝ) * C₂) * ((k + 1 : ℕ) : ℝ) ^ 5 := by ring

/-- **Unconditional Uniform Subcritical `$L^p$` Boundedness (`0` Premises, `Track 59A`):**
For every `p ∈ (1, 2)`, there exists `C_p > 0` independent of `k` such that
`𝔼_k[(v^(k))^p] ≤ C_p` for every `k ≥ 1`. -/
theorem unconditional_towerEigVec_lp_uniform_bound {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ k : ℕ, 1 ≤ k →
      coprimeMean k (fun r => (towerEigVec k r) ^ p) ≤ C_p := by
  obtain ⟨C_stat, hC_pos, hstat⟩ :=
    CollatzSynthesis.Tier3BClosure.unconditional_stationary_lp_uniform_bound p hp1 hp2
  refine ⟨(3 / 2 : ℝ) * (7 : ℝ) ^ p * C_stat, by positivity, fun k hk => ?_⟩
  have := neZero_three_pow k
  have hrew : ∀ r : ℕ, (towerEigVec k r) ^ p =
      (7 : ℝ) ^ p * ((3 : ℝ) ^ k * syracIterDist k k (r : ZMod (3 ^ k))) ^ p := fun r => by
    rw [towerEigVec_eq_seven_mul_three_pow_syracIterDist hk r, mul_assoc,
      Real.mul_rpow (by norm_num) (mul_nonneg (by positivity) (syracIterDist_nonneg k k _))]
  simp_rw [hrew]
  have hsum := coprimeMean_rpow_le_three_halves_zmod_sum hk
    (fun w : ZMod (3 ^ k) => (7 : ℝ) ^ p * ((3 : ℝ) ^ k * syracIterDist k k w) ^ p)
    (fun w => mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (by positivity) (syracIterDist_nonneg k k w)) p))
  have hfactor : (1 / (3 : ℝ) ^ k) * ∑ w : ZMod (3 ^ k), (7 : ℝ) ^ p * ((3 : ℝ) ^ k * syracIterDist k k w) ^ p =
      (7 : ℝ) ^ p * ((1 / (3 : ℝ) ^ k) * ∑ w : ZMod (3 ^ k), ((3 : ℝ) ^ k * syracIterDist k k w) ^ p) := by
    rw [← Finset.mul_sum]; ring
  rw [hfactor] at hsum
  exact hsum.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hstat k hk) (by positivity)) (by positivity))

/-- **Unconditional Uniform Orlicz `$L \log L$` Boundedness (`0` Premises, `Track 59A`):**
There exists `C_orl > 0` independent of `k` such that
`𝔼_k[v^(k) * log(max (v^(k)) 1)] ≤ C_orl` for every `k ≥ 1`. -/
theorem unconditional_towerEigVec_orlicz_llogl_uniform_bound :
    ∃ C_orl : ℝ, 0 < C_orl ∧ ∀ k : ℕ, 1 ≤ k →
      coprimeMean k (fun r => towerEigVec k r * Real.log (max (towerEigVec k r) 1)) ≤ C_orl := by
  obtain ⟨C₃₂, _hC_pos, hbd32⟩ := unconditional_towerEigVec_lp_uniform_bound (p := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨2 * C₃₂, by positivity, fun k hk => ?_⟩
  have hpt : ∀ r ∈ coprimeClasses k,
      towerEigVec k r * Real.log (max (towerEigVec k r) 1) ≤ 2 * (towerEigVec k r) ^ (3 / 2 : ℝ) := by
    intro r _
    set v := towerEigVec k r
    have hv_nn : 0 ≤ v := towerEigVec_nonneg hk r
    rcases le_total v 1 with hv1 | hv1
    · have hmax : max v 1 = 1 := max_eq_right hv1
      rw [hmax, Real.log_one, mul_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg hv_nn _)
    · have hmax : max v 1 = v := max_eq_left hv1
      rw [hmax]
      have hlog_le : Real.log v ≤ 2 * v ^ (1 / 2 : ℝ) := by
        have hpos : 0 < v := by linarith
        have hexp : (1 / 2 : ℝ) * Real.log v ≤ v ^ (1 / 2 : ℝ) := by
          have ha := Real.add_one_le_exp ((1 / 2 : ℝ) * Real.log v)
          have heq : Real.exp ((1 / 2 : ℝ) * Real.log v) = v ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_def_of_pos hpos, mul_comm]
          linarith only [ha, heq]
        linarith only [hexp]
      have hmul := mul_le_mul_of_nonneg_left hlog_le hv_nn
      have hpow : v * (2 * v ^ (1 / 2 : ℝ)) = 2 * v ^ (3 / 2 : ℝ) := by
        have hpos : 0 < v := by linarith
        calc v * (2 * v ^ (1 / 2 : ℝ)) = 2 * (v * v ^ (1 / 2 : ℝ)) := by ring
          _ = 2 * (v ^ (1 : ℝ) * v ^ (1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = 2 * v ^ ((1 : ℝ) + 1 / 2) := by rw [← Real.rpow_add hpos]
          _ = 2 * v ^ (3 / 2 : ℝ) := by norm_num
      exact hmul.trans_eq hpow
  have hmean : coprimeMean k (fun r => towerEigVec k r * Real.log (max (towerEigVec k r) 1)) ≤
      2 * coprimeMean k (fun r => (towerEigVec k r) ^ (3 / 2 : ℝ)) := by
    unfold coprimeMean
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg ((coprimeClasses k).card))
    linarith only [hdiv, mul_div_assoc (2 : ℝ) (∑ r ∈ coprimeClasses k, (towerEigVec k r) ^ (3 / 2 : ℝ))
      ((coprimeClasses k).card : ℝ)]
  exact hmean.trans (mul_le_mul_of_nonneg_left (hbd32 k hk) (by norm_num))

/-- **Principal Declaration `#421` (`Track 59A`: Exact `towerEigVec = 7 * 3^k * syracIterDist`
Unification & Unconditional Polynomial `$L^2$` / Uniform Subcritical `$L^p$` / Orlicz `$L \log L$` Bounds):** -/
theorem tower_syracIterDist_exact_equivalence_and_unconditional_lp_orlicz_bounds :
    (∀ {k : ℕ}, 1 ≤ k → ∀ r : ℕ,
      towerEigVec k r = 7 * (3 : ℝ) ^ k * syracIterDist k k (r : ZMod (3 ^ k))) ∧
    (∃ C_L2 : ℝ, 0 < C_L2 ∧ ∀ {k : ℕ}, 1 ≤ k →
      coprimeMean k (fun r => (towerEigVec k r) ^ 2) ≤ C_L2 * ((k + 1 : ℕ) : ℝ) ^ 5) ∧
    (∀ {p : ℝ}, 1 < p → p < 2 → ∃ C_p : ℝ, 0 < C_p ∧ ∀ k : ℕ, 1 ≤ k →
      coprimeMean k (fun r => (towerEigVec k r) ^ p) ≤ C_p) ∧
    (∃ C_orl : ℝ, 0 < C_orl ∧ ∀ k : ℕ, 1 ≤ k →
      coprimeMean k (fun r => towerEigVec k r * Real.log (max (towerEigVec k r) 1)) ≤ C_orl) :=
  ⟨fun {_} hk r => towerEigVec_eq_seven_mul_three_pow_syracIterDist hk r,
   unconditional_towerEigVec_l2_poly_bound,
   fun {_} hp1 hp2 => unconditional_towerEigVec_lp_uniform_bound hp1 hp2,
   unconditional_towerEigVec_orlicz_llogl_uniform_bound⟩

end CollatzAnalytic.TowerSyracIterDistEquivalenceAndLpMomentCore

-- APAF Bioinformatics | TowerSyracIterDistEquivalenceAndLpMomentCore.lean | Approved | 2026-12-15
