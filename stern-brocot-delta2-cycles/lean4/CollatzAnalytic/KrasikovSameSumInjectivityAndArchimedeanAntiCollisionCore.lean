/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionBase
import CollatzAnalytic.KrasikovMultiWindowHolderAndLastStepAntiCollisionCore
import Mathlib.Tactic

/-!
# Same-Sum Injectivity, Archimedean Anti-Collision & Penultimate Non-Wieferich Law (`SB #717` Core)

Unconditional, non-closing Side-A theorems (`collatz_conjecture_closed = false`; pure
`Finset`/`Nat`/`Int`/`Real`/`ZMod`, zero `MeasureTheory`, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#686`/`#689`
hub imports, zero private helper clones):

1. Exact modular bridge & unconditional same-sum Archimedean anti-collision.
2. Exact `lcp = b - 2, Delta_S = 0` non-Wieferich anti-collision for all `T, b ≥ 2, d ≥ 1, e ≥ 1`
   with `p = 3, r = 2` and `p = 5, r = 4` instantiations.
3. Bimodal pigeonhole wired directly into `SB #716` `bulk_mode_holder_carry_escape_step`.
4. Five non-vacuity witnesses (including the `2^7 < 3^5` counterexample) and principal theorem
   `krasikov_same_sum_injectivity_and_archimedean_anti_collision_core`.
-/

namespace CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionCore

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore
open CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinCore
open CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase
open CollatzAnalytic.KrasikovSingleSpeedHolderReductionBase
open CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceBase
open CollatzAnalytic.KrasikovMultiWindowHolderAndLastStepAntiCollisionBase
open CollatzAnalytic.KrasikovMultiWindowHolderAndLastStepAntiCollisionCore
open CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionBase

/-! ## 1. Exact Modular Bridge & Unconditional Same-Sum Archimedean Anti-Collision -/

/-- Exact modular clearing-denominators identity in `ZMod (p ^ M)`. -/
theorem two_pow_sum_mul_syrPrefixRes_eq_syrWordInt {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (b M : ℕ) (w : Fin b → ℕ) :
    (2 : ZMod (p ^ M)) ^ (∑ i : Fin b, w i) * syrPrefixRes p hp2 b M w =
      (syrWordInt p w : ZMod (p ^ M)) := by
  unfold syrPrefixRes syrWordInt
  rw [Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  set inv2 : ZMod (p ^ M) := (((twoUnit p M hp2)⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M))
  have hmul : (2 : ZMod (p ^ M)) * inv2 = 1 := by
    dsimp only [inv2]; rw [← twoUnit_val p M hp2, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [← prefixPartialSum_add_suffixSum w j, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  calc (2 : ZMod (p ^ M)) ^ prefixPartialSum w j * (2 : ZMod (p ^ M)) ^ suffixSum w j *
          ((p : ZMod (p ^ M)) ^ j.val * inv2 ^ prefixPartialSum w j)
      = ((2 : ZMod (p ^ M)) * inv2) ^ prefixPartialSum w j *
          ((p : ZMod (p ^ M)) ^ j.val * (2 : ZMod (p ^ M)) ^ suffixSum w j) := by rw [mul_pow]; ring
    _ = (p : ZMod (p ^ M)) ^ j.val * (2 : ZMod (p ^ M)) ^ suffixSum w j := by rw [hmul, one_pow, one_mul]

/-- Same-sum residue equality mod `p ^ M` iff `(p ^ M : ℤ) ∣ M(u) - M(v)`. -/
theorem syrPrefixRes_sameSum_eq_iff_dvd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (b M : ℕ) {u v : Fin b → ℕ} (hsum : ∑ i : Fin b, u i = ∑ i : Fin b, v i) :
    syrPrefixRes p hp2 b M u = syrPrefixRes p hp2 b M v ↔
      (p ^ M : ℤ) ∣ (syrWordInt p u : ℤ) - (syrWordInt p v : ℤ) := by
  set S := ∑ i : Fin b, u i
  have hunit : IsUnit ((2 : ZMod (p ^ M)) ^ S) := by
    rw [← twoUnit_val p M hp2, ← Units.val_pow_eq_pow_val]; exact (twoUnit p M hp2 ^ S).isUnit
  have hu := two_pow_sum_mul_syrPrefixRes_eq_syrWordInt (p := p) hp2 b M u
  have hv := two_pow_sum_mul_syrPrefixRes_eq_syrWordInt (p := p) hp2 b M v
  rw [← hsum] at hv
  have h1 : syrPrefixRes p hp2 b M u = syrPrefixRes p hp2 b M v ↔
      (syrWordInt p u : ZMod (p ^ M)) = (syrWordInt p v : ZMod (p ^ M)) :=
    ⟨fun h => by rw [← hu, ← hv, h], fun h => hunit.mul_left_cancel (hu.trans (h.trans hv.symm))⟩
  rw [h1, ← sub_eq_zero]
  have hcast : (((syrWordInt p u : ℤ) - (syrWordInt p v : ℤ) : ℤ) : ZMod (p ^ M)) =
      (syrWordInt p u : ZMod (p ^ M)) - (syrWordInt p v : ZMod (p ^ M)) := by push_cast; rfl
  rw [← hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl

/-- Exact off-diagonal carry covariance when no distinct fine collisions exist. -/
theorem offDiagCarryCov_eq_neg_coarse_of_no_fine_collision {W G H : Type*}
    (p d : ℕ) (W_S : Finset W) (w : W → ℝ) (τ : W → G) (π : G → H)
    (hinj : ∀ u ∈ W_S, ∀ v ∈ W_S, u ≠ v → τ u ≠ τ v) :
    offDiagCarryCov p d W_S w τ π =
      -(1 / (p : ℝ) ^ d) * ∑ u ∈ W_S, ∑ v ∈ W_S.erase u,
        if π (τ u) = π (τ v) then w u * w v else 0 := by
  unfold offDiagCarryCov; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hne_τ : τ u ≠ τ v := hinj u hu v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1.symm
  by_cases hcoarse : π (τ u) = π (τ v)
  · simp [hne_τ, hcoarse]; ring
  · simp [hne_τ, hcoarse]

/-- **Unconditional Same-Sum Archimedean Zero-Exclusion Anti-Collision (sharp span form).** -/
theorem syrPrefixRes_sameSum_archimedean_offDiagCarryCov_le_zero
    {p : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2) {b S d : ℕ} (hb : 1 ≤ b) (hS : b ≤ S)
    (hspan : (p ^ (b - 1) - 2 ^ (b - 1)) * (2 ^ (S - b + 1) - 2) < (p - 2) * p ^ (b + d))
    (W_S : Finset (Fin b → ℕ)) (hpos : ∀ u ∈ W_S, ∀ j, 1 ≤ u j)
    (hsum : ∀ u ∈ W_S, ∑ j : Fin b, u j = S) {π : (Fin b → ℕ) → ℝ} (hπ : ∀ u ∈ W_S, 0 ≤ π u) :
    offDiagCarryCov p d W_S π (syrPrefixRes p hp2 b (b + d)) (addProj p b d) =
      -(1 / (p : ℝ) ^ d) * ∑ u ∈ W_S, ∑ v ∈ W_S.erase u,
        (if syrPrefixRes p hp2 b b u = syrPrefixRes p hp2 b b v then π u * π v else 0) ∧
    offDiagCarryCov p d W_S π (syrPrefixRes p hp2 b (b + d)) (addProj p b d) ≤ 0 := by
  have hp3 : 3 ≤ p := by have := hp_fact.out.two_le; omega
  have hp_odd : p % 2 = 1 := hp_fact.out.eq_two_or_odd.resolve_left hp2
  have hinj : ∀ u ∈ W_S, ∀ v ∈ W_S, u ≠ v →
      syrPrefixRes p hp2 b (b + d) u ≠ syrPrefixRes p hp2 b (b + d) v := fun u hu v hv hne heq =>
    (syrWordInt_sameSum_archimedean_sep hp3 hp_odd hb hS hspan (hpos u hu) (hpos v hv)
      (hsum u hu) (hsum v hv) hne).2.2
      ((syrPrefixRes_sameSum_eq_iff_dvd hp2 b (b + d) ((hsum u hu).trans (hsum v hv).symm)).mp heq)
  have heq_form := offDiagCarryCov_eq_neg_coarse_of_no_fine_collision p d W_S π
    (syrPrefixRes p hp2 b (b + d)) (addProj p b d) hinj
  simp_rw [addProj_syrPrefixRes] at heq_form
  have heq_form' : offDiagCarryCov p d W_S π (syrPrefixRes p hp2 b (b + d)) (addProj p b d) =
      -(1 / (p : ℝ) ^ d) * ∑ u ∈ W_S, ∑ v ∈ W_S.erase u,
        (if syrPrefixRes p hp2 b b u = syrPrefixRes p hp2 b b v then π u * π v else 0) := by
    rw [heq_form]; congr 1
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr (by ext v; simp) (fun _ _ => rfl)
  refine ⟨heq_form', ?_⟩; rw [heq_form']
  have hsum_nn : 0 ≤ ∑ u ∈ W_S, ∑ v ∈ W_S.erase u,
      if syrPrefixRes p hp2 b b u = syrPrefixRes p hp2 b b v then π u * π v else 0 :=
    Finset.sum_nonneg fun u hu => Finset.sum_nonneg fun v hv => by
      split_ifs; exact mul_nonneg (hπ u hu) (hπ v (Finset.mem_erase.mp hv).2); exact le_rfl
  have hfac_nn : (0 : ℝ) ≤ 1 / (p : ℝ) ^ d :=
    div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg (α := ℝ) p) d)
  nlinarith

/-- Strict `< 0` corollary when any distinct coarse-colliding pair carries positive weight. -/
theorem syrPrefixRes_sameSum_archimedean_offDiagCarryCov_neg
    {p : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2) {b S d : ℕ} (hb : 1 ≤ b) (hS : b ≤ S)
    (hspan : (p ^ (b - 1) - 2 ^ (b - 1)) * (2 ^ (S - b + 1) - 2) < (p - 2) * p ^ (b + d))
    (W_S : Finset (Fin b → ℕ)) (hpos : ∀ u ∈ W_S, ∀ j, 1 ≤ u j)
    (hsum : ∀ u ∈ W_S, ∑ j : Fin b, u j = S) {π : (Fin b → ℕ) → ℝ} (hπ : ∀ u ∈ W_S, 0 ≤ π u)
    {u₀ v₀ : Fin b → ℕ} (hu₀ : u₀ ∈ W_S) (hv₀ : v₀ ∈ W_S) (hne : u₀ ≠ v₀)
    (hcoarse : syrPrefixRes p hp2 b b u₀ = syrPrefixRes p hp2 b b v₀)
    (hwu₀ : 0 < π u₀) (hwv₀ : 0 < π v₀) :
    offDiagCarryCov p d W_S π (syrPrefixRes p hp2 b (b + d)) (addProj p b d) < 0 := by
  rw [(syrPrefixRes_sameSum_archimedean_offDiagCarryCov_le_zero hp2 hb hS hspan W_S hpos hsum hπ).1]
  have hinner : π u₀ * π v₀ ≤ ∑ v ∈ W_S.erase u₀,
      if syrPrefixRes p hp2 b b u₀ = syrPrefixRes p hp2 b b v then π u₀ * π v else 0 := by
    have := Finset.single_le_sum (f := fun v =>
        if syrPrefixRes p hp2 b b u₀ = syrPrefixRes p hp2 b b v then π u₀ * π v else 0)
      (fun v hv => by split_ifs; exact mul_nonneg (hπ u₀ hu₀) (hπ v (Finset.mem_erase.mp hv).2); exact le_rfl)
      (Finset.mem_erase.mpr ⟨hne.symm, hv₀⟩)
    simpa only [hcoarse, ↓reduceIte] using this
  have houter : (∑ v ∈ W_S.erase u₀,
      if syrPrefixRes p hp2 b b u₀ = syrPrefixRes p hp2 b b v then π u₀ * π v else 0) ≤
      ∑ u ∈ W_S, ∑ v ∈ W_S.erase u,
        if syrPrefixRes p hp2 b b u = syrPrefixRes p hp2 b b v then π u * π v else 0 :=
    Finset.single_le_sum
      (f := fun u => ∑ v ∈ W_S.erase u,
        if syrPrefixRes p hp2 b b u = syrPrefixRes p hp2 b b v then π u * π v else 0)
      (fun u hu => Finset.sum_nonneg fun v hv => by
        split_ifs; exact mul_nonneg (hπ u hu) (hπ v (Finset.mem_erase.mp hv).2); exact le_rfl) hu₀
  have hfac_pos : (0 : ℝ) < 1 / (p : ℝ) ^ d :=
    div_pos one_pos (pow_pos (Nat.cast_pos.mpr hp_fact.out.pos) d)
  nlinarith [mul_pos hwu₀ hwv₀]

/-- Sufficient-condition corollary using `2 ^ (S - b + 1) ≤ (p - 2) * p ^ (d + 1)`. -/
theorem syrPrefixRes_sameSum_archimedean_offDiagCarryCov_pow_le_zero
    {p : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2) {b S d : ℕ} (hb : 1 ≤ b) (hS : b ≤ S)
    (hsuff : 2 ^ (S - b + 1) ≤ (p - 2) * p ^ (d + 1))
    (W_S : Finset (Fin b → ℕ)) (hpos : ∀ u ∈ W_S, ∀ j, 1 ≤ u j)
    (hsum : ∀ u ∈ W_S, ∑ j : Fin b, u j = S) {π : (Fin b → ℕ) → ℝ} (hπ : ∀ u ∈ W_S, 0 ≤ π u) :
    offDiagCarryCov p d W_S π (syrPrefixRes p hp2 b (b + d)) (addProj p b d) ≤ 0 :=
  (syrPrefixRes_sameSum_archimedean_offDiagCarryCov_le_zero hp2 hb hS
    (span_lt_of_two_pow_le (by have := hp_fact.out.two_le; omega) hb hS hsuff) W_S hpos hsum hπ).2

/-! ## 2. Exact `lcp = b - 2, Delta_S = 0` Non-Wieferich Anti-Collision (All `T`) -/

/-- Same-sum penultimate-pair word update setting index `b - 2` to `T - a` and index `b - 1` to `a`. -/
def sameSumPenultWord {b : ℕ} (hb : 2 ≤ b) (u₀ : Fin b → ℕ) (T a : ℕ) : Fin b → ℕ :=
  Function.update (Function.update u₀ ⟨b - 2, by omega⟩ (T - a)) ⟨b - 1, by omega⟩ a

/-- Total sum of `sameSumPenultWord hb u₀ T a` is independent of `a` for all `a ≤ T`. -/
theorem sameSumPenultWord_sum_eq {b : ℕ} (hb : 2 ≤ b) (u₀ : Fin b → ℕ) {T a₁ a₂ : ℕ}
    (ha₁ : a₁ ≤ T) (ha₂ : a₂ ≤ T) :
    ∑ j : Fin b, sameSumPenultWord hb u₀ T a₁ j =
      ∑ j : Fin b, sameSumPenultWord hb u₀ T a₂ j := by
  let j0 : Fin b := ⟨b - 2, by omega⟩; let j1 : Fin b := ⟨b - 1, by omega⟩
  have hne : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp only [j0, j1] at this; omega
  have heval : ∀ a ≤ T, ∑ j : Fin b, sameSumPenultWord hb u₀ T a j =
      T + ∑ j ∈ (Finset.univ.erase j1).erase j0, u₀ j := fun a ha => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j0⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j1).erase j0, sameSumPenultWord hb u₀ T a j =
        ∑ j ∈ (Finset.univ.erase j1).erase j0, u₀ j :=
      Finset.sum_congr rfl fun j hj => by
        simp [sameSumPenultWord, j0, j1, (Finset.mem_erase.mp hj).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1]
    rw [hrest]; simp only [sameSumPenultWord, j0, j1, Function.update_self, Function.update_of_ne hne]
    omega
  rw [heval a₁ ha₁, heval a₂ ha₂]

/-- **Exact `lcp = b - 2, Delta_S = 0` non-Wieferich collision criterion.** -/
theorem syrPrefixRes_sameSumPenult_eq_iff {p : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2)
    {b r e T a₁ a₂ : ℕ} (hb : 2 ≤ b) (_hr : 1 ≤ r)
    (hord : orderOf (2 : ZMod p) = r) (hnd2 : ¬ (p ^ 2 ∣ 2 ^ r - 1))
    (u₀ : Fin b → ℕ) (_ha₁ : 1 ≤ a₁) (hle : a₁ ≤ a₂) (ha₂ : a₂ < T) :
    syrPrefixRes p hp2 b (b + e) (sameSumPenultWord hb u₀ T a₁) =
      syrPrefixRes p hp2 b (b + e) (sameSumPenultWord hb u₀ T a₂) ↔ r * p ^ (1 + e) ∣ a₂ - a₁ := by
  have hp : p.Prime := hp_fact.out
  have hd1 : p ∣ 2 ^ r - 1 := by
    have hpow : (2 : ZMod p) ^ r = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self])
  by_cases haeq : a₁ = a₂; · subst haeq; simp
  have hpos_d : 1 ≤ a₂ - a₁ := by omega
  let j0 : Fin b := ⟨b - 2, by omega⟩; let j1 : Fin b := ⟨b - 1, by omega⟩
  have hne01 : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp only [j0, j1] at this; omega
  let u := sameSumPenultWord hb u₀ T a₁; let v := sameSumPenultWord hb u₀ T a₂
  have hps_eq : ∀ j : Fin b, j ≠ j0 → prefixPartialSum u j = prefixPartialSum v j := fun j hj => by
    by_cases hj1 : j = j1
    · subst hj1
      have hfull : ∀ w : Fin b → ℕ, prefixPartialSum w j1 = ∑ i : Fin b, w i := fun w =>
        Finset.sum_congr (by ext i; simp [j1, Fin.le_def]; omega) (fun _ _ => rfl)
      rw [hfull u, hfull v]; exact sameSumPenultWord_sum_eq hb u₀ (by omega) (by omega)
    · have hj_lt : j.val < b - 2 := by
        have : j.val ≠ b - 2 := fun h => hj (Fin.ext h)
        have : j.val ≠ b - 1 := fun h => hj1 (Fin.ext h); omega
      exact Finset.sum_congr rfl fun i hi => by
        have hi_le : i.val ≤ j.val := (Finset.mem_filter.mp hi).2
        simp [u, v, sameSumPenultWord, j0, j1,
          show i ≠ j0 from fun h => by have := congrArg Fin.val h; dsimp only [j0] at this; omega,
          show i ≠ j1 from fun h => by have := congrArg Fin.val h; dsimp only [j1] at this; omega]
  have hps_j0 : prefixPartialSum u j0 = prefixPartialSum v j0 + (a₂ - a₁) := by
    unfold prefixPartialSum
    have hmem : j0 ∈ Finset.univ.filter (fun i : Fin b => i ≤ j0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    rw [← Finset.add_sum_erase _ u hmem, ← Finset.add_sum_erase _ v hmem]
    have hrest : ∑ i ∈ (Finset.univ.filter (fun i : Fin b => i ≤ j0)).erase j0, u i =
        ∑ i ∈ (Finset.univ.filter (fun i : Fin b => i ≤ j0)).erase j0, v i :=
      Finset.sum_congr rfl fun i hi => by
        rcases Finset.mem_erase.mp hi with ⟨hin0, hif⟩
        have hi_le : i.val ≤ b - 2 := (Finset.mem_filter.mp hif).2
        simp [u, v, sameSumPenultWord, j0, j1, hin0,
          show i ≠ j1 from fun h => by have := congrArg Fin.val h; dsimp only [j1] at this; omega]
    rw [hrest]; simp only [u, v, sameSumPenultWord, j0, j1, Function.update_of_ne hne01, Function.update_self]; omega
  set M := b + e
  set inv2 : ZMod (p ^ M) := (((twoUnit p M hp2)⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M))
  have hdiff : syrPrefixRes p hp2 b M v - syrPrefixRes p hp2 b M u =
      (p : ZMod (p ^ M)) ^ (b - 2) * inv2 ^ prefixPartialSum u j0 * ((2 ^ (a₂ - a₁) - 1 : ℕ) : ZMod (p ^ M)) := by
    unfold syrPrefixRes
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j0
      (fun j _ hj => by rw [hps_eq j hj, sub_self]) (fun h => absurd (Finset.mem_univ j0) h)]
    have hinv2_mul : inv2 * (2 : ZMod (p ^ M)) = 1 := by
      dsimp only [inv2]; rw [← twoUnit_val p M hp2, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hpow_cancel : inv2 ^ (a₂ - a₁) * (2 : ZMod (p ^ M)) ^ (a₂ - a₁) = 1 := by
      rw [← mul_pow, hinv2_mul, one_pow]
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hps_j0]
    change (p : ZMod (p ^ M)) ^ (b - 2) * inv2 ^ prefixPartialSum v j0 -
      (p : ZMod (p ^ M)) ^ (b - 2) * inv2 ^ (prefixPartialSum v j0 + (a₂ - a₁)) = _
    calc (p : ZMod (p ^ M)) ^ (b - 2) * inv2 ^ prefixPartialSum v j0 -
            (p : ZMod (p ^ M)) ^ (b - 2) * inv2 ^ (prefixPartialSum v j0 + (a₂ - a₁))
        = (p : ZMod (p ^ M)) ^ (b - 2) * inv2 ^ prefixPartialSum v j0 * (1 - inv2 ^ (a₂ - a₁)) := by
            rw [pow_add inv2]; ring
      _ = (p : ZMod (p ^ M)) ^ (b - 2) * inv2 ^ prefixPartialSum v j0 *
            (inv2 ^ (a₂ - a₁) * (2 : ZMod (p ^ M)) ^ (a₂ - a₁) - inv2 ^ (a₂ - a₁)) := by rw [hpow_cancel]
      _ = (p : ZMod (p ^ M)) ^ (b - 2) * inv2 ^ (prefixPartialSum v j0 + (a₂ - a₁)) *
            ((2 : ZMod (p ^ M)) ^ (a₂ - a₁) - 1) := by rw [pow_add inv2]; ring
  have hunit : IsUnit (inv2 ^ prefixPartialSum u j0) := ((twoUnit p M hp2)⁻¹ ^ prefixPartialSum u j0).isUnit
  have hM_eq : p ^ M = p ^ (b - 2) * p ^ (2 + e) := by rw [← pow_add]; congr 1; omega
  have hiff_dvd : syrPrefixRes p hp2 b M u = syrPrefixRes p hp2 b M v ↔ p ^ (2 + e) ∣ 2 ^ (a₂ - a₁) - 1 := by
    rw [eq_comm, ← sub_eq_zero, hdiff]
    constructor
    · intro h0
      have hmul0 : (p : ZMod (p ^ M)) ^ (b - 2) * ((2 ^ (a₂ - a₁) - 1 : ℕ) : ZMod (p ^ M)) = 0 :=
        hunit.mul_right_cancel (by
          rw [mul_right_comm, h0, zero_mul])
      have hdvd_all : p ^ M ∣ p ^ (b - 2) * (2 ^ (a₂ - a₁) - 1) :=
        (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [Nat.cast_mul, Nat.cast_pow] using hmul0)
      rw [hM_eq] at hdvd_all; exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hdvd_all
    · intro ⟨q, hq⟩
      have hmul0 : (p : ZMod (p ^ M)) ^ (b - 2) * ((2 ^ (a₂ - a₁) - 1 : ℕ) : ZMod (p ^ M)) = 0 := by
        have hc := (ZMod.natCast_eq_zero_iff (p ^ (b - 2) * (2 ^ (a₂ - a₁) - 1)) (p ^ M)).mpr
          (by rw [hq, hM_eq]; exact ⟨q, by ring⟩)
        simpa [Nat.cast_mul, Nat.cast_pow] using hc
      rw [mul_right_comm, hmul0, zero_mul]
  rw [hiff_dvd, show 2 + e = 1 + (1 + e) by omega]
  constructor
  · intro hdvd
    have hr_dvd : r ∣ a₂ - a₁ := by
      rw [← hord, orderOf_dvd_iff_pow_eq_one]
      have h0 : ((2 ^ (a₂ - a₁) - 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_pow_self p (by omega : 1 + (1 + e) ≠ 0)).trans hdvd)
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
      exact sub_eq_zero.mp h0
    obtain ⟨t, ht⟩ := hr_dvd
    have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero fun h0 => by simp [h0] at ht; omega
    obtain ⟨s, hs⟩ := (odd_prime_nonwieferich_lte (e := 1 + e) hp hp2 (Nat.one_le_two_pow (n := r))
      hd1 hnd2 ht_pos).mp (by rw [← pow_mul, ← ht]; exact hdvd)
    exact ⟨s, by rw [ht, hs]; ring⟩
  · intro ⟨s, hs⟩
    have ht_pos : 1 ≤ p ^ (1 + e) * s := Nat.pos_of_ne_zero fun h0 => by
      rw [show a₂ - a₁ = r * (p ^ (1 + e) * s) by rw [hs]; ring, h0, mul_zero] at hpos_d; omega
    rw [show 2 ^ (a₂ - a₁) = (2 ^ r) ^ (p ^ (1 + e) * s) by rw [← pow_mul]; congr 1; rw [hs]; ring]
    exact (odd_prime_nonwieferich_lte hp hp2 (Nat.one_le_two_pow (n := r)) hd1 hnd2 ht_pos).mpr (dvd_mul_right _ _)

/-- **Exact zero fine carry collision for `T ≤ r * p ^ 2` (`lcp = b - 2, Delta_S = 0`).** -/
theorem sameSumPenult_zero_carry_collision_of_le_rp2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {b r e T a₁ a₂ : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r) (he : 1 ≤ e)
    (hord : orderOf (2 : ZMod p) = r) (hnd2 : ¬ (p ^ 2 ∣ 2 ^ r - 1)) (hT : T ≤ r * p ^ 2)
    (u₀ : Fin b → ℕ) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (h1T : a₁ < T) (h2T : a₂ < T) (hne : a₁ ≠ a₂) :
    syrPrefixRes p hp2 b (b + e) (sameSumPenultWord hb u₀ T a₁) ≠
      syrPrefixRes p hp2 b (b + e) (sameSumPenultWord hb u₀ T a₂) := by
  have hrp2_le : r * p ^ 2 ≤ r * p ^ (1 + e) :=
    Nat.mul_le_mul_left r (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))
  by_cases hle : a₁ ≤ a₂
  · intro heq; have := Nat.le_of_dvd (by omega)
      ((syrPrefixRes_sameSumPenult_eq_iff hp2 (e := e) hb hr hord hnd2 u₀ ha₁ hle h2T).mp heq); omega
  · intro heq; have := Nat.le_of_dvd (by omega)
      ((syrPrefixRes_sameSumPenult_eq_iff hp2 (e := e) hb hr hord hnd2 u₀ ha₂ (by omega) h1T).mp heq.symm); omega

/-- Exact triangular lag count `max 0 ((T - 1) - t * r * p)`. -/
def triLagCount (T r p t : ℕ) : ℝ := max 0 (((T - 1 : ℕ) : ℝ) - ((t * r * p : ℕ) : ℝ))

lemma triLagCount_nonneg (T r p t : ℕ) : 0 ≤ triLagCount T r p t := le_max_left 0 _

lemma triLagCount_antitone (T r p : ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    triLagCount T r p t₂ ≤ triLagCount T r p t₁ := by
  refine max_le_max_left 0 ?_
  have hc : ((t₁ * r * p : ℕ) : ℝ) ≤ ((t₂ * r * p : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right p (Nat.mul_le_mul_right r ht)
  linarith

/-- Exact shell `e ≥ 1` off-diagonal sum kernel for `lcp = b - 2, Delta_S = 0`. -/
noncomputable def penultShellOffDiagSum (p e T r : ℕ) : ℝ :=
  2 * ∑ t ∈ Finset.Icc 1 ((T - 2) / (r * p)),
    triLagCount T r p t * (if p ^ e ∣ t then (p : ℝ) - 1 else if p ^ (e - 1) ∣ t then -1 else 0)

/-- Exact total off-diagonal sum kernel for `lcp = b - 2, Delta_S = 0`. -/
noncomputable def penultTotalOffDiagSum (p d T r : ℕ) : ℝ :=
  2 * ∑ t ∈ Finset.Icc 1 ((T - 2) / (r * p)),
    triLagCount T r p t * ((if p ^ d ∣ t then (1 : ℝ) else 0) - 1 / (p : ℝ) ^ d)

/-- Re-indexes multiples of `p ^ s` inside `Finset.Icc 1 M`. -/
lemma sum_Icc_filter_pow_dvd {p s M : ℕ} (hp : 1 ≤ p) (g : ℕ → ℝ) :
    ∑ t ∈ (Finset.Icc 1 M).filter (fun t => p ^ s ∣ t), g t =
      ∑ j ∈ Finset.Icc 1 (M / p ^ s), g (p ^ s * j) := by
  have hps_pos : 0 < p ^ s := pow_pos (by omega) s
  symm; refine Finset.sum_nbij (fun j => p ^ s * j)
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hps_pos (Nat.pos_of_ne_zero fun h0 => by have := (Finset.mem_Icc.mp hj).1; omega),
        le_trans (Nat.mul_le_mul_left _ (Finset.mem_Icc.mp hj).2) (Nat.mul_div_le M (p ^ s))⟩,
      dvd_mul_right _ _⟩)
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hps_pos h)
    (fun t ht => by
      rcases Finset.mem_filter.mp ht with ⟨ht_icc, ⟨j, rfl⟩⟩
      exact ⟨j, Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero fun h0 => by have := (Finset.mem_Icc.mp ht_icc).1; simp [h0] at this,
          (Nat.le_div_iff_mul_le hps_pos).mpr (by rw [mul_comm]; exact (Finset.mem_Icc.mp ht_icc).2)⟩, rfl⟩)
    (fun _ _ => rfl)

/-- **Unconditional all-`T` `lcp = b - 2, Delta_S = 0` per-shell off-diagonal non-positivity.** -/
theorem windowed_penult_shell_offdiag_nonpos {p e T r : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) :
    penultShellOffDiagSum p e T r ≤ 0 := by
  set M := (T - 2) / (r * p); set N := M / p ^ e; let g := triLagCount T r p
  have hpe1_pos : 0 < p ^ (e - 1) := pow_pos (by omega) (e - 1)
  have hpow : p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he]
  have hsub : ((Finset.Icc 1 (p * N)).filter (fun s => ¬ (p ∣ s))).image (fun s => p ^ (e - 1) * s) ⊆
      (Finset.Icc 1 M).filter (fun t => p ^ (e - 1) ∣ t ∧ ¬ (p ^ e ∣ t)) := fun t ht => by
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    rcases Finset.mem_filter.mp hs with ⟨hs_icc, hs_ndvd⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hpe1_pos (by have := (Finset.mem_Icc.mp hs_icc).1; omega),
      le_trans (Nat.mul_le_mul_left _ (Finset.mem_Icc.mp hs_icc).2)
        (by rw [← mul_assoc, ← hpow]; exact Nat.mul_div_le M (p ^ e))⟩, dvd_mul_right _ _,
      fun hbad => hs_ndvd (by rw [hpow] at hbad; exact Nat.dvd_of_mul_dvd_mul_left hpe1_pos hbad)⟩
  have hneg_ge : ∑ s ∈ (Finset.Icc 1 (p * N)).filter (fun s => ¬ (p ∣ s)), g (p ^ (e - 1) * s) ≤
      ∑ t ∈ (Finset.Icc 1 M).filter (fun t => p ^ (e - 1) ∣ t ∧ ¬ (p ^ e ∣ t)), g t := by
    rw [← Finset.sum_image (f := g) (s := (Finset.Icc 1 (p * N)).filter (fun s => ¬ (p ∣ s)))
      (g := fun s => p ^ (e - 1) * s) (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hpe1_pos h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => triLagCount_nonneg T r p t
  have hsum_eq : penultShellOffDiagSum p e T r =
      2 * (((p : ℝ) - 1) * ∑ j ∈ Finset.Icc 1 N, g (p ^ e * j) -
        ∑ t ∈ (Finset.Icc 1 M).filter (fun t => p ^ (e - 1) ∣ t ∧ ¬ (p ^ e ∣ t)), g t) := by
    unfold penultShellOffDiagSum; rw [← sum_Icc_filter_pow_dvd (s := e) (M := M) (by omega) g]; congr 1
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : p ^ e ∣ t
    · simp only [h1, ↓reduceIte, not_true_eq_false, and_false, sub_zero]; ring
    · by_cases h2 : p ^ (e - 1) ∣ t
      · simp only [h1, h2, ↓reduceIte, not_false_eq_true, and_self, zero_sub]; ring
      · simp [h1, h2]
  have hdec := decrement_shell_e_nonpos (p := p) (e := e) (N := N) hp he (g := g)
    (fun _ _ _ hab _ => triLagCount_antitone T r p hab)
  rw [hsum_eq]; linarith

/-- **Unconditional all-`T` `lcp = b - 2, Delta_S = 0` total off-diagonal non-positivity.** -/
theorem windowed_penult_total_offdiag_nonpos {p d T r : ℕ} (hp : 2 ≤ p) :
    penultTotalOffDiagSum p d T r ≤ 0 := by
  set M := (T - 2) / (r * p); set N := M / p ^ d; let g := triLagCount T r p
  have hpd_rpos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  have hsum_eq : penultTotalOffDiagSum p d T r =
      2 * (∑ j ∈ Finset.Icc 1 N, g (p ^ d * j) - (1 / (p : ℝ) ^ d) * ∑ t ∈ Finset.Icc 1 M, g t) := by
    unfold penultTotalOffDiagSum; rw [← sum_Icc_filter_pow_dvd (s := d) (M := M) (by omega) g]; congr 1
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  have htot_ge : ∑ t ∈ Finset.Icc 1 (p ^ d * N), g t ≤ ∑ t ∈ Finset.Icc 1 M, g t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.mul_div_le M (p ^ d)))
      fun t _ _ => triLagCount_nonneg T r p t
  have hdec' : ∑ j ∈ Finset.Icc 1 N, g (p ^ d * j) ≤ (1 / (p : ℝ) ^ d) * ∑ t ∈ Finset.Icc 1 (p ^ d * N), g t := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpd_rpos]
    linarith [decrement_pow_d_sum_le (d := d) (N := N) hp (g := g) (fun _ _ _ hab _ => triLagCount_antitone T r p hab)]
  rw [hsum_eq]; linarith [mul_le_mul_of_nonneg_left htot_ge (div_nonneg zero_le_one hpd_rpos.le)]

/-- **Unconditional strict total off-diagonal negativity for all `T ≥ r * p + 2`.** -/
theorem windowed_penult_total_offdiag_neg {p d T r : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hT : r * p + 2 ≤ T) : penultTotalOffDiagSum p d T r < 0 := by
  set M := (T - 2) / (r * p); set N := M / p ^ d; let g := triLagCount T r p
  have hpd_rpos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
  have hM1 : 1 ≤ M := (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr (by omega)
  have hsum_eq : penultTotalOffDiagSum p d T r =
      2 * (∑ j ∈ Finset.Icc 1 N, g (p ^ d * j) - (1 / (p : ℝ) ^ d) * ∑ t ∈ Finset.Icc 1 M, g t) := by
    unfold penultTotalOffDiagSum; rw [← sum_Icc_filter_pow_dvd (s := d) (M := M) (by omega) g]; congr 1
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  rw [hsum_eq]
  by_cases hN1 : 1 ≤ N
  · have hpd_ge2 : 2 ≤ p ^ d := le_trans hp (Nat.le_self_pow (by omega) p)
    have hpd_mul : p ^ d * (r * p) ≤ T - 2 :=
      le_trans (Nat.mul_le_mul_right (r * p) (le_trans (Nat.le_mul_of_pos_right _ hN1)
        (Nat.mul_div_le M (p ^ d)))) (Nat.div_mul_le_self (T - 2) (r * p))
    have hstrict_lag : g (p ^ d) < g 1 := by
      dsimp only [g, triLagCount]
      have h1_lt : 1 * r * p < p ^ d * r * p := by
        have hrp : 0 < r * p := Nat.mul_pos (by omega) (by omega)
        rw [mul_assoc, mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hrp
      have h2_le : p ^ d * r * p ≤ T - 1 := by
        have heq_a : p ^ d * (r * p) = p ^ d * r * p := by ring
        omega
      have hc1 : ((1 * r * p : ℕ) : ℝ) < ((p ^ d * r * p : ℕ) : ℝ) := by exact_mod_cast h1_lt
      have hc2 : ((p ^ d * r * p : ℕ) : ℝ) ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast h2_le
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
    have hdec' : ∑ j ∈ Finset.Icc 1 N, g (p ^ d * j) < (1 / (p : ℝ) ^ d) * ∑ t ∈ Finset.Icc 1 (p ^ d * N), g t := by
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hpd_rpos]
      linarith [decrement_pow_d_sum_lt (d := d) (N := N) hp hd hN1 (g := g)
        (fun _ _ _ hab _ => triLagCount_antitone T r p hab) hstrict_lag]
    have htot_ge : ∑ t ∈ Finset.Icc 1 (p ^ d * N), g t ≤ ∑ t ∈ Finset.Icc 1 M, g t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.mul_div_le M (p ^ d)))
        fun t _ _ => triLagCount_nonneg T r p t
    linarith [mul_le_mul_of_nonneg_left htot_ge (div_nonneg zero_le_one hpd_rpos.le)]
  · rw [show Finset.Icc 1 N = ∅ by rw [Nat.eq_zero_of_not_pos (fun h => hN1 h)]; simp, Finset.sum_empty, zero_sub]
    have hg1_pos : 0 < g 1 := by
      have hlt : 1 * r * p < T - 1 := by rw [one_mul]; omega
      have hc : ((1 * r * p : ℕ) : ℝ) < ((T - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
      exact lt_of_lt_of_le (by linarith) (le_max_right 0 _)
    linarith [mul_pos (div_pos one_pos hpd_rpos)
      (lt_of_lt_of_le hg1_pos (Finset.single_le_sum (fun t _ => triLagCount_nonneg T r p t)
        (Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩)))]

/-- Exact rewriting of uniform-weight `lcp = b - 2, Delta_S = 0` `offDiagCarryCov`. -/
theorem syrPrefixRes_sameSumPenult_offDiagCarryCov_eq
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {b d r T : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    (hord : orderOf (2 : ZMod p) = r) (hnd2 : ¬ (p ^ 2 ∣ 2 ^ r - 1)) (u₀ : Fin b → ℕ) :
    offDiagCarryCov p d (Finset.Ico 1 T) (fun _ => (1 : ℝ))
      (fun a => syrPrefixRes p hp2 b (b + d) (sameSumPenultWord hb u₀ T a)) (addProj p b d) =
    penultTotalOffDiagSum p d T r := by
  have hrp_pos : 0 < r * p := Nat.mul_pos (by omega) (Fact.out : p.Prime).pos
  let f : ℕ → ℝ := fun diff =>
    (if r * p ^ (1 + d) ∣ diff then (1 : ℝ) else 0) - (1 / (p : ℝ) ^ d) * (if r * p ∣ diff then (1 : ℝ) else 0)
  have hico_icc : Finset.Ico 1 T = Finset.Icc 1 (T - 1) := by ext x; simp; omega
  calc offDiagCarryCov p d (Finset.Ico 1 T) (fun _ => (1 : ℝ))
        (fun a => syrPrefixRes p hp2 b (b + d) (sameSumPenultWord hb u₀ T a)) (addProj p b d)
      = ∑ a₁ ∈ Finset.Ico 1 T, ∑ a₂ ∈ (Finset.Ico 1 T).erase a₁,
          f (if a₁ ≤ a₂ then a₂ - a₁ else a₁ - a₂) :=
        Finset.sum_congr rfl fun a₁ ha₁ => Finset.sum_congr (by ext a₂; simp) fun a₂ ha₂ => by
          rcases Finset.mem_Ico.mp ha₁ with ⟨h1_lo, h1_hi⟩
          rcases Finset.mem_Ico.mp (Finset.mem_erase.mp ha₂).2 with ⟨h2_lo, h2_hi⟩
          rw [one_mul, one_mul, addProj_syrPrefixRes, addProj_syrPrefixRes]
          by_cases hle : a₁ ≤ a₂
          · simp only [hle, ↓reduceIte, f,
              syrPrefixRes_sameSumPenult_eq_iff hp2 (e := d) hb hr hord hnd2 u₀ h1_lo hle h2_hi,
              show syrPrefixRes p hp2 b b (sameSumPenultWord hb u₀ T a₁) =
                syrPrefixRes p hp2 b b (sameSumPenultWord hb u₀ T a₂) ↔ r * p ∣ a₂ - a₁ by
                simpa using syrPrefixRes_sameSumPenult_eq_iff hp2 (e := 0) hb hr hord hnd2 u₀ h1_lo hle h2_hi]
          · have hle' : a₂ ≤ a₁ := by omega
            simp only [hle, ↓reduceIte, f,
              eq_comm.trans (syrPrefixRes_sameSumPenult_eq_iff hp2 (e := d) hb hr hord hnd2 u₀ h2_lo hle' h1_hi),
              eq_comm.trans (show syrPrefixRes p hp2 b b (sameSumPenultWord hb u₀ T a₂) =
                syrPrefixRes p hp2 b b (sameSumPenultWord hb u₀ T a₁) ↔ r * p ∣ a₁ - a₂ by
                simpa using syrPrefixRes_sameSumPenult_eq_iff hp2 (e := 0) hb hr hord hnd2 u₀ h2_lo hle' h1_hi)]
    _ = ∑ a₁ ∈ Finset.Icc 1 (T - 1), ∑ a₂ ∈ (Finset.Icc 1 (T - 1)).erase a₁,
          (1 : ℝ) ^ (a₁ - 1) * (1 : ℝ) ^ (a₂ - 1) * f (if a₁ ≤ a₂ then a₂ - a₁ else a₁ - a₂) := by
        rw [hico_icc]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp
    _ = 2 * ∑ t ∈ Finset.Icc 1 (((T - 1) - 1) / (r * p)),
          windowedGeomLag 1 (r * p) 1 (T - 1) t * f (t * (r * p)) :=
        pair_sum_Icc_eq_two_mul_lag (by norm_num) hrp_pos f fun diff hndvd => by
          simp [f, hndvd, show ¬ (r * p ^ (1 + d) ∣ diff) from fun h =>
            hndvd (by rw [add_comm 1 d, pow_succ', ← mul_assoc] at h; exact (dvd_mul_right (r * p) _).trans h)]
    _ = penultTotalOffDiagSum p d T r := by
        unfold penultTotalOffDiagSum; rw [show (T - 1) - 1 = T - 2 by omega]; congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        have hlag : windowedGeomLag 1 (r * p) 1 (T - 1) t = triLagCount T r p t := by
          unfold windowedGeomLag triLagCount
          have ht_le : t * r * p ≤ T - 1 := by
            have := le_trans (Nat.mul_le_mul_right (r * p) (Finset.mem_Icc.mp ht).2) (Nat.div_mul_le_self _ _)
            rw [show t * r * p = t * (r * p) by ring]; omega
          have ht_le' : t * (r * p) ≤ T - 1 := by rwa [show t * (r * p) = t * r * p by ring]
          have hcond : ∀ a ∈ Finset.Icc 1 (T - 1),
              (if a + t * (r * p) ≤ T - 1 then (1 : ℝ) ^ (t * (r * p) + 2 * (a - 1)) else 0) =
              if a ≤ T - 1 - t * (r * p) then 1 else 0 := fun a _ => by
            simp only [one_pow]; by_cases h : a + t * (r * p) ≤ T - 1
            · simp [h, show a ≤ T - 1 - t * (r * p) by omega]
            · simp [h, show ¬ a ≤ T - 1 - t * (r * p) by omega]
          rw [Finset.sum_congr rfl hcond, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
            show (Finset.Icc 1 (T - 1)).filter (fun a => a ≤ T - 1 - t * (r * p)) =
              Finset.Icc 1 (T - 1 - t * (r * p)) by ext a; simp; omega, Nat.card_Icc]
          have hcast : ((t * r * p : ℕ) : ℝ) ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast ht_le
          rw [max_eq_right (by linarith), show t * (r * p) = t * r * p by ring,
            show T - 1 - t * r * p + 1 - 1 = T - 1 - t * r * p by omega, Nat.cast_sub ht_le]
        rw [hlag]; congr 1; dsimp only [f]
        have hd2 : r * p ^ (1 + d) ∣ t * (r * p) ↔ p ^ d ∣ t := by
          rw [add_comm 1 d, pow_succ', ← mul_assoc, mul_comm t (r * p)]; exact mul_dvd_mul_iff_left hrp_pos.ne'
        simp [dvd_mul_left (r * p) t, hd2]

/-- **Unconditional all-`T` `lcp = b - 2, Delta_S = 0` `offDiagCarryCov ≤ 0`.** -/
theorem syrPrefixRes_sameSumPenult_offDiagCarryCov_le_zero
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {b d r T : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    (hord : orderOf (2 : ZMod p) = r) (hnd2 : ¬ (p ^ 2 ∣ 2 ^ r - 1)) (u₀ : Fin b → ℕ) :
    offDiagCarryCov p d (Finset.Ico 1 T) (fun _ => (1 : ℝ))
      (fun a => syrPrefixRes p hp2 b (b + d) (sameSumPenultWord hb u₀ T a)) (addProj p b d) ≤ 0 := by
  rw [syrPrefixRes_sameSumPenult_offDiagCarryCov_eq hp2 hb hr hord hnd2 u₀]
  exact windowed_penult_total_offdiag_nonpos (Fact.out : p.Prime).two_le

/-- **Unconditional strict `< 0` for all `T ≥ r * p + 2`.** -/
theorem syrPrefixRes_sameSumPenult_offDiagCarryCov_neg
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {b d r T : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hord : orderOf (2 : ZMod p) = r) (hnd2 : ¬ (p ^ 2 ∣ 2 ^ r - 1)) (hT : r * p + 2 ≤ T)
    (u₀ : Fin b → ℕ) :
    offDiagCarryCov p d (Finset.Ico 1 T) (fun _ => (1 : ℝ))
      (fun a => syrPrefixRes p hp2 b (b + d) (sameSumPenultWord hb u₀ T a)) (addProj p b d) < 0 := by
  rw [syrPrefixRes_sameSumPenult_offDiagCarryCov_eq hp2 hb hr hord hnd2 u₀]
  exact windowed_penult_total_offdiag_neg (Fact.out : p.Prime).two_le hd hr hT

/-- Unconditional `p = 3, r = 2` instantiation (strictly `< 0` for all `T ≥ 8`). -/
theorem syrPrefixRes_sameSumPenult_offDiagCarryCov_p3 {b d T : ℕ} (hb : 2 ≤ b) (u₀ : Fin b → ℕ) :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    offDiagCarryCov 3 d (Finset.Ico 1 T) (fun _ => (1 : ℝ))
      (fun a => syrPrefixRes 3 (by norm_num) b (b + d) (sameSumPenultWord hb u₀ T a)) (addProj 3 b d) ≤ 0 ∧
    (1 ≤ d → 8 ≤ T →
      offDiagCarryCov 3 d (Finset.Ico 1 T) (fun _ => (1 : ℝ))
        (fun a => syrPrefixRes 3 (by norm_num) b (b + d) (sameSumPenultWord hb u₀ T a)) (addProj 3 b d) < 0) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf (2 : ZMod 3) = 2 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 2)]
    exact ⟨by decide, fun m hm hm0 => by interval_cases m; decide⟩
  exact ⟨syrPrefixRes_sameSumPenult_offDiagCarryCov_le_zero (by norm_num) hb (by norm_num) hord (by norm_num) u₀,
    fun hd hT => syrPrefixRes_sameSumPenult_offDiagCarryCov_neg (by norm_num) hb hd (by norm_num) hord (by norm_num) (by omega) u₀⟩

/-- Unconditional `p = 5, r = 4` instantiation (strictly `< 0` for all `T ≥ 22`). -/
theorem syrPrefixRes_sameSumPenult_offDiagCarryCov_p5 {b d T : ℕ} (hb : 2 ≤ b) (u₀ : Fin b → ℕ) :
    let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    offDiagCarryCov 5 d (Finset.Ico 1 T) (fun _ => (1 : ℝ))
      (fun a => syrPrefixRes 5 (by norm_num) b (b + d) (sameSumPenultWord hb u₀ T a)) (addProj 5 b d) ≤ 0 ∧
    (1 ≤ d → 22 ≤ T →
      offDiagCarryCov 5 d (Finset.Ico 1 T) (fun _ => (1 : ℝ))
        (fun a => syrPrefixRes 5 (by norm_num) b (b + d) (sameSumPenultWord hb u₀ T a)) (addProj 5 b d) < 0) := by
  let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hord : orderOf (2 : ZMod 5) = 4 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 4)]
    exact ⟨by decide, fun m hm hm0 => by interval_cases m <;> decide⟩
  exact ⟨syrPrefixRes_sameSumPenult_offDiagCarryCov_le_zero (by norm_num) hb (by norm_num) hord (by norm_num) u₀,
    fun hd hT => syrPrefixRes_sameSumPenult_offDiagCarryCov_neg (by norm_num) hb hd (by norm_num) hord (by norm_num) (by omega) u₀⟩

/-! ## 3. Bimodal Pigeonhole Wired Into `SB #716` `bulk_mode_holder_carry_escape_step` -/

/-- **Bimodal pigeonhole bulk-mode single-speed Hölder carry-escape step.** -/
theorem bimodal_pigeonhole_bulk_holder_carry_escape_step
    {p l s₁ s₂ J : ℕ} [Fact p.Prime] {hp2 : p ≠ 2}
    {W : Type*} (words I₁ I₂ : Finset W) (hsub₁ : I₁ ⊆ words) (hsub₂ : I₂ ⊆ words)
    {π : W → ℝ} {cW : W → ZMod (p ^ (l + 2))} {sW : W → ℕ}
    {unitShift : W → (ZMod (p ^ (l + 2)))ˣ} {a : ZMod (p ^ (l + 2))}
    {μ₁ μ₂ : ZMod (p ^ (l + 2)) → ℝ} {q q' ε γ qStar cSb c0 δ hb hchild : ℝ}
    (hq : 1 < q) (hq' : q' = q / (q - 1)) (hcSb : 0 < cSb) (hε : 0 < ε)
    (hγ : γ ≤ qStar * ε / 4) (hδ : δ < c0) (hhb : 0 < hb)
    (hπ_nn : ∀ w ∈ words, 0 ≤ π w) (hμ₁_nn : ∀ c, 0 ≤ μ₁ c) (hμ₂_nn : ∀ c, 0 ≤ μ₂ c)
    (hwin₁ : ∀ w ∈ I₁, s₁ ≤ sW w ∧ sW w ≤ s₁ + J) (hwin₂ : ∀ w ∈ I₂, s₂ ≤ sW w ∧ sW w ≤ s₂ + J)
    (hW_width : (J : ℝ) * Real.log 2 ≤ (ε * ((l + 2 : ℕ) : ℝ) / 2) * Real.log p)
    (hdom₁ : ∀ c, ∑ w ∈ I₁.filter (fun w => cW w = c), π w ≤ μ₁ c)
    (hdom₂ : ∀ c, ∑ w ∈ I₂.filter (fun w => cW w = c), π w ≤ μ₂ c)
    (hR₁ : ∑ c, (μ₁ c) ^ q ≤ (p : ℝ) ^ (-(q - 1) * (1 - γ) * ((l + 2 : ℕ) : ℝ)))
    (hR₂ : ∑ c, (μ₂ c) ^ q ≤ (p : ℝ) ^ (-(q - 1) * (1 - γ) * ((l + 2 : ℕ) : ℝ)))
    (hSB : ((syrColdSet p hp2 (2⁻¹ : ℝ) (l + 1) ((p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ) / 2)))).card : ℝ) ≤
      cSb * (p : ℝ) ^ ((1 - qStar * ε / 2) * ((l + 2 : ℕ) : ℝ)))
    (hshift : ∀ w ∈ words, IsUnit (a - cW w) →
      ((unitShift w : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) =
        ((twoUnit p (l + 2) hp2 ^ sW w : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) * (a - cW w))
    (hbimodal_mass : c0 - δ ≤
      (∑ w ∈ I₁.filter (fun w => IsUnit (a - cW w)), π w) + (∑ w ∈ I₂.filter (fun w => IsUnit (a - cW w)), π w))
    (hchild_ge : hb * ∑ w ∈ words.filter (fun w =>
      IsUnit (a - cW w) ∧ (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) < syrH p hp2 (2⁻¹ : ℝ) (l + 1) (unitShift w)),
      π w * (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) ≤ hchild)
    (hd_large : cSb ^ (1 / q') * (p : ℝ) ^ (-(qStar * ε / (4 * q')) * ((l + 2 : ℕ) : ℝ)) ≤ (c0 - δ) / 4) :
    ((c0 - δ) / 4) * (p : ℝ) ^ (-(ε * ((l + 2 : ℕ) : ℝ))) * hb ≤ hchild := by
  have hcBulk_pos : 0 < (c0 - δ) / 2 := by linarith
  have hdiv : ((c0 - δ) / 2) / 2 = (c0 - δ) / 4 := by ring
  rcases le_max_iff.mp (bimodal_pigeonhole_ge_half_of_sum hbimodal_mass) with hm₁ | hm₂
  · simpa only [hdiv] using bulk_mode_holder_carry_escape_step (l := l) (sRef := s₁) (J := J) (hp2 := hp2)
      words I₁ hsub₁ hq hq' hcSb hε hγ hcBulk_pos hhb hπ_nn hμ₁_nn hwin₁ hW_width hdom₁
      hR₁ hSB hshift hm₁ hchild_ge (by rwa [hdiv])
  · simpa only [hdiv] using bulk_mode_holder_carry_escape_step (l := l) (sRef := s₂) (J := J) (hp2 := hp2)
      words I₂ hsub₂ hq hq' hcSb hε hγ hcBulk_pos hhb hπ_nn hμ₂_nn hwin₂ hW_width hdom₂
      hR₂ hSB hshift hm₂ hchild_ge (by rwa [hdiv])

/-! ## 4. Non-Vacuity Witnesses -/

/-- Witness 1: Archimedean zero-exclusion at `p = 3, b = 3, d = 1, S = 5` (`span = 30 < 81`). -/
example : 2 ^ (5 - 3 + 1) ≤ (3 - 2) * 3 ^ (1 + 1) ∧
    (3 ^ (3 - 1) - 2 ^ (3 - 1)) * (2 ^ (5 - 3 + 1) - 2) < (3 - 2) * 3 ^ (3 + 1) ∧
    0 < |(syrWordInt 3 (![1, 1, 3] : Fin 3 → ℕ) : ℤ) - (syrWordInt 3 (![1, 2, 2] : Fin 3 → ℕ) : ℤ)| ∧
    |(syrWordInt 3 (![1, 1, 3] : Fin 3 → ℕ) : ℤ) - (syrWordInt 3 (![1, 2, 2] : Fin 3 → ℕ) : ℤ)| < (3 ^ 4 : ℤ) :=
  ⟨by norm_num, by norm_num,
    let h := syrWordInt_sameSum_archimedean_sep_pow (p := 3) (b := 3) (S := 5) (d := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (u := ![1, 1, 3]) (v := ![1, 2, 2])
      (fun j => by fin_cases j <;> decide) (fun j => by fin_cases j <;> decide)
      (by decide) (by decide) (fun h => absurd (congrFun h 1) (by decide))
    ⟨h.1, h.2.1⟩⟩

/-- Witness 2: Counterexample showing `2^7 = 128 < 243 = 3^5` does NOT exclude `M_max - M_min ≥ 3^5`. -/
example : 2 ^ 7 < 3 ^ (4 + 1) ∧
    syrWordInt 3 (![4, 1, 1, 1] : Fin 4 → ℕ) = syrWordIntMin 3 4 ∧
    syrWordInt 3 (![1, 1, 1, 4] : Fin 4 → ℕ) = syrWordIntMax 3 4 7 ∧
    3 ^ (4 + 1) ≤ syrWordIntMax 3 4 7 - syrWordIntMin 3 4 := by
  refine ⟨by norm_num, ?_, ?_, by decide⟩
  · have h := (syrWordInt_min_witness 3 (b := 4) (S := 7) (by norm_num) (by norm_num)).2.2
    convert h using 2; funext j; fin_cases j <;> decide
  · have h := (syrWordInt_max_witness 3 (b := 4) (S := 7) (by norm_num) (by norm_num)).2.2
    convert h using 2; funext j; fin_cases j <;> decide

/-- Witness 3: Concrete `p = 3, r = 2, b = 2, d = 1, T = 8` `lcp = b - 2, Delta_S = 0` strict `< 0`. -/
example : let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    offDiagCarryCov 3 1 (Finset.Ico 1 8) (fun _ => (1 : ℝ))
      (fun a => syrPrefixRes 3 (by norm_num) 2 3 (sameSumPenultWord (by norm_num) ![1, 1] 8 a))
      (addProj 3 2 1) < 0 :=
  (syrPrefixRes_sameSumPenult_offDiagCarryCov_p3 (b := 2) (d := 1) (T := 8) (by norm_num) ![1, 1]).2
    (by norm_num) (by norm_num)

/-- Witness 4: Concrete `p = 5, r = 4, b = 2, d = 1, T = 22` `lcp = b - 2, Delta_S = 0` strict `< 0`. -/
example : let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    offDiagCarryCov 5 1 (Finset.Ico 1 22) (fun _ => (1 : ℝ))
      (fun a => syrPrefixRes 5 (by norm_num) 2 3 (sameSumPenultWord (by norm_num) ![1, 1] 22 a))
      (addProj 5 2 1) < 0 :=
  (syrPrefixRes_sameSumPenult_offDiagCarryCov_p5 (b := 2) (d := 1) (T := 22) (by norm_num) ![1, 1]).2
    (by norm_num) (by norm_num)

/-- Witness 5: Balanced bimodal law at `c0 = 3/4 > 1/2, G = 12`. -/
example : ∃ (pts : Fin 2 → ℕ) (prob : Fin 2 → ℝ),
    pts 0 = 0 ∧ pts 1 = 12 ∧ (∀ i, 0 ≤ prob i) ∧ (∑ i : Fin 2, prob i = 1) ∧
    (∀ a b : ℕ, (3 / 4 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => a ≤ pts i ∧ pts i ≤ b), prob i →
      12 ≤ b - a) ∧
    (∃ a : ℕ, (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => a ≤ pts i ∧ pts i ≤ a), prob i) := by
  obtain ⟨pts, prob, h0, h1, hnn, hsum, hgap, hhalf⟩ :=
    balanced_bimodal_exceeds_half_forces_full_gap (c0 := 3 / 4) (by norm_num) 12
  exact ⟨pts, prob, h0, h1, hnn, hsum, hgap, hhalf (1 / 2) le_rfl⟩

/-! ## 5. Principal Theorem (`SB #717`) -/

/-- **Principal Theorem (`SB #717`, `KrasikovSameSumInjectivityAndArchimedeanAntiCollisionCore`):**
Unconditional, non-closing Side-A synthesis (`collatz_conjecture_closed = false`). -/
theorem krasikov_same_sum_injectivity_and_archimedean_anti_collision_core :
    (∀ (p b : ℕ), p % 2 = 1 → ∀ (u v : Fin b → ℕ), (∀ j, 1 ≤ u j) → (∀ j, 1 ≤ v j) →
      (∑ j : Fin b, u j = ∑ j : Fin b, v j) → syrWordInt p u = syrWordInt p v → u = v) ∧
    (∀ (p b S : ℕ), 3 ≤ p → 1 ≤ b → b ≤ S →
      (p - 2) * (syrWordIntMax p b S - syrWordIntMin p b) =
        (p ^ (b - 1) - 2 ^ (b - 1)) * (2 ^ (S - b + 1) - 2)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (b S d : ℕ), 1 ≤ b → b ≤ S →
      (p ^ (b - 1) - 2 ^ (b - 1)) * (2 ^ (S - b + 1) - 2) < (p - 2) * p ^ (b + d) →
      ∀ (W_S : Finset (Fin b → ℕ)), (∀ u ∈ W_S, ∀ j, 1 ≤ u j) → (∀ u ∈ W_S, ∑ j : Fin b, u j = S) →
      ∀ (π : (Fin b → ℕ) → ℝ), (∀ u ∈ W_S, 0 ≤ π u) →
      offDiagCarryCov p d W_S π (syrPrefixRes p hp2 b (b + d)) (addProj p b d) ≤ 0) ∧
    (∀ (p e d T r : ℕ), 2 ≤ p → 1 ≤ e →
      penultShellOffDiagSum p e T r ≤ 0 ∧ penultTotalOffDiagSum p d T r ≤ 0) ∧
    (∀ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (b r e T a₁ a₂ : ℕ) (hb : 2 ≤ b),
      1 ≤ r → orderOf (2 : ZMod p) = r → ¬ (p ^ 2 ∣ 2 ^ r - 1) →
      ∀ (u₀ : Fin b → ℕ), 1 ≤ a₁ → a₁ ≤ a₂ → a₂ < T →
      (syrPrefixRes p hp2 b (b + e) (sameSumPenultWord hb u₀ T a₁) =
        syrPrefixRes p hp2 b (b + e) (sameSumPenultWord hb u₀ T a₂) ↔
        r * p ^ (1 + e) ∣ a₂ - a₁)) ∧
    (∀ (c0 : ℝ), 1 / 2 < c0 → ∀ (G : ℕ),
      ∃ (pts : Fin 2 → ℕ) (prob : Fin 2 → ℝ),
        pts 0 = 0 ∧ pts 1 = G ∧ (∀ i, 0 ≤ prob i) ∧ (∑ i : Fin 2, prob i = 1) ∧
        (∀ a b : ℕ, c0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => a ≤ pts i ∧ pts i ≤ b), prob i →
          G ≤ b - a) ∧
        (∀ c1 : ℝ, c1 ≤ 1 / 2 →
          ∃ a : ℕ, c1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => a ≤ pts i ∧ pts i ≤ a), prob i)) :=
  ⟨fun _ _ hp _ _ hu hv hs heq => syrWordInt_sameSum_injective hp hu hv hs heq,
    fun _ _ _ hp hb hS => sub_two_mul_syrWordIntMax_sub_min hp hb hS,
    fun _ _ hp2 _ _ _ hb hS hspan W_S hpos hsum _ hπ =>
      (syrPrefixRes_sameSum_archimedean_offDiagCarryCov_le_zero hp2 hb hS hspan W_S hpos hsum hπ).2,
    fun _ _ _ _ _ hp he =>
      ⟨windowed_penult_shell_offdiag_nonpos hp he, windowed_penult_total_offdiag_nonpos hp⟩,
    fun _ _ hp2 _ _ _ _ _ _ hb hr hord hnd2 u₀ ha₁ hle ha₂ =>
      syrPrefixRes_sameSumPenult_eq_iff hp2 hb hr hord hnd2 u₀ ha₁ hle ha₂,
    fun _ hc0 G => balanced_bimodal_exceeds_half_forces_full_gap hc0 G⟩

end CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionCore

/- APAF Bioinformatics | KrasikovSameSumInjectivityAndArchimedeanAntiCollisionCore.lean | Approved | 2026-12-28 -/
