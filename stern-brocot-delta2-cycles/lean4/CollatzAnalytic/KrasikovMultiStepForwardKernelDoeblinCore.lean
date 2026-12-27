/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore
import CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinBase
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-!
# Multi-Step Forward Syracuse Kernel, Doeblin Monotonicity, & `SB #677` Contrast (`SB #711` Core)

Unconditional, non-closing Side-A finite-level multi-step Markov-kernel identities built on
`SB #710` Base/Core and `SB #711` Base (`collatz_conjecture_closed = false`; zero
`MeasureTheory`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero
legacy `#613`/`#614`/`#686`/`#689` hub imports, zero private helper clones).
-/

namespace CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinCore

open scoped BigOperators
open CollatzAnalytic.KrasikovReversibleStationaryChainCheegerBase
open CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore
open CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinBase

/-! ## 1. Multi-Step Syracuse Projection, 1D Pushforward, Mixture, & Harmonic Mean -/
section SyracuseMultiStep
variable (p : ℕ) [hp_fact : Fact p.Prime]
/-- Canonical unit projection `(ℤ/p^M ℤ)ˣ →* (ℤ/p^d ℤ)ˣ` for `d ≤ M`. -/
def unitProjTo {d M : ℕ} (hdM : d ≤ M) : (ZMod (p ^ M))ˣ →* (ZMod (p ^ d))ˣ := ZMod.unitsMap (pow_dvd_pow p hdM)
omit [Fact p.Prime] in
lemma unitProjTo_self (d : ℕ) (x : (ZMod (p ^ d))ˣ) : unitProjTo p le_rfl x = x := Units.ext (by
  change ZMod.castHom (pow_dvd_pow p le_rfl) (ZMod (p ^ d)) x.val = x.val; simp)
omit [Fact p.Prime] in
lemma unitProjTo_comp {d m M : ℕ} (h1 : d ≤ m) (h2 : m ≤ M) (x : (ZMod (p ^ M))ˣ) :
    unitProjTo p h1 (unitProjTo p h2 x) = unitProjTo p (h1.trans h2) x := Units.ext (by
  change (ZMod.castHom (pow_dvd_pow p h1) (ZMod (p ^ d))).comp
    (ZMod.castHom (pow_dvd_pow p h2) (ZMod (p ^ m))) x.val =
    ZMod.castHom (pow_dvd_pow p (h1.trans h2)) (ZMod (p ^ d)) x.val
  rw [ZMod.castHom_comp])
omit [Fact p.Prime] in
/-- Records the definitional identification between `unitProj` and `unitProjTo`. -/
lemma unitProj_eq_unitProjTo (l : ℕ) : unitProj p l = unitProjTo p (Nat.le_succ (l + 1)) := rfl
lemma generatesUnits_le {d M : ℕ} (hd : 1 ≤ d) (hdM : d ≤ M) {hp2 : p ≠ 2}
    (hgen : GeneratesUnits p M hp2) : GeneratesUnits p d hp2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdM
  induction k with
  | zero => exact hgen
  | succ k ih =>
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hd
      have h1 : 1 + l + k = (l + k) + 1 := by omega
      have h2 : 1 + l + (k + 1) = (l + k) + 2 := by omega
      exact ih (by omega) (by rw [h1]; exact generatesUnits_proj p (l := l + k) (hp2 := hp2) (by rw [← h2]; exact hgen))
lemma unitProj_syrNextUnit (l : ℕ) (x : (ZMod (p ^ (l + 3)))ˣ) :
    unitProj p (l + 1) (syrNextUnit p (l + 3) x) = syrNextUnit p (l + 2) (unitProj p (l + 1) x) := by
  rw [syrNextUnit_eq_syrNextLift_proj p (l + 1) x, unitProj_syrNextLift_succ p l, ← syrNextUnit_eq_syrNextLift_proj p l]
lemma syrD_succ (l : ℕ) : syrD p (l + 2) = p * syrD p (l + 1) := by
  unfold syrD; rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp_fact.out (by omega), Nat.totient_prime_pow hp_fact.out (by omega)]
  rw [show l + 2 - 1 = l + 1 by omega, show l + 1 - 1 = l by omega, pow_succ']; ring
lemma syrD_ge_two (l : ℕ) (hp2 : p ≠ 2) : 2 ≤ syrD p (l + 1) := by
  have hp3 : 3 ≤ p := by have := hp_fact.out.two_le; omega
  unfold syrD; rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp_fact.out (by omega)]
  exact (show 2 = 1 * 2 by norm_num).trans_le (Nat.mul_le_mul (Nat.one_le_pow l p (by omega)) (by omega))

lemma syrQ_proj_intertwine {l : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (x : (ZMod (p ^ (l + 3)))ˣ) (v : (ZMod (p ^ (l + 2)))ˣ) :
    ∑ y ∈ Finset.univ.filter (fun y => unitProj p (l + 1) y = v),
      syrQ p (l + 3) hp2 q x y = syrQ p (l + 2) hp2 q (unitProj p (l + 1) x) v := by
  set D := syrD p (l + 2)
  have hD_pos : 0 < D := syrD_pos p (l + 2)
  have hD_mul : syrD p (l + 3) = p * D := syrD_succ p (l + 1)
  have hden_small := one_sub_pow_pos hq0 hq1 hD_pos
  have haD : twoUnit p (l + 2) hp2 ^ D = 1 := pow_card_eq_one
  unfold syrQ; rw [Finset.sum_comm]
  have hinner : ∀ r : Fin (syrD p (l + 3)),
      (∑ y ∈ Finset.univ.filter (fun y => unitProj p (l + 1) y = v),
        if twoUnit p (l + 3) hp2 ^ (r.val + 1) * y = syrNextUnit p (l + 3) x
        then (1 - q) * q ^ r.val / (1 - q ^ syrD p (l + 3)) else 0) =
      if twoUnit p (l + 2) hp2 ^ (r.val + 1) * v = syrNextUnit p (l + 2) (unitProj p (l + 1) x)
      then (1 - q) * q ^ r.val / (1 - q ^ syrD p (l + 3)) else 0 := fun r => by
    let y₀ := (twoUnit p (l + 3) hp2 ^ (r.val + 1))⁻¹ * syrNextUnit p (l + 3) x
    have hiff : ∀ y, twoUnit p (l + 3) hp2 ^ (r.val + 1) * y = syrNextUnit p (l + 3) x ↔ y = y₀ :=
      fun _ => ⟨fun h => by dsimp only [y₀]; rw [← h, inv_mul_cancel_left],
                fun h => by rw [h]; dsimp only [y₀]; rw [mul_inv_cancel_left]⟩
    simp_rw [hiff, Finset.sum_ite_eq']
    have hmem : y₀ ∈ Finset.univ.filter (fun y => unitProj p (l + 1) y = v) ↔
        twoUnit p (l + 2) hp2 ^ (r.val + 1) * v = syrNextUnit p (l + 2) (unitProj p (l + 1) x) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y₀, map_mul, map_inv, map_pow,
        unitProj_twoUnit, unitProj_syrNextUnit]
      exact ⟨fun h => by rw [← h, mul_inv_cancel_left], fun h => by rw [← h, inv_mul_cancel_left]⟩
    simp [hmem]
  simp_rw [hinner]
  rw [← (finCongr hD_mul.symm).sum_comp, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hval : ∀ t : Fin p, (finCongr hD_mul.symm (finProdFinEquiv (t, j))).val = j.val + D * t.val :=
    fun t => by simp [finProdFinEquiv, finCongr]
  have hcond : ∀ t : Fin p,
      twoUnit p (l + 2) hp2 ^ ((finCongr hD_mul.symm (finProdFinEquiv (t, j))).val + 1) =
        twoUnit p (l + 2) hp2 ^ (j.val + 1) := fun t => by
    rw [hval t]
    calc twoUnit p (l + 2) hp2 ^ (j.val + D * t.val + 1)
        = twoUnit p (l + 2) hp2 ^ (D * t.val + (j.val + 1)) := by congr 1; omega
      _ = (twoUnit p (l + 2) hp2 ^ D) ^ t.val * twoUnit p (l + 2) hp2 ^ (j.val + 1) :=
            (pow_add _ _ _).trans (congrArg (· * _) (pow_mul _ _ _))
      _ = twoUnit p (l + 2) hp2 ^ (j.val + 1) := by rw [haD, one_pow, one_mul]
  have hsum_t : ∀ t : Fin p, q ^ (finCongr hD_mul.symm (finProdFinEquiv (t, j))).val =
      (q ^ D) ^ t.val * q ^ j.val := fun t => by
    rw [hval t, pow_add, pow_mul, mul_comm]
  simp_rw [hcond, hsum_t]
  split_ifs
  · have hqD_ne : q ^ D ≠ 1 := (pow_lt_one₀ hq0.le hq1 hD_pos.ne').ne
    have hgeom : ∑ t : Fin p, (q ^ D) ^ t.val = (1 - q ^ (p * D)) / (1 - q ^ D) := by
      rw [Fin.sum_univ_eq_sum_range (fun t => (q ^ D) ^ t), geom_sum_eq hqD_ne, ← pow_mul, mul_comm D p]
      field_simp [sub_ne_zero.mpr hqD_ne, sub_ne_zero.mpr hqD_ne.symm]; ring
    calc ∑ t : Fin p, (1 - q) * ((q ^ D) ^ t.val * q ^ j.val) / (1 - q ^ syrD p (l + 3))
        = (∑ t : Fin p, (q ^ D) ^ t.val) * ((1 - q) * q ^ j.val / (1 - q ^ (p * D))) := by
            rw [hD_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (1 - q) * q ^ j.val / (1 - q ^ D) := by
            rw [hgeom]; have h1 : 1 - q ^ (p * D) ≠ 0 := by
              rw [← hD_mul]; exact (one_sub_pow_pos hq0 hq1 (syrD_pos p (l + 3))).ne'
            field_simp [h1, hden_small.ne']
  · simp

theorem syrQ_matPow_proj_intertwine {l : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (k : ℕ) (x : (ZMod (p ^ (l + 3)))ˣ) (v : (ZMod (p ^ (l + 2)))ˣ) :
    ∑ y ∈ Finset.univ.filter (fun y => unitProj p (l + 1) y = v),
      matPow (syrQ p (l + 3) hp2 q) k x y =
    matPow (syrQ p (l + 2) hp2 q) k (unitProj p (l + 1) x) v := by
  induction k generalizing v with
  | zero => unfold matPow; rw [Finset.sum_ite_eq]; simp [eq_comm]
  | succ k ih =>
      show ∑ y ∈ Finset.univ.filter (fun y => unitProj p (l + 1) y = v),
          ∑ z, matPow (syrQ p (l + 3) hp2 q) k x z * syrQ p (l + 3) hp2 q z y =
        ∑ u, matPow (syrQ p (l + 2) hp2 q) k (unitProj p (l + 1) x) u * syrQ p (l + 2) hp2 q u v
      rw [Finset.sum_comm]
      calc ∑ z, ∑ y ∈ Finset.univ.filter (fun y => unitProj p (l + 1) y = v),
              matPow (syrQ p (l + 3) hp2 q) k x z * syrQ p (l + 3) hp2 q z y
          = ∑ z, matPow (syrQ p (l + 3) hp2 q) k x z * syrQ p (l + 2) hp2 q (unitProj p (l + 1) z) v :=
              Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum, syrQ_proj_intertwine p hq0 hq1 z v]
        _ = ∑ u, (∑ z ∈ Finset.univ.filter (fun z => unitProj p (l + 1) z = u),
              matPow (syrQ p (l + 3) hp2 q) k x z) * syrQ p (l + 2) hp2 q u v := by
              rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := unitProj p (l + 1)) (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
        _ = ∑ u, matPow (syrQ p (l + 2) hp2 q) k (unitProj p (l + 1) x) u * syrQ p (l + 2) hp2 q u v :=
              Finset.sum_congr rfl fun u _ => by rw [ih u]

/-- Multi-step marginal projection of `syrNu`. -/
theorem syrNu_marginal_to {d0 k : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a : (ZMod (p ^ (d0 + 1)))ˣ) :
    ∑ u ∈ Finset.univ.filter (fun u : (ZMod (p ^ (d0 + k + 1)))ˣ =>
        unitProjTo p (by omega) u = a), syrNu p hp2 q (d0 + k) u = syrNu p hp2 q d0 a := by
  induction k with
  | zero =>
      have : ∀ u : (ZMod (p ^ (d0 + 0 + 1)))ˣ, (unitProjTo p (by omega) u = a) ↔ u = a := fun u =>
        iff_of_eq (congrArg (· = a) (unitProjTo_self p (d0 + 1) u))
      simp_rw [this]
      rw [Finset.filter_eq' Finset.univ a]; simp
  | succ k ih =>
      have hfilt : ∀ w : (ZMod (p ^ (d0 + k + 1)))ˣ,
          (Finset.univ.filter (fun u : (ZMod (p ^ (d0 + k + 2)))ˣ =>
              unitProjTo p (by omega) u = a)).filter (fun u => unitProj p (d0 + k) u = w) =
          if unitProjTo p (by omega) w = a
          then Finset.univ.filter (fun u => unitProj p (d0 + k) u = w) else ∅ := fun w => by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hw
        · refine ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, fun hu => ?_⟩
          have hu' : unitProj p (d0 + k) u = w := (Finset.mem_filter.mp hu).2
          have hc := unitProjTo_comp p (show d0 + 1 ≤ d0 + k + 1 by omega)
            (show d0 + k + 1 ≤ d0 + k + 2 by omega) u
          exact ⟨by rw [← hc, ← unitProj_eq_unitProjTo p (d0 + k), hu', hw], hu'⟩
        · refine ⟨fun ⟨ha, hu⟩ => absurd ?_ hw, fun h => absurd h (by simp)⟩
          have hc := unitProjTo_comp p (show d0 + 1 ≤ d0 + k + 1 by omega)
            (show d0 + k + 1 ≤ d0 + k + 2 by omega) u
          have h1 : unitProjTo p (show d0 + 1 ≤ d0 + k + 1 by omega) (unitProj p (d0 + k) u) = a := by
            rw [unitProj_eq_unitProjTo p (d0 + k), hc, ha]
          rwa [hu] at h1
      have hstep_sum := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun u : (ZMod (p ^ (d0 + k + 2)))ˣ => unitProjTo p (show d0 + 1 ≤ d0 + k + 2 by omega) u = a))
        (t := Finset.univ) (g := unitProj p (d0 + k)) (f := syrNu p hp2 q (d0 + k + 1))
        (fun _ _ => Finset.mem_univ _)
      change ∑ u ∈ Finset.univ.filter (fun u : (ZMod (p ^ (d0 + k + 2)))ˣ =>
          unitProjTo p (show d0 + 1 ≤ d0 + k + 2 by omega) u = a), syrNu p hp2 q (d0 + k + 1) u = _
      rw [← hstep_sum]; simp_rw [hfilt]
      calc ∑ w : (ZMod (p ^ (d0 + k + 1)))ˣ,
            (∑ u ∈ if unitProjTo p (by omega) w = a
              then Finset.univ.filter (fun u => unitProj p (d0 + k) u = w) else ∅,
              syrNu p hp2 q (d0 + k + 1) u)
          = ∑ w ∈ Finset.univ.filter (fun w : (ZMod (p ^ (d0 + k + 1)))ˣ =>
              unitProjTo p (by omega) w = a), syrNu p hp2 q (d0 + k) w := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ => ?_
              split_ifs
              · exact syrNu_marginal p hq0 hq1 w
              · simp
        _ = syrNu p hp2 q d0 a := ih

lemma syrQtilde_row_sum (l : ℕ) {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (v : (ZMod (p ^ (l + 1)))ˣ) : ∑ y : (ZMod (p ^ (l + 2)))ˣ, syrQtilde p l hp2 q v y = 1 := by
  obtain ⟨x, rfl⟩ := unitProj_surjective p l v
  simp_rw [← syrQ_factor_eq]; exact syrQ_row_sum p hq0 hq1 x

lemma syrQtilde_pos (l : ℕ) {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hgen : GeneratesUnits p (l + 2) hp2) (v : (ZMod (p ^ (l + 1)))ˣ) (y : (ZMod (p ^ (l + 2)))ˣ) :
    0 < syrQtilde p l hp2 q v y := by
  obtain ⟨x, rfl⟩ := unitProj_surjective p l v
  rw [← syrQ_factor_eq]; exact syrQ_pos p hq0 hq1 hgen x y

lemma syrNu_pushforward_tilde (l : ℕ) {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (y : (ZMod (p ^ (l + 2)))ˣ) :
    ∑ v : (ZMod (p ^ (l + 1)))ˣ, syrNu p hp2 q l v * syrQtilde p l hp2 q v y =
      syrNu p hp2 q (l + 1) y := by
  rw [← syrNu_stationary p hq0 hq1 y]; symm; simp_rw [syrQ_factor_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := unitProj p l) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2],
    ← Finset.sum_mul, syrNu_marginal p hq0 hq1 v]

/-- Recursive 1D forward pushforward `r_a^{(d+k, d)}` on `(ℤ/p^{d+k}ℤ)ˣ` for `d = d0 + 1`. -/
noncomputable def syrR (hp2 : p ≠ 2) (q : ℝ) (d0 : ℕ)
    (a : (ZMod (p ^ (d0 + 1)))ˣ) : ∀ k : ℕ, (ZMod (p ^ (d0 + k + 1)))ˣ → ℝ
  | 0, y => if y = a then 1 else 0
  | k + 1, y => ∑ v : (ZMod (p ^ (d0 + k + 1)))ˣ,
      syrR hp2 q d0 a k v * syrQtilde p (d0 + k) hp2 q v y

/-- Exact `(M - d)`-step forward Syracuse factorisation `Q_M^{M-d}(x, y) = r_{x mod p^d}^{(M, d)}(y)`. -/
theorem syrR_eq_matPow_syrQ {d0 k : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (x y : (ZMod (p ^ (d0 + k + 2)))ˣ) :
    matPow (syrQ p (d0 + k + 2) hp2 q) (k + 1) x y =
      syrR p hp2 q d0 (unitProjTo p (by omega) x) (k + 1) y := by
  induction k with
  | zero =>
      rw [matPow_one, syrQ_factor_eq p d0 hp2 q x y]
      change syrQtilde p d0 hp2 q (unitProj p d0 x) y =
        ∑ v, (if v = unitProjTo p (Nat.le_succ (d0 + 1)) x then 1 else 0) * syrQtilde p d0 hp2 q v y
      simp [unitProj_eq_unitProjTo]
  | succ k ih =>
      show ∑ z, matPow (syrQ p (d0 + k + 3) hp2 q) (k + 1) x z * syrQ p (d0 + k + 3) hp2 q z y =
        ∑ v, syrR p hp2 q d0 (unitProjTo p (by omega) x) (k + 1) v *
          syrQtilde p (d0 + k + 1) hp2 q v y
      simp_rw [syrQ_factor_eq p (d0 + k + 1) hp2 q]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := unitProj p (d0 + k + 1)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2],
        ← Finset.sum_mul, syrQ_matPow_proj_intertwine p (l := d0 + k) (hp2 := hp2) hq0 hq1 (k + 1) x v,
        ih (unitProj p (d0 + k + 1) x) v, unitProj_eq_unitProjTo p (d0 + k + 1)]
      exact congrArg (fun a => syrR p hp2 q d0 a (k + 1) v * syrQtilde p (d0 + k + 1) hp2 q v y)
        (unitProjTo_comp p (show d0 + 1 ≤ d0 + k + 2 by omega) (Nat.le_succ (d0 + k + 2)) x)

theorem syrR_row_sum {d0 k : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a : (ZMod (p ^ (d0 + 1)))ˣ) : ∑ y : (ZMod (p ^ (d0 + k + 1)))ˣ, syrR p hp2 q d0 a k y = 1 := by
  induction k with
  | zero => unfold syrR; simp
  | succ k ih =>
      show ∑ y, ∑ v, syrR p hp2 q d0 a k v * syrQtilde p (d0 + k) hp2 q v y = 1
      rw [Finset.sum_comm]
      calc ∑ v, ∑ y, syrR p hp2 q d0 a k v * syrQtilde p (d0 + k) hp2 q v y
          = ∑ v, syrR p hp2 q d0 a k v * ∑ y, syrQtilde p (d0 + k) hp2 q v y :=
              Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
        _ = 1 := by simp_rw [syrQtilde_row_sum p (d0 + k) hq0 hq1, mul_one]; exact ih

theorem syrR_pos {d0 k : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hgen : GeneratesUnits p (d0 + k + 2) hp2) (a : (ZMod (p ^ (d0 + 1)))ˣ)
    (y : (ZMod (p ^ (d0 + k + 2)))ˣ) : 0 < syrR p hp2 q d0 a (k + 1) y := by
  induction k with
  | zero =>
      change 0 < ∑ v, (if v = a then 1 else 0) * syrQtilde p d0 hp2 q v y
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact syrQtilde_pos p d0 hq0 hq1 hgen a y
  | succ k ih =>
      have hgen' : GeneratesUnits p (d0 + k + 2) hp2 :=
        generatesUnits_le p (by omega) (Nat.le_succ (d0 + k + 2)) hgen
      exact Finset.sum_pos
        (fun v _ => mul_pos (ih hgen' v) (syrQtilde_pos p (d0 + k + 1) hq0 hq1 hgen v y))
        Finset.univ_nonempty

/-- Exact mixture identity `∑_{a ∈ U_d} ν_d(a) r_a^{(M, d)}(y) = ν_M(y)`. -/
theorem syrR_mixture_eq {d0 k : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (y : (ZMod (p ^ (d0 + k + 1)))ˣ) :
    ∑ a : (ZMod (p ^ (d0 + 1)))ˣ, syrNu p hp2 q d0 a * syrR p hp2 q d0 a k y =
      syrNu p hp2 q (d0 + k) y := by
  induction k with
  | zero => unfold syrR; simp
  | succ k ih =>
      show ∑ a, syrNu p hp2 q d0 a * ∑ v, syrR p hp2 q d0 a k v * syrQtilde p (d0 + k) hp2 q v y =
        syrNu p hp2 q (d0 + k + 1) y
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      calc ∑ v, ∑ a, syrNu p hp2 q d0 a * (syrR p hp2 q d0 a k v * syrQtilde p (d0 + k) hp2 q v y)
          = ∑ v, (∑ a, syrNu p hp2 q d0 a * syrR p hp2 q d0 a k v) * syrQtilde p (d0 + k) hp2 q v y :=
              Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ v, syrNu p hp2 q (d0 + k) v * syrQtilde p (d0 + k) hp2 q v y :=
              Finset.sum_congr rfl fun v _ => by rw [ih v]
        _ = syrNu p hp2 q (d0 + k + 1) y := syrNu_pushforward_tilde p (d0 + k) hq0 hq1 y

/-- Normalised stationary Syracuse density `H_M(y) = φ(p^M) ν_M(y)`. -/
noncomputable def syrH (hp2 : p ≠ 2) (q : ℝ) (l : ℕ) (y : (ZMod (p ^ (l + 1)))ˣ) : ℝ :=
  (syrD p (l + 1) : ℝ) * syrNu p hp2 q l y

/-- Exact harmonic-mean normalisation `E_{ν_M}[H_M⁻¹] = 1`. -/
theorem syrH_harmonic_mean_eq_one {l : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hgen : GeneratesUnits p (l + 1) hp2) :
    ∑ y : (ZMod (p ^ (l + 1)))ˣ, syrNu p hp2 q l y * (syrH p hp2 q l y)⁻¹ = 1 :=
  harmonicMean_inv_expect_eq_one (syrNu_pos p hq0 hq1 hgen)

/-! ## 2. Syracuse Multi-Step Spectral Parity, `χ²` Trace, & Monotonicity -/
theorem syr_gram_spectral_and_chi2 {d0 k : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hgen : GeneratesUnits p (d0 + k + 2) hp2) :
    let P := matPow (syrQ p (d0 + k + 2) hp2 q) (k + 1)
    let νd := syrNu p hp2 q d0; let νM := syrNu p hp2 q (d0 + k + 1)
    let r := fun a y => syrR p hp2 q d0 a (k + 1) y
    let T : ((ZMod (p ^ (d0 + k + 2)))ˣ → ℝ) →ₗ[ℝ] ((ZMod (p ^ (d0 + k + 2)))ˣ → ℝ) :=
      { toFun := matVec P
        map_add' := fun g₁ g₂ => funext fun x => by
          unfold matVec; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun s g => funext fun x => by
          unfold matVec; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring }
    Module.finrank ℝ (LinearMap.range T) ≤ syrD p (d0 + 1) ∧
    (∀ lam : ℝ, lam ≠ 0 →
      ((∃ g, g ≠ 0 ∧ ∀ y, matVec (revSymKernel P νM) g y = lam * g y) ↔
       (∃ c, c ≠ 0 ∧ ∀ a, matVec (gramMatrix νd νM r) c a = lam * c a))) ∧
    gramTrace νd νM r = ∑ y, revSymKernel P νM y y ∧
    gramTrace νd νM r - 1 = ∑ a, νd a * chiSq (r a) νM := by
  intro P νd νM r T
  have hgen_d : GeneratesUnits p (d0 + 1) hp2 :=
    generatesUnits_le p (Nat.succ_pos d0) (by omega) hgen
  have hνM_pos : ∀ y, 0 < νM y := syrNu_pos p hq0 hq1 hgen
  have hfac : ∀ x y, P x y = r (unitProjTo p (show d0 + 1 ≤ d0 + k + 2 by omega) x) y :=
    syrR_eq_matPow_syrQ p hq0 hq1
  have hfm : fibreMass νM (unitProjTo p (show d0 + 1 ≤ d0 + k + 2 by omega)) = νd :=
    funext fun a => syrNu_marginal_to p (d0 := d0) (k := k + 1) hq0 hq1 a
  refine ⟨factor_matVec_finrank_le (unitProjTo p (show d0 + 1 ≤ d0 + k + 2 by omega)) r hfac, ?_, ?_, ?_⟩
  · intro lam hlam
    have hsp := spectral_parity_iff hνM_pos (unitProjTo p (show d0 + 1 ≤ d0 + k + 2 by omega)) r hfac hlam
    rwa [hfm] at hsp
  · have htr := gramTrace_eq_revSymKernel_trace hνM_pos (unitProjTo p (show d0 + 1 ≤ d0 + k + 2 by omega)) r hfac
    rwa [hfm] at htr
  · exact gramTrace_sub_one_eq_weighted_chiSq (fun a => (syrNu_pos p hq0 hq1 hgen_d a).le)
      (syrNu_sum_eq_one p (l := d0) (hp2 := hp2) hq0 hq1) hνM_pos
      (syrNu_sum_eq_one p (l := d0 + k + 1) (hp2 := hp2) hq0 hq1)
      (syrR_row_sum p (d0 := d0) (k := k + 1) (hp2 := hp2) hq0 hq1)

theorem syr_data_processing_step {d0 k : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hgen : GeneratesUnits p (d0 + k + 3) hp2) :
    let νd := syrNu p hp2 q d0; let νp := syrNu p hp2 q (d0 + k + 1); let νc := syrNu p hp2 q (d0 + k + 2)
    let rp := fun a y => syrR p hp2 q d0 a (k + 1) y; let rc := fun a y => syrR p hp2 q d0 a (k + 2) y
    0 < doeblinFloor νp rp ∧ doeblinFloor νp rp ≤ doeblinFloor νc rc ∧ doeblinFloor νc rc ≤ 1 ∧
    1 ≤ envCeil νc rc ∧ envCeil νc rc ≤ envCeil νp rp ∧
    maxRatioOsc νc rc ≤ maxRatioOsc νp rp ∧ maxLogRatioOsc νc rc ≤ maxLogRatioOsc νp rp ∧
    (∀ a, chiSq (rc a) νc ≤ chiSq (rp a) νp) ∧ gramTrace νd νc rc ≤ gramTrace νd νp rp ∧
    sigma2Sq νd νc rc ≤ sigma2Sq νd νp rp ∧ sigma2Sq νd νp rp < 1 := by
  intro νd νp νc rp rc
  have hgen_p : GeneratesUnits p (d0 + k + 2) hp2 :=
    generatesUnits_le p (by omega) (Nat.le_succ (d0 + k + 2)) hgen
  have hgen_d : GeneratesUnits p (d0 + 1) hp2 :=
    generatesUnits_le p (Nat.succ_pos d0) (by omega) hgen
  have hνd_pos : ∀ a, 0 < νd a := syrNu_pos p (l := d0) hq0 hq1 hgen_d
  have hνp_pos : ∀ u, 0 < νp u := syrNu_pos p (l := d0 + k + 1) hq0 hq1 hgen_p
  have hνc_pos : ∀ y, 0 < νc y := syrNu_pos p (l := d0 + k + 2) hq0 hq1 hgen
  have hrp_pos : ∀ a u, 0 < rp a u := syrR_pos p (d0 := d0) (k := k) hq0 hq1 hgen_p
  have hQt_nn : ∀ u y, 0 ≤ syrQtilde p (d0 + k + 1) hp2 q u y :=
    fun u y => (syrQtilde_pos p (d0 + k + 1) hq0 hq1 hgen u y).le
  have hstat := syrNu_pushforward_tilde p (d0 + k + 1) (hp2 := hp2) hq0 hq1
  have hpush : ∀ a y, rc a y = ∑ u, rp a u * syrQtilde p (d0 + k + 1) hp2 q u y := fun _ _ => rfl
  have hd_pos : 0 < doeblinFloor νp rp :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun pair _ => div_pos (hrp_pos pair.1 pair.2) (hνp_pos pair.2)
  have hdeo := doeblin_env_osc_mono_step hνp_pos hνc_pos hQt_nn hstat hpush
  have hlog := logRatioOsc_anti_step hνp_pos hνc_pos hQt_nn hrp_pos hstat hpush
  have hbd_c := doeblinFloor_le_one_le_envCeil (fun a => (hνd_pos a).le)
    (syrNu_sum_eq_one p (l := d0) (hp2 := hp2) hq0 hq1) hνc_pos
    (syrR_mixture_eq p (d0 := d0) (k := k + 2) (hp2 := hp2) hq0 hq1)
  have hchi := chiSq_and_trace_anti_step (fun a => (hνd_pos a).le) hνp_pos hνc_pos hQt_nn
    (syrQtilde_row_sum p (d0 + k + 1) hq0 hq1) hstat hpush
  have hsig_anti := sigma2Sq_anti_step (syrD_ge_two p d0 hp2) hνd_pos hνp_pos hνc_pos hQt_nn
    (syrQtilde_row_sum p (d0 + k + 1) hq0 hq1) (fun a u => (hrp_pos a u).le)
    (syrR_row_sum p (d0 := d0) (k := k + 1) (hp2 := hp2) hq0 hq1)
    (syrR_mixture_eq p (d0 := d0) (k := k + 1) (hp2 := hp2) hq0 hq1) hstat hpush
  have hsig_lt := sigma2Sq_le_one_sub_doeblin_sq (syrD_ge_two p d0 hp2) hνd_pos
    (syrNu_sum_eq_one p (l := d0) (hp2 := hp2) hq0 hq1) hνp_pos
    (syrR_row_sum p (d0 := d0) (k := k + 1) (hp2 := hp2) hq0 hq1)
    (syrR_mixture_eq p (d0 := d0) (k := k + 1) (hp2 := hp2) hq0 hq1) hd_pos le_rfl
  exact ⟨hd_pos, hdeo.1, hbd_c.1, hbd_c.2, hdeo.2.1, hdeo.2.2.2, hlog.2,
    hchi.1, hchi.2, hsig_anti, lt_of_le_of_lt hsig_lt.2.1 hsig_lt.2.2⟩

theorem syr_data_processing_from_base {d0 k : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hgen : GeneratesUnits p (d0 + k + 2) hp2) :
    let νd := syrNu p hp2 q d0; let ν1 := syrNu p hp2 q (d0 + 1); let νM := syrNu p hp2 q (d0 + k + 1)
    let r1 := fun a y => syrR p hp2 q d0 a 1 y; let rM := fun a y => syrR p hp2 q d0 a (k + 1) y
    0 < doeblinFloor ν1 r1 ∧ doeblinFloor ν1 r1 ≤ doeblinFloor νM rM ∧ doeblinFloor νM rM ≤ 1 ∧
    1 ≤ envCeil νM rM ∧ envCeil νM rM ≤ envCeil ν1 r1 ∧
    maxRatioOsc νM rM ≤ maxRatioOsc ν1 r1 ∧ maxLogRatioOsc νM rM ≤ maxLogRatioOsc ν1 r1 ∧
    sigma2Sq νd νM rM ≤ sigma2Sq νd ν1 r1 ∧ sigma2Sq νd ν1 r1 < 1 := by
  induction k with
  | zero =>
      intro νd ν1 _ r1 _
      have hνd_pos : ∀ a, 0 < νd a := syrNu_pos p (l := d0) hq0 hq1
        (generatesUnits_le p (Nat.succ_pos d0) (Nat.le_succ (d0 + 1)) hgen)
      have hν1_pos : ∀ y, 0 < ν1 y := syrNu_pos p (l := d0 + 1) hq0 hq1 hgen
      have hd_pos : 0 < doeblinFloor ν1 r1 :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun pair _ =>
          div_pos (syrR_pos p (d0 := d0) (k := 0) hq0 hq1 hgen pair.1 pair.2) (hν1_pos pair.2)
      have hbd := doeblinFloor_le_one_le_envCeil (fun a => (hνd_pos a).le)
        (syrNu_sum_eq_one p (l := d0) (hp2 := hp2) hq0 hq1) hν1_pos
        (syrR_mixture_eq p (d0 := d0) (k := 1) (hp2 := hp2) hq0 hq1)
      have hsig_lt := sigma2Sq_le_one_sub_doeblin_sq (syrD_ge_two p d0 hp2) hνd_pos
        (syrNu_sum_eq_one p (l := d0) (hp2 := hp2) hq0 hq1) hν1_pos
        (syrR_row_sum p (d0 := d0) (k := 1) (hp2 := hp2) hq0 hq1)
        (syrR_mixture_eq p (d0 := d0) (k := 1) (hp2 := hp2) hq0 hq1) hd_pos le_rfl
      exact ⟨hd_pos, le_rfl, hbd.1, hbd.2, le_rfl, le_rfl, le_rfl, le_rfl,
        lt_of_le_of_lt hsig_lt.2.1 hsig_lt.2.2⟩
  | succ k ih =>
      have hih := ih (generatesUnits_le p (by omega) (Nat.le_succ (d0 + k + 2)) hgen)
      have hs := syr_data_processing_step p (d0 := d0) (k := k) hq0 hq1 hgen
      exact ⟨hih.1, hih.2.1.trans hs.2.1, hs.2.2.1, hs.2.2.2.1,
        hs.2.2.2.2.1.trans hih.2.2.2.2.1, hs.2.2.2.2.2.1.trans hih.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.1.trans hih.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1.trans hih.2.2.2.2.2.2.2.1,
        hih.2.2.2.2.2.2.2.2⟩
end SyracuseMultiStep

/-! ## 3. Exact `p = 3, d = 1` Closed Form for `σ₂²` -/
private lemma zmod3_units_pair :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (1 : (ZMod (3 ^ 1))ˣ) ≠ twoUnit 3 1 (by omega) ∧
    (Finset.univ : Finset (ZMod (3 ^ 1))ˣ) = {1, twoUnit 3 1 (by omega)} := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨by intro h; have hv := congrArg (fun u : (ZMod (3 ^ 1))ˣ => u.val.val) h; simp [twoUnit] at hv; exact absurd hv (by decide), ?_⟩
  ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hlt : u.val.val < 3 := by simpa using u.val.val_lt
  have hne0 : u.val.val ≠ 0 := fun h0 => by
    have hz : u.val = 0 := by rw [← ZMod.natCast_zmod_val u.val, h0]; simp
    exact Units.ne_zero u hz
  have h12 : u.val.val = 1 ∨ u.val.val = 2 := by omega
  rcases h12 with h1 | h2
  · left; exact Units.ext (by change u.val = 1; rw [← ZMod.natCast_zmod_val u.val, h1]; simp)
  · right; exact Units.ext (by
      change u.val = ((twoUnit 3 1 (by omega) : (ZMod (3 ^ 1))ˣ) : ZMod (3 ^ 1))
      rw [twoUnit_val, ← ZMod.natCast_zmod_val u.val, h2]; rfl)

theorem syr_p3_d1_sigma2Sq_eq (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hgen : let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; GeneratesUnits 3 (0 + k + 2) (by decide)) :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; let hp2 : (3 : ℕ) ≠ 2 := by decide
    let a₁ : (ZMod (3 ^ 1))ˣ := 1; let a₂ : (ZMod (3 ^ 1))ˣ := twoUnit 3 1 hp2
    let ν₁ := syrNu 3 hp2 q 0; let νM := syrNu 3 hp2 q (0 + k + 1)
    let r := fun a y => syrR 3 hp2 q 0 a (k + 1) y
    sigma2Sq ν₁ νM r = ν₁ a₁ * ν₁ a₂ * ∑ y, (r a₁ y - r a₂ y) ^ 2 / νM y ∧
    gramTrace ν₁ νM r - 1 = ν₁ a₁ * ν₁ a₂ * ∑ y, (r a₁ y - r a₂ y) ^ 2 / νM y := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; intro _ hp2 a₁ a₂ ν₁ νM r
  have hgen_d : GeneratesUnits 3 1 hp2 := generatesUnits_le 3 (by omega) (by omega) hgen
  have hpair := zmod3_units_pair
  exact card_two_sigma2Sq_eq
    (syrNu_pos 3 (l := 0) (hp2 := hp2) hq0 hq1 hgen_d)
    (syrNu_sum_eq_one 3 (l := 0) (hp2 := hp2) hq0 hq1)
    (syrNu_pos 3 (l := 0 + k + 1) (hp2 := hp2) hq0 hq1 hgen)
    (syrNu_sum_eq_one 3 (l := 0 + k + 1) (hp2 := hp2) hq0 hq1)
    (syrR_row_sum 3 (d0 := 0) (k := k + 1) (hp2 := hp2) hq0 hq1)
    (syrR_mixture_eq 3 (d0 := 0) (k := k + 1) (hp2 := hp2) hq0 hq1) hpair.1 hpair.2

/-! ## 4. Exact `SB #677` Multi-Step Disjoint-Support Contrast (`G = I`, `σ₂² = 1`, `δ = 0`) -/
section TreeShiftMultiStep

/-- Recursive multi-step pushforward on the `SB #677` tree-shift chain (`d = d0 + 1`, `M = d + k`). -/
def treeShiftR (p : ℕ) (hp0 : 0 < p) (w : Fin p → Fin p → ℝ) (d0 : ℕ)
    (a : Fin (p ^ (d0 + 1))) : ∀ k : ℕ, Fin (p ^ (d0 + k + 1)) → ℝ
  | 0, y => if y = a then 1 else 0
  | k + 1, y =>
      let q := y.val / p; let r := y.val % p
      treeShiftR p hp0 w d0 a k ⟨q, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact y.isLt)⟩ *
        w ⟨q % p, Nat.mod_lt _ hp0⟩ ⟨r, Nat.mod_lt _ hp0⟩

lemma treeShiftR_support_zero {p d0 k : ℕ} (hp0 : 0 < p) (w : Fin p → Fin p → ℝ)
    (a : Fin (p ^ (d0 + 1))) (y : Fin (p ^ (d0 + k + 1))) (hne : y.val / p ^ k ≠ a.val) :
    treeShiftR p hp0 w d0 a k y = 0 := by
  induction k with
  | zero => simp only [pow_zero, Nat.div_one] at hne; unfold treeShiftR; exact ite_eq_right fun h => hne (congrArg Fin.val h)
  | succ k ih =>
      dsimp only [treeShiftR]
      rw [ih _ (by rwa [Nat.div_div_eq_div_mul, ← pow_succ']), zero_mul]

lemma treeShiftR_pos_on_block {p d0 k : ℕ} (hp0 : 0 < p) {w : Fin p → Fin p → ℝ}
    (hw : ∀ a d, 0 < w a d) (a : Fin (p ^ (d0 + 1))) (y : Fin (p ^ (d0 + k + 1)))
    (heq : y.val / p ^ k = a.val) : 0 < treeShiftR p hp0 w d0 a k y := by
  induction k with
  | zero => simp only [pow_zero, Nat.div_one] at heq; unfold treeShiftR; simp [Fin.ext heq]
  | succ k ih =>
      dsimp only [treeShiftR]
      exact mul_pos (ih _ (by rwa [Nat.div_div_eq_div_mul, ← pow_succ'])) (hw _ _)

lemma treeShiftR_row_sum {p d0 k : ℕ} (hp0 : 0 < p) {w : Fin p → Fin p → ℝ}
    (hrow : ∀ a, ∑ d : Fin p, w a d = 1) (a : Fin (p ^ (d0 + 1))) :
    ∑ y : Fin (p ^ (d0 + k + 1)), treeShiftR p hp0 w d0 a k y = 1 := by
  induction k with
  | zero => unfold treeShiftR; simp
  | succ k ih =>
      let e : Fin (p ^ (d0 + k + 2)) ≃ Fin (p ^ (d0 + k + 1)) × Fin p :=
        { toFun := fun y => (⟨y.val / p, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact y.isLt)⟩,
                             ⟨y.val % p, Nat.mod_lt _ hp0⟩)
          invFun := fun qr => ⟨p * qr.1.val + qr.2.val, by
            have h1 : p ^ (d0 + k + 2) = p * p ^ (d0 + k + 1) := by rw [pow_succ']
            rw [h1]; nlinarith [qr.1.isLt, qr.2.isLt]⟩
          left_inv := fun y => Fin.ext (Nat.div_add_mod y.val p)
          right_inv := fun qr => Prod.ext
            (Fin.ext (by dsimp; rw [Nat.mul_add_div hp0, Nat.div_eq_of_lt qr.2.isLt, add_zero]))
            (Fin.ext (by dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt qr.2.isLt])) }
      change ∑ y : Fin (p ^ (d0 + k + 2)), treeShiftR p hp0 w d0 a (k + 1) y = 1
      rw [← (e.symm).sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (q : Fin (p ^ (d0 + k + 1))) (r : Fin p),
          treeShiftR p hp0 w d0 a (k + 1) (e.symm (q, r)) =
            treeShiftR p hp0 w d0 a k q * w ⟨q.val % p, Nat.mod_lt _ hp0⟩ r := fun q r => by
        have hq : (e.symm (q, r)).val / p = q.val := congrArg (·.1.val) (e.apply_symm_apply (q, r))
        have hr : (e.symm (q, r)).val % p = r.val := congrArg (·.2.val) (e.apply_symm_apply (q, r))
        dsimp only [treeShiftR]
        exact congrArg₂ (· * ·) (congrArg _ (Fin.ext hq)) (congrArg₂ w (Fin.ext (by simp [hq])) (Fin.ext hr))
      simp_rw [hterm, ← Finset.mul_sum, hrow, mul_one]; exact ih

lemma treeShiftR_mixture_eq {p d0 k : ℕ} (hp0 : 0 < p) {w : Fin p → Fin p → ℝ} {π : Fin p → ℝ}
    (y : Fin (p ^ (d0 + k + 1))) :
    ∑ a : Fin (p ^ (d0 + 1)), treeShiftNu p hp0 w π d0 a * treeShiftR p hp0 w d0 a k y =
      treeShiftNu p hp0 w π (d0 + k) y := by
  induction k with
  | zero => unfold treeShiftR; simp
  | succ k ih =>
      dsimp only [treeShiftR]
      calc ∑ a, treeShiftNu p hp0 w π d0 a *
            (treeShiftR p hp0 w d0 a k ⟨y.val / p, _⟩ * w ⟨(y.val / p) % p, _⟩ ⟨y.val % p, _⟩)
          = (∑ a, treeShiftNu p hp0 w π d0 a * treeShiftR p hp0 w d0 a k ⟨y.val / p, _⟩) *
              w ⟨(y.val / p) % p, _⟩ ⟨y.val % p, _⟩ := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = treeShiftNu p hp0 w π (d0 + k + 1) y := by rw [ih]; rfl

lemma treeShiftQ_proj_intertwine {p l : ℕ} (hp0 : 0 < p) (w : Fin p → Fin p → ℝ)
    (x : Fin (p ^ (l + 3))) (v : Fin (p ^ (l + 2))) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin (p ^ (l + 3)) => y.val % p ^ (l + 2) = v.val),
      treeShiftQ p (l + 1) hp0 w x y =
    treeShiftQ p l hp0 w ⟨x.val % p ^ (l + 2), Nat.mod_lt _ (pow_pos hp0 _)⟩ v := by
  set q := x.val % p ^ (l + 2)
  have hpow : p ^ (l + 2) = p * p ^ (l + 1) := by rw [pow_succ']
  let y_of (r : Fin p) : Fin (p ^ (l + 3)) :=
    ⟨q * p + r.val, by
      have hqlt : q < p ^ (l + 2) := Nat.mod_lt x.val (pow_pos hp0 (l + 2))
      have hp3 : p ^ (l + 3) = p ^ (l + 2) * p := by rw [pow_succ]
      rw [hp3]; nlinarith [r.isLt]⟩
  have hmod_y : ∀ r : Fin p, (q * p + r.val) % p ^ (l + 2) = (q % p ^ (l + 1)) * p + r.val := fun r => by
    have hsplit : q * p + r.val = ((q % p ^ (l + 1)) * p + r.val) + (q / p ^ (l + 1)) * p ^ (l + 2) := by
      have := Nat.div_add_mod q (p ^ (l + 1)); rw [hpow]; nlinarith
    have hlt : (q % p ^ (l + 1)) * p + r.val < p ^ (l + 2) := by
      have h1 : q % p ^ (l + 1) < p ^ (l + 1) := Nat.mod_lt q (pow_pos hp0 (l + 1))
      have hp2' : p ^ (l + 2) = p ^ (l + 1) * p := by rw [pow_succ]
      rw [hp2']; nlinarith [r.isLt]
    rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hrew : ∑ y ∈ Finset.univ.filter (fun y : Fin (p ^ (l + 3)) => y.val % p ^ (l + 2) = v.val),
        treeShiftQ p (l + 1) hp0 w x y =
      ∑ y ∈ Finset.univ.filter (fun y : Fin (p ^ (l + 3)) => y.val % p ^ (l + 2) = v.val ∧ y.val / p = q),
        w ⟨q % p, Nat.mod_lt _ hp0⟩ ⟨y.val % p, Nat.mod_lt _ hp0⟩ := by
    rw [show Finset.univ.filter (fun y : Fin (p ^ (l + 3)) => y.val % p ^ (l + 2) = v.val ∧ y.val / p = q) =
        (Finset.univ.filter (fun y : Fin (p ^ (l + 3)) => y.val % p ^ (l + 2) = v.val)).filter (fun y => y.val / p = q)
        from (Finset.filter_filter ..).symm]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold treeShiftQ
    by_cases hy : y.val / p = q
    · rw [ite_eq_left hy]
    · rw [ite_eq_right hy]
  rw [hrew]; unfold treeShiftQ
  by_cases hv : v.val / p = q % p ^ (l + 1)
  · rw [ite_eq_left hv]
    have hq_mod_eq : q % p ^ (l + 1) % p = q % p := by
      have : p ^ (l + 1) = p * p ^ l := by rw [pow_succ']
      rw [this, Nat.mod_mul_right_mod]
    calc ∑ y ∈ Finset.univ.filter (fun y : Fin (p ^ (l + 3)) => y.val % p ^ (l + 2) = v.val ∧ y.val / p = q),
          w ⟨q % p, Nat.mod_lt _ hp0⟩ ⟨y.val % p, Nat.mod_lt _ hp0⟩
        = w ⟨q % p, Nat.mod_lt _ hp0⟩ ⟨(y_of ⟨v.val % p, Nat.mod_lt _ hp0⟩).val % p, Nat.mod_lt _ hp0⟩ := by
            refine Finset.sum_eq_single (y_of ⟨v.val % p, Nat.mod_lt _ hp0⟩) (fun y hy hne => ?_) (fun hnot => ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              exfalso; apply hne; apply Fin.ext
              have hy_eq : y.val = q * p + y.val % p := by
                have := Nat.div_add_mod y.val p; rw [hy.2] at this; linarith
              have hvr : y.val % p = v.val % p := by rw [← Nat.mod_mul_right_mod y.val p (p ^ (l + 1)), ← hpow, hy.1]
              dsimp [y_of]; omega
            · exfalso; apply hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and, y_of]
              refine ⟨by rw [hmod_y ⟨v.val % p, Nat.mod_lt _ hp0⟩, ← hv]; have := Nat.div_add_mod v.val p; linarith,
                by rw [mul_comm q p, Nat.mul_add_div hp0, Nat.div_eq_of_lt (Nat.mod_lt _ hp0), add_zero]⟩
      _ = w ⟨q % p ^ (l + 1) % p, Nat.mod_lt _ hp0⟩ ⟨v.val % p, Nat.mod_lt _ hp0⟩ :=
            congrArg₂ w (Fin.ext hq_mod_eq.symm)
              (Fin.ext (by dsimp [y_of]; rw [mul_comm q p, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hp0)]))
  · rw [ite_eq_right hv]; refine Finset.sum_eq_zero fun y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy; exfalso; apply hv
    have hy_eq : y.val = q * p + y.val % p := by
      have := Nat.div_add_mod y.val p; rw [hy.2] at this; linarith
    rw [← hy.1, hy_eq, hmod_y ⟨y.val % p, Nat.mod_lt _ hp0⟩,
      mul_comm _ p, Nat.mul_add_div hp0, Nat.div_eq_of_lt (Nat.mod_lt _ hp0), add_zero]

theorem treeShift_matPow_proj_intertwine {p l : ℕ} (hp0 : 0 < p) (w : Fin p → Fin p → ℝ)
    (k : ℕ) (x : Fin (p ^ (l + 3))) (v : Fin (p ^ (l + 2))) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin (p ^ (l + 3)) => y.val % p ^ (l + 2) = v.val),
      matPow (treeShiftQ p (l + 1) hp0 w) k x y =
    matPow (treeShiftQ p l hp0 w) k ⟨x.val % p ^ (l + 2), Nat.mod_lt _ (pow_pos hp0 _)⟩ v := by
  induction k generalizing v with
  | zero =>
      unfold matPow; simp_rw [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : x.val % p ^ (l + 2) = v.val
      · simp [h]
      · simp [h, show (⟨x.val % p ^ (l + 2), Nat.mod_lt _ (pow_pos hp0 _)⟩ : Fin (p ^ (l + 2))) ≠ v from
          fun heq => h (congrArg Fin.val heq)]
  | succ k ih =>
      show ∑ y ∈ Finset.univ.filter (fun y : Fin (p ^ (l + 3)) => y.val % p ^ (l + 2) = v.val),
          ∑ z, matPow (treeShiftQ p (l + 1) hp0 w) k x z * treeShiftQ p (l + 1) hp0 w z y =
        ∑ u, matPow (treeShiftQ p l hp0 w) k ⟨x.val % p ^ (l + 2), _⟩ u * treeShiftQ p l hp0 w u v
      rw [Finset.sum_comm]
      calc ∑ z, ∑ y ∈ Finset.univ.filter (fun y : Fin (p ^ (l + 3)) => y.val % p ^ (l + 2) = v.val),
              matPow (treeShiftQ p (l + 1) hp0 w) k x z * treeShiftQ p (l + 1) hp0 w z y
          = ∑ z, matPow (treeShiftQ p (l + 1) hp0 w) k x z *
              treeShiftQ p l hp0 w ⟨z.val % p ^ (l + 2), Nat.mod_lt _ (pow_pos hp0 _)⟩ v :=
              Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum, treeShiftQ_proj_intertwine hp0 w z v]
        _ = ∑ u : Fin (p ^ (l + 2)),
              (∑ z ∈ Finset.univ.filter (fun z : Fin (p ^ (l + 3)) => z.val % p ^ (l + 2) = u.val),
                matPow (treeShiftQ p (l + 1) hp0 w) k x z) * treeShiftQ p l hp0 w u v := by
              rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := fun z : Fin (p ^ (l + 3)) => (⟨z.val % p ^ (l + 2), Nat.mod_lt _ (pow_pos hp0 _)⟩ : Fin (p ^ (l + 2))))
                (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun u _ => ?_
              have hfeq : Finset.univ.filter (fun z : Fin (p ^ (l + 3)) =>
                  (⟨z.val % p ^ (l + 2), Nat.mod_lt _ (pow_pos hp0 _)⟩ : Fin (p ^ (l + 2))) = u) =
                Finset.univ.filter (fun z : Fin (p ^ (l + 3)) => z.val % p ^ (l + 2) = u.val) := by ext z; simp [Fin.ext_iff]
              rw [hfeq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun z hz => congrArg _ (congrArg (fun a => treeShiftQ p l hp0 w a v)
                (Fin.ext (Finset.mem_filter.mp hz).2))
        _ = ∑ u, matPow (treeShiftQ p l hp0 w) k ⟨x.val % p ^ (l + 2), _⟩ u * treeShiftQ p l hp0 w u v :=
              Finset.sum_congr rfl fun u _ => by rw [ih u]

theorem treeShift_matPow_eq_R {p d0 k : ℕ} (hp0 : 0 < p) (w : Fin p → Fin p → ℝ)
    (x y : Fin (p ^ (d0 + k + 2))) :
    matPow (treeShiftQ p (d0 + k) hp0 w) (k + 1) x y =
      treeShiftR p hp0 w d0 ⟨x.val % p ^ (d0 + 1), Nat.mod_lt _ (pow_pos hp0 _)⟩ (k + 1) y := by
  induction k with
  | zero =>
      rw [matPow_one]; unfold treeShiftQ; dsimp only [treeShiftR]
      by_cases h : y.val / p = x.val % p ^ (d0 + 1)
      · rw [ite_eq_left h, show (⟨y.val / p, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact y.isLt)⟩ : Fin (p ^ (d0 + 1))) =
            ⟨x.val % p ^ (d0 + 1), Nat.mod_lt _ (pow_pos hp0 _)⟩ from Fin.ext h,
          ite_eq_left rfl, one_mul]
        exact congrArg₂ w (Fin.ext (by simp [h])) (Fin.ext rfl)
      · rw [ite_eq_right h, ite_eq_right (fun heq => h (congrArg Fin.val heq)), zero_mul]
  | succ k ih =>
      show ∑ z, matPow (treeShiftQ p (d0 + k + 1) hp0 w) (k + 1) x z * treeShiftQ p (d0 + k + 1) hp0 w z y =
        treeShiftR p hp0 w d0 ⟨x.val % p ^ (d0 + 1), _⟩ (k + 2) y
      let v : Fin (p ^ (d0 + k + 2)) := ⟨y.val / p, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact y.isLt)⟩
      have hsum_z : ∀ z : Fin (p ^ (d0 + k + 3)),
          matPow (treeShiftQ p (d0 + k + 1) hp0 w) (k + 1) x z * treeShiftQ p (d0 + k + 1) hp0 w z y =
          if z.val % p ^ (d0 + k + 2) = v.val
          then matPow (treeShiftQ p (d0 + k + 1) hp0 w) (k + 1) x z *
            w ⟨v.val % p, Nat.mod_lt _ hp0⟩ ⟨y.val % p, Nat.mod_lt _ hp0⟩ else 0 := fun z => by
        unfold treeShiftQ
        by_cases h : y.val / p = z.val % p ^ (d0 + k + 2)
        · rw [ite_eq_left h, ite_eq_left h.symm]
          exact congrArg _ (congrArg (fun a => w a ⟨y.val % p, _⟩) (Fin.ext (by simp [v, h])))
        · rw [ite_eq_right h, mul_zero, ite_eq_right (fun heq => h heq.symm)]
      simp_rw [hsum_z, ← Finset.sum_filter, ← Finset.sum_mul]
      rw [treeShift_matPow_proj_intertwine (l := d0 + k) hp0 w (k + 1) x v,
        ih ⟨x.val % p ^ (d0 + k + 2), Nat.mod_lt _ (pow_pos hp0 _)⟩ v]
      unfold treeShiftR
      exact congrArg (· * w ⟨v.val % p, Nat.mod_lt _ hp0⟩ ⟨y.val % p, Nat.mod_lt _ hp0⟩)
        (congrArg (fun a => treeShiftR p hp0 w d0 a (k + 1) v)
          (Fin.ext (Nat.mod_mod_of_dvd x.val (pow_dvd_pow p (by omega)))))

/-- Exact Pillar 4 `SB #677` multi-step disjoint-support contrast for all `p ≥ 2`, `d ≥ 1`, `M > d`. -/
theorem treeShift_multistep_disjoint_contrast {p d0 k : ℕ} (hp : 2 ≤ p) (hp0 : 0 < p)
    {w : Fin p → Fin p → ℝ} {π : Fin p → ℝ}
    (hw : ∀ a d, 0 < w a d) (hrow : ∀ a, ∑ d : Fin p, w a d = 1) (hπ : ∀ d, 0 < π d) :
    let _ : Nonempty (Fin (p ^ (d0 + 1))) := ⟨⟨0, pow_pos hp0 _⟩⟩
    let _ : Nonempty (Fin (p ^ (d0 + k + 2))) := ⟨⟨0, pow_pos hp0 _⟩⟩
    let νd := treeShiftNu p hp0 w π d0; let νM := treeShiftNu p hp0 w π (d0 + k + 1)
    let r := fun a y => treeShiftR p hp0 w d0 a (k + 1) y
    (∀ a y, y.val / p ^ (k + 1) ≠ a.val → r a y = 0) ∧
    (∀ a y, y.val / p ^ (k + 1) = a.val → 0 < r a y) ∧
    (∀ y, ∑ a, νd a * r a y = νM y) ∧
    (∀ a b, gramMatrix νd νM r a b = if a = b then 1 else 0) ∧
    gramTrace νd νM r - 1 = (p ^ (d0 + 1) : ℝ) - 1 ∧
    sigma2Sq νd νM r = 1 ∧ doeblinFloor νM r = 0 ∧ (∀ a, ∃ y₁ y₂, r a y₁ = 0 ∧ 0 < r a y₂) := by
  intro _ _ νd νM r
  have hpd_ge2 : 2 ≤ p ^ (d0 + 1) := hp.trans (Nat.le_self_pow (Nat.succ_ne_zero d0) p)
  have hdisj : ∀ a b y, a ≠ b → r a y = 0 ∨ r b y = 0 := fun a b y hab => by
    by_cases ha : y.val / p ^ (k + 1) = a.val
    · exact Or.inr (treeShiftR_support_zero hp0 w b y (by rw [ha]; exact fun h => hab (Fin.ext h)))
    · exact Or.inl (treeShiftR_support_zero hp0 w a y ha)
  have hres := disjoint_support_contrast (by rwa [Fintype.card_fin])
    (treeShiftNu_pos hp0 hw hπ) (treeShiftNu_pos hp0 hw hπ)
    (fun a y => by
      by_cases ha : y.val / p ^ (k + 1) = a.val
      · exact (treeShiftR_pos_on_block hp0 hw a y ha).le
      · rw [treeShiftR_support_zero hp0 w a y ha])
    (treeShiftR_row_sum hp0 hrow) (treeShiftR_mixture_eq hp0) hdisj
  have hosc : ∀ a : Fin (p ^ (d0 + 1)), ∃ y₁ y₂ : Fin (p ^ (d0 + k + 2)), r a y₁ = 0 ∧ 0 < r a y₂ := fun a => by
    let b : Fin (p ^ (d0 + 1)) := if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hpow : p ^ (d0 + k + 2) = p ^ (d0 + 1) * p ^ (k + 1) := by rw [← pow_add]; congr 1; omega
    exact ⟨⟨b.val * p ^ (k + 1), by rw [hpow]; exact Nat.mul_lt_mul_of_pos_right b.isLt (pow_pos hp0 _)⟩,
      ⟨a.val * p ^ (k + 1), by rw [hpow]; exact Nat.mul_lt_mul_of_pos_right a.isLt (pow_pos hp0 _)⟩,
      treeShiftR_support_zero hp0 w a _ (by
        change (b.val * p ^ (k + 1)) / p ^ (k + 1) ≠ a.val
        rw [Nat.mul_div_cancel _ (pow_pos hp0 _)]
        by_cases ha0 : a.val = 0
        · simp [b, ha0]
        · simp [b, ha0]; exact Ne.symm ha0),
      treeShiftR_pos_on_block hp0 hw a _ (by
        change (a.val * p ^ (k + 1)) / p ^ (k + 1) = a.val; exact Nat.mul_div_cancel _ (pow_pos hp0 _))⟩
  exact ⟨fun a y hne => treeShiftR_support_zero hp0 w a y hne,
    fun a y heq => treeShiftR_pos_on_block hp0 hw a y heq,
    treeShiftR_mixture_eq hp0, hres.1,
    by change gramTrace (treeShiftNu p hp0 w π d0) (treeShiftNu p hp0 w π (d0 + (k + 1)))
        (fun a => treeShiftR p hp0 w d0 a (k + 1)) - 1 = (p ^ (d0 + 1) : ℝ) - 1
       rw [hres.2.1, Fintype.card_fin, Nat.cast_pow],
    hres.2.2.1, hres.2.2.2, hosc⟩
end TreeShiftMultiStep

/-! ## 5. Principal Unconditional Theorem (`SB #711`) -/
/-- Principal declaration `SB #711`: unconditional finite-level multi-step forward Syracuse
Markov-kernel identities for all odd primes `p` with `GeneratesUnits p M hp2`, all `α > 0`
(`q = 2^{-α}`), and all `M > d ≥ 1`, plus exact `p = 3, d = 1` closed form, `GeneratesUnits 3 2`
non-vacuity witness, and exact `SB #677` disjoint-support contrast
(`collatz_conjecture_closed = false`). -/
theorem krasikov_multistep_forward_kernel_doeblin_core :
    (∀ (p d0 k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (α : ℝ), 0 < α →
      let q := (2 : ℝ) ^ (-α)
      GeneratesUnits p (d0 + k + 2) hp2 →
      let P := matPow (syrQ p (d0 + k + 2) hp2 q) (k + 1)
      let νd := syrNu p hp2 q d0; let ν1 := syrNu p hp2 q (d0 + 1); let νM := syrNu p hp2 q (d0 + k + 1)
      let r1 := fun a y => syrR p hp2 q d0 a 1 y; let rM := fun a y => syrR p hp2 q d0 a (k + 1) y
      (∀ x y, P x y = rM (unitProjTo p (by omega) x) y) ∧
      (∀ y, ∑ a, νd a * rM a y = νM y) ∧
      (∑ y, νM y * (syrH p hp2 q (d0 + k + 1) y)⁻¹ = 1) ∧
      gramTrace νd νM rM - 1 = ∑ a, νd a * chiSq (rM a) νM ∧
      (∀ lam : ℝ, lam ≠ 0 →
        ((∃ g, g ≠ 0 ∧ ∀ y, matVec (revSymKernel P νM) g y = lam * g y) ↔
         (∃ c, c ≠ 0 ∧ ∀ a, matVec (gramMatrix νd νM rM) c a = lam * c a))) ∧
      0 < doeblinFloor ν1 r1 ∧ doeblinFloor ν1 r1 ≤ doeblinFloor νM rM ∧ doeblinFloor νM rM ≤ 1 ∧
      1 ≤ envCeil νM rM ∧ envCeil νM rM ≤ envCeil ν1 r1 ∧
      maxLogRatioOsc νM rM ≤ maxLogRatioOsc ν1 r1 ∧
      sigma2Sq νd νM rM ≤ sigma2Sq νd ν1 r1 ∧ sigma2Sq νd ν1 r1 < 1) ∧
    (∀ (k : ℕ) (α : ℝ), 0 < α →
      let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; let hp2 : (3 : ℕ) ≠ 2 := by decide
      let q := (2 : ℝ) ^ (-α)
      GeneratesUnits 3 (0 + k + 2) hp2 →
      let ν₁ := syrNu 3 hp2 q 0; let νM := syrNu 3 hp2 q (0 + k + 1)
      let r := fun a y => syrR 3 hp2 q 0 a (k + 1) y
      sigma2Sq ν₁ νM r = ν₁ 1 * ν₁ (twoUnit 3 1 hp2) * ∑ y, (r 1 y - r (twoUnit 3 1 hp2) y) ^ 2 / νM y) ∧
    (∀ (p d0 k : ℕ) (hp : 2 ≤ p) (w : Fin p → Fin p → ℝ) (π : Fin p → ℝ),
      (∀ a d, 0 < w a d) → (∀ a, ∑ d : Fin p, w a d = 1) → (∀ d, 0 < π d) →
      let _ : Nonempty (Fin (p ^ (d0 + 1))) := ⟨⟨0, pow_pos (by omega) _⟩⟩
      let _ : Nonempty (Fin (p ^ (d0 + k + 2))) := ⟨⟨0, pow_pos (by omega) _⟩⟩
      let νd := treeShiftNu p (by omega) w π d0; let νM := treeShiftNu p (by omega) w π (d0 + k + 1)
      let r := fun a y => treeShiftR p (by omega) w d0 a (k + 1) y
      (∀ a b, gramMatrix νd νM r a b = if a = b then 1 else 0) ∧
      gramTrace νd νM r - 1 = (p ^ (d0 + 1) : ℝ) - 1 ∧
      sigma2Sq νd νM r = 1 ∧ doeblinFloor νM r = 0 ∧ (∀ a, ∃ y₁ y₂, r a y₁ = 0 ∧ 0 < r a y₂)) ∧
    (let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; GeneratesUnits 3 2 (by decide)) := by
  refine ⟨?_, ?_, ?_, generatesUnits_three_two⟩
  · intro p d0 k _ hp2 α hα q hgen
    have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) (-α)
    have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hsp := syr_gram_spectral_and_chi2 p (d0 := d0) (k := k) hq0 hq1 hgen
    have hdp := syr_data_processing_from_base p (d0 := d0) (k := k) hq0 hq1 hgen
    exact ⟨syrR_eq_matPow_syrQ p hq0 hq1, syrR_mixture_eq p (k := k + 1) hq0 hq1,
      syrH_harmonic_mean_eq_one p hq0 hq1 hgen, hsp.2.2.2, hsp.2.1,
      hdp.1, hdp.2.1, hdp.2.2.1, hdp.2.2.2.1, hdp.2.2.2.2.1,
      hdp.2.2.2.2.2.2.1, hdp.2.2.2.2.2.2.2.1, hdp.2.2.2.2.2.2.2.2⟩
  · intro k α hα _ hp2 q hgen
    exact (syr_p3_d1_sigma2Sq_eq k (Real.rpow_pos_of_pos (by norm_num) (-α))
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)) hgen).1
  · intro p d0 k hp w π hw hrow hπ _ _
    have h := treeShift_multistep_disjoint_contrast (d0 := d0) (k := k) hp (by omega) hw hrow hπ
    exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

end CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinCore

/- APAF Bioinformatics | KrasikovMultiStepForwardKernelDoeblinCore.lean | Approved | 2026-12-27 -/
