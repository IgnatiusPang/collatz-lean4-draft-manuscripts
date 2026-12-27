/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovReversibleStationaryChainCheegerBase
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-!
# Forward Syracuse Fibre Compression, Rank-1 Nilpotency, & `SB #677` Contrast (`SB #710` Core)

Unconditional, non-closing Side-A finite-level Markov-chain and spectral theorems built on
`KrasikovReversibleStationaryChainCheegerBase` (`collatz_conjecture_closed = false`; zero
`MeasureTheory`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero
legacy `#613`/`#614`/`#686`/`#689` hub imports, zero private helper clones).
-/

namespace CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore

open scoped BigOperators
open CollatzAnalytic.KrasikovReversibleStationaryChainCheegerBase

/-! ## 1. `M`-Step Rank-1 Nilpotency -/
section Nilpotency
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem matPow_eq_rank1_implies_unique_stat {Q : α → α → ℝ} {ν μ : α → ℝ} {M : ℕ}
    (hnilp : ∀ x y, matPow Q M x y = ν y)
    (hμ_sum : ∑ x : α, μ x = 1) (hμ_stat : ∀ y, ∑ x : α, μ x * Q x y = μ y) (y : α) :
    μ y = ν y := by
  have hpow := matPow_stationary hμ_stat M y
  simp_rw [hnilp, ← Finset.sum_mul, hμ_sum, one_mul] at hpow; exact hpow.symm

theorem matPow_eq_rank1_zero_var {Q : α → α → ℝ} {ν : α → ℝ} {M : ℕ}
    (hν_sum : ∑ x : α, ν x = 1) (hnilp : ∀ x y, matPow Q M x y = ν y) (g : α → ℝ) :
    (∀ x, matVec (matPow Q M) g x = l2Mean ν g) ∧ l2Var ν (matVec (matPow Q M) g) = 0 := by
  have hconst : ∀ x, matVec (matPow Q M) g x = l2Mean ν g := fun x => by
    unfold matVec l2Mean; simp_rw [hnilp]
  have hmean : l2Mean ν (matVec (matPow Q M) g) = l2Mean ν g := by
    unfold l2Mean; simp_rw [hconst, ← Finset.sum_mul, hν_sum, one_mul]; rfl
  exact ⟨hconst, Finset.sum_eq_zero fun x _ => by
    rw [hconst x, hmean, sub_self, zero_pow two_ne_zero, mul_zero]⟩

theorem matPow_eq_rank1_all_ge {Q : α → α → ℝ} {ν : α → ℝ} {M : ℕ}
    (h : IsStationaryChain Q ν) (hnilp : ∀ x y, matPow Q M x y = ν y)
    {m : ℕ} (hm : M ≤ m) (x y : α) : matPow Q m x y = ν y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k generalizing y with
  | zero => exact hnilp x y
  | succ k ih =>
      show matMul (matPow Q (M + k)) Q x y = ν y; unfold matMul
      calc ∑ z : α, matPow Q (M + k) x z * Q z y
          = ∑ z : α, ν z * Q z y := Finset.sum_congr rfl fun z _ => by rw [ih z (by omega)]
        _ = ν y := h.nu_stat y

theorem matPow_eq_rank1_of_const_rows {Q : α → α → ℝ} {ν : α → ℝ} {M : ℕ}
    (h : IsStationaryChain Q ν) (hconst : ∀ x₁ x₂ y, matPow Q M x₁ y = matPow Q M x₂ y)
    (x y : α) : matPow Q M x y = ν y := by
  calc matPow Q M x y = (∑ x' : α, ν x') * matPow Q M x y := by rw [h.nu_sum, one_mul]
    _ = ∑ x' : α, ν x' * matPow Q M x' y := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x' _ => by rw [hconst x x' y]
    _ = ν y := matPow_stationary h.nu_stat M y
end Nilpotency

/-! ## 2. Concrete `p`-Adic Forward Syracuse Fibre Projection & Chain `Q_M` -/
theorem syr_fiber_congruence {p M x₁ x₂ : ℕ} (hM : 2 ≤ M)
    (hmod : x₁ ≡ x₂ [MOD p ^ (M - 1)]) : p * x₁ + 1 ≡ p * x₂ + 1 [MOD p ^ M] := by
  have hpow : p ^ M = p * p ^ (M - 1) := by rw [← pow_succ', show M - 1 + 1 = M by omega]
  have hmul : p * x₁ ≡ p * x₂ [MOD p ^ M] := by
    rw [hpow, Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]; exact congrArg (p * ·) hmod
  exact hmul.add_right 1

theorem syr_fiber_mod_eq (p M x : ℕ) (hM : 2 ≤ M) :
    p * x + 1 ≡ p * (x % p ^ (M - 1)) + 1 [MOD p ^ M] :=
  syr_fiber_congruence hM (Nat.mod_modEq x (p ^ (M - 1))).symm

theorem syr_fiber_coprime (p M x : ℕ) (hp : p.Prime) : Nat.Coprime (p * x + 1) (p ^ M) :=
  (hp.coprime_iff_not_dvd.mpr fun hd =>
    hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p x)).mp hd)).symm.pow_right M

lemma one_sub_pow_pos {q : ℝ} {D : ℕ} (hq0 : 0 < q) (hq1 : q < 1) (hD : 0 < D) :
    0 < 1 - q ^ D := by linarith [pow_lt_one₀ hq0.le hq1 hD.ne']

lemma geom_fin_sum_eq {q : ℝ} (hq1 : q ≠ 1) (D : ℕ) :
    ∑ r : Fin D, (1 - q) * q ^ r.val = 1 - q ^ D := by
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => q ^ i), geom_sum_eq hq1]
  field_simp [sub_ne_zero.mpr hq1.symm, show q - 1 ≠ 0 from sub_ne_zero.mpr hq1]; ring

lemma twoMap_telescope {G : Type*} [Group G] (a : G) {D : ℕ}
    (haD : a ^ D = 1) {q : ℝ} (hqD : 1 - q ^ D ≠ 0) (em : G → ℝ) (u : G) :
    let ν : G → ℝ := fun x => (1 / (1 - q ^ D)) * ∑ r : Fin D, q ^ r.val * em (a ^ r.val * x)
    ν u - q * ν (a * u) = em u := by
  intro ν
  have hshift : q * ∑ r : Fin D, q ^ r.val * em (a ^ r.val * (a * u)) =
      ∑ r : Fin D, q ^ (r.val + 1) * em (a ^ (r.val + 1) * u) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc (a ^ r.val) a u, ← pow_succ a r.val, ← mul_assoc q (q ^ r.val), ← pow_succ' q r.val]
  have hsplit : ∀ k : ℕ, (∑ i ∈ Finset.range k, q ^ i * em (a ^ i * u)) -
      (∑ i ∈ Finset.range k, q ^ (i + 1) * em (a ^ (i + 1) * u)) = em u - q ^ k * em (a ^ k * u) :=
    fun k => by induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
  have htelesc : (∑ r : Fin D, q ^ r.val * em (a ^ r.val * u)) -
      (∑ r : Fin D, q ^ (r.val + 1) * em (a ^ (r.val + 1) * u)) = (1 - q ^ D) * em u := by
    rw [Fin.sum_univ_eq_sum_range (fun i => q ^ i * em (a ^ i * u)),
        Fin.sum_univ_eq_sum_range (fun i => q ^ (i + 1) * em (a ^ (i + 1) * u)),
        hsplit D, haD, one_mul]; ring
  dsimp only [ν]
  have hmul : (1 / (1 - q ^ D)) * ∑ r : Fin D, q ^ r.val * em (a ^ r.val * u) -
      q * ((1 / (1 - q ^ D)) * ∑ r : Fin D, q ^ r.val * em (a ^ r.val * (a * u))) =
      (1 / (1 - q ^ D)) * ((∑ r : Fin D, q ^ r.val * em (a ^ r.val * u)) -
        q * ∑ r : Fin D, q ^ r.val * em (a ^ r.val * (a * u))) := by ring
  rw [hmul, hshift, htelesc]; field_simp [hqD]

lemma twoMap_unique {G : Type*} [Group G] (a : G) {D : ℕ}
    (haD : a ^ D = 1) {q : ℝ} (hqD : 1 - q ^ D ≠ 0) (f g : G → ℝ)
    (heq : ∀ u, f u - q * f (a * u) = g u - q * g (a * u)) (u : G) : f u = g u := by
  have hiter : ∀ k : ℕ, ∀ x, f x - g x = q ^ k * (f (a ^ k * x) - g (a ^ k * x)) := fun k => by
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [show f x - g x = q * (f (a * x) - g (a * x)) by linarith [heq x],
        ih (a * x), ← mul_assoc (a ^ k) a x, ← pow_succ a k, ← mul_assoc q (q ^ k), ← pow_succ' q k]
  have hD := hiter D u; rw [haD, one_mul] at hD
  linarith [(mul_eq_zero.mp (show (1 - q ^ D) * (f u - g u) = 0 by linarith)).resolve_left hqD]

section SyracuseChain
variable (p : ℕ) [hp_fact : Fact p.Prime]

private lemma p_prime : p.Prime := hp_fact.out
instance instNeZeroPowP (M : ℕ) : NeZero (p ^ M) := ⟨pow_ne_zero M (p_prime p).ne_zero⟩

def twoUnit (M : ℕ) (hp2 : p ≠ 2) : (ZMod (p ^ M))ˣ :=
  ZMod.unitOfCoprime 2 ((Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (p_prime p)).mp hd).symm).pow_right M)
@[simp] lemma twoUnit_val (M : ℕ) (hp2 : p ≠ 2) :
    ((twoUnit p M hp2 : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) = 2 := by simp [twoUnit]
def syrNextUnit (M : ℕ) (x : (ZMod (p ^ M))ˣ) : (ZMod (p ^ M))ˣ :=
  ZMod.unitOfCoprime (p * x.val.val + 1) (syr_fiber_coprime p M x.val.val (p_prime p))
def syrNextLift (l : ℕ) (v : (ZMod (p ^ (l + 1)))ˣ) : (ZMod (p ^ (l + 2)))ˣ :=
  ZMod.unitOfCoprime (p * v.val.val + 1) (syr_fiber_coprime p (l + 2) v.val.val (p_prime p))
def unitProj (l : ℕ) : (ZMod (p ^ (l + 2)))ˣ →* (ZMod (p ^ (l + 1)))ˣ :=
  ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (l + 1)))
abbrev syrD (M : ℕ) : ℕ := Fintype.card (ZMod (p ^ M))ˣ
lemma syrD_pos (M : ℕ) : 0 < syrD p M := Fintype.card_pos

@[simp] lemma unitProj_twoUnit (l : ℕ) (hp2 : p ≠ 2) :
    unitProj p l (twoUnit p (l + 2) hp2) = twoUnit p (l + 1) hp2 := Units.ext (by
  change ZMod.castHom (pow_dvd_pow p (Nat.le_succ (l + 1))) (ZMod (p ^ (l + 1)))
    ((twoUnit p (l + 2) hp2 : (ZMod (p ^ (l + 2)))ˣ) : ZMod (p ^ (l + 2))) = 2
  rw [twoUnit_val, map_ofNat])

lemma unitProj_val_eq (l : ℕ) (x : (ZMod (p ^ (l + 2)))ˣ) :
    ((unitProj p l x : (ZMod (p ^ (l + 1)))ˣ) : ZMod (p ^ (l + 1))).val =
      x.val.val % p ^ (l + 1) := by
  have hcast : ((unitProj p l x : (ZMod (p ^ (l + 1)))ˣ) : ZMod (p ^ (l + 1))) =
      (x.val.val : ZMod (p ^ (l + 1))) := by
    change ZMod.castHom (pow_dvd_pow p (Nat.le_succ (l + 1))) (ZMod (p ^ (l + 1))) x.val = _
    conv_lhs => rw [← ZMod.natCast_zmod_val x.val]
    rw [map_natCast]
  rw [hcast, ZMod.val_natCast]

theorem syrNextUnit_eq_syrNextLift_proj (l : ℕ) (x : (ZMod (p ^ (l + 2)))ˣ) :
    syrNextUnit p (l + 2) x = syrNextLift p l (unitProj p l x) := Units.ext (by
  change ((p * x.val.val + 1 : ℕ) : ZMod (p ^ (l + 2))) =
    ((p * (unitProj p l x).val.val + 1 : ℕ) : ZMod (p ^ (l + 2)))
  rw [unitProj_val_eq]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (syr_fiber_mod_eq p (l + 2) x.val.val (by omega)))

lemma unitProj_syrNextLift_zero (v : (ZMod (p ^ 1))ˣ) : unitProj p 0 (syrNextLift p 0 v) = 1 :=
  Units.ext (by
    change ZMod.castHom (pow_dvd_pow p (Nat.le_succ 1)) (ZMod (p ^ 1))
      ((p * v.val.val + 1 : ℕ) : ZMod (p ^ 2)) = 1
    rw [map_natCast, Nat.cast_add, Nat.cast_mul,
      show (p : ZMod (p ^ 1)) = 0 from (ZMod.natCast_eq_zero_iff p (p ^ 1)).mpr (by rw [pow_one]),
      zero_mul, zero_add, Nat.cast_one])

lemma unitProj_syrNextLift_succ (l : ℕ) (v : (ZMod (p ^ (l + 2)))ˣ) :
    unitProj p (l + 1) (syrNextLift p (l + 1) v) = syrNextLift p l (unitProj p l v) := Units.ext (by
  change ZMod.castHom (pow_dvd_pow p (Nat.le_succ (l + 2))) (ZMod (p ^ (l + 2)))
    ((p * v.val.val + 1 : ℕ) : ZMod (p ^ (l + 3))) =
    ((p * (unitProj p l v).val.val + 1 : ℕ) : ZMod (p ^ (l + 2)))
  rw [map_natCast, unitProj_val_eq]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (syr_fiber_mod_eq p (l + 2) v.val.val (by omega)))

theorem unitProj_surjective (l : ℕ) : Function.Surjective (unitProj p l) := fun v => by
  have hunit : IsUnit ((v.val.val : ℕ) : ZMod (p ^ (l + 1))) := by
    rw [ZMod.natCast_zmod_val]; exact v.isUnit
  have hcop : Nat.Coprime v.val.val p :=
    ((ZMod.isUnit_iff_coprime _ _).mp hunit).coprime_dvd_right (dvd_pow_self p (Nat.succ_ne_zero l))
  exact ⟨ZMod.unitOfCoprime v.val.val (hcop.pow_right (l + 2)), Units.ext (by
    change ZMod.castHom (pow_dvd_pow p (Nat.le_succ (l + 1))) (ZMod (p ^ (l + 1)))
      ((v.val.val : ℕ) : ZMod (p ^ (l + 2))) = v.val
    rw [map_natCast, ZMod.natCast_zmod_val])⟩

def GeneratesUnits (M : ℕ) (hp2 : p ≠ 2) : Prop :=
  ∀ u : (ZMod (p ^ M))ˣ, ∃ k : ℕ, twoUnit p M hp2 ^ k = u

theorem generatesUnits_proj {l : ℕ} {hp2 : p ≠ 2}
    (hgen : GeneratesUnits p (l + 2) hp2) : GeneratesUnits p (l + 1) hp2 := fun v => by
  obtain ⟨u, rfl⟩ := unitProj_surjective p l v; obtain ⟨k, hk⟩ := hgen u
  exact ⟨k, by rw [← unitProj_twoUnit p l hp2, ← map_pow, hk]⟩

lemma exists_pow_twoUnit_fin {M : ℕ} {hp2 : p ≠ 2}
    (hgen : GeneratesUnits p M hp2) (y u : (ZMod (p ^ M))ˣ) :
    ∃ r : Fin (syrD p M), twoUnit p M hp2 ^ (r.val + 1) * y = u := by
  set a := twoUnit p M hp2; set D := syrD p M
  have hD : 0 < D := syrD_pos p M
  have haD : a ^ D = 1 := pow_card_eq_one
  obtain ⟨k, hk⟩ := hgen (u * y⁻¹)
  refine ⟨⟨(k + D - 1) % D, Nat.mod_lt _ hD⟩, ?_⟩
  have hrem : ((k + D - 1) % D + 1) % D = k % D := by
    have h1 : (k + D - 1) % D + 1 ≡ k + D [MOD D] := by
      have := (Nat.mod_modEq (k + D - 1) D).add_right 1
      rwa [show k + D - 1 + 1 = k + D by omega] at this
    exact h1.trans (by simp [Nat.ModEq])
  have hm : ∀ n : ℕ, a ^ n = a ^ (n % D) := fun n => by
    conv_lhs => rw [← Nat.mod_add_div n D]; rw [pow_add, pow_mul, haD, one_pow, mul_one]
  change a ^ ((k + D - 1) % D + 1) * y = u
  rw [hm ((k + D - 1) % D + 1), hrem, ← hm k, hk, inv_mul_cancel_right]

noncomputable def syrQ (M : ℕ) (hp2 : p ≠ 2) (q : ℝ) (x y : (ZMod (p ^ M))ˣ) : ℝ :=
  ∑ r : Fin (syrD p M),
    if twoUnit p M hp2 ^ (r.val + 1) * y = syrNextUnit p M x
    then (1 - q) * q ^ r.val / (1 - q ^ syrD p M) else 0

noncomputable def syrQtilde (l : ℕ) (hp2 : p ≠ 2) (q : ℝ)
    (v : (ZMod (p ^ (l + 1)))ˣ) (y : (ZMod (p ^ (l + 2)))ˣ) : ℝ :=
  ∑ r : Fin (syrD p (l + 2)),
    if twoUnit p (l + 2) hp2 ^ (r.val + 1) * y = syrNextLift p l v
    then (1 - q) * q ^ r.val / (1 - q ^ syrD p (l + 2)) else 0

theorem syrQ_factor_eq (l : ℕ) (hp2 : p ≠ 2) (q : ℝ) (x y : (ZMod (p ^ (l + 2)))ˣ) :
    syrQ p (l + 2) hp2 q x y = syrQtilde p l hp2 q (unitProj p l x) y := by
  unfold syrQ syrQtilde; simp_rw [syrNextUnit_eq_syrNextLift_proj]

lemma syrQ_ge_min {M : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hgen : GeneratesUnits p M hp2) (x y : (ZMod (p ^ M))ˣ) :
    (1 - q) * q ^ (syrD p M - 1) / (1 - q ^ syrD p M) ≤ syrQ p M hp2 q x y := by
  have hden := one_sub_pow_pos hq0 hq1 (syrD_pos p M)
  obtain ⟨r₀, hr₀⟩ := exists_pow_twoUnit_fin p hgen y (syrNextUnit p M x)
  have hnn : ∀ r : Fin (syrD p M), 0 ≤ (if twoUnit p M hp2 ^ (r.val + 1) * y = syrNextUnit p M x
      then (1 - q) * q ^ r.val / (1 - q ^ syrD p M) else 0) := fun _ => by
    split_ifs; exact div_nonneg (mul_nonneg (by linarith) (pow_nonneg hq0.le _)) hden.le; exact le_rfl
  refine (show (1 - q) * q ^ (syrD p M - 1) / (1 - q ^ syrD p M) ≤
      (if twoUnit p M hp2 ^ (r₀.val + 1) * y = syrNextUnit p M x
       then (1 - q) * q ^ r₀.val / (1 - q ^ syrD p M) else 0) by
    simp only [hr₀, ↓reduceIte]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq0.le hq1.le (by omega)) (by linarith)) hden.le).trans
    (Finset.single_le_sum (fun r _ => hnn r) (Finset.mem_univ r₀))

theorem syrQ_pos {M : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hgen : GeneratesUnits p M hp2) (x y : (ZMod (p ^ M))ˣ) : 0 < syrQ p M hp2 q x y :=
  lt_of_lt_of_le (div_pos (mul_pos (by linarith) (pow_pos hq0 _))
    (one_sub_pow_pos hq0 hq1 (syrD_pos p M))) (syrQ_ge_min p hq0 hq1 hgen x y)

theorem syrQ_row_sum {M : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (x : (ZMod (p ^ M))ˣ) : ∑ y : (ZMod (p ^ M))ˣ, syrQ p M hp2 q x y = 1 := by
  unfold syrQ; rw [Finset.sum_comm]
  have hinner : ∀ r : Fin (syrD p M), (∑ y : (ZMod (p ^ M))ˣ,
      if twoUnit p M hp2 ^ (r.val + 1) * y = syrNextUnit p M x
      then (1 - q) * q ^ r.val / (1 - q ^ syrD p M) else 0) =
      (1 - q) * q ^ r.val / (1 - q ^ syrD p M) := fun r => by
    have hiff : ∀ y, twoUnit p M hp2 ^ (r.val + 1) * y = syrNextUnit p M x ↔
        y = (twoUnit p M hp2 ^ (r.val + 1))⁻¹ * syrNextUnit p M x :=
      fun _ => ⟨fun h => by rw [← h, inv_mul_cancel_left], fun h => by rw [h, mul_inv_cancel_left]⟩
    simp_rw [hiff]; simp
  simp_rw [hinner]
  rw [← Finset.sum_div, geom_fin_sum_eq hq1.ne, div_self (one_sub_pow_pos hq0 hq1 (syrD_pos p M)).ne']

noncomputable def syrNu (hp2 : p ≠ 2) (q : ℝ) : ∀ l : ℕ, (ZMod (p ^ (l + 1)))ˣ → ℝ
  | 0, u => (1 / (1 - q ^ syrD p 1)) * ∑ r : Fin (syrD p 1),
      q ^ r.val * (if twoUnit p 1 hp2 ^ (r.val + 1) * u = 1 then 1 - q else 0)
  | l + 1, u => (1 / (1 - q ^ syrD p (l + 2))) * ∑ r : Fin (syrD p (l + 2)),
      q ^ r.val * ∑ v : (ZMod (p ^ (l + 1)))ˣ,
        if twoUnit p (l + 2) hp2 ^ (r.val + 1) * u = syrNextLift p l v
        then (1 - q) * syrNu hp2 q l v else 0

private lemma syrNu_twoMap_step {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (l : ℕ) (u : (ZMod (p ^ (l + 2)))ˣ) :
    syrNu p hp2 q (l + 1) u - q * syrNu p hp2 q (l + 1) (twoUnit p (l + 2) hp2 * u) =
      ∑ v : (ZMod (p ^ (l + 1)))ˣ,
        if twoUnit p (l + 2) hp2 * u = syrNextLift p l v
        then (1 - q) * syrNu p hp2 q l v else 0 := by
  have h := twoMap_telescope (twoUnit p (l + 2) hp2) pow_card_eq_one
    (one_sub_pow_pos hq0 hq1 (syrD_pos p (l + 2))).ne'
    (fun x => ∑ v : (ZMod (p ^ (l + 1)))ˣ,
      if twoUnit p (l + 2) hp2 * x = syrNextLift p l v then (1 - q) * syrNu p hp2 q l v else 0) u
  have hpow : ∀ (r : Fin (syrD p (l + 2))) (x : (ZMod (p ^ (l + 2)))ˣ),
      twoUnit p (l + 2) hp2 * (twoUnit p (l + 2) hp2 ^ r.val * x) =
        twoUnit p (l + 2) hp2 ^ (r.val + 1) * x := fun _ _ => by rw [← mul_assoc, ← pow_succ']
  dsimp only [syrNu] at h ⊢; simpa only [hpow] using h

private lemma fibre_shift_sum {l : ℕ} {hp2 : p ≠ 2} (f : (ZMod (p ^ (l + 2)))ˣ → ℝ)
    (z : (ZMod (p ^ (l + 1)))ˣ) :
    (∑ u ∈ Finset.univ.filter (fun u => unitProj p l u = twoUnit p (l + 1) hp2 * z), f u) =
    ∑ u ∈ Finset.univ.filter (fun u => unitProj p l u = z), f (twoUnit p (l + 2) hp2 * u) :=
  Finset.sum_bij (fun u _ => (twoUnit p (l + 2) hp2)⁻¹ * u)
    (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [map_mul, map_inv, unitProj_twoUnit, (Finset.mem_filter.mp hu).2, inv_mul_cancel_left]⟩)
    (fun _ _ _ _ h => mul_left_cancel h)
    (fun u hu => ⟨twoUnit p (l + 2) hp2 * u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [map_mul, unitProj_twoUnit, (Finset.mem_filter.mp hu).2]⟩, inv_mul_cancel_left _ u⟩)
    (fun _ _ => by rw [mul_inv_cancel_left])

private lemma fibre_em_sum {l : ℕ} {hp2 : p ≠ 2} (z : (ZMod (p ^ (l + 1)))ˣ)
    (c : (ZMod (p ^ (l + 1)))ˣ → ℝ) :
    (∑ u ∈ Finset.univ.filter (fun u => unitProj p l u = z),
      ∑ v : (ZMod (p ^ (l + 1)))ˣ, if twoUnit p (l + 2) hp2 * u = syrNextLift p l v then c v else 0) =
    ∑ v : (ZMod (p ^ (l + 1)))ˣ,
      if twoUnit p (l + 1) hp2 * z = unitProj p l (syrNextLift p l v) then c v else 0 := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
  let u₀ := (twoUnit p (l + 2) hp2)⁻¹ * syrNextLift p l v
  have hiff : ∀ u, twoUnit p (l + 2) hp2 * u = syrNextLift p l v ↔ u = u₀ :=
    fun _ => ⟨fun h => by dsimp only [u₀]; rw [← h, inv_mul_cancel_left],
              fun h => by rw [h]; dsimp only [u₀]; rw [mul_inv_cancel_left]⟩
  simp_rw [hiff, Finset.sum_ite_eq']
  have hmem : u₀ ∈ Finset.univ.filter (fun u => unitProj p l u = z) ↔
      twoUnit p (l + 1) hp2 * z = unitProj p l (syrNextLift p l v) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, u₀, map_mul, map_inv, unitProj_twoUnit]
    exact ⟨fun h => by rw [← h, mul_inv_cancel_left], fun h => by rw [← h, inv_mul_cancel_left]⟩
  simp [hmem]

lemma syrNu_sum_zero {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∑ u : (ZMod (p ^ 1))ˣ, syrNu p hp2 q 0 u = 1 := by
  dsimp only [syrNu]; rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ r : Fin (syrD p 1), (∑ u : (ZMod (p ^ 1))ˣ,
      q ^ r.val * (if twoUnit p 1 hp2 ^ (r.val + 1) * u = 1 then 1 - q else 0)) =
      (1 - q) * q ^ r.val := fun r => by
    have hiff : ∀ u : (ZMod (p ^ 1))ˣ,
        twoUnit p 1 hp2 ^ (r.val + 1) * u = 1 ↔ u = (twoUnit p 1 hp2 ^ (r.val + 1))⁻¹ :=
      fun _ => ⟨fun h => eq_inv_of_mul_eq_one_right h, fun h => by rw [h, mul_inv_cancel]⟩
    simp_rw [← Finset.mul_sum, hiff]; simp [mul_comm]
  simp_rw [hinner]
  rw [geom_fin_sum_eq hq1.ne, one_div_mul_cancel (one_sub_pow_pos hq0 hq1 (syrD_pos p 1)).ne']

theorem syrNu_marginal {l : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (w : (ZMod (p ^ (l + 1)))ˣ) :
    ∑ u ∈ Finset.univ.filter (fun u => unitProj p l u = w), syrNu p hp2 q (l + 1) u =
      syrNu p hp2 q l w := by
  induction l with
  | zero =>
      refine twoMap_unique (twoUnit p 1 hp2) pow_card_eq_one
        (one_sub_pow_pos hq0 hq1 (syrD_pos p 1)).ne'
        (fun z => ∑ u ∈ Finset.univ.filter (fun u => unitProj p 0 u = z), syrNu p hp2 q 1 u)
        (syrNu p hp2 q 0) (fun z => ?_) w
      rw [fibre_shift_sum p, Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp_rw [syrNu_twoMap_step p hq0 hq1 0]; rw [fibre_em_sum p]; simp_rw [unitProj_syrNextLift_zero]
      have hrhs : syrNu p hp2 q 0 z - q * syrNu p hp2 q 0 (twoUnit p 1 hp2 * z) =
          if twoUnit p 1 hp2 * z = 1 then 1 - q else 0 := by
        have h := twoMap_telescope (twoUnit p 1 hp2) pow_card_eq_one
          (one_sub_pow_pos hq0 hq1 (syrD_pos p 1)).ne'
          (fun x => if twoUnit p 1 hp2 * x = 1 then 1 - q else 0) z
        have hpow : ∀ (r : Fin (syrD p 1)) (x : (ZMod (p ^ 1))ˣ),
            twoUnit p 1 hp2 * (twoUnit p 1 hp2 ^ r.val * x) =
              twoUnit p 1 hp2 ^ (r.val + 1) * x := fun _ _ => by rw [← mul_assoc, ← pow_succ']
        dsimp only [syrNu] at h ⊢; simpa only [hpow] using h
      rw [hrhs]; by_cases hz : twoUnit p 1 hp2 * z = 1
      · simp [hz, ← Finset.mul_sum, syrNu_sum_zero p hq0 hq1]
      · simp [hz]
  | succ l ih =>
      refine twoMap_unique (twoUnit p (l + 2) hp2) pow_card_eq_one
        (one_sub_pow_pos hq0 hq1 (syrD_pos p (l + 2))).ne'
        (fun z => ∑ u ∈ Finset.univ.filter (fun u => unitProj p (l + 1) u = z),
          syrNu p hp2 q (l + 2) u)
        (syrNu p hp2 q (l + 1)) (fun z => ?_) w
      rw [fibre_shift_sum p, Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp_rw [syrNu_twoMap_step p hq0 hq1 (l + 1)]
      rw [fibre_em_sum p, syrNu_twoMap_step p hq0 hq1 l z]; simp_rw [unitProj_syrNextLift_succ]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := unitProj p l) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v₀ _ => ?_
      rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]]
      split_ifs with hcond
      · rw [← Finset.mul_sum, ih v₀]
      · simp

theorem syrNu_sum_eq_one {l : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∑ u : (ZMod (p ^ (l + 1)))ˣ, syrNu p hp2 q l u = 1 := by
  induction l with
  | zero => exact syrNu_sum_zero p hq0 hq1
  | succ l ih =>
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := unitProj p l) (fun _ _ => Finset.mem_univ _)]
      simp_rw [syrNu_marginal p hq0 hq1]; exact ih

theorem syrNu_pos {l : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hgen : GeneratesUnits p (l + 1) hp2) (u : (ZMod (p ^ (l + 1)))ˣ) :
    0 < syrNu p hp2 q l u := by
  induction l with
  | zero =>
      obtain ⟨r₀, hr₀⟩ := exists_pow_twoUnit_fin p hgen u 1; dsimp only [syrNu]
      exact mul_pos (one_div_pos.mpr (one_sub_pow_pos hq0 hq1 (syrD_pos p 1)))
        (Finset.sum_pos' (fun _ _ => by split_ifs; exact mul_nonneg (pow_nonneg hq0.le _) (by linarith); simp)
          ⟨r₀, Finset.mem_univ _, by simp [hr₀]; exact mul_pos (pow_pos hq0 _) (by linarith)⟩)
  | succ l ih =>
      have hgen' := generatesUnits_proj p hgen
      obtain ⟨r₀, hr₀⟩ := exists_pow_twoUnit_fin p hgen u (syrNextLift p l 1); dsimp only [syrNu]
      have hnn : ∀ r v, 0 ≤ (if twoUnit p (l + 2) hp2 ^ (r + 1) * u = syrNextLift p l v
          then (1 - q) * syrNu p hp2 q l v else 0) := fun _ v => by
        split_ifs; exact mul_nonneg (by linarith) (ih hgen' v).le; exact le_rfl
      exact mul_pos (one_div_pos.mpr (one_sub_pow_pos hq0 hq1 (syrD_pos p (l + 2))))
        (Finset.sum_pos' (fun r _ => mul_nonneg (pow_nonneg hq0.le _) (Finset.sum_nonneg fun v _ => hnn r.val v))
          ⟨r₀, Finset.mem_univ _, mul_pos (pow_pos hq0 _)
            (Finset.sum_pos' (fun v _ => hnn r₀.val v)
              ⟨1, Finset.mem_univ _, by simp [hr₀]; exact mul_pos (by linarith) (ih hgen' 1)⟩)⟩)

theorem syrNu_stationary {l : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (y : (ZMod (p ^ (l + 2)))ˣ) :
    ∑ x : (ZMod (p ^ (l + 2)))ˣ, syrNu p hp2 q (l + 1) x * syrQ p (l + 2) hp2 q x y =
      syrNu p hp2 q (l + 1) y := by
  simp_rw [syrQ_factor_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := unitProj p l) (fun _ _ => Finset.mem_univ _)]
  have hgroup : ∀ v : (ZMod (p ^ (l + 1)))ˣ,
      (∑ x ∈ Finset.univ.filter (fun x => unitProj p l x = v),
        syrNu p hp2 q (l + 1) x * syrQtilde p l hp2 q (unitProj p l x) y) =
      syrNu p hp2 q l v * syrQtilde p l hp2 q v y := fun v => by
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2],
      ← Finset.sum_mul, syrNu_marginal p hq0 hq1 v]
  simp_rw [hgroup]; unfold syrQtilde; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  dsimp only [syrNu]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

theorem syrQ_isStationaryChain {l : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hgen : GeneratesUnits p (l + 2) hp2) :
    IsStationaryChain (syrQ p (l + 2) hp2 q) (syrNu p hp2 q (l + 1)) where
  q_nonneg x y := (syrQ_pos p hq0 hq1 hgen x y).le
  q_row_sum := syrQ_row_sum p hq0 hq1
  nu_pos := syrNu_pos p hq0 hq1 hgen
  nu_sum := syrNu_sum_eq_one p hq0 hq1
  nu_stat := syrNu_stationary p hq0 hq1

private lemma matMul_syrQ_eq {l : ℕ} {hp2 : p ≠ 2} (q : ℝ)
    (B : (ZMod (p ^ (l + 2)))ˣ → (ZMod (p ^ (l + 2)))ˣ → ℝ) (x y : (ZMod (p ^ (l + 2)))ˣ) :
    matMul (syrQ p (l + 2) hp2 q) B x y = ∑ k : Fin (syrD p (l + 2)),
      ((1 - q) * q ^ k.val / (1 - q ^ syrD p (l + 2))) *
        B ((twoUnit p (l + 2) hp2 ^ (k.val + 1))⁻¹ * syrNextUnit p (l + 2) x) y := by
  unfold matMul syrQ; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hiff : ∀ z, twoUnit p (l + 2) hp2 ^ (k.val + 1) * z = syrNextUnit p (l + 2) x ↔
      z = (twoUnit p (l + 2) hp2 ^ (k.val + 1))⁻¹ * syrNextUnit p (l + 2) x :=
    fun _ => ⟨fun h => by rw [← h, inv_mul_cancel_left], fun h => by rw [h, mul_inv_cancel_left]⟩
  simp_rw [hiff, ite_mul, zero_mul]; simp

private lemma syrNext_mul_congr {l r : ℕ} {hp2 : p ≠ 2} (hr : r ≤ l + 2)
    (k : Fin (syrD p (l + 2))) {x₁ x₂ : (ZMod (p ^ (l + 2)))ˣ}
    (hmod : x₁.val.val ≡ x₂.val.val [MOD p ^ (l + 2 - (r + 1))]) :
    ((twoUnit p (l + 2) hp2 ^ (k.val + 1))⁻¹ * syrNextUnit p (l + 2) x₁).val.val ≡
      ((twoUnit p (l + 2) hp2 ^ (k.val + 1))⁻¹ * syrNextUnit p (l + 2) x₂).val.val
      [MOD p ^ (l + 2 - r)] := by
  set a := twoUnit p (l + 2) hp2
  have hle : p ^ (l + 2 - r) ∣ p ^ (l + 2) := pow_dvd_pow p (by omega)
  have hcong : p * x₁.val.val + 1 ≡ p * x₂.val.val + 1 [MOD p ^ (l + 2 - r)] := by
    by_cases h0 : l + 2 - r = 0
    · rw [h0, pow_zero]; exact Nat.modEq_one
    · have hpow : p ^ (l + 2 - r) = p * p ^ (l + 2 - (r + 1)) := by
        rw [← pow_succ', show l + 2 - (r + 1) + 1 = l + 2 - r by omega]
      exact (show p * x₁.val.val ≡ p * x₂.val.val [MOD p ^ (l + 2 - r)] by
        rw [hpow, Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
        exact congrArg (p * ·) hmod).add_right 1
  have hz_eq : ZMod.unitsMap hle ((a ^ (k.val + 1))⁻¹ * syrNextUnit p (l + 2) x₁) =
      ZMod.unitsMap hle ((a ^ (k.val + 1))⁻¹ * syrNextUnit p (l + 2) x₂) := by
    rw [map_mul, map_mul]; refine congrArg _ (Units.ext ?_)
    change ZMod.castHom hle (ZMod (p ^ (l + 2 - r))) ((p * x₁.val.val + 1 : ℕ) : ZMod (p ^ (l + 2))) =
      ZMod.castHom hle (ZMod (p ^ (l + 2 - r))) ((p * x₂.val.val + 1 : ℕ) : ZMod (p ^ (l + 2)))
    rw [map_natCast, map_natCast]; exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong
  have hv := congrArg Units.val hz_eq
  change ZMod.castHom hle (ZMod (p ^ (l + 2 - r))) _ = ZMod.castHom hle (ZMod (p ^ (l + 2 - r))) _ at hv
  rw [← ZMod.natCast_zmod_val ((a ^ (k.val + 1))⁻¹ * syrNextUnit p (l + 2) x₁).val,
      ← ZMod.natCast_zmod_val ((a ^ (k.val + 1))⁻¹ * syrNextUnit p (l + 2) x₂).val,
      map_natCast, map_natCast] at hv
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hv

private lemma matPow_const_of_fiber_step {p l : ℕ} [Fact p.Prime] {hp2 : p ≠ 2} {q : ℝ}
    (Q : (ZMod (p ^ (l + 2)))ˣ → (ZMod (p ^ (l + 2)))ˣ → ℝ) (hQ_eq : Q = syrQ p (l + 2) hp2 q)
    (y : (ZMod (p ^ (l + 2)))ˣ) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ l + 2)
    (x₁ x₂ : (ZMod (p ^ (l + 2)))ˣ) (hmod : x₁.val.val ≡ x₂.val.val [MOD p ^ (l + 2 - r)]) :
    matPow Q r x₁ y = matPow Q r x₂ y := by
  induction r generalizing x₁ x₂ with
  | zero => omega
  | succ r ih =>
      rcases eq_or_ne r 0 with rfl | hr0
      · rw [matPow_one, matPow_one, hQ_eq]
        have hnext : syrNextUnit p (l + 2) x₁ = syrNextUnit p (l + 2) x₂ := Units.ext (by
          change ((p * x₁.val.val + 1 : ℕ) : ZMod (p ^ (l + 2))) =
            ((p * x₂.val.val + 1 : ℕ) : ZMod (p ^ (l + 2)))
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
            (syr_fiber_congruence (by omega) (by simpa using hmod)))
        unfold syrQ; exact Finset.sum_congr rfl fun _ _ => by rw [hnext]
      · rw [matPow_succ_left, matPow_succ_left, hQ_eq, matMul_syrQ_eq, matMul_syrQ_eq]
        exact Finset.sum_congr rfl fun k _ => congrArg _ (by
          rw [← hQ_eq]; exact ih (by omega) (by omega) _ _ (syrNext_mul_congr p (by omega) k hmod))

theorem syrQ_nilpotent {l : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hgen : GeneratesUnits p (l + 2) hp2) (x y : (ZMod (p ^ (l + 2)))ˣ) :
    matPow (syrQ p (l + 2) hp2 q) (l + 2) x y = syrNu p hp2 q (l + 1) y :=
  matPow_eq_rank1_of_const_rows (syrQ_isStationaryChain p hq0 hq1 hgen)
    (fun x₁ x₂ y' => matPow_const_of_fiber_step (p := p) _ rfl y' (l + 2) (by omega) le_rfl x₁ x₂
      (by rw [Nat.sub_self, pow_zero]; exact Nat.modEq_one)) x y

theorem syrK_uniform_gap_pos {l : ℕ} {hp2 : p ≠ 2} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hgen : GeneratesUnits p (l + 2) hp2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : (ZMod (p ^ (l + 2)))ˣ → ℝ,
      l2Mean (syrNu p hp2 q (l + 1)) g = 0 →
      l2Inner (syrNu p hp2 q (l + 1))
        (matVec (revSymKernel (syrQ p (l + 2) hp2 q) (syrNu p hp2 q (l + 1))) g) g ≤
          (1 - δ) * l2NormSq (syrNu p hp2 q (l + 1)) g := by
  set Q := syrQ p (l + 2) hp2 q; set ν := syrNu p hp2 q (l + 1)
  set qmin := (1 - q) * q ^ (syrD p (l + 2) - 1) / (1 - q ^ syrD p (l + 2))
  have hchain := syrQ_isStationaryChain p hq0 hq1 hgen
  have hK := revSymKernel_isStationaryChain hchain
  have hqmin_pos : 0 < qmin :=
    div_pos (mul_pos (by linarith) (pow_pos hq0 _)) (one_sub_pow_pos hq0 hq1 (syrD_pos p (l + 2)))
  refine ⟨qmin ^ 2, sq_pos_of_pos hqmin_pos, fun g hg => ?_⟩
  have hmin : ∀ y z, qmin ^ 2 * ν z ≤ revSymKernel Q ν y z := fun y z => by
    have hle1 : ∀ w, ν w ≤ 1 := fun w =>
      (Finset.single_le_sum (fun x _ => (hchain.nu_pos x).le) (Finset.mem_univ w)).trans_eq hchain.nu_sum
    have hK_ge : qmin ^ 2 ≤ revSymKernel Q ν y z := calc
      qmin ^ 2 = (∑ x, ν x) * qmin ^ 2 := by rw [hchain.nu_sum, one_mul]
      _ = ∑ x, ν x * qmin * qmin := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ x, (ν x / ν y) * Q x y * Q x z := Finset.sum_le_sum fun x _ =>
          mul_le_mul (mul_le_mul ((le_div_iff₀ (hchain.nu_pos y)).mpr
            (mul_le_of_le_one_right (hchain.nu_pos x).le (hle1 y)))
            (syrQ_ge_min p hq0 hq1 hgen x y) hqmin_pos.le
            (div_nonneg (hchain.nu_pos x).le (hchain.nu_pos y).le))
            (syrQ_ge_min p hq0 hq1 hgen x z) hqmin_pos.le
            (mul_nonneg (div_nonneg (hchain.nu_pos x).le (hchain.nu_pos y).le) (hchain.q_nonneg x y))
      _ = revSymKernel Q ν y z := rfl
    exact (mul_le_of_le_one_right (sq_pos_of_pos hqmin_pos).le (hle1 z)).trans hK_ge
  exact reversible_doeblin_gap hchain.nu_sum hK.q_row_sum
    (revSymKernel_detailed_balance hchain.nu_pos) hmin (fun y => (hchain.nu_pos y).le) hg
end SyracuseChain

/-! ## 3. Certified `SB #677` Disjoint-Fibre Contrast (`gap_K = 0`) -/
private def divModEquiv (p k : ℕ) (hp : 0 < p) : Fin (p ^ (k + 1)) ≃ Fin (p ^ k) × Fin p where
  toFun y := (⟨y.val / p, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact y.isLt)⟩, ⟨y.val % p, Nat.mod_lt _ hp⟩)
  invFun qd := ⟨p * qd.1.val + qd.2.val, by rw [pow_succ']; nlinarith [qd.1.isLt, qd.2.isLt]⟩
  left_inv y := Fin.ext (Nat.div_add_mod y.val p)
  right_inv qd := Prod.ext (Fin.ext (by dsimp; rw [Nat.mul_add_div hp, Nat.div_eq_of_lt qd.2.isLt, add_zero]))
    (Fin.ext (by dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt qd.2.isLt]))

private def modDivEquiv (p k : ℕ) (hp : 0 < p) : Fin (p ^ (k + 1)) ≃ Fin (p ^ k) × Fin p where
  toFun x := (⟨x.val % p ^ k, Nat.mod_lt _ (pow_pos hp _)⟩,
    ⟨x.val / p ^ k, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ']; exact x.isLt)⟩)
  invFun va := ⟨va.1.val + va.2.val * p ^ k, by rw [pow_succ']; nlinarith [va.1.isLt, va.2.isLt]⟩
  left_inv x := Fin.ext (by have := Nat.div_add_mod x.val (p ^ k); linarith)
  right_inv va := Prod.ext (Fin.ext (by dsimp; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt va.1.isLt]))
    (Fin.ext (by dsimp; rw [Nat.add_mul_div_right _ _ (pow_pos hp _), Nat.div_eq_of_lt va.1.isLt, zero_add]))

def treeShiftQ (p l : ℕ) (hp : 0 < p) (w : Fin p → Fin p → ℝ) (x y : Fin (p ^ (l + 2))) : ℝ :=
  if y.val / p = x.val % p ^ (l + 1)
  then w ⟨(x.val % p ^ (l + 1)) % p, Nat.mod_lt _ hp⟩ ⟨y.val % p, Nat.mod_lt _ hp⟩ else 0
def treeOutFibre (p l : ℕ) (hp : 0 < p) (y : Fin (p ^ (l + 2))) : Fin (p ^ (l + 1)) :=
  (divModEquiv p (l + 1) hp y).1
def treeShiftNu (p : ℕ) (hp : 0 < p) (w : Fin p → Fin p → ℝ) (π : Fin p → ℝ) :
    ∀ l : ℕ, Fin (p ^ (l + 1)) → ℝ
  | 0, x => π ⟨x.val, by simpa using x.isLt⟩
  | l + 1, x =>
      let qd := divModEquiv p (l + 1) hp x
      treeShiftNu p hp w π l qd.1 * w ⟨qd.1.val % p, Nat.mod_lt _ hp⟩ qd.2

lemma treeShiftNu_pos {p l : ℕ} (hp : 0 < p) {w : Fin p → Fin p → ℝ} {π : Fin p → ℝ}
    (hw : ∀ a d, 0 < w a d) (hπ : ∀ d, 0 < π d) (x : Fin (p ^ (l + 1))) :
    0 < treeShiftNu p hp w π l x := by
  induction l with | zero => exact hπ _ | succ _ ih => exact mul_pos (ih _) (hw _ _)

lemma treeShiftQ_row_sum {p l : ℕ} (hp : 0 < p) {w : Fin p → Fin p → ℝ}
    (hrow : ∀ a, ∑ d : Fin p, w a d = 1) (x : Fin (p ^ (l + 2))) :
    ∑ y : Fin (p ^ (l + 2)), treeShiftQ p l hp w x y = 1 := by
  set v : Fin (p ^ (l + 1)) := (modDivEquiv p (l + 1) hp x).1
  rw [← (divModEquiv p (l + 1) hp).symm.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (u : Fin (p ^ (l + 1))) (d : Fin p),
      treeShiftQ p l hp w x ((divModEquiv p (l + 1) hp).symm (u, d)) =
      if u = v then w ⟨v.val % p, Nat.mod_lt _ hp⟩ d else 0 := fun u d => by
    have hd := (divModEquiv p (l + 1) hp).apply_symm_apply (u, d)
    have hdiv : ((divModEquiv p (l + 1) hp).symm (u, d)).val / p = u.val := congrArg (·.1.val) hd
    have hmod : ((divModEquiv p (l + 1) hp).symm (u, d)).val % p = d.val := congrArg (·.2.val) hd
    unfold treeShiftQ
    by_cases huv : u = v
    · subst huv; have hxv : v.val = x.val % p ^ (l + 1) := by dsimp [v, modDivEquiv]
      rw [hdiv, hxv, ite_eq_left rfl, ite_eq_left rfl]; exact congrArg₂ w (Fin.ext rfl) (Fin.ext hmod)
    · have hne : u.val ≠ x.val % p ^ (l + 1) := fun h => huv (Fin.ext h)
      rw [hdiv, ite_eq_right hne, ite_eq_right huv]
  simp_rw [hterm]; simp [hrow]

private lemma sum_mod_filter {p k : ℕ} (hp : 0 < p) (v : Fin (p ^ k)) (f : Fin (p ^ (k + 1)) → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin (p ^ (k + 1)) => x.val % p ^ k = v.val), f x =
    ∑ a : Fin p, f ((modDivEquiv p k hp).symm (v, a)) := by
  rw [Finset.sum_filter, ← (modDivEquiv p k hp).symm.sum_comp, Fintype.sum_prod_type]
  have h : ∀ u a, (if ((modDivEquiv p k hp).symm (u, a)).val % p ^ k = v.val
      then f ((modDivEquiv p k hp).symm (u, a)) else 0) =
      if u = v then f ((modDivEquiv p k hp).symm (u, a)) else 0 := fun u a => by
    have hm : ((modDivEquiv p k hp).symm (u, a)).val % p ^ k = u.val :=
      congrArg (·.1.val) ((modDivEquiv p k hp).apply_symm_apply (u, a))
    simp [hm, Fin.ext_iff]
  simp_rw [h]; simp

private lemma nat_div_mod_shift {p k v a : ℕ} (hp : 0 < p) :
    (v + a * p ^ (k + 2)) / p = v / p + a * p ^ (k + 1) ∧
    (v + a * p ^ (k + 2)) % p = v % p ∧ (v / p + a * p ^ (k + 1)) % p = (v / p) % p :=
  ⟨by rw [pow_succ, ← mul_assoc, Nat.add_mul_div_right _ _ hp],
   by rw [pow_succ, ← mul_assoc, Nat.add_mul_mod_self_right],
   by rw [pow_succ, ← mul_assoc, Nat.add_mul_mod_self_right]⟩

lemma treeShiftNu_marginal {p l : ℕ} (hp : 0 < p) {w : Fin p → Fin p → ℝ} {π : Fin p → ℝ}
    (hstat : ∀ d, ∑ a : Fin p, π a * w a d = π d) (v : Fin (p ^ (l + 1))) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin (p ^ (l + 2)) => x.val % p ^ (l + 1) = v.val),
      treeShiftNu p hp w π (l + 1) x = treeShiftNu p hp w π l v := by
  induction l with
  | zero =>
      rw [sum_mod_filter hp]
      have hpt : ∀ a : Fin p, treeShiftNu p hp w π 1 ((modDivEquiv p 1 hp).symm (v, a)) =
          π a * w a ⟨v.val, by simpa using v.isLt⟩ := fun a => by
        have hv : v.val < p := by simpa using v.isLt
        have hval : ((modDivEquiv p 1 hp).symm (v, a)).val = v.val + a.val * p := by
          change v.val + a.val * p ^ 1 = v.val + a.val * p; simp [pow_one]
        have h1 : ((modDivEquiv p 1 hp).symm (v, a)).val / p = a.val := by
          rw [hval, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hv, zero_add]
        have h2 : ((modDivEquiv p 1 hp).symm (v, a)).val % p = v.val := by
          rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
        exact congrArg₂ (· * ·) (congrArg π (Fin.ext h1))
          (congrArg₂ w (Fin.ext (by simp [divModEquiv, h1, Nat.mod_eq_of_lt a.isLt]))
            (Fin.ext (by simp [divModEquiv, h2])))
      simp_rw [hpt]; exact hstat _
  | succ l ih =>
      rw [sum_mod_filter hp]
      set vp := (divModEquiv p (l + 1) hp v).1; set vd := (divModEquiv p (l + 1) hp v).2
      have hpt : ∀ a : Fin p, treeShiftNu p hp w π (l + 2) ((modDivEquiv p (l + 2) hp).symm (v, a)) =
          treeShiftNu p hp w π (l + 1) ((modDivEquiv p (l + 1) hp).symm (vp, a)) *
            w ⟨vp.val % p, Nat.mod_lt _ hp⟩ vd := fun a => by
        obtain ⟨hdv, hmd, hvp⟩ := nat_div_mod_shift (k := l) (v := v.val) (a := a.val) hp
        have hdiv_eq : (divModEquiv p (l + 2) hp ((modDivEquiv p (l + 2) hp).symm (v, a))).1 =
            (modDivEquiv p (l + 1) hp).symm (vp, a) := Fin.ext hdv
        have hmod_eq : (divModEquiv p (l + 2) hp ((modDivEquiv p (l + 2) hp).symm (v, a))).2 = vd :=
          Fin.ext hmd
        have hpair : ∀ (q₁ q₂ : Fin (p ^ (l + 2))) (d₁ d₂ : Fin p), q₁ = q₂ → d₁ = d₂ →
            q₁.val % p = vp.val % p →
            treeShiftNu p hp w π (l + 1) q₁ * w ⟨q₁.val % p, Nat.mod_lt _ hp⟩ d₁ =
              treeShiftNu p hp w π (l + 1) q₂ * w ⟨vp.val % p, Nat.mod_lt _ hp⟩ d₂ := by
          rintro q₁ q₂ d₁ d₂ rfl rfl hq; exact congrArg (_ * ·) (congrArg (fun d => w d d₁) (Fin.ext hq))
        exact hpair _ _ _ _ hdiv_eq hmod_eq (by rw [congrArg Fin.val hdiv_eq]; exact hvp)
      simp_rw [hpt, ← Finset.sum_mul, ← sum_mod_filter hp vp, ih vp]; rfl

theorem treeShift_isStationaryChain {p l : ℕ} (hp : 0 < p) {w : Fin p → Fin p → ℝ} {π : Fin p → ℝ}
    (hw : ∀ a d, 0 < w a d) (hrow : ∀ a, ∑ d : Fin p, w a d = 1)
    (hπ : ∀ d, 0 < π d) (hπ_sum : ∑ d : Fin p, π d = 1)
    (hstat : ∀ d, ∑ a : Fin p, π a * w a d = π d) :
    IsStationaryChain (treeShiftQ p l hp w) (treeShiftNu p hp w π (l + 1)) where
  q_nonneg x y := by unfold treeShiftQ; split_ifs; exact (hw _ _).le; exact le_rfl
  q_row_sum := treeShiftQ_row_sum hp hrow
  nu_pos := treeShiftNu_pos hp hw hπ
  nu_sum := by
    have hsum : ∀ k : ℕ, ∑ x : Fin (p ^ (k + 1)), treeShiftNu p hp w π k x = 1 := fun k => by
      induction k with
      | zero => rw [← (finCongr (pow_one p).symm).sum_comp]; exact hπ_sum
      | succ k ih =>
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun x => (modDivEquiv p (k + 1) hp x).1) (fun _ _ => Finset.mem_univ _)]
          simp_rw [show ∀ v : Fin (p ^ (k + 1)),
              (∑ x ∈ Finset.univ.filter (fun x => (modDivEquiv p (k + 1) hp x).1 = v),
                treeShiftNu p hp w π (k + 1) x) = treeShiftNu p hp w π k v from fun v => by
            convert treeShiftNu_marginal hp hstat v using 2; ext x; simp [modDivEquiv, Fin.ext_iff]]
          exact ih
    exact hsum (l + 1)
  nu_stat y := by
    let v : Fin (p ^ (l + 1)) := treeOutFibre p l hp y
    have hrew : ∀ x : Fin (p ^ (l + 2)),
        treeShiftNu p hp w π (l + 1) x * treeShiftQ p l hp w x y =
          if x.val % p ^ (l + 1) = v.val
          then treeShiftNu p hp w π (l + 1) x *
            w ⟨v.val % p, Nat.mod_lt _ hp⟩ ⟨y.val % p, Nat.mod_lt _ hp⟩ else 0 := fun x => by
      unfold treeShiftQ; have hv_eq : v.val = y.val / p := rfl
      by_cases h : y.val / p = x.val % p ^ (l + 1)
      · rw [ite_eq_left h, ite_eq_left (h.symm.trans hv_eq.symm)]
        exact congrArg (treeShiftNu p hp w π (l + 1) x * ·)
          (congrArg (fun a => w a ⟨y.val % p, Nat.mod_lt _ hp⟩) (Fin.ext (by simp [h.symm, hv_eq])))
      · rw [ite_eq_right h, mul_zero, ite_eq_right (fun heq => h (hv_eq.symm.trans heq.symm))]
    simp_rw [hrew, ← Finset.sum_filter, ← Finset.sum_mul, treeShiftNu_marginal hp hstat v]
    change treeShiftNu p hp w π l (divModEquiv p (l + 1) hp y).1 *
        w ⟨(divModEquiv p (l + 1) hp y).1.val % p, Nat.mod_lt _ hp⟩ (divModEquiv p (l + 1) hp y).2 =
      treeShiftNu p hp w π (l + 1) y; rfl

theorem treeShift_disjoint_fibre_gap_zero {p l : ℕ} (hp : 2 ≤ p) (hp0 : 0 < p)
    {w : Fin p → Fin p → ℝ} {π : Fin p → ℝ}
    (hw : ∀ a d, 0 < w a d) (hrow : ∀ a, ∑ d : Fin p, w a d = 1)
    (hπ : ∀ d, 0 < π d) (hπ_sum : ∑ d : Fin p, π d = 1)
    (hstat : ∀ d, ∑ a : Fin p, π a * w a d = π d) :
    (∀ b y, matVec (revSymKernel (treeShiftQ p l hp0 w) (treeShiftNu p hp0 w π (l + 1)))
      (blockInd (treeOutFibre p l hp0) b) y = blockInd (treeOutFibre p l hp0) b y) ∧
    ∃ g : Fin (p ^ (l + 2)) → ℝ, l2Mean (treeShiftNu p hp0 w π (l + 1)) g = 0 ∧
      0 < l2NormSq (treeShiftNu p hp0 w π (l + 1)) g ∧
      (∀ y, matVec (revSymKernel (treeShiftQ p l hp0 w) (treeShiftNu p hp0 w π (l + 1))) g y = g y) ∧
      l2Inner (treeShiftNu p hp0 w π (l + 1))
        (matVec (revSymKernel (treeShiftQ p l hp0 w) (treeShiftNu p hp0 w π (l + 1))) g) g =
      l2NormSq (treeShiftNu p hp0 w π (l + 1)) g := by
  have hchain := treeShift_isStationaryChain (l := l) hp0 hw hrow hπ hπ_sum hstat
  have hK := revSymKernel_isStationaryChain hchain
  have hdisj : ∀ x y z, treeShiftQ p l hp0 w x y ≠ 0 → treeShiftQ p l hp0 w x z ≠ 0 →
      treeOutFibre p l hp0 y = treeOutFibre p l hp0 z := fun x y z hxy hxz => Fin.ext (by
    have hy : y.val / p = x.val % p ^ (l + 1) := by by_contra h; simp [treeShiftQ, h] at hxy
    have hz : z.val / p = x.val % p ^ (l + 1) := by by_contra h; simp [treeShiftQ, h] at hxz
    exact hy.trans hz.symm)
  have hge2 : 2 ≤ p ^ (l + 1) := hp.trans (Nat.le_self_pow (Nat.succ_ne_zero l) p)
  have hlt_p : p < p ^ (l + 2) := by rw [pow_succ']; nlinarith
  have hgap := disjoint_output_fibre_gap_zero hchain (treeOutFibre p l hp0) hdisj
    (fun h => Nat.zero_ne_one (congrArg Fin.val h))
    (Fin.ext (Nat.zero_div p)) (Fin.ext (Nat.div_self hp0))
    (b₁ := ⟨0, by omega⟩) (b₂ := ⟨1, by omega⟩) (y₁ := ⟨0, by omega⟩) (y₂ := ⟨p, hlt_p⟩)
  exact ⟨fun b y => block_diag_preserves_indicator hK.q_row_sum _
      (fun _ _ hne => revSymKernel_block_zero_of_disjoint_output _ hdisj hne) b y,
    ⟨_, hgap.1, hgap.2.1, hgap.2.2.1, hgap.2.2.2⟩⟩

/-! ## 4. Unconditional `p = 3, M = 2` Witness & Principal `#710` Theorem -/
theorem generatesUnits_three_two :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    GeneratesUnits 3 2 (by decide) := by
  intro _ u
  have hfin : ∀ v : (ZMod 9)ˣ, ∃ k : Fin 6, twoUnit 3 2 (by decide) ^ k.val = v := by decide
  obtain ⟨k, hk⟩ := hfin u; exact ⟨k.val, hk⟩

/-- Principal declaration `SB #710`: unconditional finite-level forward Syracuse fibre
compression, rank-1 nilpotency, `ν`-reversible detailed balance, Cheeger symmetry, return-ratio
variance, positive uniform spectral gap, and `SB #677` disjoint-fibre `gap_K = 0` contrast
(`collatz_conjecture_closed = false`). -/
theorem krasikov_reversible_stationary_chain_cheeger_core :
    (∀ (p M x : ℕ), 2 ≤ M → p * x + 1 ≡ p * (x % p ^ (M - 1)) + 1 [MOD p ^ M]) ∧
    (∀ (p l : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (q : ℝ),
      0 < q → q < 1 → GeneratesUnits p (l + 2) hp2 →
      let Q := syrQ p (l + 2) hp2 q
      let ν := syrNu p hp2 q (l + 1)
      let K := revSymKernel Q ν
      IsStationaryChain Q ν ∧
      (∀ x y, Q x y = syrQtilde p l hp2 q (unitProj p l x) y) ∧
      (∀ x y, matPow Q (l + 2) x y = ν y) ∧
      (∀ y z, ν y * K y z = ν z * K z y) ∧
      (∀ S, cheegerRatio (adjKernel Q ν) ν S = cheegerRatio Q ν S) ∧
      (∀ y, ∑ x, ν x * (adjKernel Q ν y x / ν x - 1) ^ 2 = K y y / ν y - 1) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ g, l2Mean ν g = 0 →
        l2Inner ν (matVec K g) g ≤ (1 - δ) * l2NormSq ν g)) ∧
    (∀ (p l : ℕ) (hp : 2 ≤ p) (w : Fin p → Fin p → ℝ) (π : Fin p → ℝ),
      (∀ a d, 0 < w a d) → (∀ a, ∑ d : Fin p, w a d = 1) →
      (∀ d, 0 < π d) → (∑ d : Fin p, π d = 1) → (∀ d, ∑ a : Fin p, π a * w a d = π d) →
      ∃ g : Fin (p ^ (l + 2)) → ℝ,
        l2Mean (treeShiftNu p (by omega) w π (l + 1)) g = 0 ∧
        0 < l2NormSq (treeShiftNu p (by omega) w π (l + 1)) g ∧
        l2Inner (treeShiftNu p (by omega) w π (l + 1))
          (matVec (revSymKernel (treeShiftQ p l (by omega) w)
            (treeShiftNu p (by omega) w π (l + 1))) g) g =
        l2NormSq (treeShiftNu p (by omega) w π (l + 1)) g) ∧
    (let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; GeneratesUnits 3 2 (by decide)) := by
  refine ⟨fun p M x hM => syr_fiber_mod_eq p M x hM, ?_, ?_, generatesUnits_three_two⟩
  · intro p l _ hp2 q hq0 hq1 hgen
    have hchain := syrQ_isStationaryChain p hq0 hq1 hgen
    exact ⟨hchain, syrQ_factor_eq p l hp2 q, syrQ_nilpotent p hq0 hq1 hgen,
      revSymKernel_detailed_balance hchain.nu_pos, cheeger_symmetry hchain,
      revSymKernel_point_variance_eq hchain, syrK_uniform_gap_pos p hq0 hq1 hgen⟩
  · intro p l hp w π hw hrow hπ hπ_sum hstat
    obtain ⟨_, g, hmean, hpos, _, hquad⟩ :=
      treeShift_disjoint_fibre_gap_zero hp (by omega) hw hrow hπ hπ_sum hstat (l := l)
    exact ⟨g, hmean, hpos, hquad⟩

end CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore

/- APAF Bioinformatics | KrasikovReversibleStationaryChainCheegerCore.lean | Approved | 2026-12-27 -/
