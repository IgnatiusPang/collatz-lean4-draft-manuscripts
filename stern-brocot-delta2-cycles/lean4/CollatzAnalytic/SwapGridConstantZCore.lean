/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.BilinearCarryConvolutionEnergy
import CollatzAnalytic.ValuationShellCore

/-!
# Supporting Core: Connected-Component Constant-$Z$ Rigidity (`Track 27A-2`)

Isolates the pure integer invariant `zGrid L k r a` on the swap-hypercube `(r, a)` grid:
1. `srem`, `gridResidue`, `zGrid`: signed residue representative and CRT lift `Z = 3^a * srem(...)`.
2. `zGrid_dvd_three_pow`, `zGrid_add_k_dvd_two_pow`, `zGrid_ne_zero_of_lt`.
3. `IsBadGridPoint`, `IsBallotAdjStep`, `zGrid_eq_of_bad_step`: adjacent bad-step lock `Z' = Z`
   since `2^{L - 2 r'} * 3^a | (Z' - Z)` while `20 |Z' - Z| <= 13 * 2^{L - 2 r'} * 3^a`.
4. `bad_path_const_z_and_ceiling_span`: connected-component constant-`Z` rigidity and ceiling-span.
-/

namespace CollatzAnalytic.SwapGridConstantZCore

open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore

private instance instNeZeroTwoPowSGZ (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-- Signed balanced residue representative in `[-(2^M)/2, (2^M)/2]`. -/
def srem (M : ℕ) (u : ZMod (2 ^ M)) : ℤ :=
  if 2 * u.val ≤ 2 ^ M then (u.val : ℤ) else (u.val : ℤ) - (2 ^ M : ℤ)

/-- Target residue `(-k * 3^{-a}) mod 2^{L - 2r}` for the `(r, a)` swap-grid coordinate. -/
noncomputable def gridResidue (L k r a : ℕ) : ZMod (2 ^ (L - 2 * r)) :=
  -(((k : ℕ) : ZMod (2 ^ (L - 2 * r))) * (inv3ZMod (L - 2 * r)) ^ a)

/-- Integer lift `Z_k(r, a) = 3^a * srem((-k * 3^{-a}) mod 2^{L - 2r})`. -/
noncomputable def zGrid (L k r a : ℕ) : ℤ :=
  (3 : ℤ) ^ a * srem (L - 2 * r) (gridResidue L k r a)

lemma srem_cast_zmod (M : ℕ) (u : ZMod (2 ^ M)) :
    ((srem M u : ℤ) : ZMod (2 ^ M)) = u := by
  unfold srem
  split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, ZMod.natCast_zmod_val]
    norm_cast; rw [ZMod.natCast_self, sub_zero]

lemma abs_two_mul_srem_le (M : ℕ) (u : ZMod (2 ^ M)) :
    2 * |srem M u| ≤ (2 : ℤ) ^ M := by
  unfold srem
  have hlt : (u.val : ℤ) < (2 : ℤ) ^ M := by exact_mod_cast u.val_lt
  split_ifs with hle
  · have hnn : (0 : ℤ) ≤ (u.val : ℤ) := Int.natCast_nonneg _
    rw [abs_of_nonneg hnn]
    exact_mod_cast hle
  · have h2pow_gt : (2 : ℤ) ^ M < 2 * (u.val : ℤ) := by
      exact_mod_cast (Nat.lt_of_not_ge hle)
    have hneg : (u.val : ℤ) - (2 ^ M : ℤ) < 0 := by linarith
    rw [abs_of_neg hneg]
    linarith

lemma zGrid_dvd_three_pow (L k r a : ℕ) :
    (3 : ℤ) ^ a ∣ zGrid L k r a :=
  dvd_mul_right _ _

lemma zGrid_add_k_dvd_two_pow (L k r a : ℕ) :
    (2 : ℤ) ^ (L - 2 * r) ∣ zGrid L k r a + (k : ℤ) := by
  let M := L - 2 * r
  have hz : ((zGrid L k r a + (k : ℤ) : ℤ) : ZMod (2 ^ M)) = 0 := by
    unfold zGrid
    dsimp [M]
    rw [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, srem_cast_zmod, Int.cast_natCast]
    unfold gridResidue
    calc (3 : ZMod (2 ^ M)) ^ a * (-(((k : ℕ) : ZMod (2 ^ M)) * (inv3ZMod M) ^ a)) +
          ((k : ℕ) : ZMod (2 ^ M))
        = -((k : ℕ) : ZMod (2 ^ M)) * ((3 : ZMod (2 ^ M)) ^ a * (inv3ZMod M) ^ a) +
            ((k : ℕ) : ZMod (2 ^ M)) := by ring
      _ = -((k : ℕ) : ZMod (2 ^ M)) * 1 + ((k : ℕ) : ZMod (2 ^ M)) := by rw [inv3_pow_cancel]
      _ = 0 := by ring
  have hdvd : ((2 ^ M : ℕ) : ℤ) ∣ zGrid L k r a + (k : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ M)).mp hz
  simpa using hdvd

lemma zGrid_ne_zero_of_not_dvd {L k r a : ℕ}
    (hndvd : ¬ ((2 : ℤ) ^ (L - 2 * r) ∣ (k : ℤ))) :
    zGrid L k r a ≠ 0 := by
  intro hz
  apply hndvd
  have h := zGrid_add_k_dvd_two_pow L k r a
  rwa [hz, zero_add] at h

lemma zGrid_ne_zero_of_lt {L k r a : ℕ} (hk_pos : 0 < k) (hk_lt : k < 2 ^ (L - 2 * r)) :
    zGrid L k r a ≠ 0 := by
  refine zGrid_ne_zero_of_not_dvd fun hdvd => ?_
  have hdvdN : 2 ^ (L - 2 * r) ∣ k := by exact_mod_cast hdvd
  exact absurd (Nat.le_of_dvd hk_pos hdvdN) (Nat.not_le_of_gt hk_lt)

/-- Bad `(r, a)` grid point with `|srem| <= (1/20) * 2^{L - 2r}`. -/
def IsBadGridPoint (L k r a : ℕ) : Prop :=
  2 * r < L ∧ 20 * |srem (L - 2 * r) (gridResidue L k r a)| ≤ (2 : ℤ) ^ (L - 2 * r)

/-- Adjacent step along a ballot-respecting `(r, a)` component (`|Δr| = 1`, `a` non-decreasing by `<= 2`). -/
def IsBallotAdjStep (p q : ℕ × ℕ) : Prop :=
  (q.1 = p.1 + 1 ∧ p.2 ≤ q.2 ∧ q.2 ≤ p.2 + 2) ∨
  (p.1 = q.1 + 1 ∧ q.2 ≤ p.2 ∧ p.2 ≤ q.2 + 2)

lemma isBadGridPoint_abs_zGrid_le {L k r a : ℕ} (hbad : IsBadGridPoint L k r a) :
    20 * |zGrid L k r a| ≤ (3 : ℤ) ^ a * (2 : ℤ) ^ (L - 2 * r) := by
  unfold zGrid
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ a)]
  have h1 := hbad.2
  calc 20 * ((3 : ℤ) ^ a * |srem (L - 2 * r) (gridResidue L k r a)|)
      = (3 : ℤ) ^ a * (20 * |srem (L - 2 * r) (gridResidue L k r a)|) := by ring
    _ ≤ (3 : ℤ) ^ a * (2 : ℤ) ^ (L - 2 * r) := by
        exact mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma zGrid_eq_of_bad_step_dir {L k r₁ a₁ r₂ a₂ : ℕ}
    (hb₁ : IsBadGridPoint L k r₁ a₁) (hb₂ : IsBadGridPoint L k r₂ a₂)
    (hr : r₂ = r₁ + 1) (ha₁ : a₁ ≤ a₂) (ha₂ : a₂ ≤ a₁ + 2) :
    zGrid L k r₂ a₂ = zGrid L k r₁ a₁ := by
  let M₁ := L - 2 * r₁
  let M₂ := L - 2 * r₂
  have hM₂_lt : 2 * r₂ < L := hb₂.1
  have hM₁_eq : M₁ = M₂ + 2 := by dsimp [M₁, M₂]; omega
  have hM_le : M₂ ≤ M₁ := by omega
  let Z₁ := zGrid L k r₁ a₁
  let Z₂ := zGrid L k r₂ a₂
  let B : ℤ := (2 : ℤ) ^ M₂ * (3 : ℤ) ^ a₁
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hdvd3 : (3 : ℤ) ^ a₁ ∣ Z₂ - Z₁ := by
    refine dvd_sub ?_ (zGrid_dvd_three_pow L k r₁ a₁)
    exact dvd_trans (pow_dvd_pow (3 : ℤ) ha₁) (zGrid_dvd_three_pow L k r₂ a₂)
  have hdvd2 : (2 : ℤ) ^ M₂ ∣ Z₂ - Z₁ := by
    have hsub : Z₂ - Z₁ = (Z₂ + (k : ℤ)) - (Z₁ + (k : ℤ)) := by ring
    rw [hsub]
    refine dvd_sub (zGrid_add_k_dvd_two_pow L k r₂ a₂) ?_
    exact dvd_trans (pow_dvd_pow (2 : ℤ) hM_le) (zGrid_add_k_dvd_two_pow L k r₁ a₁)
  have hcop : IsCoprime ((2 : ℤ) ^ M₂) ((3 : ℤ) ^ a₁) := by
    rw [Int.isCoprime_iff_nat_coprime]
    have h1 : (2 : ℤ).natAbs = 2 := rfl
    have h2 : (3 : ℤ).natAbs = 3 := rfl
    rw [Int.natAbs_pow, Int.natAbs_pow, h1, h2]
    exact Nat.Coprime.pow M₂ a₁ (by decide)
  have hdvdB : B ∣ Z₂ - Z₁ := hcop.mul_dvd hdvd2 hdvd3
  have hz1_bound : 20 * |Z₁| ≤ 4 * B := by
    have h := isBadGridPoint_abs_zGrid_le hb₁
    have h2pow : (2 : ℤ) ^ M₁ = 4 * (2 : ℤ) ^ M₂ := by
      rw [hM₁_eq, pow_add]; ring
    dsimp [Z₁]
    calc 20 * |zGrid L k r₁ a₁| ≤ (3 : ℤ) ^ a₁ * (2 : ℤ) ^ M₁ := h
      _ = 4 * B := by dsimp [B]; rw [h2pow]; ring
  have hz2_bound : 20 * |Z₂| ≤ 9 * B := by
    have h := isBadGridPoint_abs_zGrid_le hb₂
    have h3pow : (3 : ℤ) ^ a₂ ≤ 9 * (3 : ℤ) ^ a₁ := by
      have hle : (3 : ℤ) ^ a₂ ≤ (3 : ℤ) ^ (a₁ + 2) :=
        pow_le_pow_right₀ (by norm_num) ha₂
      rw [pow_add] at hle; linarith
    calc 20 * |Z₂| ≤ (3 : ℤ) ^ a₂ * (2 : ℤ) ^ M₂ := h
      _ ≤ (9 * (3 : ℤ) ^ a₁) * (2 : ℤ) ^ M₂ :=
        mul_le_mul_of_nonneg_right h3pow (by positivity)
      _ = 9 * B := by dsimp [B]; ring
  have hdiff_bound : 20 * |Z₂ - Z₁| ≤ 13 * B := by
    have htri : |Z₂ - Z₁| ≤ |Z₂| + |Z₁| := abs_sub Z₂ Z₁
    linarith [hz1_bound, hz2_bound]
  by_contra hne
  have hne_sub : Z₂ - Z₁ ≠ 0 := sub_ne_zero.mpr hne
  have hdvdAbs : B ∣ |Z₂ - Z₁| := by
    rcases abs_choice (Z₂ - Z₁) with h | h
    · rw [h]; exact hdvdB
    · rw [h]; exact hdvdB.neg_right
  have hle_abs : B ≤ |Z₂ - Z₁| := Int.le_of_dvd (abs_pos.mpr hne_sub) hdvdAbs
  linarith [hdiff_bound, hB_pos]

lemma zGrid_eq_of_bad_step {L k : ℕ} {p q : ℕ × ℕ}
    (hp : IsBadGridPoint L k p.1 p.2) (hq : IsBadGridPoint L k q.1 q.2)
    (hadj : IsBallotAdjStep p q) :
    zGrid L k q.1 q.2 = zGrid L k p.1 p.2 := by
  rcases hadj with ⟨hr, ha₁, ha₂⟩ | ⟨hr, ha₁, ha₂⟩
  · exact zGrid_eq_of_bad_step_dir hp hq hr ha₁ ha₂
  · exact (zGrid_eq_of_bad_step_dir hq hp hr ha₁ ha₂).symm

theorem bad_path_const_z_and_ceiling_span {L k n : ℕ} (γ : Fin (n + 1) → ℕ × ℕ)
    (hbad : ∀ i : Fin (n + 1), IsBadGridPoint L k (γ i).1 (γ i).2)
    (hstep : ∀ i : Fin n, IsBallotAdjStep (γ i.castSucc) (γ i.succ)) :
    let Z_C := zGrid L k (γ 0).1 (γ 0).2
    (∀ i : Fin (n + 1), zGrid L k (γ i).1 (γ i).2 = Z_C) ∧
    (∀ i : Fin (n + 1), (3 : ℤ) ^ (γ i).2 ∣ Z_C) ∧
    (∀ i : Fin (n + 1), (2 : ℤ) ^ (L - 2 * (γ i).1) ∣ Z_C + (k : ℤ)) ∧
    (∀ i : Fin (n + 1), 20 * |Z_C| ≤ (3 : ℤ) ^ (γ i).2 * (2 : ℤ) ^ (L - 2 * (γ i).1)) := by
  intro Z_C
  have hconst : ∀ i : Fin (n + 1), zGrid L k (γ i).1 (γ i).2 = Z_C := by
    intro ⟨m, hm⟩
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm_lt : m < n + 1 := Nat.lt_of_succ_lt hm
      have hm_n : m < n := Nat.succ_lt_succ_iff.mp hm
      have h1 := zGrid_eq_of_bad_step (hbad ⟨m, hm_lt⟩) (hbad ⟨m + 1, hm⟩) (hstep ⟨m, hm_n⟩)
      exact h1.trans (ih hm_lt)
  refine ⟨hconst, ?_, ?_, ?_⟩
  · intro i; rw [← hconst i]; exact zGrid_dvd_three_pow L k (γ i).1 (γ i).2
  · intro i; rw [← hconst i]; exact zGrid_add_k_dvd_two_pow L k (γ i).1 (γ i).2
  · intro i; rw [← hconst i]; exact isBadGridPoint_abs_zGrid_le (hbad i)

end CollatzAnalytic.SwapGridConstantZCore

-- APAF Bioinformatics | SwapGridConstantZCore.lean | Approved | 2026-12-10
