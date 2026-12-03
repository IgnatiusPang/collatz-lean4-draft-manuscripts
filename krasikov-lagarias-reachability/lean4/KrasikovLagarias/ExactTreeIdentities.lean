/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic

/-!
# Exact Krasikov–Lagarias Backward Tree & `3^k`-Residue Counting Identities (`D02`)

Formalises the reverse Collatz reachability tree over coprime residue classes `(ℤ/3^k ℤ)*`:

1. **`collatzShortcut` & `ReachesOne`:**
   Defines backward-closed reachability to `1`, proving `reachesOne_one`, doubling closure
   `reachesOne_two_mul`, and odd inverse closure `reachesOne_preimage_odd` (`m ↦ (2m - 1) / 3`
   when `m ≡ 2 (mod 3)`).
2. **`mul2Mod` & `oddChildMod` Residue Transitions:**
   Proves that `mul2Mod k` bijects on `coprimeClasses k`, while for `k ≥ 2`, `oddChildMod k`
   injectively maps `coprimeClasses (k - 1)` into `{r ∈ coprimeClasses k | r % 3 = 2}`
   (missing `r = 1`, hence `C_1 = 0`).
3. **Exact Disjoint Tree Injections:**
   - Even branch: `n ↦ 2 * n` injects `reachSet k r (X / 2)` into
     `(reachSet k (mul2Mod k r) X).filter Even`.
   - Odd inverse branch: `m ↦ (2 * m - 1) / 3` injects `reachSet k (oddChildMod k r₀) X`
     into the mod-`3^(k-1)` fiber `reachSetOddFiber k r₀ X = ⋃_{r ∈ lifts k r₀} (reachSet k r X).filter Odd`,
     with strict contraction `3 * ((2 * m - 1) / 3) < 2 * m`.
-/

namespace KrasikovLagarias.ExactTreeIdentities

open scoped BigOperators Classical

/-! ## 1. Collatz Shortcut & Backward Tree Closure -/

/-- Standard Collatz shortcut step `n / 2` (even) or `(3n + 1) / 2` (odd). -/
def collatzShortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Forward Collatz reachability to `1` (`n ≥ 1` and `∃ t, collatzShortcut^[t] n = 1`). -/
def ReachesOne (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ t : ℕ, Nat.iterate collatzShortcut t n = 1

theorem reachesOne_one : ReachesOne 1 :=
  ⟨by decide, 0, rfl⟩

theorem reachesOne_two_mul {n : ℕ} (hn : ReachesOne n) : ReachesOne (2 * n) := by
  rcases hn with ⟨hn1, t, ht⟩
  refine ⟨by omega, t + 1, ?_⟩
  rw [Function.iterate_succ_apply]
  have hstep : collatzShortcut (2 * n) = n := by
    unfold collatzShortcut
    split_ifs with hmod
    · omega
    · exfalso; exact hmod (by omega)
  rw [hstep, ht]

theorem reachesOne_preimage_odd {m : ℕ} (hm : ReachesOne m) (hmod : m % 3 = 2) :
    ReachesOne ((2 * m - 1) / 3) := by
  rcases hm with ⟨_hm1, t, ht⟩
  let q := m / 3
  have hmq : m = 3 * q + 2 := by dsimp [q]; omega
  have hpre : (2 * m - 1) / 3 = 2 * q + 1 := by omega
  rw [hpre]
  refine ⟨by omega, t + 1, ?_⟩
  rw [Function.iterate_succ_apply]
  have hstep : collatzShortcut (2 * q + 1) = m := by
    unfold collatzShortcut
    split_ifs with hpar
    · exfalso; omega
    · omega
  rw [hstep, ht]

/-! ## 2. Mod-`3^k` Coprime Residue Transitions -/

/-- Modular inverse of `2` modulo `3^k`: `(3^k + 1) / 2`. -/
def inv2Mod3Pow (k : ℕ) : ℕ :=
  (3 ^ k + 1) / 2

/-- Coprime residue classes `r ∈ {0, ..., 3^k - 1}` with `3 ∤ r`. -/
def coprimeClasses (k : ℕ) : Finset ℕ :=
  (Finset.range (3 ^ k)).filter (fun r => r % 3 ≠ 0)

/-- Even branch transition `r ↦ (2 * r) % 3^k`. -/
def mul2Mod (k r : ℕ) : ℕ :=
  (2 * r) % 3 ^ k

/-- Odd inverse branch target `r₀ ↦ ((3 * r₀ + 1) * inv2Mod3Pow k) % 3^k`. -/
def oddChildMod (k r₀ : ℕ) : ℕ :=
  ((3 * r₀ + 1) * inv2Mod3Pow k) % 3 ^ k

/-- Fiber of `coprimeClasses k` lifting `r₀ ∈ coprimeClasses (k - 1)` (`r % 3^(k-1) = r₀`). -/
def coprimeLifts (k r₀ : ℕ) : Finset ℕ :=
  (coprimeClasses k).filter (fun r => r % 3 ^ (k - 1) = r₀)

lemma three_pow_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

lemma two_mul_inv2Mod3Pow (k : ℕ) : 2 * inv2Mod3Pow k = 3 ^ k + 1 := by
  unfold inv2Mod3Pow
  have h := three_pow_mod_two k
  omega

lemma three_dvd_three_pow {k : ℕ} (hk : 1 ≤ k) : 3 ∣ 3 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ]
  exact dvd_mul_left 3 _

lemma mod_three_of_mod_three_pow (n k : ℕ) (hk : 1 ≤ k) : (n % 3 ^ k) % 3 = n % 3 :=
  Nat.mod_mod_of_dvd n (three_dvd_three_pow hk)

lemma mod_three_pow_pred_of_mod_three_pow (n k : ℕ) (_hk : 1 ≤ k) :
    (n % 3 ^ k) % 3 ^ (k - 1) = n % 3 ^ (k - 1) :=
  Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 3 (Nat.sub_le k 1))

theorem mul2Mod_mem_coprimeClasses {k r : ℕ} (hk : 1 ≤ k) (hr : r ∈ coprimeClasses k) :
    mul2Mod k r ∈ coprimeClasses k := by
  rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr ⊢
  have hpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  refine ⟨Nat.mod_lt _ hpos, ?_⟩
  unfold mul2Mod
  rw [mod_three_of_mod_three_pow _ k hk]
  omega

private lemma mul2Mod_inv_left {k r : ℕ} (hr : r < 3 ^ k) :
    (mul2Mod k r * inv2Mod3Pow k) % 3 ^ k = r := by
  unfold mul2Mod
  rw [Nat.mod_mul_mod]
  have heq : 2 * r * inv2Mod3Pow k = r * 3 ^ k + r := by
    calc
      2 * r * inv2Mod3Pow k = r * (2 * inv2Mod3Pow k) := by ring
      _ = r * (3 ^ k + 1) := by rw [two_mul_inv2Mod3Pow]
      _ = r * 3 ^ k + r := by ring
  rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]

theorem mul2Mod_injOn (k : ℕ) : Set.InjOn (mul2Mod k) (coprimeClasses k) := by
  intro r₁ hr₁ r₂ hr₂ heq
  rw [Finset.mem_coe, coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
  have h1 := mul2Mod_inv_left hr₁.1
  have h2 := mul2Mod_inv_left hr₂.1
  rw [heq] at h1
  exact h1.symm.trans h2

lemma two_mul_oddChildMod_modEq {k r₀ : ℕ} :
    (2 * oddChildMod k r₀) % 3 ^ k = (3 * r₀ + 1) % 3 ^ k := by
  unfold oddChildMod
  have hmod : (2 * ((3 * r₀ + 1) * inv2Mod3Pow k % 3 ^ k)) % 3 ^ k =
      ((3 * r₀ + 1) * (2 * inv2Mod3Pow k)) % 3 ^ k := by
    rw [Nat.mul_mod 2 _, Nat.mod_mod, ← Nat.mul_mod,
      show 2 * ((3 * r₀ + 1) * inv2Mod3Pow k) = (3 * r₀ + 1) * (2 * inv2Mod3Pow k) by ring]
  rw [hmod, two_mul_inv2Mod3Pow k, mul_add, mul_one,
    show (3 * r₀ + 1) * 3 ^ k + (3 * r₀ + 1) = 3 ^ k * (3 * r₀ + 1) + (3 * r₀ + 1) by ring,
    Nat.mul_add_mod_self_left]

theorem oddChildMod_mem_and_mod3 {k r₀ : ℕ} (hk : 2 ≤ k) :
    oddChildMod k r₀ ∈ coprimeClasses k ∧ oddChildMod k r₀ % 3 = 2 ∧ oddChildMod k r₀ ≠ 1 := by
  have hpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  have hlt : oddChildMod k r₀ < 3 ^ k := Nat.mod_lt _ hpos
  have h2m := two_mul_oddChildMod_modEq (k := k) (r₀ := r₀)
  have hk1 : 1 ≤ k := by omega
  have hmod3_2m : (2 * oddChildMod k r₀) % 3 = (3 * r₀ + 1) % 3 := by
    rw [← mod_three_of_mod_three_pow (2 * oddChildMod k r₀) k hk1, h2m,
      mod_three_of_mod_three_pow (3 * r₀ + 1) k hk1]
  have hmod3_eq : (2 * oddChildMod k r₀) % 3 = 1 := by omega
  have hmod3 : oddChildMod k r₀ % 3 = 2 := by omega
  have hmem : oddChildMod k r₀ ∈ coprimeClasses k := by
    rw [coprimeClasses, Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt, by omega⟩
  exact ⟨hmem, hmod3, by omega⟩

theorem oddChildMod_injOn {k : ℕ} (hk : 2 ≤ k) :
    Set.InjOn (oddChildMod k) (coprimeClasses (k - 1)) := by
  intro r₁ hr₁ r₂ hr₂ heq
  rw [Finset.mem_coe, coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have h2 : (2 * oddChildMod k r₁) % 3 ^ k = (2 * oddChildMod k r₂) % 3 ^ k := by rw [heq]
  rw [two_mul_oddChildMod_modEq, two_mul_oddChildMod_modEq,
    Nat.mod_eq_of_lt (by omega : 3 * r₁ + 1 < 3 ^ k),
    Nat.mod_eq_of_lt (by omega : 3 * r₂ + 1 < 3 ^ k)] at h2
  omega

theorem lifts_mem_iff {k r₀ r : ℕ} :
    r ∈ coprimeLifts k r₀ ↔ r ∈ coprimeClasses k ∧ r % 3 ^ (k - 1) = r₀ := by
  unfold coprimeLifts
  rw [Finset.mem_filter]

theorem pairwiseDisjoint_coprimeLifts {k : ℕ} :
    (coprimeClasses (k - 1) : Set ℕ).PairwiseDisjoint (coprimeLifts k) := by
  intro r₁ _ r₂ _ hne
  refine Finset.disjoint_left.mpr ?_
  intro r hr₁ hr₂
  rw [coprimeLifts, Finset.mem_filter] at hr₁ hr₂
  exact hne (hr₁.2.symm.trans hr₂.2)

theorem biUnion_coprimeLifts_eq {k : ℕ} (hk : 2 ≤ k) :
    (coprimeClasses (k - 1)).biUnion (coprimeLifts k) = coprimeClasses k := by
  ext r
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨r₀, _, hr⟩
    exact (Finset.mem_filter.mp hr).1
  · intro hr
    refine ⟨r % 3 ^ (k - 1), ?_, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
    rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr ⊢
    have hpos : 0 < 3 ^ (k - 1) := Nat.pow_pos (by decide)
    have hmod3 : (r % 3 ^ (k - 1)) % 3 = r % 3 := mod_three_of_mod_three_pow r (k - 1) (by omega)
    exact ⟨Nat.mod_lt r hpos, hmod3 ▸ hr.2⟩

/-! ## 3. Exact Reachability Sets & Disjoint Branch Injections -/

/-- Integers `n ∈ [1, X]` satisfying `n ≡ r (mod 3^k)` and `ReachesOne n`. -/
noncomputable def reachSet (k r X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n => n % 3 ^ k = r ∧ ReachesOne n)

/-- Odd integers `n ∈ [1, X]` satisfying `n ≡ r₀ (mod 3^(k-1))` and `ReachesOne n`. -/
noncomputable def reachSetOddFiber (k r₀ X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n => n % 3 ^ (k - 1) = r₀ ∧ Odd n ∧ ReachesOne n)

/-- Total reachability count `π(X) = #{1 ≤ n ≤ X : ReachesOne n}`. -/
noncomputable def reachCount (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter ReachesOne).card

theorem reachSetOddFiber_eq_biUnion {k r₀ X : ℕ} (hk : 2 ≤ k) (hr₀ : r₀ ∈ coprimeClasses (k - 1)) :
    reachSetOddFiber k r₀ X = (coprimeLifts k r₀).biUnion (fun r => (reachSet k r X).filter Odd) := by
  rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr₀
  have hk1 : 1 ≤ k := by omega
  have hpred1 : 1 ≤ k - 1 := by omega
  ext n
  rw [Finset.mem_biUnion]
  constructor
  · intro hn
    rw [reachSetOddFiber, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨hnX, hmod_pred, hodd, hreach⟩
    have hmod3 : n % 3 ≠ 0 := by
      rw [← mod_three_of_mod_three_pow n (k - 1) hpred1, hmod_pred]
      exact hr₀.2
    have hmod_r : n % 3 ^ k ∈ coprimeLifts k r₀ := by
      rw [coprimeLifts, Finset.mem_filter, coprimeClasses, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt n (Nat.pow_pos (by decide)), ?_⟩, ?_⟩
      · rw [mod_three_of_mod_three_pow n k hk1]; exact hmod3
      · rw [mod_three_pow_pred_of_mod_three_pow n k hk1]; exact hmod_pred
    refine ⟨n % 3 ^ k, hmod_r, Finset.mem_filter.mpr ?_⟩
    exact ⟨by rw [reachSet, Finset.mem_filter, Finset.mem_Icc]; exact ⟨hnX, rfl, hreach⟩, hodd⟩
  · rintro ⟨r, hr, hn⟩
    rw [Finset.mem_filter, reachSet, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [coprimeLifts, Finset.mem_filter] at hr
    rw [reachSetOddFiber, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨hn.1.1, ?_, hn.2, hn.1.2.2⟩
    rw [← mod_three_pow_pred_of_mod_three_pow n k hk1, hn.1.2.1, hr.2]

theorem even_doubling_subset_reachSet (k r X : ℕ) :
    (reachSet k r (X / 2)).image (2 * ·) ⊆ (reachSet k (mul2Mod k r) X).filter Even := by
  intro y hy
  rw [Finset.mem_image] at hy
  rcases hy with ⟨n, hn, rfl⟩
  rw [reachSet, Finset.mem_filter, Finset.mem_Icc] at hn
  rcases hn with ⟨⟨hn1, hnX⟩, hmod, hreach⟩
  rw [Finset.mem_filter, reachSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨⟨by omega, by omega⟩, ?_, reachesOne_two_mul hreach⟩, ⟨n, by omega⟩⟩
  unfold mul2Mod
  rw [← Nat.mul_mod_mod 2 n (3 ^ k), hmod]

theorem odd_preimage_subset_reachSetOddFiber {k r₀ X : ℕ} (hk : 2 ≤ k)
    (hr₀ : r₀ ∈ coprimeClasses (k - 1)) :
    (reachSet k (oddChildMod k r₀) X).image (fun m => (2 * m - 1) / 3) ⊆
      reachSetOddFiber k r₀ X := by
  rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr₀
  intro n hn
  rw [Finset.mem_image] at hn
  rcases hn with ⟨m, hm, rfl⟩
  rw [reachSet, Finset.mem_filter, Finset.mem_Icc] at hm
  rcases hm with ⟨⟨hm1, hmX⟩, hmod, hreach⟩
  have hchild := oddChildMod_mem_and_mod3 (k := k) (r₀ := r₀) hk
  have hk1 : 1 ≤ k := by omega
  have hm3 : m % 3 = 2 := by
    rw [← mod_three_of_mod_three_pow m k hk1, hmod]
    exact hchild.2.1
  have hm2 : 2 ≤ m := by omega
  let q := m / 3
  have hmq : m = 3 * q + 2 := by dsimp [q]; omega
  let p := (2 * m - 1) / 3
  have hp_eq : p = 2 * q + 1 := by dsimp [p]; omega
  have h3p1 : 3 * p + 1 = 2 * m := by omega
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have hmod_2m : (2 * m) % 3 ^ k = (3 * r₀ + 1) % 3 ^ k := by
    rw [← Nat.mul_mod_mod 2 m (3 ^ k), hmod]
    exact two_mul_oddChildMod_modEq
  have hmod_lhs : (3 * p + 1) % 3 ^ k = 3 * (p % 3 ^ (k - 1)) + 1 := by
    have hdiv : p = (p / 3 ^ (k - 1)) * 3 ^ (k - 1) + p % 3 ^ (k - 1) := by
      have := Nat.div_add_mod p (3 ^ (k - 1))
      linarith
    have hlt_rem : p % 3 ^ (k - 1) < 3 ^ (k - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hrearr : 3 * p + 1 = (p / 3 ^ (k - 1)) * 3 ^ k + (3 * (p % 3 ^ (k - 1)) + 1) := by
      rw [hpow]; linarith
    rw [hrearr, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
  have hmod_rhs : (3 * r₀ + 1) % 3 ^ k = 3 * r₀ + 1 :=
    Nat.mod_eq_of_lt (by rw [hpow]; omega)
  have hmod_pred : p % 3 ^ (k - 1) = r₀ := by
    rw [← h3p1] at hmod_2m
    rw [hmod_lhs, hmod_rhs] at hmod_2m
    omega
  rw [reachSetOddFiber, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by omega, by omega⟩, hmod_pred, ?_, reachesOne_preimage_odd hreach hm3⟩
  change Odd p
  rw [hp_eq]
  exact ⟨q, by ring⟩

theorem preimage_odd_injOn (k r₀ X : ℕ) (hk : 2 ≤ k) :
    Set.InjOn (fun m => (2 * m - 1) / 3) (reachSet k (oddChildMod k r₀) X) := by
  intro m₁ hm₁ m₂ hm₂ heq
  rw [Finset.mem_coe, reachSet, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
  have hchild := oddChildMod_mem_and_mod3 (k := k) (r₀ := r₀) hk
  have hk1 : 1 ≤ k := by omega
  have hm₁_mod : m₁ % 3 = 2 := by rw [← mod_three_of_mod_three_pow m₁ k hk1, hm₁.2.1]; exact hchild.2.1
  have hm₂_mod : m₂ % 3 = 2 := by rw [← mod_three_of_mod_three_pow m₂ k hk1, hm₂.2.1]; exact hchild.2.1
  have h21 : 3 * ((2 * m₁ - 1) / 3) + 1 = 2 * m₁ := by omega
  have h22 : 3 * ((2 * m₂ - 1) / 3) + 1 = 2 * m₂ := by omega
  dsimp only at heq
  omega

theorem preimage_odd_strict_lt {k r₀ X m : ℕ} (hk : 2 ≤ k)
    (hm : m ∈ reachSet k (oddChildMod k r₀) X) :
    3 * ((2 * m - 1) / 3) < 2 * m := by
  rw [reachSet, Finset.mem_filter, Finset.mem_Icc] at hm
  have hchild := oddChildMod_mem_and_mod3 (k := k) (r₀ := r₀) hk
  have hk1 : 1 ≤ k := by omega
  have hm3 : m % 3 = 2 := by rw [← mod_three_of_mod_three_pow m k hk1, hm.2.1]; exact hchild.2.1
  omega

theorem reachSet_one_mem_one {k X : ℕ} (hk : 1 ≤ k) (hX : 1 ≤ X) : 1 ∈ reachSet k 1 X := by
  rw [reachSet, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by omega, hX⟩, Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide)), reachesOne_one⟩

end KrasikovLagarias.ExactTreeIdentities
