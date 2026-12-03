/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import KrasikovLagarias.ExactTreeIdentities

/-!
# Krasikov–Lagarias Dual-LP Mellin/Dirichlet Reachability Theorem & Pure-Kernel BitTrie Checker (`D02`)

Formalises the analytic Krasikov–Lagarias dual-LP bridge from discrete `3^k`-residue backward-tree
counts to a lower bound `π(X) ≥ c * X^(p/q)` for all `X ≥ 1`:

1. **Exact Binary-Trie Certificate Verifier (`BitTrie`, `checkBinPow`):**
   Represents the dual multipliers `λ : coprimeClasses (k - 1) → ℕ` and
   `μ : coprimeClasses k → ℕ` in `O(k)`-depth binary tries (`BitTrie ℕ`) and verifies all
   dual LP rows over `[0, 2^d)` using structurally recursive binary halving (`checkBinPow`).
   Every concrete `CertK*` theorem checks via pure kernel reduction (`rfl`, zero `ofReduceBool`).
2. **Exact Finite Dirichlet Weight (`dirichletSum k r X α`):**
   Proves the even-doubling + dyadic-tail bound (`dirichletSum_even_tail_bound`) and odd
   backward-preimage bound (`dirichletSum_odd_bound`), with unit base witness
   `1 ≤ dirichletSum k 1 X α` for all `X ≥ 1` (`dirichletSum_one_ge_one`).
3. **Universal Dual-LP Soundness Theorem (`krasikov_lagarias_dual_lp_reachability_bound`):**
   If `1 ≤ D`, `1 ≤ M_A`, `0 < p < q`, `N₂^q * 2^p ≤ D^q`, `N₃₂^q * 2^p ≤ D^q * 3^p`,
   `3^k ≤ 2^d`, and `checkBinPow (lpRowCheck k D N₂ N₃₂ M_A lamTree muTree) d 0 = true`, then
   `∀ X ≥ 1, ((1 : ℝ) / ((D : ℝ) * (M_A : ℝ))) * (X : ℝ)^((p : ℝ) / (q : ℝ)) ≤ (reachCount X : ℝ)`.
-/

namespace KrasikovLagarias.MellinDualLPTheorem

open scoped BigOperators Classical
open Real
open KrasikovLagarias.ExactTreeIdentities

/-! ## 1. Radix-2 Binary Trie & Structurally Recursive Row Verifier -/

/-- Binary trie keyed by least-significant-bit decomposition of a natural number. -/
inductive BitTrie (α : Type) where
  | empty : BitTrie α
  | leaf (val : α) : BitTrie α
  | node (left right : BitTrie α) : BitTrie α
  deriving Repr, DecidableEq

/-- Depth-bounded bit-trie lookup (`O(depth)` kernel reduction steps). -/
def trieGetD : ℕ → BitTrie ℕ → ℕ → ℕ
  | _, .empty, _ => 0
  | _, .leaf v, _ => v
  | 0, .node _ _, _ => 0
  | d + 1, .node l r, key =>
    if key % 2 == 0 then trieGetD d l (key / 2) else trieGetD d r (key / 2)

/-- Fixed depth `20` covers up to `2^20 = 1,048,576 > 3^12`. -/
def trieGet (t : BitTrie ℕ) (key : ℕ) : ℕ :=
  trieGetD 20 t key

/-- Structurally recursive binary-halving verifier over `[lo, lo + 2^d)`. -/
def checkBinPow (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => p lo
  | d + 1, lo => checkBinPow p d lo && checkBinPow p d (lo + 2 ^ d)

theorem checkBinPow_sound {p : ℕ → Bool} {d lo : ℕ}
    (h : checkBinPow p d lo = true) : ∀ r, lo ≤ r → r < lo + 2 ^ d → p r = true := by
  induction d generalizing lo with
  | zero =>
    intro r hr_lo hr_hi
    have : r = lo := by omega
    subst this
    exact h
  | succ d ih =>
    intro r hr_lo hr_hi
    unfold checkBinPow at h
    rw [Bool.and_eq_true] at h
    rw [pow_succ, Nat.mul_two] at hr_hi
    by_cases hmid : r < lo + 2 ^ d
    · exact ih h.1 r hr_lo hmid
    · exact ih h.2 r (by omega) (by omega)

theorem checkBinPow_lt_bound {p : ℕ → Bool} {d B : ℕ}
    (h : checkBinPow p d 0 = true) (hB : B ≤ 2 ^ d) : ∀ r < B, p r = true := by
  intro r hr
  have hr' : r < 0 + 2 ^ d := by simpa only [zero_add] using lt_of_lt_of_le hr hB
  exact checkBinPow_sound h r (Nat.zero_le r) hr'

/-- Dual coefficient `A_r = λ_{r mod 3^(k-1)} + μ_r`. -/
def dualA (k : ℕ) (lamTree muTree : BitTrie ℕ) (r : ℕ) : ℕ :=
  trieGet lamTree (r % 3 ^ (k - 1)) + trieGet muTree r

/-- Boolean test checking whether `r` lies in the odd inverse image `oddChildMod k '' (ℤ/3^(k-1)ℤ)*`. -/
def isOddChildClass (r : ℕ) : Bool :=
  decide (r % 3 = 2) && decide (((2 * r - 1) / 3) % 3 ≠ 0)

/-- Dual odd-child multiplier `C_r = λ_{(2r-1)/3 mod 3^(k-1)}` on `isOddChildClass r`, else `0`. -/
def dualC (k : ℕ) (lamTree : BitTrie ℕ) (r : ℕ) : ℕ :=
  if isOddChildClass r then trieGet lamTree (((2 * r - 1) / 3) % 3 ^ (k - 1)) else 0

/-- Single-row pure-kernel checker for `r ∈ {0, ..., 3^k - 1}`. -/
def lpRowCheck (k D N₂ N₃₂ maxA : ℕ) (lamTree muTree : BitTrie ℕ) (r : ℕ) : Bool :=
  if r < 3 ^ k && decide (r % 3 ≠ 0) then
    let ar := dualA k lamTree muTree r
    let a2r := dualA k lamTree muTree ((2 * r) % 3 ^ k)
    let cr := dualC k lamTree r
    decide (ar ≤ maxA) && decide (D * ar + 1 ≤ N₂ * a2r + N₃₂ * cr)
  else
    true

/-! ## 2. Exact `OddChild` Image Identification -/

private lemma dualC_of_oddChildMod {k r₀ : ℕ} (hk : 2 ≤ k)
    (hr₀ : r₀ ∈ coprimeClasses (k - 1)) (lamTree : BitTrie ℕ) :
    dualC k lamTree (oddChildMod k r₀) = trieGet lamTree r₀ := by
  rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr₀
  have hchild := oddChildMod_mem_and_mod3 (k := k) (r₀ := r₀) hk
  have hm := hchild.1
  rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hm
  let m := oddChildMod k r₀
  let p := (2 * m - 1) / 3
  have hm3 : m % 3 = 2 := hchild.2.1
  have h3p1 : 3 * p + 1 = 2 * m := by dsimp [m, p]; omega
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have hmod_2m : (2 * m) % 3 ^ k = (3 * r₀ + 1) % 3 ^ k := two_mul_oddChildMod_modEq
  have hmod_lhs : (3 * p + 1) % 3 ^ k = 3 * (p % 3 ^ (k - 1)) + 1 := by
    have hdiv : p = (p / 3 ^ (k - 1)) * 3 ^ (k - 1) + p % 3 ^ (k - 1) := by
      have := Nat.div_add_mod p (3 ^ (k - 1)); linarith
    have hlt_rem : p % 3 ^ (k - 1) < 3 ^ (k - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hrearr : 3 * p + 1 = (p / 3 ^ (k - 1)) * 3 ^ k + (3 * (p % 3 ^ (k - 1)) + 1) := by
      rw [hpow]; linarith
    rw [hrearr, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
  have hmod_rhs : (3 * r₀ + 1) % 3 ^ k = 3 * r₀ + 1 := Nat.mod_eq_of_lt (by rw [hpow]; omega)
  have hmod_pred : p % 3 ^ (k - 1) = r₀ := by
    rw [← h3p1] at hmod_2m
    rw [hmod_lhs, hmod_rhs] at hmod_2m
    omega
  have hp3 : p % 3 ≠ 0 := by
    have hpred1 : 1 ≤ k - 1 := by omega
    rw [← mod_three_of_mod_three_pow p (k - 1) hpred1, hmod_pred]
    exact hr₀.2
  have his : isOddChildClass m = true := by
    unfold isOddChildClass
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨hm3, hp3⟩
  unfold dualC
  change (if isOddChildClass m then trieGet lamTree (p % 3 ^ (k - 1)) else 0) = trieGet lamTree r₀
  simp [his, hmod_pred]

private lemma oddChildClass_iff_exists_preimage {k r : ℕ} (hk : 2 ≤ k) :
    (r ∈ coprimeClasses k ∧ isOddChildClass r = true) ↔
      ∃ r₀ ∈ coprimeClasses (k - 1), oddChildMod k r₀ = r := by
  constructor
  · rintro ⟨hr, his⟩
    rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr
    unfold isOddChildClass at his
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at his
    let p := (2 * r - 1) / 3
    let r₀ := p % 3 ^ (k - 1)
    have h3p1 : 3 * p + 1 = 2 * r := by dsimp [p]; omega
    have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    have hpred1 : 1 ≤ k - 1 := by omega
    have hr₀_mem : r₀ ∈ coprimeClasses (k - 1) := by
      rw [coprimeClasses, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
      dsimp [r₀]
      rw [mod_three_of_mod_three_pow p (k - 1) hpred1]
      exact his.2
    refine ⟨r₀, hr₀_mem, ?_⟩
    have hdiv : p = (p / 3 ^ (k - 1)) * 3 ^ (k - 1) + r₀ := by
      dsimp [r₀]
      have := Nat.div_add_mod p (3 ^ (k - 1)); linarith
    have hcong : (3 * r₀ + 1) % 3 ^ k = (2 * r) % 3 ^ k := by
      rw [← h3p1]
      have hrearr : 3 * p + 1 = (p / 3 ^ (k - 1)) * 3 ^ k + (3 * r₀ + 1) := by
        rw [hpow]; linarith
      rw [hrearr, Nat.mul_add_mod_self_right]
    have h2eq : (2 * oddChildMod k r₀) % 3 ^ k = (2 * r) % 3 ^ k :=
      two_mul_oddChildMod_modEq.trans hcong
    have hmem_child := (oddChildMod_mem_and_mod3 (k := k) (r₀ := r₀) hk).1
    have hr_mem : r ∈ coprimeClasses k := by
      rw [coprimeClasses, Finset.mem_filter, Finset.mem_range]; exact hr
    exact mul2Mod_injOn k hmem_child hr_mem h2eq
  · rintro ⟨r₀, hr₀, rfl⟩
    have hchild := oddChildMod_mem_and_mod3 (k := k) (r₀ := r₀) hk
    refine ⟨hchild.1, ?_⟩
    rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr₀
    let m := oddChildMod k r₀
    let p := (2 * m - 1) / 3
    have hm3 : m % 3 = 2 := hchild.2.1
    have h3p1 : 3 * p + 1 = 2 * m := by dsimp [m, p]; omega
    have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    have hmod_2m : (2 * m) % 3 ^ k = (3 * r₀ + 1) % 3 ^ k := two_mul_oddChildMod_modEq
    have hmod_lhs : (3 * p + 1) % 3 ^ k = 3 * (p % 3 ^ (k - 1)) + 1 := by
      have hdiv : p = (p / 3 ^ (k - 1)) * 3 ^ (k - 1) + p % 3 ^ (k - 1) := by
        have := Nat.div_add_mod p (3 ^ (k - 1)); linarith
      have hlt_rem : p % 3 ^ (k - 1) < 3 ^ (k - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hrearr : 3 * p + 1 = (p / 3 ^ (k - 1)) * 3 ^ k + (3 * (p % 3 ^ (k - 1)) + 1) := by
        rw [hpow]; linarith
      rw [hrearr, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
    have hmod_rhs : (3 * r₀ + 1) % 3 ^ k = 3 * r₀ + 1 := Nat.mod_eq_of_lt (by rw [hpow]; omega)
    have hmod_pred : p % 3 ^ (k - 1) = r₀ := by
      rw [← h3p1] at hmod_2m
      rw [hmod_lhs, hmod_rhs] at hmod_2m
      omega
    have hp3 : p % 3 ≠ 0 := by
      rw [← mod_three_of_mod_three_pow p (k - 1) (by omega), hmod_pred]
      exact hr₀.2
    unfold isOddChildClass
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨hm3, hp3⟩

/-! ## 3. Finite Dirichlet Reachability Weight & Tree Bounds -/

/-- Exact finite Dirichlet sum `∑_{n ∈ reachSet k r X} n^(-α)`. -/
noncomputable def dirichletSum (k r X : ℕ) (α : ℝ) : ℝ :=
  ∑ n ∈ reachSet k r X, (n : ℝ) ^ (-α)

lemma dirichletSum_nonneg (k r X : ℕ) (α : ℝ) : 0 ≤ dirichletSum k r X α := by
  unfold dirichletSum
  exact Finset.sum_nonneg fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _

lemma dirichletSum_split_even_odd (k r X : ℕ) (α : ℝ) :
    dirichletSum k r X α =
      (∑ n ∈ (reachSet k r X).filter Even, (n : ℝ) ^ (-α)) +
      (∑ n ∈ (reachSet k r X).filter Odd, (n : ℝ) ^ (-α)) := by
  unfold dirichletSum
  have hpart := Finset.sum_filter_add_sum_filter_not (reachSet k r X) Even (fun n => (n : ℝ) ^ (-α))
  have hnot : (reachSet k r X).filter (fun x => ¬Even x) = (reachSet k r X).filter Odd := by
    ext x
    simp [Nat.not_even_iff_odd]
  rw [hnot] at hpart
  exact hpart.symm

lemma dirichletSum_one_ge_one {k X : ℕ} (hk : 1 ≤ k) (hX : 1 ≤ X) (α : ℝ) :
    1 ≤ dirichletSum k 1 X α := by
  unfold dirichletSum
  have h1mem : 1 ∈ reachSet k 1 X := reachSet_one_mem_one hk hX
  have hle := Finset.single_le_sum (f := fun n : ℕ => (n : ℝ) ^ (-α))
    (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _) h1mem
  simpa using hle

lemma dirichletSum_even_tail_bound (k r X : ℕ) (hX : 1 ≤ X) {α : ℝ} (hα : 0 ≤ α) :
    (2 : ℝ) ^ (-α) * dirichletSum k r X α ≤
      (∑ n ∈ (reachSet k (mul2Mod k r) X).filter Even, (n : ℝ) ^ (-α)) +
        ((reachSet k r X).card : ℝ) * (X : ℝ) ^ (-α) := by
  have heven_inj : Set.InjOn (2 * · : ℕ → ℕ) (reachSet k r (X / 2)) := by
    intro a _ b _ hab
    dsimp only at hab
    omega
  have heven_sum : (2 : ℝ) ^ (-α) * dirichletSum k r (X / 2) α ≤
      ∑ n ∈ (reachSet k (mul2Mod k r) X).filter Even, (n : ℝ) ^ (-α) := by
    have himg_eq : (∑ y ∈ (reachSet k r (X / 2)).image (2 * · : ℕ → ℕ), (y : ℝ) ^ (-α)) =
        (2 : ℝ) ^ (-α) * dirichletSum k r (X / 2) α := by
      rw [Finset.sum_image (fun a ha b hb hab => heven_inj ha hb hab)]
      unfold dirichletSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    rw [← himg_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (even_doubling_subset_reachSet k r X)
      fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hsub_half : reachSet k r (X / 2) ⊆ reachSet k r X := by
    intro n hn
    rw [reachSet, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, le_trans hn.1.2 (Nat.div_le_self X 2)⟩, hn.2⟩
  have hdiff_eq : dirichletSum k r X α - dirichletSum k r (X / 2) α =
      ∑ m ∈ reachSet k r X \ reachSet k r (X / 2), (m : ℝ) ^ (-α) := by
    unfold dirichletSum
    have hsplit := Finset.sum_sdiff hsub_half (f := fun n : ℕ => (n : ℝ) ^ (-α))
    linarith
  have htail_term : ∀ m ∈ reachSet k r X \ reachSet k r (X / 2),
      (2 : ℝ) ^ (-α) * (m : ℝ) ^ (-α) ≤ (X : ℝ) ^ (-α) := by
    intro m hm
    rw [Finset.mem_sdiff, reachSet, Finset.mem_filter, Finset.mem_Icc,
      reachSet, Finset.mem_filter, Finset.mem_Icc] at hm
    have hm_gt : X / 2 < m := by
      by_contra hle
      exact hm.2 ⟨⟨hm.1.1.1, Nat.le_of_not_lt hle⟩, hm.1.2⟩
    have hm_ge : (X : ℝ) ≤ 2 * (m : ℝ) := by
      have : X ≤ 2 * m := by omega
      exact_mod_cast this
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have hmpos : (0 : ℝ) < (m : ℝ) := by
      have : 1 ≤ m := hm.1.1.1
      exact_mod_cast this
    have hrpow_le : (2 * (m : ℝ)) ^ (-α) ≤ (X : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hXpos hm_ge (by linarith)
    rw [Real.mul_rpow (by norm_num) hmpos.le] at hrpow_le
    exact hrpow_le
  have htail_sum : (2 : ℝ) ^ (-α) * (dirichletSum k r X α - dirichletSum k r (X / 2) α) ≤
      ((reachSet k r X).card : ℝ) * (X : ℝ) ^ (-α) := by
    rw [hdiff_eq, Finset.mul_sum]
    have hs1 := Finset.sum_le_sum htail_term
    simp only [Finset.sum_const, nsmul_eq_mul] at hs1
    have hcard : ((reachSet k r X \ reachSet k r (X / 2)).card : ℝ) ≤ ((reachSet k r X).card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    exact hs1.trans (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (Nat.cast_nonneg X) _))
  linarith

lemma dirichletSum_odd_bound {k r₀ X : ℕ} (hk : 2 ≤ k) (hr₀ : r₀ ∈ coprimeClasses (k - 1))
    {α : ℝ} (hα : 0 ≤ α) :
    ((3 : ℝ) / 2) ^ α * dirichletSum k (oddChildMod k r₀) X α ≤
      ∑ r ∈ coprimeLifts k r₀, ∑ n ∈ (reachSet k r X).filter Odd, (n : ℝ) ^ (-α) := by
  have himg_eq : ∑ m ∈ reachSet k (oddChildMod k r₀) X, (((2 * m - 1) / 3 : ℕ) : ℝ) ^ (-α) =
      ∑ n ∈ (reachSet k (oddChildMod k r₀) X).image (fun m : ℕ => (2 * m - 1) / 3), (n : ℝ) ^ (-α) := by
    symm
    exact Finset.sum_image (fun m₁ hm₁ m₂ hm₂ heq => preimage_odd_injOn k r₀ X hk hm₁ hm₂ heq)
  have hterm : ∀ m ∈ reachSet k (oddChildMod k r₀) X,
      ((3 : ℝ) / 2) ^ α * (m : ℝ) ^ (-α) ≤ (((2 * m - 1) / 3 : ℕ) : ℝ) ^ (-α) := by
    intro m hm
    have hlt := preimage_odd_strict_lt hk hm
    have hm1 : 1 ≤ m := by
      rw [reachSet, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1.1
    have hchild := oddChildMod_mem_and_mod3 (k := k) (r₀ := r₀) hk
    have hm3 : m % 3 = 2 := by
      rw [reachSet, Finset.mem_filter] at hm
      rw [← mod_three_of_mod_three_pow m k (by omega), hm.2.1]; exact hchild.2.1
    have hp_pos : (0 : ℝ) < (((2 * m - 1) / 3 : ℕ) : ℝ) := by
      have : 1 ≤ (2 * m - 1) / 3 := by omega
      exact_mod_cast this
    have hp_le : (((2 * m - 1) / 3 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (m : ℝ) := by
      have : 3 * ((2 * m - 1) / 3) ≤ 2 * m := hlt.le
      have hR : 3 * (((2 * m - 1) / 3 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast this
      linarith
    have hrpow : ((2 / 3 : ℝ) * (m : ℝ)) ^ (-α) ≤ (((2 * m - 1) / 3 : ℕ) : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hp_pos hp_le (by linarith)
    have h32 : ((2 : ℝ) / 3) ^ (-α) = ((3 : ℝ) / 2) ^ α := by
      rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), inv_div]
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg m), h32] at hrpow
    exact hrpow
  have hsum_img : ((3 : ℝ) / 2) ^ α * dirichletSum k (oddChildMod k r₀) X α ≤
      ∑ n ∈ reachSetOddFiber k r₀ X, (n : ℝ) ^ (-α) := by
    have hs1 : ((3 : ℝ) / 2) ^ α * dirichletSum k (oddChildMod k r₀) X α ≤
        ∑ m ∈ reachSet k (oddChildMod k r₀) X, (((2 * m - 1) / 3 : ℕ) : ℝ) ^ (-α) := by
      unfold dirichletSum
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hs2 : (∑ n ∈ (reachSet k (oddChildMod k r₀) X).image (fun m : ℕ => (2 * m - 1) / 3),
        (n : ℝ) ^ (-α)) ≤ ∑ n ∈ reachSetOddFiber k r₀ X, (n : ℝ) ^ (-α) :=
      Finset.sum_le_sum_of_subset_of_nonneg (odd_preimage_subset_reachSetOddFiber hk hr₀)
        fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _
    exact hs1.trans (himg_eq ▸ hs2)
  have hdisj : (coprimeLifts k r₀ : Set ℕ).PairwiseDisjoint (fun r => (reachSet k r X).filter Odd) := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro n hn₁ hn₂
    rw [Finset.mem_filter, reachSet, Finset.mem_filter] at hn₁ hn₂
    exact hne (hn₁.1.2.1.symm.trans hn₂.1.2.1)
  have hbi : ∑ n ∈ reachSetOddFiber k r₀ X, (n : ℝ) ^ (-α) =
      ∑ r ∈ coprimeLifts k r₀, ∑ n ∈ (reachSet k r X).filter Odd, (n : ℝ) ^ (-α) := by
    rw [reachSetOddFiber_eq_biUnion hk hr₀, Finset.sum_biUnion hdisj]
  exact hsum_img.trans_eq hbi

private lemma sum_reachSet_card_le_reachCount (k X : ℕ) :
    (∑ r ∈ coprimeClasses k, (reachSet k r X).card) ≤ reachCount X := by
  have hdisj : (coprimeClasses k : Set ℕ).PairwiseDisjoint (fun r => reachSet k r X) := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro n hn₁ hn₂
    unfold reachSet at hn₁ hn₂
    rw [Finset.mem_filter] at hn₁ hn₂
    exact hne (hn₁.2.1.symm.trans hn₂.2.1)
  have hsub : (coprimeClasses k).biUnion (fun r => reachSet k r X) ⊆ (Finset.Icc 1 X).filter ReachesOne := by
    intro n hn
    rw [Finset.mem_biUnion] at hn
    rcases hn with ⟨r, _, hnr⟩
    rw [reachSet, Finset.mem_filter] at hnr
    exact Finset.mem_filter.mpr ⟨hnr.1, hnr.2.2⟩
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card hsub

private lemma ratio_le_two_neg_rpow {D N₂ p q : ℕ} (hD : 0 < D) (hq : 0 < q)
    (hpow : N₂ ^ q * 2 ^ p ≤ D ^ q) :
    (N₂ : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpowR : (N₂ : ℝ) ^ q * (2 : ℝ) ^ p ≤ (D : ℝ) ^ q := by exact_mod_cast hpow
  have hdiv_pow : ((N₂ : ℝ) / (D : ℝ)) ^ q ≤ (1 : ℝ) / (2 : ℝ) ^ p := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hDR q) (by positivity), one_mul]
    exact hpowR
  have hrhs_pow : ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q = (1 : ℝ) / (2 : ℝ) ^ p := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) q,
      ← Real.rpow_mul (by norm_num)]
    have hmul : -((p : ℝ) / (q : ℝ)) * (q : ℝ) = -(p : ℝ) := by field_simp
    rw [hmul, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  rw [← hrhs_pow] at hdiv_pow
  exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg (by norm_num) _) hq.ne').mp hdiv_pow

private lemma ratio_le_three_halves_rpow {D N₃₂ p q : ℕ} (hD : 0 < D) (hq : 0 < q)
    (hpow : N₃₂ ^ q * 2 ^ p ≤ D ^ q * 3 ^ p) :
    (N₃₂ : ℝ) / (D : ℝ) ≤ ((3 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hpowR : (N₃₂ : ℝ) ^ q * (2 : ℝ) ^ p ≤ (D : ℝ) ^ q * (3 : ℝ) ^ p := by exact_mod_cast hpow
  have hdiv_pow : ((N₃₂ : ℝ) / (D : ℝ)) ^ q ≤ ((3 : ℝ) / 2) ^ p := by
    rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hDR q) (by positivity)]
    linarith
  have hrhs_pow : (((3 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ))) ^ q = ((3 : ℝ) / 2) ^ p := by
    rw [← Real.rpow_natCast (((3 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ))) q,
      ← Real.rpow_mul (by norm_num)]
    have hmul : ((p : ℝ) / (q : ℝ)) * (q : ℝ) = (p : ℝ) := by field_simp
    rw [hmul, Real.rpow_natCast]
  rw [← hrhs_pow] at hdiv_pow
  exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg (by norm_num) _) hq.ne').mp hdiv_pow

/-! ## 4. Sharded & Unsharded Pure-Kernel Dual-LP Reachability Theorems -/

/-- Bounded binary-halving verifier over `[lo, lo + 2^d)` short-circuiting above `cap`. -/
def checkBinPowCap (p : ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < cap then p lo else true
  | d + 1, lo =>
    if cap ≤ lo then true
    else checkBinPowCap p cap d lo && checkBinPowCap p cap d (lo + 2 ^ d)

theorem checkBinPowCap_sound {p : ℕ → Bool} {cap d lo : ℕ}
    (h : checkBinPowCap p cap d lo = true) :
    ∀ r, lo ≤ r → r < lo + 2 ^ d → r < cap → p r = true := by
  induction d generalizing lo with
  | zero =>
    intro r hr_lo hr_hi hrcap
    have hreq : r = lo := by omega
    subst hreq
    unfold checkBinPowCap at h
    split_ifs at h
    exact h
  | succ d ih =>
    intro r hr_lo hr_hi hrcap
    unfold checkBinPowCap at h
    split_ifs at h with hbad
    · exfalso; omega
    · rw [Bool.and_eq_true] at h
      rw [pow_succ, Nat.mul_two] at hr_hi
      by_cases hmid : r < lo + 2 ^ d
      · exact ih h.1 r hr_lo hmid hrcap
      · exact ih h.2 r (by omega) (by omega) hrcap

/-- Fast precomputed-modulus single-row pure-kernel checker (identical to `lpRowCheck` when `powK = 3^k` and `powPred = 3^(k-1)`). -/
def lpRowCheckFast (powK powPred D N₂ N₃₂ maxA : ℕ) (lamTree muTree : BitTrie ℕ) (r : ℕ) : Bool :=
  if r < powK && decide (r % 3 ≠ 0) then
    let ar := trieGet lamTree (r % powPred) + trieGet muTree r
    let a2r := trieGet lamTree (((2 * r) % powK) % powPred) + trieGet muTree ((2 * r) % powK)
    let cr := if isOddChildClass r then trieGet lamTree (((2 * r - 1) / 3) % powPred) else 0
    decide (ar ≤ maxA) && decide (D * ar + 1 ≤ N₂ * a2r + N₃₂ * cr)
  else
    true

lemma lpRowCheckFast_eq (k D N₂ N₃₂ maxA : ℕ) (lamTree muTree : BitTrie ℕ) :
    lpRowCheckFast (3 ^ k) (3 ^ (k - 1)) D N₂ N₃₂ maxA lamTree muTree =
      lpRowCheck k D N₂ N₃₂ maxA lamTree muTree := by
  funext r
  rfl

private theorem krasikov_lagarias_dual_lp_reachability_bound_of_all
    (k D N₂ N₃₂ maxA p q : ℕ) (lamTree muTree : BitTrie ℕ)
    (hk : 2 ≤ k) (hD : 1 ≤ D) (hmaxA : 1 ≤ maxA) (_hp : 0 < p) (hq : 0 < q)
    (hN2 : N₂ ^ q * 2 ^ p ≤ D ^ q)
    (hN32 : N₃₂ ^ q * 2 ^ p ≤ D ^ q * 3 ^ p)
    (hrow_all : ∀ r ∈ coprimeClasses k,
      dualA k lamTree muTree r ≤ maxA ∧
      D * dualA k lamTree muTree r + 1 ≤
        N₂ * dualA k lamTree muTree (mul2Mod k r) + N₃₂ * dualC k lamTree r) :
    ∀ X : ℕ, 1 ≤ X →
      ((1 : ℝ) / ((D : ℝ) * (maxA : ℝ))) * (X : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (reachCount X : ℝ) := by
  intro X hX
  let α : ℝ := (p : ℝ) / (q : ℝ)
  have hα_pos : 0 ≤ α := by dsimp [α]; positivity
  have hr2 := ratio_le_two_neg_rpow hD hq hN2
  have hr32 := ratio_le_three_halves_rpow hD hq hN32
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hrow_real : ∀ r ∈ coprimeClasses k,
      (dualA k lamTree muTree r : ℝ) + (1 : ℝ) / (D : ℝ) ≤
        (2 : ℝ) ^ (-α) * (dualA k lamTree muTree (mul2Mod k r) : ℝ) +
        ((3 : ℝ) / 2) ^ α * (dualC k lamTree r : ℝ) := by
    intro r hr
    have hNat := (hrow_all r hr).2
    have hR : (D : ℝ) * (dualA k lamTree muTree r : ℝ) + 1 ≤
        (N₂ : ℝ) * (dualA k lamTree muTree (mul2Mod k r) : ℝ) +
        (N₃₂ : ℝ) * (dualC k lamTree r : ℝ) := by exact_mod_cast hNat
    have hdiv : ((D : ℝ) * (dualA k lamTree muTree r : ℝ) + 1) / (D : ℝ) ≤
        ((N₂ : ℝ) * (dualA k lamTree muTree (mul2Mod k r) : ℝ) +
        (N₃₂ : ℝ) * (dualC k lamTree r : ℝ)) / (D : ℝ) :=
      div_le_div_of_nonneg_right hR hDR.le
    have hlhs_eq : ((D : ℝ) * (dualA k lamTree muTree r : ℝ) + 1) / (D : ℝ) =
        (dualA k lamTree muTree r : ℝ) + (1 : ℝ) / (D : ℝ) := by
      field_simp
    have hrhs_le : ((N₂ : ℝ) * (dualA k lamTree muTree (mul2Mod k r) : ℝ) +
        (N₃₂ : ℝ) * (dualC k lamTree r : ℝ)) / (D : ℝ) ≤
        (2 : ℝ) ^ (-α) * (dualA k lamTree muTree (mul2Mod k r) : ℝ) +
        ((3 : ℝ) / 2) ^ α * (dualC k lamTree r : ℝ) := by
      rw [add_div, mul_div_right_comm, mul_div_right_comm]
      exact add_le_add
        (mul_le_mul_of_nonneg_right hr2 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right hr32 (Nat.cast_nonneg _))
    exact (hlhs_eq ▸ hdiv).trans hrhs_le
  -- Multiply each row inequality by S_r(X) ≥ 0 and sum over coprimeClasses k
  have hsum_rows : (∑ r ∈ coprimeClasses k,
        (dualA k lamTree muTree r : ℝ) * dirichletSum k r X α) +
      ((1 : ℝ) / (D : ℝ)) * (∑ r ∈ coprimeClasses k, dirichletSum k r X α) ≤
      (∑ r ∈ coprimeClasses k,
        (dualA k lamTree muTree (mul2Mod k r) : ℝ) * ((2 : ℝ) ^ (-α) * dirichletSum k r X α)) +
      (∑ r ∈ coprimeClasses k,
        (dualC k lamTree r : ℝ) * (((3 : ℝ) / 2) ^ α * dirichletSum k r X α)) := by
    have h1 : ∀ r ∈ coprimeClasses k,
        (dualA k lamTree muTree r : ℝ) * dirichletSum k r X α +
          ((1 : ℝ) / (D : ℝ)) * dirichletSum k r X α ≤
        (dualA k lamTree muTree (mul2Mod k r) : ℝ) * ((2 : ℝ) ^ (-α) * dirichletSum k r X α) +
          (dualC k lamTree r : ℝ) * (((3 : ℝ) / 2) ^ α * dirichletSum k r X α) := by
      intro r hr
      have hm := mul_le_mul_of_nonneg_right (hrow_real r hr) (dirichletSum_nonneg k r X α)
      linarith
    have hs := Finset.sum_le_sum h1
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hs
  -- Upper bound even-branch sum using mul2Mod bijection on coprimeClasses k
  have hmul2_bij : Finset.image (mul2Mod k) (coprimeClasses k) = coprimeClasses k := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨r, hr, rfl⟩
      exact mul2Mod_mem_coprimeClasses (by omega) hr
    · rw [Finset.card_image_of_injOn (mul2Mod_injOn k)]
  have heven_total :
      (∑ r ∈ coprimeClasses k,
        (dualA k lamTree muTree (mul2Mod k r) : ℝ) * ((2 : ℝ) ^ (-α) * dirichletSum k r X α)) ≤
      (∑ r ∈ coprimeClasses k,
        (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (reachSet k r X).filter Even, (n : ℝ) ^ (-α))) +
      (maxA : ℝ) * (reachCount X : ℝ) * (X : ℝ) ^ (-α) := by
    have hterm : ∀ r ∈ coprimeClasses k,
        (dualA k lamTree muTree (mul2Mod k r) : ℝ) * ((2 : ℝ) ^ (-α) * dirichletSum k r X α) ≤
        (dualA k lamTree muTree (mul2Mod k r) : ℝ) *
          (∑ n ∈ (reachSet k (mul2Mod k r) X).filter Even, (n : ℝ) ^ (-α)) +
        (maxA : ℝ) * (((reachSet k r X).card : ℝ) * (X : ℝ) ^ (-α)) := by
      intro r hr
      have ha_le : (dualA k lamTree muTree (mul2Mod k r) : ℝ) ≤ (maxA : ℝ) := by
        exact_mod_cast (hrow_all (mul2Mod k r) (mul2Mod_mem_coprimeClasses (by omega) hr)).1
      have hsub := mul_le_mul_of_nonneg_left (dirichletSum_even_tail_bound k r X hX hα_pos)
        (Nat.cast_nonneg (dualA k lamTree muTree (mul2Mod k r)))
      have htail_le : (dualA k lamTree muTree (mul2Mod k r) : ℝ) *
          (((reachSet k r X).card : ℝ) * (X : ℝ) ^ (-α)) ≤
          (maxA : ℝ) * (((reachSet k r X).card : ℝ) * (X : ℝ) ^ (-α)) :=
        mul_le_mul_of_nonneg_right ha_le
          (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg X) _))
      linarith
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib] at hsum1
    have hreidx : ∑ r ∈ coprimeClasses k,
          (dualA k lamTree muTree (mul2Mod k r) : ℝ) *
            (∑ n ∈ (reachSet k (mul2Mod k r) X).filter Even, (n : ℝ) ^ (-α)) =
        ∑ r ∈ coprimeClasses k,
          (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (reachSet k r X).filter Even, (n : ℝ) ^ (-α)) := by
      conv_rhs => rw [← hmul2_bij]
      exact (Finset.sum_image (f := fun r : ℕ =>
        (dualA k lamTree muTree r : ℝ) * ∑ n ∈ (reachSet k r X).filter Even, (n : ℝ) ^ (-α))
        (fun a ha b hb hab => mul2Mod_injOn k ha hb hab)).symm
    have htail_sum : ∑ r ∈ coprimeClasses k,
          (maxA : ℝ) * (((reachSet k r X).card : ℝ) * (X : ℝ) ^ (-α)) ≤
        (maxA : ℝ) * (reachCount X : ℝ) * (X : ℝ) ^ (-α) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hcards : (∑ r ∈ coprimeClasses k, ((reachSet k r X).card : ℝ)) ≤ (reachCount X : ℝ) := by
        exact_mod_cast sum_reachSet_card_le_reachCount k X
      have hmul1 : (maxA : ℝ) * ((∑ r ∈ coprimeClasses k, ((reachSet k r X).card : ℝ)) * (X : ℝ) ^ (-α)) ≤
          (maxA : ℝ) * ((reachCount X : ℝ) * (X : ℝ) ^ (-α)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcards (Real.rpow_nonneg (Nat.cast_nonneg X) _))
          (Nat.cast_nonneg maxA)
      linarith
    exact hsum1.trans (by rw [hreidx]; exact add_le_add le_rfl htail_sum)
  -- Upper bound odd-branch sum using oddChildMod injection and coprimeLifts partition
  have hodd_total :
      (∑ r ∈ coprimeClasses k,
        (dualC k lamTree r : ℝ) * (((3 : ℝ) / 2) ^ α * dirichletSum k r X α)) ≤
      ∑ r ∈ coprimeClasses k,
        (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (reachSet k r X).filter Odd, (n : ℝ) ^ (-α)) := by
    let oddTargets := (coprimeClasses k).filter (fun r => isOddChildClass r = true)
    have hsplit_zero : ∀ r ∈ coprimeClasses k, r ∉ oddTargets →
        (dualC k lamTree r : ℝ) * (((3 : ℝ) / 2) ^ α * dirichletSum k r X α) = 0 := by
      intro r hr hnot
      dsimp [oddTargets] at hnot
      rw [Finset.mem_filter] at hnot
      have hf : isOddChildClass r = false := Bool.eq_false_iff.mpr fun ht => hnot ⟨hr, ht⟩
      unfold dualC
      simp [hf]
    have hsum_filt : ∑ r ∈ coprimeClasses k,
          (dualC k lamTree r : ℝ) * (((3 : ℝ) / 2) ^ α * dirichletSum k r X α) =
        ∑ r ∈ oddTargets,
          (dualC k lamTree r : ℝ) * (((3 : ℝ) / 2) ^ α * dirichletSum k r X α) := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) hsplit_zero
    have himg_targets : (coprimeClasses (k - 1)).image (oddChildMod k) = oddTargets := by
      ext r
      rw [Finset.mem_image]
      dsimp [oddTargets]
      rw [Finset.mem_filter]
      exact (oddChildClass_iff_exists_preimage (k := k) (r := r) hk).symm
    have hreidx_odd : ∑ r ∈ oddTargets,
          (dualC k lamTree r : ℝ) * (((3 : ℝ) / 2) ^ α * dirichletSum k r X α) =
        ∑ r₀ ∈ coprimeClasses (k - 1),
          (trieGet lamTree r₀ : ℝ) * (((3 : ℝ) / 2) ^ α * dirichletSum k (oddChildMod k r₀) X α) := by
      rw [← himg_targets, Finset.sum_image (fun a ha b hb hab => oddChildMod_injOn hk ha hb hab)]
      refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
      rw [dualC_of_oddChildMod hk hr₀ lamTree]
    have hfiber_sum : ∀ r₀ ∈ coprimeClasses (k - 1),
        (trieGet lamTree r₀ : ℝ) * (((3 : ℝ) / 2) ^ α * dirichletSum k (oddChildMod k r₀) X α) ≤
        ∑ r ∈ coprimeLifts k r₀,
          (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (reachSet k r X).filter Odd, (n : ℝ) ^ (-α)) := by
      intro r₀ hr₀
      have h1 := mul_le_mul_of_nonneg_left (dirichletSum_odd_bound (X := X) hk hr₀ hα_pos)
        (Nat.cast_nonneg (trieGet lamTree r₀))
      have h2 : (trieGet lamTree r₀ : ℝ) *
            (∑ r ∈ coprimeLifts k r₀, ∑ n ∈ (reachSet k r X).filter Odd, (n : ℝ) ^ (-α)) ≤
          ∑ r ∈ coprimeLifts k r₀,
            (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (reachSet k r X).filter Odd, (n : ℝ) ^ (-α)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        rw [lifts_mem_iff] at hr
        have hle_lam : trieGet lamTree r₀ ≤ dualA k lamTree muTree r := by
          unfold dualA
          rw [hr.2]
          omega
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast hle_lam) ?_
        exact Finset.sum_nonneg fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _
      linarith
    have hbi_odd : ∑ r₀ ∈ coprimeClasses (k - 1),
          ∑ r ∈ coprimeLifts k r₀,
            (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (reachSet k r X).filter Odd, (n : ℝ) ^ (-α)) =
        ∑ r ∈ coprimeClasses k,
          (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (reachSet k r X).filter Odd, (n : ℝ) ^ (-α)) := by
      conv_rhs => rw [← biUnion_coprimeLifts_eq hk]
      exact (Finset.sum_biUnion pairwiseDisjoint_coprimeLifts).symm
    rw [hsum_filt, hreidx_odd, ← hbi_odd]
    exact Finset.sum_le_sum hfiber_sum
  -- Combine even + odd sums back into ∑_r A_r S_r(X) and cancel!
  have hcombine :
      (∑ r ∈ coprimeClasses k,
        (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (reachSet k r X).filter Even, (n : ℝ) ^ (-α))) +
      (∑ r ∈ coprimeClasses k,
        (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (reachSet k r X).filter Odd, (n : ℝ) ^ (-α))) =
      ∑ r ∈ coprimeClasses k, (dualA k lamTree muTree r : ℝ) * dirichletSum k r X α := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_add, ← dirichletSum_split_even_odd k r X α]
  have hcancelled : ((1 : ℝ) / (D : ℝ)) * (∑ r ∈ coprimeClasses k, dirichletSum k r X α) ≤
      (maxA : ℝ) * (reachCount X : ℝ) * (X : ℝ) ^ (-α) := by
    linarith [hsum_rows, heven_total, hodd_total, hcombine]
  have h1mem : 1 ∈ coprimeClasses k := by
    rw [coprimeClasses, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.one_lt_pow (by omega) (by decide), by decide⟩
  have hsum_ge_1 : 1 ≤ ∑ r ∈ coprimeClasses k, dirichletSum k r X α := by
    have h1 := dirichletSum_one_ge_one (k := k) (by omega) hX α
    have hs := Finset.single_le_sum (f := fun r => dirichletSum k r X α)
      (fun r _ => dirichletSum_nonneg k r X α) h1mem
    exact h1.trans hs
  have h1D_le : (1 : ℝ) / (D : ℝ) ≤ (maxA : ℝ) * (reachCount X : ℝ) * (X : ℝ) ^ (-α) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_ge_1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (D : ℝ))
    linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hX_pow : (X : ℝ) ^ (-α) * (X : ℝ) ^ α = 1 := by
    rw [← Real.rpow_add hXpos, neg_add_cancel, Real.rpow_zero]
  have hmulX : ((1 : ℝ) / (D : ℝ)) * (X : ℝ) ^ α ≤
      ((maxA : ℝ) * (reachCount X : ℝ) * (X : ℝ) ^ (-α)) * (X : ℝ) ^ α :=
    mul_le_mul_of_nonneg_right h1D_le (Real.rpow_nonneg hXpos.le α)
  have hrhs_eq : ((maxA : ℝ) * (reachCount X : ℝ) * (X : ℝ) ^ (-α)) * (X : ℝ) ^ α =
      (maxA : ℝ) * (reachCount X : ℝ) := by
    rw [mul_assoc ((maxA : ℝ) * (reachCount X : ℝ)), hX_pow, mul_one]
  rw [hrhs_eq] at hmulX
  have hmaxA_pos : (0 : ℝ) < (maxA : ℝ) := by exact_mod_cast hmaxA
  have hdiv_maxA : (((1 : ℝ) / (D : ℝ)) * (X : ℝ) ^ α) / (maxA : ℝ) ≤ (reachCount X : ℝ) := by
    exact (div_le_iff₀ hmaxA_pos).mpr (by linarith)
  have hlhs_final : ((1 : ℝ) / ((D : ℝ) * (maxA : ℝ))) * (X : ℝ) ^ α =
      (((1 : ℝ) / (D : ℝ)) * (X : ℝ) ^ α) / (maxA : ℝ) := by
    ring
  exact hlhs_final ▸ hdiv_maxA

/-- **Universal Krasikov–Lagarias Dual-LP Lower Bound Theorem (Single-Tree Certificate):**
given any verified binary-trie LP certificate at depth `d` (`3^k ≤ 2^d`), rational scaling bounds
`N₂^q * 2^p ≤ D^q` and `N₃₂^q * 2^p ≤ D^q * 3^p`, and `checkBinPow ... d 0 = true`,
every `X ≥ 1` satisfies `reachCount X ≥ (1 / (D * maxA)) * X^(p/q)`. -/
theorem krasikov_lagarias_dual_lp_reachability_bound
    (k d D N₂ N₃₂ maxA p q : ℕ) (lamTree muTree : BitTrie ℕ)
    (hk : 2 ≤ k) (hD : 1 ≤ D) (hmaxA : 1 ≤ maxA) (hp : 0 < p) (hq : 0 < q) (_hpq : p < q)
    (h3d : 3 ^ k ≤ 2 ^ d)
    (hN2 : N₂ ^ q * 2 ^ p ≤ D ^ q)
    (hN32 : N₃₂ ^ q * 2 ^ p ≤ D ^ q * 3 ^ p)
    (hcert : checkBinPow (lpRowCheck k D N₂ N₃₂ maxA lamTree muTree) d 0 = true) :
    ∀ X : ℕ, 1 ≤ X →
      ((1 : ℝ) / ((D : ℝ) * (maxA : ℝ))) * (X : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (reachCount X : ℝ) := by
  refine krasikov_lagarias_dual_lp_reachability_bound_of_all k D N₂ N₃₂ maxA p q lamTree muTree
    hk hD hmaxA hp hq hN2 hN32 ?_
  intro r hr
  rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr
  have hchk := checkBinPow_lt_bound hcert h3d r hr.1
  unfold lpRowCheck at hchk
  have hif : (r < 3 ^ k && decide (r % 3 ≠ 0)) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hr
  simp only [hif, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact hchk

/-- **Universal Krasikov–Lagarias Dual-LP Lower Bound Theorem (Sharded Certificate):**
splits pure-kernel `rfl` verification across `numShards` bounded blocks of size `2^blockBits`. -/
theorem krasikov_lagarias_dual_lp_reachability_bound_sharded
    (k powK powPred blockBits numShards D N₂ N₃₂ maxA p q : ℕ) (lamTree muTree : BitTrie ℕ)
    (hk : 2 ≤ k) (hpowK : powK = 3 ^ k) (hpowPred : powPred = 3 ^ (k - 1))
    (hD : 1 ≤ D) (hmaxA : 1 ≤ maxA) (hp : 0 < p) (hq : 0 < q) (_hpq : p < q)
    (hcap : powK ≤ numShards * 2 ^ blockBits)
    (hN2 : N₂ ^ q * 2 ^ p ≤ D ^ q)
    (hN32 : N₃₂ ^ q * 2 ^ p ≤ D ^ q * 3 ^ p)
    (hshards : ∀ i : Fin numShards,
      checkBinPowCap (lpRowCheckFast powK powPred D N₂ N₃₂ maxA lamTree muTree)
        powK blockBits (i.1 * 2 ^ blockBits) = true) :
    ∀ X : ℕ, 1 ≤ X →
      ((1 : ℝ) / ((D : ℝ) * (maxA : ℝ))) * (X : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (reachCount X : ℝ) := by
  refine krasikov_lagarias_dual_lp_reachability_bound_of_all k D N₂ N₃₂ maxA p q lamTree muTree
    hk hD hmaxA hp hq hN2 hN32 ?_
  intro r hr
  rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr
  have hr_powK : r < powK := hpowK ▸ hr.1
  have h2pos : 0 < 2 ^ blockBits := Nat.pow_pos (by decide)
  have hi_lt : r / 2 ^ blockBits < numShards :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_le hr_powK (mul_comm numShards (2 ^ blockBits) ▸ hcap))
  have hdiv_mod := Nat.div_add_mod r (2 ^ blockBits)
  have hmod_lt : r % 2 ^ blockBits < 2 ^ blockBits := Nat.mod_lt r h2pos
  have hlo : (r / 2 ^ blockBits) * 2 ^ blockBits ≤ r := by
    rw [mul_comm]; omega
  have hhi : r < (r / 2 ^ blockBits) * 2 ^ blockBits + 2 ^ blockBits := by
    rw [mul_comm]; omega
  have hchk := checkBinPowCap_sound (hshards ⟨r / 2 ^ blockBits, hi_lt⟩) r hlo hhi hr_powK
  rw [hpowK, hpowPred, lpRowCheckFast_eq] at hchk
  unfold lpRowCheck at hchk
  have hif : (r < 3 ^ k && decide (r % 3 ≠ 0)) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hr
  simp only [hif, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact hchk

end KrasikovLagarias.MellinDualLPTheorem
