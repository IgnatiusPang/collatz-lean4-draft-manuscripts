/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.OddCAscRunBallotBase
import CollatzAnalytic.KrasikovMdpLiftDualityCore
import CollatzAnalytic.KrasikovFeketeSupermultBase
import CollatzAnalytic.KrasikovBellmanSpectralEquivBase

/-!
# Odd-`c` Backward-Tree `ReachesSeedC` & Real Krasikov Dual Bridge (`#646` Base)

Generalises `KrasikovRealDualReachBridgeBase` unconditionally (`0` axioms; zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; `collatz_conjecture_closed = false`)
to every odd `c ≥ 1` with `3 ∤ c`:

1. **`ReachesSeedC`, `IsBackwardOddCClosed`, `seedReachSetC`, `seedReachCountC`:**
   Clean odd-`c` backward-tree definitions matching `OddCAscRunBallotBase.iterShortcutC`.
2. **`krasikov_dual_feasible_implies_odd_c_seed_reach_pow_bound`:**
   For any odd `c ≥ 1` (`3 ∤ c`), `k ≥ 2`, `α > 0`, and `KrasikovDualFeasible 3 c k α`,
   every backward-closed `S` avoiding `Icc 1 (c / 2)` satisfies
   `(δ / maxA / x₀ ^ α) * X ^ α ≤ seedReachCountCoprime3C c S X ≤ seedReachCountC c S X`
   with the exact `c`-independent constant `c_k = δ / maxA`.
3. **`odd_c_live_seed_exists_avoiding_small`:**
   Via pigeonhole on `c / 2 + 1` distinct live odd parents `w_i = (2^{a_i} w - c) / 3`
   above any cycle of `w`, every live seed `w` (`3 ∤ w`) has a live odd child `w'` avoiding
   `Icc 1 (c / 2)`, yielding unconditional `c_w * X^α ≤ seedReachCountC c (ReachesSeedC c w) X`.
-/

namespace CollatzAnalytic.OddCReachesSeedKrasikovBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.OddCAscRunBallotBase
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase

/-! ## 1. Odd-`c` Backward-Tree Definitions & Basic Helpers -/

/-- `n` reaches seed `w` under `iterShortcutC c`. -/
def ReachesSeedC (c w n : ℕ) : Prop :=
  ∃ t : ℕ, iterShortcutC c t n = w

/-- Backward closure under `shortcutStepC c` for positive integers. -/
def IsBackwardOddCClosed (c : ℕ) (S : ℕ → Prop) : Prop :=
  ∀ m : ℕ, 1 ≤ m → S (shortcutStepC c m) → S m

/-- Finite residue slice of `S` in `[1, X]` modulo `3 ^ k`. -/
noncomputable def seedReachSetC (c : ℕ) (S : ℕ → Prop) (k r X : ℕ) : Finset ℕ :=
  let _ := c
  (Finset.Icc 1 X).filter (fun n => n % 3 ^ k = r ∧ S n)

/-- Total count of `S` in `[1, X]`. -/
noncomputable def seedReachCountC (S : ℕ → Prop) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter S).card

/-- Count of `S` in `[1, X]` coprime to `3`. -/
noncomputable def seedReachCountCoprime3C (S : ℕ → Prop) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun n => n % 3 ≠ 0 ∧ S n)).card

/-- Finite Dirichlet sum over `seedReachSetC`. -/
noncomputable def seedDirichletSumC (c : ℕ) (S : ℕ → Prop) (k r X : ℕ) (α : ℝ) : ℝ :=
  ∑ n ∈ seedReachSetC c S k r X, (n : ℝ) ^ (-α)

lemma reachesSeedC_self (c w : ℕ) : ReachesSeedC c w w := ⟨0, rfl⟩

lemma reachesSeedC_trans {c a b d : ℕ} (h1 : ReachesSeedC c b a) (h2 : ReachesSeedC c d b) :
    ReachesSeedC c d a := by
  rcases h1 with ⟨t₁, ht1⟩; rcases h2 with ⟨t₂, ht2⟩
  exact ⟨t₁ + t₂, by rw [iterShortcutC_add, ht1, ht2]⟩

lemma reachesSeedC_isBackwardClosed (c w : ℕ) : IsBackwardOddCClosed c (ReachesSeedC c w) :=
  fun _ _ ⟨t, ht⟩ => ⟨t + 1, ht⟩

lemma seedDirichletSumC_nonneg (c : ℕ) (S : ℕ → Prop) (k r X : ℕ) (α : ℝ) :
    0 ≤ seedDirichletSumC c S k r X α :=
  Finset.sum_nonneg fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _

lemma seedReachCountCoprime3C_le (S : ℕ → Prop) (X : ℕ) :
    seedReachCountCoprime3C S X ≤ seedReachCountC S X := by
  unfold seedReachCountCoprime3C seedReachCountC
  exact Finset.card_le_card fun n hn => by
    rw [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.2⟩

private lemma mod_three_of_mod_pow3 {n k : ℕ} (hk : 1 ≤ k) : (n % 3 ^ k) % 3 = n % 3 :=
  Nat.mod_mod_of_dvd n (dvd_pow_self 3 (by omega))

private lemma sum_seedReachSetC_card_le_coprime3 (c : ℕ) (S : ℕ → Prop) (k X : ℕ) (hk : 1 ≤ k) :
    ∑ r ∈ coprimeModP 3 k, (seedReachSetC c S k r X).card ≤ seedReachCountCoprime3C S X := by
  have hdisj : (coprimeModP 3 k : Set ℕ).PairwiseDisjoint (fun r => seedReachSetC c S k r X) := by
    intro r₁ _ r₂ _ hne; refine Finset.disjoint_left.mpr fun n hn₁ hn₂ => ?_
    exact hne ((Finset.mem_filter.mp hn₁).2.1.symm.trans (Finset.mem_filter.mp hn₂).2.1)
  have hsub : (coprimeModP 3 k).biUnion (fun r => seedReachSetC c S k r X) ⊆
      (Finset.Icc 1 X).filter (fun n => n % 3 ≠ 0 ∧ S n) := by
    intro n hn; rw [Finset.mem_biUnion] at hn; rcases hn with ⟨r, hr, hnr⟩
    rw [seedReachSetC, Finset.mem_filter] at hnr
    have hr3 := (coprimeModP_mem_iff.mp hr).2
    exact Finset.mem_filter.mpr ⟨hnr.1, by rw [← mod_three_of_mod_pow3 hk, hnr.2.1]; exact hr3, hnr.2.2⟩
  unfold seedReachCountCoprime3C
  rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_card hsub

lemma seedDirichletSumC_even_tail_bound {c : ℕ} {S : ℕ → Prop} (hS : IsBackwardOddCClosed c S)
    (k r : ℕ) {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 ≤ α) :
    (2 : ℝ) ^ (-α) * seedDirichletSumC c S k r X α ≤
      (∑ n ∈ (seedReachSetC c S k (mul2ModP 3 k r) X).filter Even, (n : ℝ) ^ (-α)) +
        ((seedReachSetC c S k r X).card : ℝ) * (X : ℝ) ^ (-α) := by
  let small := (seedReachSetC c S k r X).filter (fun n => 2 * n ≤ X)
  let big := (seedReachSetC c S k r X).filter (fun n => ¬ 2 * n ≤ X)
  have hsplit := Finset.sum_filter_add_sum_filter_not (seedReachSetC c S k r X)
    (fun n => 2 * n ≤ X) (fun n => (n : ℝ) ^ (-α))
  have hsm : (2 : ℝ) ^ (-α) * ∑ n ∈ small, (n : ℝ) ^ (-α) ≤
      ∑ m ∈ (seedReachSetC c S k (mul2ModP 3 k r) X).filter Even, (m : ℝ) ^ (-α) := by
    rw [Finset.mul_sum]
    have himg : small.image (fun n => 2 * n) ⊆
        (seedReachSetC c S k (mul2ModP 3 k r) X).filter Even := by
      intro m hm; rw [Finset.mem_image] at hm; rcases hm with ⟨n, hn, rfl⟩
      simp only [small, seedReachSetC, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hsc : shortcutStepC c (2 * n) = n := by unfold shortcutStepC; simp
      refine ⟨⟨⟨by omega, hn.2⟩, ?_, hS (2 * n) (by omega) (by rw [hsc]; exact hn.1.2.2)⟩, ⟨n, by ring⟩⟩
      unfold mul2ModP; rw [← hn.1.2.1, Nat.mul_mod_mod]
    calc ∑ n ∈ small, (2 : ℝ) ^ (-α) * (n : ℝ) ^ (-α)
        = ∑ n ∈ small, ((2 * n : ℕ) : ℝ) ^ (-α) := Finset.sum_congr rfl fun n _ => by
            rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
      _ = ∑ m ∈ small.image (fun n : ℕ => 2 * n), (m : ℝ) ^ (-α) :=
            (Finset.sum_image (f := fun m : ℕ => (m : ℝ) ^ (-α))
              (g := fun n : ℕ => 2 * n) (fun a _ b _ hab => by dsimp only at hab; omega)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg himg fun m _ _ => Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hbg : (2 : ℝ) ^ (-α) * ∑ n ∈ big, (n : ℝ) ^ (-α) ≤
      ((seedReachSetC c S k r X).card : ℝ) * (X : ℝ) ^ (-α) := by
    rw [Finset.mul_sum]
    calc ∑ n ∈ big, (2 : ℝ) ^ (-α) * (n : ℝ) ^ (-α)
        = ∑ n ∈ big, ((2 * n : ℕ) : ℝ) ^ (-α) := Finset.sum_congr rfl fun n _ => by
            rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
      _ ≤ ∑ _n ∈ big, (X : ℝ) ^ (-α) := Finset.sum_le_sum fun n hn => by
            have hgt : X < 2 * n := by simp [big] at hn; omega
            exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hX) (by exact_mod_cast hgt.le) (by linarith)
      _ = (big.card : ℝ) * (X : ℝ) ^ (-α) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
            (Real.rpow_nonneg (Nat.cast_nonneg X) _)
  have heq : seedDirichletSumC c S k r X α = (∑ n ∈ small, (n : ℝ) ^ (-α)) + ∑ n ∈ big, (n : ℝ) ^ (-α) :=
    hsplit.symm
  rw [heq, mul_add]; linarith

lemma oddChildModP_three_odd_iff {c k r₀ : ℕ} (_hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hk : 2 ≤ k) (_hr₀ : r₀ ∈ coprimeModP 3 (k - 1)) :
    oddChildModP 3 (c : ℤ) k r₀ ∈ coprimeModP 3 k := by
  have hp3 : Nat.Prime 3 := by decide
  have h2k : (2 : ℤ) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) = ((3 ^ k : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p (p := 3) (by decide) (k := k)
  have hmod_nat : (2 * oddChildModP 3 (c : ℤ) k r₀) % 3 = c % 3 := by
    have hc_eq := oddChildModP_cast_eq (c : ℤ) hp3 r₀ (k := k)
    have h1 : (oddChildModP 3 (c : ℤ) k r₀ : ℤ) ≡
        (3 * (r₀ : ℤ) + (c : ℤ)) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
      rw [hc_eq]; exact Int.mod_modEq _ _
    have h2 := (h1.mul_left 2).of_dvd (by exact_mod_cast dvd_pow_self 3 (by omega) : (3 : ℤ) ∣ ((3 ^ k : ℕ) : ℤ))
    have h3 : (2 : ℤ) * ((3 * (r₀ : ℤ) + (c : ℤ)) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) ≡
        (c : ℤ) [ZMOD 3] := by
      rw [show (2 : ℤ) * ((3 * (r₀ : ℤ) + (c : ℤ)) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) =
          (3 * (r₀ : ℤ) + (c : ℤ)) * ((3 ^ k : ℕ) : ℤ) + 3 * (r₀ : ℤ) + (c : ℤ) by
        rw [mul_left_comm, h2k]; ring]
      rw [Int.modEq_iff_dvd]
      rcases (by exact_mod_cast dvd_pow_self 3 (by omega) : (3 : ℤ) ∣ ((3 ^ k : ℕ) : ℤ)) with ⟨t, ht⟩
      exact ⟨-(r₀ : ℤ) - (3 * (r₀ : ℤ) + (c : ℤ)) * t, by rw [ht]; ring⟩
    have hz : ((2 * oddChildModP 3 (c : ℤ) k r₀ : ℕ) : ℤ) % 3 = (c : ℤ) % 3 := h2.trans h3
    exact_mod_cast hz
  have hlt : oddChildModP 3 (c : ℤ) k r₀ < 3 ^ k := by
    have hpow_pos : (0 : ℤ) < ((3 ^ k : ℕ) : ℤ) := by positivity
    have := oddChildModP_cast_eq (c : ℤ) hp3 r₀ (k := k)
    have hltz : (oddChildModP 3 (c : ℤ) k r₀ : ℤ) < ((3 ^ k : ℕ) : ℤ) := by
      rw [this]; exact Int.emod_lt_of_pos _ hpow_pos
    exact_mod_cast hltz
  refine coprimeModP_mem_iff.mpr ⟨hlt, fun h0 => ?_⟩
  rw [Nat.mul_mod, h0, mul_zero] at hmod_nat
  exact hc3 hmod_nat.symm

lemma seedDirichletSumC_odd_bound_avoid_small {c k r₀ X : ℕ} {S : ℕ → Prop} {α : ℝ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hS : IsBackwardOddCClosed c S)
    (havoid : ∀ m ∈ Finset.Icc 1 (c / 2), ¬ S m)
    (hk : 2 ≤ k) (hr₀ : r₀ ∈ coprimeModP 3 (k - 1)) (hα : 0 ≤ α) :
    ((3 : ℝ) / 2) ^ α * seedDirichletSumC c S k (oddChildModP 3 (c : ℤ) k r₀) X α ≤
      ∑ r ∈ (coprimeModP 3 k).filter (fun r => r % 3 ^ (k - 1) = r₀),
        ∑ n ∈ (seedReachSetC c S k r X).filter Odd, (n : ℝ) ^ (-α) := by
  have hp3 : Nat.Prime 3 := by decide
  have h2k : (2 : ℤ) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) = ((3 ^ k : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p (p := 3) (by decide) (k := k)
  let src := seedReachSetC c S k (oddChildModP 3 (c : ℤ) k r₀) X
  let dst := ((coprimeModP 3 k).filter (fun r => r % 3 ^ (k - 1) = r₀)).biUnion
    (fun r => (seedReachSetC c S k r X).filter Odd)
  have hdisj : (((coprimeModP 3 k).filter (fun r => r % 3 ^ (k - 1) = r₀)) : Set ℕ).PairwiseDisjoint
      (fun r => (seedReachSetC c S k r X).filter Odd) := by
    intro r₁ _ r₂ _ hne; refine Finset.disjoint_left.mpr fun n hn₁ hn₂ => ?_
    exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp hn₁).1).2.1.symm.trans
      (Finset.mem_filter.mp (Finset.mem_filter.mp hn₂).1).2.1)
  rw [← Finset.sum_biUnion hdisj]
  change ((3 : ℝ) / 2) ^ α * ∑ y ∈ src, (y : ℝ) ^ (-α) ≤ ∑ n ∈ dst, (n : ℝ) ^ (-α)
  let f : ℕ → ℕ := fun y => (2 * y - c) / 3
  have hprop : ∀ y ∈ src, c < 2 * y ∧ 3 * f y + c = 2 * y ∧ Odd (f y) ∧
      f y ∈ dst := by
    intro y hy
    simp only [src, seedReachSetC, Finset.mem_filter, Finset.mem_Icc] at hy
    have hgt_c : c < 2 * y := by
      by_contra hle; push Not at hle
      exact havoid y (Finset.mem_Icc.mpr ⟨hy.1.1, by omega⟩) hy.2.2
    have hcongr_k : (2 : ℤ) * (y : ℤ) ≡ 3 * (r₀ : ℤ) + (c : ℤ) [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
      have hy_m : (y : ℤ) ≡ (oddChildModP 3 (c : ℤ) k r₀ : ℤ) [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
        rw [Int.ModEq]
        have hlt_o : oddChildModP 3 (c : ℤ) k r₀ < 3 ^ k :=
          (coprimeModP_mem_iff.mp (oddChildModP_three_odd_iff hc_odd hc3 hk hr₀)).1
        have hnat : y % 3 ^ k = oddChildModP 3 (c : ℤ) k r₀ % 3 ^ k := by
          rw [hy.2.1, Nat.mod_eq_of_lt hlt_o]
        exact_mod_cast hnat
      have hc_eq := oddChildModP_cast_eq (c : ℤ) hp3 r₀ (k := k)
      have h1 : (oddChildModP 3 (c : ℤ) k r₀ : ℤ) ≡
          (3 * (r₀ : ℤ) + (c : ℤ)) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
        rw [hc_eq]; exact Int.mod_modEq _ _
      refine ((hy_m.trans h1).mul_left 2).trans ?_
      rw [show (2 : ℤ) * ((3 * (r₀ : ℤ) + (c : ℤ)) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) =
          (3 * (r₀ : ℤ) + (c : ℤ)) * ((3 ^ k : ℕ) : ℤ) + (3 * (r₀ : ℤ) + (c : ℤ)) by
        rw [mul_left_comm, h2k]; ring]
      rw [Int.modEq_iff_dvd]; exact ⟨-(3 * (r₀ : ℤ) + (c : ℤ)), by ring⟩
    have hdvd3 : (3 : ℤ) ∣ ((2 * (y : ℤ)) - (c : ℤ)) := by
      have h3 := hcongr_k.of_dvd (by exact_mod_cast dvd_pow_self 3 (by omega) : (3 : ℤ) ∣ ((3 ^ k : ℕ) : ℤ))
      rcases Int.modEq_iff_dvd.mp h3 with ⟨q, hq⟩
      exact ⟨(r₀ : ℤ) - q, by linarith⟩
    have hdvd3_nat : 3 ∣ 2 * y - c := by
      have : ((2 * y - c : ℕ) : ℤ) = 2 * (y : ℤ) - (c : ℤ) := by omega
      exact_mod_cast (this ▸ hdvd3)
    have hmul_eq : 3 * f y + c = 2 * y := by
      dsimp [f]; have := Nat.mul_div_cancel' hdvd3_nat; omega
    have hodd_f : Odd (f y) := ⟨(f y - 1) / 2, by omega⟩
    have hfy_ge1 : 1 ≤ f y := by omega
    have hfy_leX : f y ≤ X := by omega
    have hmod_r0 : f y % 3 ^ (k - 1) = r₀ := by
      have hpow : ((3 ^ k : ℕ) : ℤ) = 3 * ((3 ^ (k - 1) : ℕ) : ℤ) := by
        exact_mod_cast (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)] : 3 ^ k = 3 * 3 ^ (k - 1))
      have hdvd_k : ((3 ^ k : ℕ) : ℤ) ∣ (3 * ((f y : ℤ) - (r₀ : ℤ))) := by
        rcases Int.modEq_iff_dvd.mp hcongr_k with ⟨q, hq⟩
        have hZ : 3 * (f y : ℤ) + (c : ℤ) = 2 * (y : ℤ) := by exact_mod_cast hmul_eq
        exact ⟨-q, by linarith⟩
      rw [hpow] at hdvd_k
      have hdvd_m : ((3 ^ (k - 1) : ℕ) : ℤ) ∣ ((f y : ℤ) - (r₀ : ℤ)) :=
        (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp hdvd_k
      have hmeq : (f y : ℤ) ≡ (r₀ : ℤ) [ZMOD ((3 ^ (k - 1) : ℕ) : ℤ)] :=
        Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using hdvd_m.neg_right)
      have hmeq_nat : f y % 3 ^ (k - 1) = r₀ % 3 ^ (k - 1) := by exact_mod_cast hmeq
      rwa [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr₀).1] at hmeq_nat
    have hfy_cop : f y % 3 ^ k ∈ coprimeModP 3 k := by
      refine coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos (by decide) k), ?_⟩
      rw [mod_three_of_mod_pow3 (by omega), ← mod_three_of_mod_pow3 (k := k - 1) (by omega), hmod_r0]
      exact (coprimeModP_mem_iff.mp hr₀).2
    have hsc_eq : shortcutStepC c (f y) = y := by
      unfold shortcutStepC
      have ho : f y % 2 = 1 := by rcases hodd_f with ⟨t, ht⟩; omega
      simp only [show f y % 2 ≠ 0 by omega, ↓reduceIte]; omega
    have hS_fy : S (f y) := hS (f y) hfy_ge1 (by rw [hsc_eq]; exact hy.2.2)
    have hmem_dst : f y ∈ dst := Finset.mem_biUnion.mpr
      ⟨f y % 3 ^ k, Finset.mem_filter.mpr ⟨hfy_cop, by
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega : k - 1 ≤ k))]; exact hmod_r0⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hfy_ge1, hfy_leX⟩, rfl, hS_fy⟩, hodd_f⟩⟩
    exact ⟨hgt_c, hmul_eq, hodd_f, hmem_dst⟩
  have hterm : ∀ y ∈ src, ((3 : ℝ) / 2) ^ α * (y : ℝ) ^ (-α) ≤ (f y : ℝ) ^ (-α) := fun y hy => by
    obtain ⟨_, hmul, _, _⟩ := hprop y hy
    have hfy_pos : (0 : ℝ) < (f y : ℝ) := by
      have : 1 ≤ f y := by omega
      exact_mod_cast this
    have hle : ((3 : ℝ) / 2) * (f y : ℝ) ≤ (y : ℝ) := by
      have : (3 : ℝ) * (f y : ℝ) + (c : ℝ) = 2 * (y : ℝ) := by exact_mod_cast hmul
      linarith [show (0 : ℝ) ≤ (c : ℝ) by positivity]
    calc ((3 : ℝ) / 2) ^ α * (y : ℝ) ^ (-α)
        ≤ ((3 : ℝ) / 2) ^ α * (((3 : ℝ) / 2) * (f y : ℝ)) ^ (-α) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith))
            (Real.rpow_nonneg (by norm_num) _)
      _ = ((3 : ℝ) / 2) ^ α * (((3 : ℝ) / 2) ^ (-α) * (f y : ℝ) ^ (-α)) := by
          rw [Real.mul_rpow (by norm_num) hfy_pos.le]
      _ = (f y : ℝ) ^ (-α) := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2), add_neg_cancel,
            Real.rpow_zero, one_mul]
  rw [Finset.mul_sum]
  calc ∑ y ∈ src, ((3 : ℝ) / 2) ^ α * (y : ℝ) ^ (-α)
      ≤ ∑ y ∈ src, (f y : ℝ) ^ (-α) := Finset.sum_le_sum hterm
    _ = ∑ n ∈ src.image f, (n : ℝ) ^ (-α) :=
          (Finset.sum_image (f := fun n : ℕ => (n : ℝ) ^ (-α)) fun y₁ hy₁ y₂ hy₂ heq => by
            have h1 := (hprop y₁ hy₁).2.1; have h2 := (hprop y₂ hy₂).2.1
            omega).symm
    _ ≤ ∑ n ∈ dst, (n : ℝ) ^ (-α) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn => by rcases Finset.mem_image.mp hn with ⟨y, hy, rfl⟩; exact (hprop y hy).2.2.2)
            fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _

/-! ## 2. Real Odd-`c` `KrasikovDualFeasible` -> `X^α` Lower Bound -/

/-- **Unconditional Real Odd-`c` Krasikov-Lagarias Lower Bound (`0` Axioms):**
With exact `c`-independent constant `δ / maxA`, for every backward-closed `S` avoiding
`Icc 1 (c / 2)` and every live seed `x₀ ∈ [1, X]` (`3 ∤ x₀`, `S x₀`). -/
theorem krasikov_dual_feasible_implies_odd_c_seed_reach_pow_bound_with_const
    {c k : ℕ} {α δ M_max : ℝ} {lam mu : ℕ → ℝ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hk : 2 ≤ k) (hα : 0 < α) (hδ_pos : 0 < δ)
    (hlam_pos : ∀ u ∈ coprimeModP 3 (k - 1), 0 < lam u)
    (hmu_nn : ∀ r ∈ coprimeModP 3 k, 0 ≤ mu r)
    (hrow_all : ∀ r ∈ coprimeModP 3 k,
      lam (r % 3 ^ (k - 1)) + mu r + δ ≤
        (2 : ℝ) ^ (-α) * (lam (mul2ModP 3 k r % 3 ^ (k - 1)) + mu (mul2ModP 3 k r)) +
          ((3 : ℝ) / 2) ^ α * dualCP 3 (c : ℤ) k lam r)
    (hM_le : ∀ r ∈ coprimeModP 3 k, lam (r % 3 ^ (k - 1)) + mu r ≤ M_max)
    {S : ℕ → Prop} {x₀ X : ℕ} (hS : IsBackwardOddCClosed c S)
    (havoid : ∀ m ∈ Finset.Icc 1 (c / 2), ¬ S m)
    (hx0 : 1 ≤ x₀) (hx03 : x₀ % 3 ≠ 0) (hSx0 : S x₀) (hX : x₀ ≤ X) :
    (δ / M_max / (x₀ : ℝ) ^ α) * (X : ℝ) ^ α ≤ (seedReachCountC S X : ℝ) := by
  have hp3 : Nat.Prime 3 := by decide
  let A : ℕ → ℝ := fun r => lam (r % 3 ^ (k - 1)) + mu r
  have hne : (coprimeModP 3 k).Nonempty := coprimeModP_nonempty hp3 (by omega)
  have hA_le_max : ∀ r ∈ coprimeModP 3 k, A r ≤ M_max := hM_le
  let maxA : ℝ := M_max
  have hA_pos : ∀ r ∈ coprimeModP 3 k, 0 < A r := fun r hr =>
    add_pos_of_pos_of_nonneg (hlam_pos _ (mod_pred_mem_coprimeModP hp3 hk hr)) (hmu_nn r hr)
  have hmaxA_pos : 0 < maxA := lt_of_lt_of_le (hA_pos _ hne.choose_spec) (hA_le_max _ hne.choose_spec)
  have hX1 : 1 ≤ X := hx0.trans hX
  have hsum_rows :
      (∑ r ∈ coprimeModP 3 k, A r * seedDirichletSumC c S k r X α) +
        δ * (∑ r ∈ coprimeModP 3 k, seedDirichletSumC c S k r X α) ≤
      (∑ r ∈ coprimeModP 3 k, A (mul2ModP 3 k r) * ((2 : ℝ) ^ (-α) * seedDirichletSumC c S k r X α)) +
        (∑ r ∈ coprimeModP 3 k, dualCP 3 (c : ℤ) k lam r *
          (((3 : ℝ) / 2) ^ α * seedDirichletSumC c S k r X α)) := by
    have h1 :
        ∑ r ∈ coprimeModP 3 k, (A r * seedDirichletSumC c S k r X α +
            δ * seedDirichletSumC c S k r X α) ≤
        ∑ r ∈ coprimeModP 3 k,
          (A (mul2ModP 3 k r) * ((2 : ℝ) ^ (-α) * seedDirichletSumC c S k r X α) +
            dualCP 3 (c : ℤ) k lam r * (((3 : ℝ) / 2) ^ α * seedDirichletSumC c S k r X α)) :=
      Finset.sum_le_sum fun r hr => by
        have hrw := hrow_all r hr
        have hm := mul_le_mul_of_nonneg_right hrw (seedDirichletSumC_nonneg c S k r X α)
        have hA_eq : A r = lam (r % 3 ^ (k - 1)) + mu r := rfl
        have hAm_eq : A (mul2ModP 3 k r) = lam (mul2ModP 3 k r % 3 ^ (k - 1)) + mu (mul2ModP 3 k r) := rfl
        rw [← hA_eq, ← hAm_eq] at hm
        linarith [hm]
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using h1
  have hmul2_inj : Set.InjOn (mul2ModP 3 k) (coprimeModP 3 k : Set ℕ) := by
    intro a ha b hb hab
    have h2 : (2 : ℤ) * ((a : ℤ) - (b : ℤ)) ≡ 0 [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
      have : (2 * a) % 3 ^ k = (2 * b) % 3 ^ k := hab
      have hZ : ((2 * a : ℕ) : ℤ) ≡ ((2 * b : ℕ) : ℤ) [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
        rw [Int.ModEq]; exact_mod_cast this
      rw [Int.modEq_iff_dvd] at hZ ⊢; rcases hZ with ⟨q, hq⟩
      refine ⟨q, ?_⟩; push_cast at hq ⊢; linarith
    rcases Int.modEq_iff_dvd.mp h2 with ⟨q, hq⟩
    have hcop : IsCoprime (2 : ℤ) ((3 ^ k : ℕ) : ℤ) := by
      have : Nat.Coprime 2 (3 ^ k) := (by decide : Nat.Coprime 2 3).pow_right k
      exact this.isCoprime
    have hdvd : ((3 ^ k : ℕ) : ℤ) ∣ ((a : ℤ) - (b : ℤ)) :=
      hcop.symm.dvd_of_dvd_mul_left ⟨-q, by linarith⟩
    rcases hdvd with ⟨t, ht⟩
    have ha_lt : (a : ℤ) < ((3 ^ k : ℕ) : ℤ) := by exact_mod_cast (coprimeModP_mem_iff.mp ha).1
    have hb_lt : (b : ℤ) < ((3 ^ k : ℕ) : ℤ) := by exact_mod_cast (coprimeModP_mem_iff.mp hb).1
    have ht0 : t = 0 := by nlinarith
    have : (a : ℤ) = (b : ℤ) := by rw [ht0, mul_zero] at ht; linarith
    exact_mod_cast this
  have hmul2_bij : Finset.image (mul2ModP 3 k) (coprimeModP 3 k) = coprimeModP 3 k :=
    Finset.eq_of_subset_of_card_le
      (fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
        exact mul2ModP_mem hp3 (by decide) hr)
      (by rw [Finset.card_image_of_injOn hmul2_inj])
  have heven_total :
      ∑ r ∈ coprimeModP 3 k, A (mul2ModP 3 k r) * ((2 : ℝ) ^ (-α) * seedDirichletSumC c S k r X α) ≤
        (∑ r ∈ coprimeModP 3 k, A r * ∑ n ∈ (seedReachSetC c S k r X).filter Even, (n : ℝ) ^ (-α)) +
          maxA * (seedReachCountCoprime3C S X : ℝ) * (X : ℝ) ^ (-α) := by
    have h1 :
        ∑ r ∈ coprimeModP 3 k, A (mul2ModP 3 k r) * ((2 : ℝ) ^ (-α) * seedDirichletSumC c S k r X α) ≤
        ∑ r ∈ coprimeModP 3 k,
          (A (mul2ModP 3 k r) * ∑ n ∈ (seedReachSetC c S k (mul2ModP 3 k r) X).filter Even, (n : ℝ) ^ (-α) +
            maxA * (((seedReachSetC c S k r X).card : ℝ) * (X : ℝ) ^ (-α))) :=
      Finset.sum_le_sum fun r hr => by
        have hm_r : mul2ModP 3 k r ∈ coprimeModP 3 k := mul2ModP_mem hp3 (by decide) hr
        have ha := mul_le_mul_of_nonneg_left (seedDirichletSumC_even_tail_bound hS k r hX1 hα.le) (hA_pos _ hm_r).le
        have ht : A (mul2ModP 3 k r) * (((seedReachSetC c S k r X).card : ℝ) * (X : ℝ) ^ (-α)) ≤
            maxA * (((seedReachSetC c S k r X).card : ℝ) * (X : ℝ) ^ (-α)) :=
          mul_le_mul_of_nonneg_right (hA_le_max _ hm_r)
            (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg X) _))
        rw [mul_add] at ha
        exact ha.trans (add_le_add le_rfl ht)
    rw [Finset.sum_add_distrib] at h1
    have hreidx : ∑ r ∈ coprimeModP 3 k, A (mul2ModP 3 k r) *
          ∑ n ∈ (seedReachSetC c S k (mul2ModP 3 k r) X).filter Even, (n : ℝ) ^ (-α) =
        ∑ r ∈ coprimeModP 3 k, A r * ∑ n ∈ (seedReachSetC c S k r X).filter Even, (n : ℝ) ^ (-α) := by
      conv_rhs => rw [← hmul2_bij]
      exact (Finset.sum_image
        (f := fun y : ℕ => A y * ∑ n ∈ (seedReachSetC c S k y X).filter Even, (n : ℝ) ^ (-α))
        fun a ha b hb hab => hmul2_inj ha hb hab).symm
    have htail : ∑ r ∈ coprimeModP 3 k, maxA * (((seedReachSetC c S k r X).card : ℝ) * (X : ℝ) ^ (-α)) ≤
        maxA * (seedReachCountCoprime3C S X : ℝ) * (X : ℝ) ^ (-α) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hc : (∑ r ∈ coprimeModP 3 k, ((seedReachSetC c S k r X).card : ℝ)) ≤
          (seedReachCountCoprime3C S X : ℝ) := by
        exact_mod_cast sum_seedReachSetC_card_le_coprime3 c S k X (by omega)
      have hXnn : (0 : ℝ) ≤ (X : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg X) (-α)
      calc maxA * ((∑ r ∈ coprimeModP 3 k, ((seedReachSetC c S k r X).card : ℝ)) * (X : ℝ) ^ (-α))
          ≤ maxA * ((seedReachCountCoprime3C S X : ℝ) * (X : ℝ) ^ (-α)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hXnn) hmaxA_pos.le
        _ = maxA * (seedReachCountCoprime3C S X : ℝ) * (X : ℝ) ^ (-α) := by ring
    exact h1.trans (by rw [hreidx]; exact add_le_add le_rfl htail)
  have hodd_total :
      ∑ r ∈ coprimeModP 3 k, dualCP 3 (c : ℤ) k lam r * (((3 : ℝ) / 2) ^ α * seedDirichletSumC c S k r X α) ≤
        ∑ r ∈ coprimeModP 3 k, A r * ∑ n ∈ (seedReachSetC c S k r X).filter Odd, (n : ℝ) ^ (-α) := by
    let oddTargets := (coprimeModP 3 (k - 1)).image (oddChildModP 3 (c : ℤ) k)
    have hsub_t : oddTargets ⊆ coprimeModP 3 k := fun r hr => by
      rcases Finset.mem_image.mp hr with ⟨r₀, hr₀, rfl⟩
      exact oddChildModP_three_odd_iff hc_odd hc3 hk hr₀
    have hfilt_eq : ∑ r ∈ coprimeModP 3 k, dualCP 3 (c : ℤ) k lam r *
          (((3 : ℝ) / 2) ^ α * seedDirichletSumC c S k r X α) =
        ∑ r ∈ oddTargets, dualCP 3 (c : ℤ) k lam r *
          (((3 : ℝ) / 2) ^ α * seedDirichletSumC c S k r X α) := by
      symm; refine Finset.sum_subset hsub_t fun r _ hnot => ?_
      have hd0 : dualCP 3 (c : ℤ) k lam r = 0 := Finset.sum_eq_zero fun r₀ hr₀ => by
        split_ifs with he
        · exact absurd (Finset.mem_image.mpr ⟨r₀, hr₀, he⟩) hnot
        · rfl
      rw [hd0, zero_mul]
    have hinj_odd : Set.InjOn (oddChildModP 3 (c : ℤ) k) (coprimeModP 3 (k - 1) : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h2k : (2 : ℤ) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) = ((3 ^ k : ℕ) : ℤ) + 1 := by
        exact_mod_cast two_mul_inv2_pow_p (p := 3) (by decide) (k := k)
      have hmod : ∀ u : ℕ, (2 : ℤ) * (oddChildModP 3 (c : ℤ) k u : ℤ) ≡
          3 * (u : ℤ) + (c : ℤ) [ZMOD ((3 ^ k : ℕ) : ℤ)] := fun u => by
        have h1 : (oddChildModP 3 (c : ℤ) k u : ℤ) ≡
            (3 * (u : ℤ) + (c : ℤ)) * (((3 ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
          rw [oddChildModP_cast_eq (c : ℤ) hp3 u]; exact Int.mod_modEq _ _
        refine (h1.mul_left 2).trans ?_
        rw [show (2 : ℤ) * ((3 * (u : ℤ) + (c : ℤ)) * (((3 ^ k + 1) / 2 : ℕ) : ℤ)) =
            (3 * (u : ℤ) + (c : ℤ)) * ((3 ^ k : ℕ) : ℤ) + (3 * (u : ℤ) + (c : ℤ)) by
          rw [mul_left_comm, h2k]; ring]
        rw [Int.modEq_iff_dvd]; exact ⟨-(3 * (u : ℤ) + (c : ℤ)), by ring⟩
      have hdiff : ((3 ^ k : ℕ) : ℤ) ∣ 3 * ((u₁ : ℤ) - (u₂ : ℤ)) := by
        have hheq : (2 : ℤ) * (oddChildModP 3 (c : ℤ) k u₁ : ℤ) ≡
            (2 : ℤ) * (oddChildModP 3 (c : ℤ) k u₂ : ℤ) [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
          rw [heq]
        have hcng : 3 * (u₁ : ℤ) + (c : ℤ) ≡ 3 * (u₂ : ℤ) + (c : ℤ) [ZMOD ((3 ^ k : ℕ) : ℤ)] :=
          ((hmod u₁).symm.trans hheq).trans (hmod u₂)
        simpa [show (3 * (u₂ : ℤ) + (c : ℤ)) - (3 * (u₁ : ℤ) + (c : ℤ)) =
          -(3 * ((u₁ : ℤ) - (u₂ : ℤ))) by ring] using (Int.modEq_iff_dvd.mp hcng).neg_right
      have hpow : ((3 ^ k : ℕ) : ℤ) = 3 * ((3 ^ (k - 1) : ℕ) : ℤ) := by
        exact_mod_cast (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)] : 3 ^ k = 3 * 3 ^ (k - 1))
      rw [hpow] at hdiff
      rcases (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp hdiff with ⟨q, hq⟩
      have h1 : (u₁ : ℤ) < ((3 ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast (coprimeModP_mem_iff.mp hu₁).1
      have h2 : (u₂ : ℤ) < ((3 ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast (coprimeModP_mem_iff.mp hu₂).1
      have hq0 : q = 0 := by nlinarith
      exact_mod_cast (by rw [hq0, mul_zero] at hq; linarith : (u₁ : ℤ) = (u₂ : ℤ))
    rw [hfilt_eq, Finset.sum_image hinj_odd]
    have hreidx : ∑ r₀ ∈ coprimeModP 3 (k - 1),
          dualCP 3 (c : ℤ) k lam (oddChildModP 3 (c : ℤ) k r₀) *
            (((3 : ℝ) / 2) ^ α * seedDirichletSumC c S k (oddChildModP 3 (c : ℤ) k r₀) X α) =
        ∑ r₀ ∈ coprimeModP 3 (k - 1),
          lam r₀ * (((3 : ℝ) / 2) ^ α * seedDirichletSumC c S k (oddChildModP 3 (c : ℤ) k r₀) X α) :=
      Finset.sum_congr rfl fun r₀ hr₀ => by
        congr 1; unfold dualCP; rw [Finset.sum_eq_single r₀]
        · simp
        · intro u hu hne; split_ifs with h
          · exact absurd (hinj_odd hu hr₀ h) hne
          · rfl
        · intro hnot; exact absurd hr₀ hnot
    rw [hreidx]
    have hbi_eq : (coprimeModP 3 (k - 1)).biUnion
        (fun r₀ => (coprimeModP 3 k).filter (fun r => r % 3 ^ (k - 1) = r₀)) = coprimeModP 3 k := by
      ext r; rw [Finset.mem_biUnion]; constructor
      · rintro ⟨_, _, hr⟩; exact (Finset.mem_filter.mp hr).1
      · intro hr; exact ⟨r % 3 ^ (k - 1), mod_pred_mem_coprimeModP hp3 hk hr, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
    have hdisj_l : (coprimeModP 3 (k - 1) : Set ℕ).PairwiseDisjoint
        (fun r₀ => (coprimeModP 3 k).filter (fun r => r % 3 ^ (k - 1) = r₀)) := by
      intro r₁ _ r₂ _ hne; refine Finset.disjoint_left.mpr fun r hr₁ hr₂ => ?_
      exact hne ((Finset.mem_filter.mp hr₁).2.symm.trans (Finset.mem_filter.mp hr₂).2)
    conv_rhs => rw [← hbi_eq, Finset.sum_biUnion hdisj_l]
    refine Finset.sum_le_sum fun r₀ hr₀ => ?_
    have h1 := mul_le_mul_of_nonneg_left
      (seedDirichletSumC_odd_bound_avoid_small (X := X) hc_odd hc3 hS havoid hk hr₀ hα.le) (hlam_pos r₀ hr₀).le
    rw [Finset.mul_sum] at h1
    refine h1.trans (Finset.sum_le_sum fun r hr => ?_)
    have hrm := Finset.mem_filter.mp hr
    exact mul_le_mul_of_nonneg_right
      (by dsimp only [A]; rw [hrm.2]; linarith [hmu_nn r hrm.1])
      (Finset.sum_nonneg fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hcombine : ∀ r : ℕ,
      (∑ n ∈ (seedReachSetC c S k r X).filter Even, (n : ℝ) ^ (-α)) +
        (∑ n ∈ (seedReachSetC c S k r X).filter Odd, (n : ℝ) ^ (-α)) =
      seedDirichletSumC c S k r X α := fun r => by
    have hnot : (seedReachSetC c S k r X).filter Odd =
        (seedReachSetC c S k r X).filter (fun n => ¬ Even n) := by
      ext n; simp [Nat.not_even_iff_odd]
    rw [hnot]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hcancel_eq :
      (∑ r ∈ coprimeModP 3 k, A r * ∑ n ∈ (seedReachSetC c S k r X).filter Even, (n : ℝ) ^ (-α)) +
        (∑ r ∈ coprimeModP 3 k, A r * ∑ n ∈ (seedReachSetC c S k r X).filter Odd, (n : ℝ) ^ (-α)) =
      ∑ r ∈ coprimeModP 3 k, A r * seedDirichletSumC c S k r X α := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [← mul_add, hcombine r]
  have hmain : δ * ∑ r ∈ coprimeModP 3 k, seedDirichletSumC c S k r X α ≤
      maxA * (seedReachCountCoprime3C S X : ℝ) * (X : ℝ) ^ (-α) := by
    linarith [hsum_rows, heven_total, hodd_total, hcancel_eq]
  have hx0_mem_c : x₀ % 3 ^ k ∈ coprimeModP 3 k :=
    coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos (by decide) k), by rwa [mod_three_of_mod_pow3 (by omega)]⟩
  have hx0_le_sum : (x₀ : ℝ) ^ (-α) ≤ ∑ r ∈ coprimeModP 3 k, seedDirichletSumC c S k r X α := by
    have h1 : (x₀ : ℝ) ^ (-α) ≤ seedDirichletSumC c S k (x₀ % 3 ^ k) X α :=
      Finset.single_le_sum (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx0, hX⟩, rfl, hSx0⟩)
    exact h1.trans (Finset.single_le_sum (fun r _ => seedDirichletSumC_nonneg c S k r X α) hx0_mem_c)
  have hcomb : δ * (x₀ : ℝ) ^ (-α) ≤ maxA * (seedReachCountCoprime3C S X : ℝ) * (X : ℝ) ^ (-α) :=
    (mul_le_mul_of_nonneg_left hx0_le_sum hδ_pos.le).trans hmain
  have hXpos : (0 : ℝ) < (X : ℝ) ^ α := Real.rpow_pos_of_pos (by exact_mod_cast hX1) α
  have hx0pos : (0 : ℝ) < (x₀ : ℝ) ^ α := Real.rpow_pos_of_pos (by exact_mod_cast hx0) α
  have hmulX := mul_le_mul_of_nonneg_right hcomb hXpos.le
  rw [show maxA * (seedReachCountCoprime3C S X : ℝ) * (X : ℝ) ^ (-α) * (X : ℝ) ^ α =
      maxA * (seedReachCountCoprime3C S X : ℝ) by
        rw [mul_assoc, ← Real.rpow_add (by exact_mod_cast hX1), neg_add_cancel, Real.rpow_zero, mul_one],
      Real.rpow_neg (Nat.cast_nonneg x₀)] at hmulX
  have hcop_lb : (δ / maxA / (x₀ : ℝ) ^ α) * (X : ℝ) ^ α ≤ (seedReachCountCoprime3C S X : ℝ) := by
    rw [show δ / maxA / (x₀ : ℝ) ^ α * (X : ℝ) ^ α = (δ * ((x₀ : ℝ) ^ α)⁻¹ * (X : ℝ) ^ α) / maxA by
      field_simp [hmaxA_pos.ne', hx0pos.ne']]
    exact (div_le_iff₀ hmaxA_pos).mpr (by linarith)
  exact hcop_lb.trans (by exact_mod_cast seedReachCountCoprime3C_le S X)

theorem krasikov_dual_feasible_implies_odd_c_seed_reach_pow_bound
    {c k : ℕ} {α : ℝ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hk : 2 ≤ k) (hα : 0 < α) (hfeas : KrasikovDualFeasible 3 (c : ℤ) k α) :
    ∃ c_k : ℝ, 0 < c_k ∧
      ∀ {S : ℕ → Prop} {x₀ X : ℕ}, IsBackwardOddCClosed c S →
        (∀ m ∈ Finset.Icc 1 (c / 2), ¬ S m) →
        1 ≤ x₀ → x₀ % 3 ≠ 0 → S x₀ → x₀ ≤ X →
        (c_k / (x₀ : ℝ) ^ α) * (X : ℝ) ^ α ≤ (seedReachCountC S X : ℝ) := by
  have hp3 : Nat.Prime 3 := by decide
  rcases hfeas with ⟨lam, mu, δ, hδ_pos, hlam_pos, hmu_nn, hrow_all⟩
  have hne : (coprimeModP 3 k).Nonempty := coprimeModP_nonempty hp3 (by omega)
  let maxA : ℝ := (coprimeModP 3 k).sup' hne (fun r => lam (r % 3 ^ (k - 1)) + mu r)
  have hmaxA_pos : 0 < maxA := by
    have h0 := add_pos_of_pos_of_nonneg
      (hlam_pos _ (mod_pred_mem_coprimeModP hp3 hk hne.choose_spec)) (hmu_nn _ hne.choose_spec)
    exact lt_of_lt_of_le h0 (Finset.le_sup' (fun r => lam (r % 3 ^ (k - 1)) + mu r) hne.choose_spec)
  exact ⟨δ / maxA, div_pos hδ_pos hmaxA_pos, fun hS havoid hx0 hx03 hSx0 hX =>
    krasikov_dual_feasible_implies_odd_c_seed_reach_pow_bound_with_const
      hc_odd hc3 hk hα hδ_pos hlam_pos hmu_nn hrow_all
      (fun r hr => Finset.le_sup' (fun s => lam (s % 3 ^ (k - 1)) + mu s) hr)
      hS havoid hx0 hx03 hSx0 hX⟩

/-! ## 3. Pigeonhole Avoidance of `[1, c / 2]` for Any Live Odd Seed -/

private lemma iterShortcutC_pow2_mul (c w : ℕ) :
    ∀ (k j : ℕ), j ≤ k → iterShortcutC c j (2 ^ k * w) = 2 ^ (k - j) * w
  | _, 0, _ => by simp [iterShortcutC]
  | k, j + 1, hj => by
      rw [iterShortcutC_succ_right, iterShortcutC_pow2_mul c w k j (by omega)]
      unfold shortcutStepC
      have hdiv : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
      have hev : (2 ^ (k - j) * w) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left hdiv w)
      simp only [hev, ↓reduceIte]
      rw [show 2 ^ (k - j) = 2 ^ (k - (j + 1)) * 2 by rw [← pow_succ]; congr 1; omega,
        mul_right_comm, Nat.mul_div_cancel _ (by decide)]

/-- Every live odd seed `w` (`1 ≤ w`, `w % 2 = 1`, `w % 3 ≠ 0`) has a live odd child `w'`
(`ReachesSeedC c w w'`) whose backward tree completely avoids `Icc 1 (c / 2)`. -/
theorem odd_c_live_seed_exists_avoiding_small {c w : ℕ}
    (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hw1 : 1 ≤ w) (hw_odd : w % 2 = 1) (hw3 : w % 3 ≠ 0) :
    ∃ w' : ℕ, 1 ≤ w' ∧ w' % 2 = 1 ∧ w' % 3 ≠ 0 ∧ ReachesSeedC c w w' ∧
      ∀ m ∈ Finset.Icc 1 (c / 2), ¬ ReachesSeedC c w' m := by
  -- Construct infinitely many distinct odd `w_j = (2^(a_j) * w - c) / 3` with `3 ∤ w_j`
  -- and strictly increasing `a_j = a₀ + 6 * j` (`2^6 = 64 ≡ 1 mod 9`, so `w_j ≡ w₀ mod 3`!).
  have hex_a0 : ∃ a₀ : ℕ, 1 ≤ a₀ ∧ c + 3 ≤ 2 ^ a₀ * w ∧
      (2 ^ a₀ * w - c) % 3 = 0 ∧ ((2 ^ a₀ * w - c) / 3) % 3 ≠ 0 := by
    -- Among `a = 1..6`, `2^a w ≡ c (mod 9)`? Actually pick `a_base` with `2^a_base * w ≡ c (mod 3)`,
    -- then test `a_base` vs `a_base + 2` (since `(2^(a+2) w - c)/3 = 4 v + c ≡ v + c (mod 3)`!).
    have hbase : ∃ a : ℕ, 1 ≤ a ∧ c + 3 ≤ 2 ^ a * w ∧ (2 ^ a * w) % 3 = c % 3 := by
      have hcov : ∀ r ∈ ({1, 2} : Finset ℕ), ∃ d ∈ ({1, 2} : Finset ℕ), (2 ^ d * r) % 3 = c % 3 := by
        intro r hr; have hr' : r = 1 ∨ r = 2 := by simpa using hr
        have hc' : c % 3 = 1 ∨ c % 3 = 2 := by omega
        rcases hr' with rfl | rfl <;> rcases hc' with h | h
        · exact ⟨2, by decide, by omega⟩
        · exact ⟨1, by decide, by omega⟩
        · exact ⟨1, by decide, by omega⟩
        · exact ⟨2, by decide, by omega⟩
      have hwr : w % 3 ∈ ({1, 2} : Finset ℕ) := by simp; omega
      obtain ⟨d, hd, hdeq⟩ := hcov (w % 3) hwr
      refine ⟨d + 2 * (c + 3), by omega, ?_, ?_⟩
      · have hpow : c + 3 ≤ 2 ^ (d + 2 * (c + 3)) := by
          have : c + 3 < 2 ^ (c + 3) := Nat.lt_two_pow_self
          have : 2 ^ (c + 3) ≤ 2 ^ (d + 2 * (c + 3)) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        nlinarith
      · have h1 : (2 ^ (d + 2 * (c + 3)) * w) % 3 = (2 ^ d * w) % 3 := by
          rw [pow_add, mul_right_comm, Nat.mul_mod, pow_mul, show 2 ^ 2 = 4 by norm_num,
            Nat.pow_mod, show 4 % 3 = 1 by norm_num, one_pow, show 1 % 3 = 1 by norm_num,
            mul_one, Nat.mod_mod]
        rw [h1]
        have h2 : (2 ^ d * w) % 3 = (2 ^ d * (w % 3)) % 3 := by
          rw [Nat.mul_mod, Nat.mul_mod (2 ^ d), Nat.mod_mod]
        rw [h2, hdeq]
    rcases hbase with ⟨a, ha1, hbig, hmod3⟩
    have hdvd : 3 ∣ 2 ^ a * w - c := by omega
    by_cases hv : ((2 ^ a * w - c) / 3) % 3 ≠ 0
    · exact ⟨a, ha1, hbig, by omega, hv⟩
    · refine ⟨a + 2, by omega, by rw [pow_add]; nlinarith, ?_, ?_⟩
      · have h1 : 2 ^ (a + 2) * w = 4 * (2 ^ a * w) := by rw [pow_add]; ring
        omega
      · have hrel : 2 ^ (a + 2) * w - c = 3 * (4 * ((2 ^ a * w - c) / 3) + c) := by
          have h3d : 3 * ((2 ^ a * w - c) / 3) = 2 ^ a * w - c := Nat.mul_div_cancel' hdvd
          have h4 : 2 ^ (a + 2) * w = 4 * (2 ^ a * w) := by rw [pow_add]; ring
          rw [h4]; omega
        rw [hrel, Nat.mul_div_cancel_left _ (by decide)]; omega
  rcases hex_a0 with ⟨a₀, ha₀1, hbig0, hdvd0, hlive0⟩
  -- Pick `K0` larger than any cycle bound of `w`.
  let cycBound : ℕ := if h : ∃ S : ℕ, 1 ≤ S ∧ iterShortcutC c S w = w
    then (Finset.range h.choose).sup (fun t => iterShortcutC c t w) else 0
  let a_start : ℕ := a₀ + 6 * (cycBound + 1)
  let seqA : ℕ → ℕ := fun j => a_start + 6 * j
  let seqW : ℕ → ℕ := fun j => (2 ^ seqA j * w - c) / 3
  have hseq_prop : ∀ j : ℕ, 1 ≤ seqW j ∧ seqW j % 2 = 1 ∧ seqW j % 3 ≠ 0 ∧
      3 * seqW j + c = 2 ^ seqA j * w ∧ ReachesSeedC c w (seqW j) ∧ cycBound < seqW j := by
    intro j
    have hge_a0 : a₀ ≤ seqA j := by dsimp [seqA, a_start]; omega
    have hbig : c + 3 ≤ 2 ^ seqA j * w := hbig0.trans (Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide) hge_a0))
    have h64 : ∀ n : ℕ, (2 ^ (a₀ + 6 * n) * w) % 9 = (2 ^ a₀ * w) % 9 := fun n => by
      have hp64 : 2 ^ (6 * n) % 9 = 1 := by
        rw [pow_mul, show 2 ^ 6 = 64 by norm_num, Nat.pow_mod, show 64 % 9 = 1 by norm_num, one_pow]
        norm_num
      rw [pow_add, mul_right_comm, Nat.mul_mod, hp64, mul_one, Nat.mod_mod]
    have hmod9 := h64 (cycBound + 1 + j)
    have hseq_eq : seqA j = a₀ + 6 * (cycBound + 1 + j) := by dsimp [seqA, a_start]; ring
    have hdvd : 3 ∣ 2 ^ seqA j * w - c := by
      have h0 : (2 ^ seqA j * w) % 3 = (2 ^ a₀ * w) % 3 := by
        have := congrArg (· % 3) hmod9
        rw [← hseq_eq, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9),
          Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at this
        exact this
      omega
    have hmul : 3 * seqW j + c = 2 ^ seqA j * w := by
      dsimp [seqW]; have := Nat.mul_div_cancel' hdvd; omega
    have hmod3_ne : seqW j % 3 ≠ 0 := by
      have h0 : 3 * ((2 ^ a₀ * w - c) / 3) + c = 2 ^ a₀ * w := by
        have := Nat.mul_div_cancel' (by omega : 3 ∣ 2 ^ a₀ * w - c); omega
      have hsub : (3 * seqW j + c) % 9 = (3 * ((2 ^ a₀ * w - c) / 3) + c) % 9 := by
        rw [hmul, h0, hseq_eq, hmod9]
      omega
    have hodd_w : seqW j % 2 = 1 := by
      have hev : (2 ^ seqA j * w) % 2 = 0 := by
        have : 2 ∣ 2 ^ seqA j := dvd_pow_self 2 (by dsimp [seqA, a_start]; omega)
        exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left this w)
      omega
    have hreach : ReachesSeedC c w (seqW j) := ⟨seqA j, by
      rw [show seqA j = 1 + (seqA j - 1) by dsimp [seqA, a_start]; omega, iterShortcutC_add]
      change iterShortcutC c (seqA j - 1) (shortcutStepC c (seqW j)) = w
      have hsc : shortcutStepC c (seqW j) = 2 ^ (seqA j - 1) * w := by
        unfold shortcutStepC; simp only [show seqW j % 2 ≠ 0 by omega, ↓reduceIte]
        have hp : 2 ^ seqA j = 2 * 2 ^ (seqA j - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by dsimp [seqA, a_start]; omega)]
        rw [hmul, hp, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
      rw [hsc]
      simpa [Nat.sub_self, pow_zero, one_mul] using iterShortcutC_pow2_mul c w (seqA j - 1) (seqA j - 1) le_rfl⟩
    have hgt_cyc : cycBound < seqW j := by
      have h1 : 3 * (cycBound + 1) ≤ 2 ^ (6 * (cycBound + 1)) := by
        have hlt : 3 * (cycBound + 1) < 2 ^ (3 * (cycBound + 1)) := Nat.lt_two_pow_self
        have hpow : 2 ^ (3 * (cycBound + 1)) ≤ 2 ^ (6 * (cycBound + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h2 : 2 ^ a₀ * w * 2 ^ (6 * (cycBound + 1)) = 2 ^ a_start * w := by
        dsimp [a_start]; rw [pow_add]; ring
      have h3 : 2 ^ a_start * w ≤ 2 ^ seqA j * w :=
        Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide) (by dsimp [seqA]; omega))
      nlinarith [hbig0, h1, h2, h3, hmul]
    exact ⟨by omega, hodd_w, hmod3_ne, hmul, hreach, hgt_cyc⟩
  -- Two distinct indices `i ≠ j` cannot both be reached from the same `m ∈ Icc 1 (c / 2)`.
  have hno_pair : ∀ i j : ℕ, i ≠ j → ∀ m : ℕ,
      ReachesSeedC c (seqW i) m → ReachesSeedC c (seqW j) m → False := by
    intro i j hne m ⟨ti, hti⟩ ⟨tj, htj⟩
    -- WLOG `ti ≤ tj`, so `seqW i` reaches `seqW j` in `tj - ti` steps.
    have hreach_dir : ∀ (a b : ℕ), a ≠ b → ReachesSeedC c (seqW b) (seqW a) → False := by
      intro a b hab ⟨s, hs⟩
      have ha := hseq_prop a; have hb := hseq_prop b
      have hlt_a : s < seqA a → False := fun hlt => by
        rcases s with _ | s'
        · simp [iterShortcutC] at hs
          have h1 := ha.2.2.2.1; have h2 := hb.2.2.2.1; rw [hs] at h1
          have heq_p : 2 ^ seqA a = 2 ^ seqA b := Nat.eq_of_mul_eq_mul_right (by omega : 0 < w) (by rw [← h1, ← h2])
          have := Nat.pow_right_injective (by decide : 2 ≤ 2) heq_p
          dsimp [seqA] at this; omega
        · have hstep : iterShortcutC c (s' + 1) (seqW a) = 2 ^ (seqA a - (s' + 1)) * w := by
            rw [show s' + 1 = 1 + s' by omega, iterShortcutC_add]
            change iterShortcutC c s' (shortcutStepC c (seqW a)) = _
            have hsc : shortcutStepC c (seqW a) = 2 ^ (seqA a - 1) * w := by
              unfold shortcutStepC; simp only [show seqW a % 2 ≠ 0 by omega, ↓reduceIte]
              have hp : 2 ^ seqA a = 2 * 2 ^ (seqA a - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel (by dsimp [seqA, a_start]; omega)]
              rw [ha.2.2.2.1, hp, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
            rw [hsc, iterShortcutC_pow2_mul c w (seqA a - 1) s' (by omega)]
            congr 2; omega
          rw [hstep] at hs
          have hdiv2 : 2 ∣ 2 ^ (seqA a - (s' + 1)) := dvd_pow_self 2 (by omega)
          have hev : (2 ^ (seqA a - (s' + 1)) * w) % 2 = 0 :=
            Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left hdiv2 w)
          rw [hs] at hev; have := hb.2.1; omega
      by_cases hlt : s < seqA a
      · exact hlt_a hlt
      · push Not at hlt
        have hw_to_b : iterShortcutC c (s - seqA a) w = seqW b := by
          have hwa : iterShortcutC c (seqA a) (seqW a) = w := by
            rw [show seqA a = 1 + (seqA a - 1) by dsimp [seqA, a_start]; omega, iterShortcutC_add]
            change iterShortcutC c (seqA a - 1) (shortcutStepC c (seqW a)) = w
            have hsc : shortcutStepC c (seqW a) = 2 ^ (seqA a - 1) * w := by
              unfold shortcutStepC; simp only [show seqW a % 2 ≠ 0 by omega, ↓reduceIte]
              have hp : 2 ^ seqA a = 2 * 2 ^ (seqA a - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel (by dsimp [seqA, a_start]; omega)]
              rw [ha.2.2.2.1, hp, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
            rw [hsc]
            simpa [Nat.sub_self, pow_zero, one_mul] using iterShortcutC_pow2_mul c w (seqA a - 1) (seqA a - 1) le_rfl
          rw [← hwa, ← iterShortcutC_add, Nat.add_sub_cancel' hlt, hs]
        have hcyc_ex : ∃ S : ℕ, 1 ≤ S ∧ iterShortcutC c S w = w := by
          refine ⟨(s - seqA a) + seqA b, by dsimp [seqA, a_start]; omega, ?_⟩
          rw [iterShortcutC_add, hw_to_b]
          rcases hb.2.2.2.2.1 with ⟨_, _⟩
          rw [show seqA b = 1 + (seqA b - 1) by dsimp [seqA, a_start]; omega, iterShortcutC_add]
          change iterShortcutC c (seqA b - 1) (shortcutStepC c (seqW b)) = w
          have hsc : shortcutStepC c (seqW b) = 2 ^ (seqA b - 1) * w := by
            unfold shortcutStepC; simp only [show seqW b % 2 ≠ 0 by omega, ↓reduceIte]
            have hp : 2 ^ seqA b = 2 * 2 ^ (seqA b - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel (by dsimp [seqA, a_start]; omega)]
            rw [hb.2.2.2.1, hp, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
          rw [hsc]
          simpa [Nat.sub_self, pow_zero, one_mul] using iterShortcutC_pow2_mul c w (seqA b - 1) (seqA b - 1) le_rfl
        have hS := hcyc_ex.choose_spec
        have hred : iterShortcutC c ((s - seqA a) % hcyc_ex.choose) w = seqW b := by
          have hper : ∀ q r : ℕ, iterShortcutC c (q * hcyc_ex.choose + r) w = iterShortcutC c r w := by
            intro q r; induction q with
            | zero => simp
            | succ q ih =>
                rw [show (q + 1) * hcyc_ex.choose + r = hcyc_ex.choose + (q * hcyc_ex.choose + r) by ring,
                  iterShortcutC_add, hS.2, ih]
          calc iterShortcutC c ((s - seqA a) % hcyc_ex.choose) w
              = iterShortcutC c ((s - seqA a) / hcyc_ex.choose * hcyc_ex.choose +
                  (s - seqA a) % hcyc_ex.choose) w := (hper _ _).symm
            _ = iterShortcutC c (s - seqA a) w := by rw [mul_comm, Nat.div_add_mod]
            _ = seqW b := hw_to_b
        have hle_cb : seqW b ≤ cycBound := by
          dsimp [cycBound]; rw [dite_eq_left hcyc_ex, ← hred]
          exact Finset.le_sup (f := fun t => iterShortcutC c t w)
            (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
        linarith [hb.2.2.2.2.2]
    rcases le_or_gt ti tj with hle | hgt
    · exact hreach_dir i j hne ⟨tj - ti, by rw [← hti, ← iterShortcutC_add, Nat.add_sub_cancel' hle, htj]⟩
    · exact hreach_dir j i hne.symm ⟨ti - tj, by rw [← htj, ← iterShortcutC_add, Nat.add_sub_cancel' hgt.le, hti]⟩
  -- Pigeonhole over `c / 2 + 1` indices in `Finset.range (c / 2 + 1)`.
  by_contra hall; push Not at hall
  have hhit : ∀ j ∈ Finset.range (c / 2 + 1), ∃ m ∈ Finset.Icc 1 (c / 2), ReachesSeedC c (seqW j) m :=
    fun j _ => by
      have hp := hseq_prop j
      exact hall (seqW j) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.2.1
  choose fm hfm_mem hfm_reach using fun j : {j // j ∈ Finset.range (c / 2 + 1)} => hhit j.1 j.2
  have hcard_lt : (Finset.Icc 1 (c / 2)).card < (Finset.range (c / 2 + 1)).card := by
    rw [Nat.card_Icc, Finset.card_range]; omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
      (f := fun j => if h : j ∈ Finset.range (c / 2 + 1) then fm ⟨j, h⟩ else 0)
      (fun j hj => by
        dsimp only
        rw [dite_eq_left (Finset.mem_coe.mp hj)]
        exact Finset.mem_coe.mpr (hfm_mem ⟨j, Finset.mem_coe.mp hj⟩))
  have hj₁' : j₁ ∈ Finset.range (c / 2 + 1) := Finset.mem_coe.mp hj₁
  have hj₂' : j₂ ∈ Finset.range (c / 2 + 1) := Finset.mem_coe.mp hj₂
  have h1 : ReachesSeedC c (seqW j₁) (fm ⟨j₁, hj₁'⟩) := hfm_reach ⟨j₁, hj₁'⟩
  have h2 : ReachesSeedC c (seqW j₂) (fm ⟨j₁, hj₁'⟩) := by
    have : fm ⟨j₁, hj₁'⟩ = fm ⟨j₂, hj₂'⟩ := by
      simp only [dite_eq_left hj₁', dite_eq_left hj₂'] at heq
      exact heq
    rw [this]; exact hfm_reach ⟨j₂, hj₂'⟩
  exact hno_pair j₁ j₂ hne _ h1 h2

end

end CollatzAnalytic.OddCReachesSeedKrasikovBase

/- APAF Bioinformatics | OddCReachesSeedKrasikovBase.lean | Approved | 2026-12-24 -/
