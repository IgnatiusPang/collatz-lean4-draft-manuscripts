import CollatzAnalytic.SeedInvariantTreeCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Seed-Invariant Dual LP & Zero-Outlier Extinction (`CollatzAnalytic.SeedInvariantBackwardTreeCore`)

Proves the seed-invariant Krasikov-Lagarias dual-LP reachability lower bound
`#(S ∩ [1, X]) ≥ c(x₀) · X^(p/q)` for any backward Collatz-closed predicate `S`,
together with `o(X^α)` extinction corollaries for unbounded orbits and nontrivial cycles,
plus the `5x + 1` Mellin-Perron-Frobenius `< 1` foil contrast.
-/

namespace CollatzAnalytic.SeedInvariantBackwardTree

open CollatzAnalytic.CycleWordFoundations

section ClassicalBackward

open Classical

/-- Exact finite Dirichlet sum `∑_{n ∈ seedReachSet S k r X} n^(-α)`. -/
noncomputable def seedDirichletSum (S : ℕ → Prop) (k r X : ℕ) (α : ℝ) : ℝ :=
  ∑ n ∈ seedReachSet S k r X, (n : ℝ) ^ (-α)

lemma seedDirichletSum_nonneg (S : ℕ → Prop) (k r X : ℕ) (α : ℝ) :
    0 ≤ seedDirichletSum S k r X α := by
  unfold seedDirichletSum
  exact Finset.sum_nonneg fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _

lemma seedDirichletSum_split_even_odd (S : ℕ → Prop) (k r X : ℕ) (α : ℝ) :
    seedDirichletSum S k r X α =
      (∑ n ∈ (seedReachSet S k r X).filter Even, (n : ℝ) ^ (-α)) +
      (∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α)) := by
  unfold seedDirichletSum
  have hpart := Finset.sum_filter_add_sum_filter_not (seedReachSet S k r X) Even (fun n => (n : ℝ) ^ (-α))
  have hnot : (seedReachSet S k r X).filter (fun x => ¬Even x) = (seedReachSet S k r X).filter Odd := by
    ext x; simp [Nat.not_even_iff_odd]
  rw [hnot] at hpart
  exact hpart.symm

lemma seedDirichletSum_seed_ge {S : ℕ → Prop} {k x₀ X : ℕ}
    (hx0 : 1 ≤ x₀) (hX : x₀ ≤ X) (hSx0 : S x₀) (α : ℝ) :
    (x₀ : ℝ) ^ (-α) ≤ seedDirichletSum S k (x₀ % 3 ^ k) X α := by
  unfold seedDirichletSum
  exact Finset.single_le_sum (f := fun n : ℕ => (n : ℝ) ^ (-α))
    (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (seed_mem_seedReachSet hx0 hX hSx0)

lemma seedDirichletSum_even_tail_bound_bounded {S : ℕ → Prop} {X : ℕ}
    (hS : IsBoundedBackwardClosed X S) (k r : ℕ) (hX : 1 ≤ X) {α : ℝ} (hα : 0 ≤ α) :
    (2 : ℝ) ^ (-α) * seedDirichletSum S k r X α ≤
      (∑ n ∈ (seedReachSet S k (mul2Mod k r) X).filter Even, (n : ℝ) ^ (-α)) +
        ((seedReachSet S k r X).card : ℝ) * (X : ℝ) ^ (-α) := by
  have heven_inj : Set.InjOn (2 * · : ℕ → ℕ) (seedReachSet S k r (X / 2)) := by
    intro a _ b _ hab; dsimp only at hab; omega
  have heven_sum : (2 : ℝ) ^ (-α) * seedDirichletSum S k r (X / 2) α ≤
      ∑ n ∈ (seedReachSet S k (mul2Mod k r) X).filter Even, (n : ℝ) ^ (-α) := by
    have himg_eq : (∑ y ∈ (seedReachSet S k r (X / 2)).image (2 * · : ℕ → ℕ), (y : ℝ) ^ (-α)) =
        (2 : ℝ) ^ (-α) * seedDirichletSum S k r (X / 2) α := by
      rw [Finset.sum_image (fun a ha b hb hab => heven_inj ha hb hab)]
      unfold seedDirichletSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    rw [← himg_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (even_doubling_subset_seedReachSet_bounded hS k r)
      fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hsub_half : seedReachSet S k r (X / 2) ⊆ seedReachSet S k r X := by
    intro n hn
    rw [seedReachSet, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, le_trans hn.1.2 (Nat.div_le_self X 2)⟩, hn.2⟩
  have hdiff_eq : seedDirichletSum S k r X α - seedDirichletSum S k r (X / 2) α =
      ∑ m ∈ seedReachSet S k r X \ seedReachSet S k r (X / 2), (m : ℝ) ^ (-α) := by
    unfold seedDirichletSum
    have hsplit := Finset.sum_sdiff hsub_half (f := fun n : ℕ => (n : ℝ) ^ (-α))
    linarith
  have htail_term : ∀ m ∈ seedReachSet S k r X \ seedReachSet S k r (X / 2),
      (2 : ℝ) ^ (-α) * (m : ℝ) ^ (-α) ≤ (X : ℝ) ^ (-α) := by
    intro m hm
    rw [Finset.mem_sdiff, seedReachSet, Finset.mem_filter, Finset.mem_Icc,
      seedReachSet, Finset.mem_filter, Finset.mem_Icc] at hm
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
  have htail_sum : (2 : ℝ) ^ (-α) * (seedDirichletSum S k r X α - seedDirichletSum S k r (X / 2) α) ≤
      ((seedReachSet S k r X).card : ℝ) * (X : ℝ) ^ (-α) := by
    rw [hdiff_eq, Finset.mul_sum]
    have hs1 := Finset.sum_le_sum htail_term
    simp only [Finset.sum_const, nsmul_eq_mul] at hs1
    have hcard : ((seedReachSet S k r X \ seedReachSet S k r (X / 2)).card : ℝ) ≤
        ((seedReachSet S k r X).card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    exact hs1.trans (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (Nat.cast_nonneg X) _))
  linarith

lemma seedDirichletSum_even_tail_bound {S : ℕ → Prop} (hS : IsBackwardCollatzClosed S)
    (k r X : ℕ) (hX : 1 ≤ X) {α : ℝ} (hα : 0 ≤ α) :
    (2 : ℝ) ^ (-α) * seedDirichletSum S k r X α ≤
      (∑ n ∈ (seedReachSet S k (mul2Mod k r) X).filter Even, (n : ℝ) ^ (-α)) +
        ((seedReachSet S k r X).card : ℝ) * (X : ℝ) ^ (-α) :=
  seedDirichletSum_even_tail_bound_bounded (hS.toBounded X) k r hX hα

lemma seedDirichletSum_odd_bound_bounded {S : ℕ → Prop} {k r₀ X : ℕ}
    (hS : IsBoundedBackwardClosed X S) (hk : 2 ≤ k) (hr₀ : r₀ ∈ coprimeClasses (k - 1))
    {α : ℝ} (hα : 0 ≤ α) :
    ((3 : ℝ) / 2) ^ α * seedDirichletSum S k (oddChildMod k r₀) X α ≤
      ∑ r ∈ coprimeLifts k r₀, ∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α) := by
  have himg_eq : ∑ m ∈ seedReachSet S k (oddChildMod k r₀) X, (((2 * m - 1) / 3 : ℕ) : ℝ) ^ (-α) =
      ∑ n ∈ (seedReachSet S k (oddChildMod k r₀) X).image (fun m : ℕ => (2 * m - 1) / 3),
        (n : ℝ) ^ (-α) := by
    symm
    exact Finset.sum_image (fun m₁ hm₁ m₂ hm₂ heq => preimage_odd_injOn_seed S k r₀ X hk hm₁ hm₂ heq)
  have hterm : ∀ m ∈ seedReachSet S k (oddChildMod k r₀) X,
      ((3 : ℝ) / 2) ^ α * (m : ℝ) ^ (-α) ≤ (((2 * m - 1) / 3 : ℕ) : ℝ) ^ (-α) := by
    intro m hm
    have hlt := preimage_odd_strict_lt_seed hk hm
    have hm1 : 1 ≤ m := by
      rw [seedReachSet, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1.1
    have hchild := oddChildMod_mem_and_mod3 (k := k) (r₀ := r₀) hk
    have hm3 : m % 3 = 2 := by
      rw [seedReachSet, Finset.mem_filter] at hm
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
  have hsum_img : ((3 : ℝ) / 2) ^ α * seedDirichletSum S k (oddChildMod k r₀) X α ≤
      ∑ n ∈ seedReachSetOddFiber S k r₀ X, (n : ℝ) ^ (-α) := by
    have hs1 : ((3 : ℝ) / 2) ^ α * seedDirichletSum S k (oddChildMod k r₀) X α ≤
        ∑ m ∈ seedReachSet S k (oddChildMod k r₀) X, (((2 * m - 1) / 3 : ℕ) : ℝ) ^ (-α) := by
      unfold seedDirichletSum
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hs2 : (∑ n ∈ (seedReachSet S k (oddChildMod k r₀) X).image (fun m : ℕ => (2 * m - 1) / 3),
        (n : ℝ) ^ (-α)) ≤ ∑ n ∈ seedReachSetOddFiber S k r₀ X, (n : ℝ) ^ (-α) :=
      Finset.sum_le_sum_of_subset_of_nonneg (odd_preimage_subset_seedReachSetOddFiber_bounded hS hk hr₀)
        fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _
    exact hs1.trans (himg_eq ▸ hs2)
  have hdisj : (coprimeLifts k r₀ : Set ℕ).PairwiseDisjoint
      (fun r => (seedReachSet S k r X).filter Odd) := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro n hn₁ hn₂
    rw [Finset.mem_filter, seedReachSet, Finset.mem_filter] at hn₁ hn₂
    exact hne (hn₁.1.2.1.symm.trans hn₂.1.2.1)
  have hbi : ∑ n ∈ seedReachSetOddFiber S k r₀ X, (n : ℝ) ^ (-α) =
      ∑ r ∈ coprimeLifts k r₀, ∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α) := by
    rw [seedReachSetOddFiber_eq_biUnion S hk hr₀, Finset.sum_biUnion hdisj]
  exact hsum_img.trans_eq hbi

lemma seedDirichletSum_odd_bound {S : ℕ → Prop} (hS : IsBackwardCollatzClosed S)
    {k r₀ X : ℕ} (hk : 2 ≤ k) (hr₀ : r₀ ∈ coprimeClasses (k - 1)) {α : ℝ} (hα : 0 ≤ α) :
    ((3 : ℝ) / 2) ^ α * seedDirichletSum S k (oddChildMod k r₀) X α ≤
      ∑ r ∈ coprimeLifts k r₀, ∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α) :=
  seedDirichletSum_odd_bound_bounded (hS.toBounded X) hk hr₀ hα

private lemma sum_seedReachSet_card_le_coprime3 (S : ℕ → Prop) (k X : ℕ) (hk : 1 ≤ k) :
    (∑ r ∈ coprimeClasses k, (seedReachSet S k r X).card) ≤ seedReachCountCoprime3 S X := by
  have hdisj : (coprimeClasses k : Set ℕ).PairwiseDisjoint (fun r => seedReachSet S k r X) := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro n hn₁ hn₂
    dsimp only at hn₁ hn₂
    rw [seedReachSet, Finset.mem_filter] at hn₁ hn₂
    exact hne (hn₁.2.1.symm.trans hn₂.2.1)
  have hsub : (coprimeClasses k).biUnion (fun r => seedReachSet S k r X) ⊆
      (Finset.Icc 1 X).filter (fun n => n % 3 ≠ 0 ∧ S n) := by
    intro n hn
    rw [Finset.mem_biUnion] at hn
    rcases hn with ⟨r, hr, hnr⟩
    rw [seedReachSet, Finset.mem_filter] at hnr
    rw [coprimeClasses, Finset.mem_filter] at hr
    have hmod3 : n % 3 ≠ 0 := by rw [← mod_three_of_mod_three_pow n k hk, hnr.2.1]; exact hr.2
    exact Finset.mem_filter.mpr ⟨hnr.1, hmod3, hnr.2.2⟩
  unfold seedReachCountCoprime3
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card hsub

private lemma sum_seedReachSet_card_le (S : ℕ → Prop) (k X : ℕ) (hk : 1 ≤ k) :
    (∑ r ∈ coprimeClasses k, (seedReachSet S k r X).card) ≤ seedReachCount S X :=
  (sum_seedReachSet_card_le_coprime3 S k X hk).trans (seedReachCountCoprime3_le_seedReachCount S X)

private lemma ratio_le_two_neg_rpow {D N₂ p q : ℕ} (hD : 0 < D) (hq : 0 < q)
    (hpow : N₂ ^ q * 2 ^ p ≤ D ^ q) :
    (N₂ : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hpowR : (N₂ : ℝ) ^ q * (2 : ℝ) ^ p ≤ (D : ℝ) ^ q := by exact_mod_cast hpow
  have hdiv_pow : ((N₂ : ℝ) / (D : ℝ)) ^ q ≤ (1 : ℝ) / (2 : ℝ) ^ p := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hDR q) (by positivity), one_mul]
    exact hpowR
  have hrhs_pow : ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q = (1 : ℝ) / (2 : ℝ) ^ p := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) q, ← Real.rpow_mul (by norm_num)]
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
    rw [← Real.rpow_natCast (((3 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ))) q, ← Real.rpow_mul (by norm_num)]
    have hmul : ((p : ℝ) / (q : ℝ)) * (q : ℝ) = (p : ℝ) := by field_simp
    rw [hmul, Real.rpow_natCast]
  rw [← hrhs_pow] at hdiv_pow
  exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg (by norm_num) _) hq.ne').mp hdiv_pow

/-! ## 2. Seed-Invariant Dual LP Lower Bound & Soundness -/

theorem seed_dual_lp_lower_bound_of_all_bounded
    (k D N₂ N₃₂ maxA p q : ℕ) (lamTree muTree : BitTrie ℕ)
    (hk : 2 ≤ k) (hD : 1 ≤ D) (hmaxA : 1 ≤ maxA) (_hp : 0 < p) (hq : 0 < q)
    (hN2 : N₂ ^ q * 2 ^ p ≤ D ^ q)
    (hN32 : N₃₂ ^ q * 2 ^ p ≤ D ^ q * 3 ^ p)
    (hrow_all : ∀ r ∈ coprimeClasses k,
      dualA k lamTree muTree r ≤ maxA ∧
      D * dualA k lamTree muTree r + 1 ≤
        N₂ * dualA k lamTree muTree (mul2Mod k r) + N₃₂ * dualC k lamTree r)
    {S : ℕ → Prop} {x₀ X : ℕ} (hS : IsBoundedBackwardClosed X S)
    (hx0 : 1 ≤ x₀) (hx03 : x₀ % 3 ≠ 0) (hSx0 : S x₀) (hX : x₀ ≤ X) :
    ((1 : ℝ) / ((D : ℝ) * (maxA : ℝ) * (x₀ : ℝ) ^ ((p : ℝ) / (q : ℝ)))) *
        (X : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤
      (seedReachCountCoprime3 S X : ℝ) := by
  let α : ℝ := (p : ℝ) / (q : ℝ)
  have hX1 : 1 ≤ X := hx0.trans hX
  have hα_pos : 0 ≤ α := by dsimp [α]; positivity
  have hr2 := ratio_le_two_neg_rpow hD hq hN2
  have hr32 := ratio_le_three_halves_rpow hD hq hN32
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hrow_real : ∀ r ∈ coprimeClasses k,
      (dualA k lamTree muTree r : ℝ) + (1 : ℝ) / (D : ℝ) ≤
        (2 : ℝ) ^ (-α) * (dualA k lamTree muTree (mul2Mod k r) : ℝ) +
        ((3 : ℝ) / 2) ^ α * (dualC k lamTree r : ℝ) := by
    intro r hr
    have hR : (D : ℝ) * (dualA k lamTree muTree r : ℝ) + 1 ≤
        (N₂ : ℝ) * (dualA k lamTree muTree (mul2Mod k r) : ℝ) +
        (N₃₂ : ℝ) * (dualC k lamTree r : ℝ) := by exact_mod_cast (hrow_all r hr).2
    have hdiv : ((D : ℝ) * (dualA k lamTree muTree r : ℝ) + 1) / (D : ℝ) ≤
        ((N₂ : ℝ) * (dualA k lamTree muTree (mul2Mod k r) : ℝ) +
        (N₃₂ : ℝ) * (dualC k lamTree r : ℝ)) / (D : ℝ) :=
      div_le_div_of_nonneg_right hR hDR.le
    have hlhs_eq : ((D : ℝ) * (dualA k lamTree muTree r : ℝ) + 1) / (D : ℝ) =
        (dualA k lamTree muTree r : ℝ) + (1 : ℝ) / (D : ℝ) := by field_simp
    have hrhs_le : ((N₂ : ℝ) * (dualA k lamTree muTree (mul2Mod k r) : ℝ) +
        (N₃₂ : ℝ) * (dualC k lamTree r : ℝ)) / (D : ℝ) ≤
        (2 : ℝ) ^ (-α) * (dualA k lamTree muTree (mul2Mod k r) : ℝ) +
        ((3 : ℝ) / 2) ^ α * (dualC k lamTree r : ℝ) := by
      rw [add_div, mul_div_right_comm, mul_div_right_comm]
      exact add_le_add
        (mul_le_mul_of_nonneg_right hr2 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right hr32 (Nat.cast_nonneg _))
    exact (hlhs_eq ▸ hdiv).trans hrhs_le
  have hsum_rows : (∑ r ∈ coprimeClasses k,
        (dualA k lamTree muTree r : ℝ) * seedDirichletSum S k r X α) +
      ((1 : ℝ) / (D : ℝ)) * (∑ r ∈ coprimeClasses k, seedDirichletSum S k r X α) ≤
      (∑ r ∈ coprimeClasses k,
        (dualA k lamTree muTree (mul2Mod k r) : ℝ) * ((2 : ℝ) ^ (-α) * seedDirichletSum S k r X α)) +
      (∑ r ∈ coprimeClasses k,
        (dualC k lamTree r : ℝ) * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k r X α)) := by
    have h1 : ∀ r ∈ coprimeClasses k,
        (dualA k lamTree muTree r : ℝ) * seedDirichletSum S k r X α +
          ((1 : ℝ) / (D : ℝ)) * seedDirichletSum S k r X α ≤
        (dualA k lamTree muTree (mul2Mod k r) : ℝ) * ((2 : ℝ) ^ (-α) * seedDirichletSum S k r X α) +
          (dualC k lamTree r : ℝ) * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k r X α) := by
      intro r hr
      have hm := mul_le_mul_of_nonneg_right (hrow_real r hr) (seedDirichletSum_nonneg S k r X α)
      linarith
    have hs := Finset.sum_le_sum h1
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hs
  have hmul2_bij : Finset.image (mul2Mod k) (coprimeClasses k) = coprimeClasses k := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨r, hr, rfl⟩
      exact mul2Mod_mem_coprimeClasses (by omega) hr
    · rw [Finset.card_image_of_injOn (mul2Mod_injOn k)]
  have heven_total :
      (∑ r ∈ coprimeClasses k,
        (dualA k lamTree muTree (mul2Mod k r) : ℝ) * ((2 : ℝ) ^ (-α) * seedDirichletSum S k r X α)) ≤
      (∑ r ∈ coprimeClasses k,
        (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (seedReachSet S k r X).filter Even, (n : ℝ) ^ (-α))) +
      (maxA : ℝ) * (seedReachCountCoprime3 S X : ℝ) * (X : ℝ) ^ (-α) := by
    have hterm : ∀ r ∈ coprimeClasses k,
        (dualA k lamTree muTree (mul2Mod k r) : ℝ) * ((2 : ℝ) ^ (-α) * seedDirichletSum S k r X α) ≤
        (dualA k lamTree muTree (mul2Mod k r) : ℝ) *
          (∑ n ∈ (seedReachSet S k (mul2Mod k r) X).filter Even, (n : ℝ) ^ (-α)) +
        (maxA : ℝ) * (((seedReachSet S k r X).card : ℝ) * (X : ℝ) ^ (-α)) := by
      intro r hr
      have ha_le : (dualA k lamTree muTree (mul2Mod k r) : ℝ) ≤ (maxA : ℝ) := by
        exact_mod_cast (hrow_all (mul2Mod k r) (mul2Mod_mem_coprimeClasses (by omega) hr)).1
      have hsub := mul_le_mul_of_nonneg_left (seedDirichletSum_even_tail_bound_bounded hS k r hX1 hα_pos)
        (Nat.cast_nonneg (dualA k lamTree muTree (mul2Mod k r)))
      have htail_le : (dualA k lamTree muTree (mul2Mod k r) : ℝ) *
          (((seedReachSet S k r X).card : ℝ) * (X : ℝ) ^ (-α)) ≤
          (maxA : ℝ) * (((seedReachSet S k r X).card : ℝ) * (X : ℝ) ^ (-α)) :=
        mul_le_mul_of_nonneg_right ha_le
          (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg X) _))
      linarith
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib] at hsum1
    have hreidx : ∑ r ∈ coprimeClasses k,
          (dualA k lamTree muTree (mul2Mod k r) : ℝ) *
            (∑ n ∈ (seedReachSet S k (mul2Mod k r) X).filter Even, (n : ℝ) ^ (-α)) =
        ∑ r ∈ coprimeClasses k,
          (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (seedReachSet S k r X).filter Even, (n : ℝ) ^ (-α)) := by
      conv_rhs => rw [← hmul2_bij]
      exact (Finset.sum_image (f := fun r : ℕ =>
        (dualA k lamTree muTree r : ℝ) * ∑ n ∈ (seedReachSet S k r X).filter Even, (n : ℝ) ^ (-α))
        (fun a ha b hb hab => mul2Mod_injOn k ha hb hab)).symm
    have htail_sum : ∑ r ∈ coprimeClasses k,
          (maxA : ℝ) * (((seedReachSet S k r X).card : ℝ) * (X : ℝ) ^ (-α)) ≤
        (maxA : ℝ) * (seedReachCountCoprime3 S X : ℝ) * (X : ℝ) ^ (-α) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hcards : (∑ r ∈ coprimeClasses k, ((seedReachSet S k r X).card : ℝ)) ≤
          (seedReachCountCoprime3 S X : ℝ) := by
        exact_mod_cast sum_seedReachSet_card_le_coprime3 S k X (by omega)
      have hmul1 : (maxA : ℝ) * ((∑ r ∈ coprimeClasses k, ((seedReachSet S k r X).card : ℝ)) * (X : ℝ) ^ (-α)) ≤
          (maxA : ℝ) * ((seedReachCountCoprime3 S X : ℝ) * (X : ℝ) ^ (-α)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcards (Real.rpow_nonneg (Nat.cast_nonneg X) _))
          (Nat.cast_nonneg maxA)
      linarith
    exact hsum1.trans (by rw [hreidx]; exact add_le_add le_rfl htail_sum)
  have hodd_total :
      (∑ r ∈ coprimeClasses k,
        (dualC k lamTree r : ℝ) * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k r X α)) ≤
      ∑ r ∈ coprimeClasses k,
        (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α)) := by
    let oddTargets := (coprimeClasses k).filter (fun r => isOddChildClass r = true)
    have hsplit_zero : ∀ r ∈ coprimeClasses k, r ∉ oddTargets →
        (dualC k lamTree r : ℝ) * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k r X α) = 0 := by
      intro r hr hnot
      dsimp [oddTargets] at hnot
      rw [Finset.mem_filter] at hnot
      have hf : isOddChildClass r = false := Bool.eq_false_iff.mpr fun ht => hnot ⟨hr, ht⟩
      unfold dualC; simp [hf]
    have hsum_filt : ∑ r ∈ coprimeClasses k,
          (dualC k lamTree r : ℝ) * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k r X α) =
        ∑ r ∈ oddTargets,
          (dualC k lamTree r : ℝ) * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k r X α) := by
      symm; exact Finset.sum_subset (Finset.filter_subset _ _) hsplit_zero
    have himg_targets : (coprimeClasses (k - 1)).image (oddChildMod k) = oddTargets := by
      ext r; rw [Finset.mem_image]; dsimp [oddTargets]; rw [Finset.mem_filter]
      exact (oddChildClass_iff_exists_preimage (k := k) (r := r) hk).symm
    have hreidx_odd : ∑ r ∈ oddTargets,
          (dualC k lamTree r : ℝ) * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k r X α) =
        ∑ r₀ ∈ coprimeClasses (k - 1),
          (trieGet lamTree r₀ : ℝ) * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k (oddChildMod k r₀) X α) := by
      rw [← himg_targets, Finset.sum_image (fun a ha b hb hab => oddChildMod_injOn hk ha hb hab)]
      refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
      rw [dualC_of_oddChildMod hk hr₀ lamTree]
    have hfiber_sum : ∀ r₀ ∈ coprimeClasses (k - 1),
        (trieGet lamTree r₀ : ℝ) * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k (oddChildMod k r₀) X α) ≤
        ∑ r ∈ coprimeLifts k r₀,
          (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α)) := by
      intro r₀ hr₀
      have h1 := mul_le_mul_of_nonneg_left (seedDirichletSum_odd_bound_bounded hS hk hr₀ hα_pos)
        (Nat.cast_nonneg (trieGet lamTree r₀))
      have h2 : (trieGet lamTree r₀ : ℝ) *
            (∑ r ∈ coprimeLifts k r₀, ∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α)) ≤
          ∑ r ∈ coprimeLifts k r₀,
            (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        rw [lifts_mem_iff] at hr
        have hle_lam : trieGet lamTree r₀ ≤ dualA k lamTree muTree r := by
          unfold dualA; rw [hr.2]; omega
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast hle_lam) ?_
        exact Finset.sum_nonneg fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _
      exact h1.trans h2
    have hbi_all : (coprimeClasses (k - 1)).biUnion (coprimeLifts k) = coprimeClasses k := by
      ext r; rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨r₀, _, hr⟩; exact (Finset.mem_filter.mp hr).1
      · intro hr
        refine ⟨r % 3 ^ (k - 1), ?_, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
        rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr ⊢
        refine ⟨Nat.mod_lt r (Nat.pow_pos (by decide)), ?_⟩
        rw [mod_three_of_mod_three_pow r (k - 1) (by omega)]; exact hr.2
    have hpairwise : (coprimeClasses (k - 1) : Set ℕ).PairwiseDisjoint (coprimeLifts k) := by
      intro r₁ _ r₂ _ hne; refine Finset.disjoint_left.mpr ?_
      intro r hr₁ hr₂; rw [coprimeLifts, Finset.mem_filter] at hr₁ hr₂
      exact hne (hr₁.2.symm.trans hr₂.2)
    calc ∑ r ∈ coprimeClasses k,
          (dualC k lamTree r : ℝ) * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k r X α)
        = ∑ r₀ ∈ coprimeClasses (k - 1),
            (trieGet lamTree r₀ : ℝ) * (((3 : ℝ) / 2) ^ α * seedDirichletSum S k (oddChildMod k r₀) X α) :=
          hsum_filt.trans hreidx_odd
      _ ≤ ∑ r₀ ∈ coprimeClasses (k - 1), ∑ r ∈ coprimeLifts k r₀,
            (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α)) :=
          Finset.sum_le_sum hfiber_sum
      _ = ∑ r ∈ coprimeClasses k,
            (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α)) := by
          rw [← Finset.sum_biUnion hpairwise, hbi_all]
  have heven_odd_merge :
      (∑ r ∈ coprimeClasses k,
        (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (seedReachSet S k r X).filter Even, (n : ℝ) ^ (-α))) +
      (∑ r ∈ coprimeClasses k,
        (dualA k lamTree muTree r : ℝ) * (∑ n ∈ (seedReachSet S k r X).filter Odd, (n : ℝ) ^ (-α))) =
      ∑ r ∈ coprimeClasses k, (dualA k lamTree muTree r : ℝ) * seedDirichletSum S k r X α := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_add, ← seedDirichletSum_split_even_odd]
  have hcomb : ((1 : ℝ) / (D : ℝ)) * (∑ r ∈ coprimeClasses k, seedDirichletSum S k r X α) ≤
      (maxA : ℝ) * (seedReachCountCoprime3 S X : ℝ) * (X : ℝ) ^ (-α) := by
    have htotal := hsum_rows.trans (add_le_add heven_total hodd_total)
    linarith [heven_odd_merge]
  have hx0_mem : x₀ % 3 ^ k ∈ coprimeClasses k := by
    rw [coprimeClasses, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
    rw [mod_three_of_mod_three_pow x₀ k (by omega)]; exact hx03
  have hsum_ge_seed : (x₀ : ℝ) ^ (-α) ≤ ∑ r ∈ coprimeClasses k, seedDirichletSum S k r X α :=
    (seedDirichletSum_seed_ge hx0 hX hSx0 α).trans
      (Finset.single_le_sum (f := fun r => seedDirichletSum S k r X α)
        (fun r _ => seedDirichletSum_nonneg S k r X α) hx0_mem)
  have hlower_D : ((1 : ℝ) / (D : ℝ)) * (x₀ : ℝ) ^ (-α) ≤
      (maxA : ℝ) * (seedReachCountCoprime3 S X : ℝ) * (X : ℝ) ^ (-α) :=
    (mul_le_mul_of_nonneg_left hsum_ge_seed (by positivity)).trans hcomb
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hx0pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast hx0
  have hmaxApos : (0 : ℝ) < (maxA : ℝ) := by exact_mod_cast hmaxA
  have hX_inv : (X : ℝ) ^ (-α) * (X : ℝ) ^ α = 1 := by
    rw [← Real.rpow_add hXpos, neg_add_cancel, Real.rpow_zero]
  have hx0_inv : (x₀ : ℝ) ^ (-α) * (x₀ : ℝ) ^ α = 1 := by
    rw [← Real.rpow_add hx0pos, neg_add_cancel, Real.rpow_zero]
  have hmul_pos := mul_le_mul_of_nonneg_right hlower_D (Real.rpow_nonneg hXpos.le α)
  have hrhs_eq : (maxA : ℝ) * (seedReachCountCoprime3 S X : ℝ) * (X : ℝ) ^ (-α) * (X : ℝ) ^ α =
      (maxA : ℝ) * (seedReachCountCoprime3 S X : ℝ) := by
    calc (maxA : ℝ) * (seedReachCountCoprime3 S X : ℝ) * (X : ℝ) ^ (-α) * (X : ℝ) ^ α
        = (maxA : ℝ) * (seedReachCountCoprime3 S X : ℝ) * ((X : ℝ) ^ (-α) * (X : ℝ) ^ α) := by ring
      _ = (maxA : ℝ) * (seedReachCountCoprime3 S X : ℝ) := by rw [hX_inv, mul_one]
  rw [hrhs_eq] at hmul_pos
  have hlhs_eq : ((1 : ℝ) / ((D : ℝ) * (maxA : ℝ) * (x₀ : ℝ) ^ α)) * (X : ℝ) ^ α =
      (((1 : ℝ) / (D : ℝ)) * (x₀ : ℝ) ^ (-α) * (X : ℝ) ^ α) / (maxA : ℝ) := by
    rw [Real.rpow_neg hx0pos.le]
    field_simp [hDR.ne', hmaxApos.ne', (Real.rpow_pos_of_pos hx0pos α).ne']
  rw [hlhs_eq]
  exact (div_le_iff₀ hmaxApos).mpr (by linarith)

theorem seed_dual_lp_lower_bound_of_all
    (k D N₂ N₃₂ maxA p q : ℕ) (lamTree muTree : BitTrie ℕ)
    (hk : 2 ≤ k) (hD : 1 ≤ D) (hmaxA : 1 ≤ maxA) (hp : 0 < p) (hq : 0 < q)
    (hN2 : N₂ ^ q * 2 ^ p ≤ D ^ q)
    (hN32 : N₃₂ ^ q * 2 ^ p ≤ D ^ q * 3 ^ p)
    (hrow_all : ∀ r ∈ coprimeClasses k,
      dualA k lamTree muTree r ≤ maxA ∧
      D * dualA k lamTree muTree r + 1 ≤
        N₂ * dualA k lamTree muTree (mul2Mod k r) + N₃₂ * dualC k lamTree r)
    {S : ℕ → Prop} (hS : IsBackwardCollatzClosed S)
    {x₀ X : ℕ} (hx0 : 1 ≤ x₀) (hx03 : x₀ % 3 ≠ 0) (hSx0 : S x₀) (hX : x₀ ≤ X) :
    ((1 : ℝ) / ((D : ℝ) * (maxA : ℝ) * (x₀ : ℝ) ^ ((p : ℝ) / (q : ℝ)))) *
        (X : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤
      (seedReachCount S X : ℝ) :=
  (seed_dual_lp_lower_bound_of_all_bounded k D N₂ N₃₂ maxA p q lamTree muTree
    hk hD hmaxA hp hq hN2 hN32 hrow_all (hS.toBounded X) hx0 hx03 hSx0 hX).trans
      (by exact_mod_cast seedReachCountCoprime3_le_seedReachCount S X)

theorem seed_dual_lp_lower_bound
    (k d D N₂ N₃₂ maxA p q : ℕ) (lamTree muTree : BitTrie ℕ)
    (hk : 2 ≤ k) (hD : 1 ≤ D) (hmaxA : 1 ≤ maxA) (hp : 0 < p) (hq : 0 < q)
    (hd : 3 ^ k ≤ 2 ^ d)
    (hN2 : N₂ ^ q * 2 ^ p ≤ D ^ q)
    (hN32 : N₃₂ ^ q * 2 ^ p ≤ D ^ q * 3 ^ p)
    (hcert : checkBinPow (lpRowCheck k D N₂ N₃₂ maxA lamTree muTree) d 0 = true)
    {S : ℕ → Prop} (hS : IsBackwardCollatzClosed S)
    {x₀ X : ℕ} (hx0 : 1 ≤ x₀) (hx03 : x₀ % 3 ≠ 0) (hSx0 : S x₀) (hX : x₀ ≤ X) :
    ((1 : ℝ) / ((D : ℝ) * (maxA : ℝ) * (x₀ : ℝ) ^ ((p : ℝ) / (q : ℝ)))) *
        (X : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤
      (seedReachCount S X : ℝ) := by
  have hrow_all : ∀ r ∈ coprimeClasses k,
      dualA k lamTree muTree r ≤ maxA ∧
      D * dualA k lamTree muTree r + 1 ≤
        N₂ * dualA k lamTree muTree (mul2Mod k r) + N₃₂ * dualC k lamTree r := by
    intro r hr
    rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr
    have hcheck := checkBinPow_sound hcert r (Nat.zero_le r) (lt_of_lt_of_le hr.1 (by simpa using hd))
    unfold lpRowCheck at hcheck
    have hcond : (r < 3 ^ k && decide (r % 3 ≠ 0)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hr
    simp only [hcond, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    exact hcheck
  exact seed_dual_lp_lower_bound_of_all k D N₂ N₃₂ maxA p q lamTree muTree
    hk hD hmaxA hp hq hN2 hN32 hrow_all hS hx0 hx03 hSx0 hX

theorem seed_dual_lp_lower_bound_sharded_bounded
    (k powK powPred blockBits numShards D N₂ N₃₂ maxA p q : ℕ)
    (lamTree muTree : BitTrie ℕ)
    (hk : 2 ≤ k) (hD : 1 ≤ D) (hmaxA : 1 ≤ maxA) (hp : 0 < p) (hq : 0 < q)
    (hpowK : powK = 3 ^ k) (hpowPred : powPred = 3 ^ (k - 1))
    (_hnum : 0 < numShards) (hcov : powK ≤ numShards * 2 ^ blockBits)
    (hN2 : N₂ ^ q * 2 ^ p ≤ D ^ q)
    (hN32 : N₃₂ ^ q * 2 ^ p ≤ D ^ q * 3 ^ p)
    (hshards : ∀ i : Fin numShards,
      checkBinPowCap (lpRowCheckFast powK powPred D N₂ N₃₂ maxA lamTree muTree)
        powK blockBits (i.1 * 2 ^ blockBits) = true)
    {S : ℕ → Prop} {x₀ X : ℕ} (hS : IsBoundedBackwardClosed X S)
    (hx0 : 1 ≤ x₀) (hx03 : x₀ % 3 ≠ 0) (hSx0 : S x₀) (hX : x₀ ≤ X) :
    ((1 : ℝ) / ((D : ℝ) * (maxA : ℝ) * (x₀ : ℝ) ^ ((p : ℝ) / (q : ℝ)))) *
        (X : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤
      (seedReachCountCoprime3 S X : ℝ) := by
  have hrow_all : ∀ r ∈ coprimeClasses k,
      dualA k lamTree muTree r ≤ maxA ∧
      D * dualA k lamTree muTree r + 1 ≤
        N₂ * dualA k lamTree muTree (mul2Mod k r) + N₃₂ * dualC k lamTree r := by
    intro r hr
    rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr
    have hlt_powK : r < powK := hpowK ▸ hr.1
    have h2pos : 0 < 2 ^ blockBits := Nat.pow_pos (by decide)
    let idx := r / 2 ^ blockBits
    have hidx_lt : idx < numShards := by
      have hmul : idx * 2 ^ blockBits ≤ r := by
        simpa [idx, mul_comm] using Nat.div_mul_le_self r (2 ^ blockBits)
      by_contra hge
      have hle : numShards ≤ idx := Nat.le_of_not_lt hge
      have := Nat.mul_le_mul_right (2 ^ blockBits) hle
      omega
    have hr_lo : idx * 2 ^ blockBits ≤ r := by
      simpa [idx, mul_comm] using Nat.div_mul_le_self r (2 ^ blockBits)
    have hr_hi : r < idx * 2 ^ blockBits + 2 ^ blockBits := by
      have hdm := Nat.div_add_mod r (2 ^ blockBits)
      have hm := Nat.mod_lt r h2pos
      dsimp [idx]; linarith
    have hfast := checkBinPowCap_sound (hshards ⟨idx, hidx_lt⟩) r hr_lo hr_hi hlt_powK
    rw [hpowK, hpowPred, lpRowCheckFast_eq] at hfast
    unfold lpRowCheck at hfast
    have hcond : (r < 3 ^ k && decide (r % 3 ≠ 0)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hr
    simp only [hcond, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hfast
    exact hfast
  exact seed_dual_lp_lower_bound_of_all_bounded k D N₂ N₃₂ maxA p q lamTree muTree
    hk hD hmaxA hp hq hN2 hN32 hrow_all hS hx0 hx03 hSx0 hX

theorem seed_dual_lp_lower_bound_sharded
    (k powK powPred blockBits numShards D N₂ N₃₂ maxA p q : ℕ)
    (lamTree muTree : BitTrie ℕ)
    (hk : 2 ≤ k) (hD : 1 ≤ D) (hmaxA : 1 ≤ maxA) (hp : 0 < p) (hq : 0 < q)
    (hpowK : powK = 3 ^ k) (hpowPred : powPred = 3 ^ (k - 1))
    (hnum : 0 < numShards) (hcov : powK ≤ numShards * 2 ^ blockBits)
    (hN2 : N₂ ^ q * 2 ^ p ≤ D ^ q)
    (hN32 : N₃₂ ^ q * 2 ^ p ≤ D ^ q * 3 ^ p)
    (hshards : ∀ i : Fin numShards,
      checkBinPowCap (lpRowCheckFast powK powPred D N₂ N₃₂ maxA lamTree muTree)
        powK blockBits (i.1 * 2 ^ blockBits) = true)
    {S : ℕ → Prop} (hS : IsBackwardCollatzClosed S)
    {x₀ X : ℕ} (hx0 : 1 ≤ x₀) (hx03 : x₀ % 3 ≠ 0) (hSx0 : S x₀) (hX : x₀ ≤ X) :
    ((1 : ℝ) / ((D : ℝ) * (maxA : ℝ) * (x₀ : ℝ) ^ ((p : ℝ) / (q : ℝ)))) *
        (X : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤
      (seedReachCount S X : ℝ) :=
  (seed_dual_lp_lower_bound_sharded_bounded k powK powPred blockBits numShards D N₂ N₃₂ maxA p q
    lamTree muTree hk hD hmaxA hp hq hpowK hpowPred hnum hcov hN2 hN32 hshards
    (hS.toBounded X) hx0 hx03 hSx0 hX).trans
      (by exact_mod_cast seedReachCountCoprime3_le_seedReachCount S X)

/-! ## 3. Conditional `o(X^α)` Extinction Corollaries & `5x + 1` Mellin-PF Contrast -/

/-- Any seed-invariant `X^α` backward-tree lower bound kills every unbounded orbit as soon as
`#{1 ≤ n ≤ X : UnboundedOrbit n} = o(X^α)`. -/
theorem no_unbounded_orbit_of_o_pow {α : ℝ} (cfn : ℕ → ℝ)
    (hcfn_pos : ∀ x₀ : ℕ, 1 ≤ x₀ → 0 < cfn x₀)
    (hseed_lb : ∀ x₀ X : ℕ, 1 ≤ x₀ → x₀ % 3 ≠ 0 → UnboundedOrbit x₀ → x₀ ≤ X →
      cfn x₀ * (X : ℝ) ^ α ≤ (seedReachCount (ReachesSeed x₀) X : ℝ))
    (ho : ∀ c : ℝ, 0 < c → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (seedReachCount UnboundedOrbit X : ℝ) < c * (X : ℝ) ^ α) :
    ∀ x : ℕ, 1 ≤ x → ¬ UnboundedOrbit x := by
  classical
  intro x hx hunb
  rcases unbounded_orbit_exists_coprime3_seed hx hunb with ⟨x₁, hx1, hx13, hunb1, hsub1⟩
  rcases ho (cfn x₁) (hcfn_pos x₁ hx1) with ⟨X₀, hX0⟩
  let X := max x₁ X₀
  have hlb := hseed_lb x₁ X hx1 hx13 hunb1 (le_max_left x₁ X₀)
  have hsub_fin : (Finset.Icc 1 X).filter (ReachesSeed x₁) ⊆ (Finset.Icc 1 X).filter UnboundedOrbit := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hsub1 n hn.2⟩
  have hcard : (seedReachCount (ReachesSeed x₁) X : ℝ) ≤ (seedReachCount UnboundedOrbit X : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_fin
  have hub := hX0 X (le_max_right x₁ X₀)
  linarith

/-- Any seed-invariant `X^α` backward-tree lower bound eliminates nontrivial cycles whenever
the non-reaching-`1` set has cardinality `o(X^α)`. -/
theorem no_nontrivial_cycle_of_o_pow {α : ℝ} (cfn : ℕ → ℝ)
    (hcfn_pos : ∀ x₀ : ℕ, 1 ≤ x₀ → 0 < cfn x₀)
    (hseed_lb : ∀ (S : ℕ → Prop) (x₀ X : ℕ), IsBackwardCollatzClosed S →
      1 ≤ x₀ → x₀ % 3 ≠ 0 → S x₀ → x₀ ≤ X →
      cfn x₀ * (X : ℝ) ^ α ≤ (seedReachCount S X : ℝ))
    (ho : ∀ c : ℝ, 0 < c → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (seedReachCount (fun n => ∀ t : ℕ, iterShortcut t n ≠ 1) X : ℝ) < c * (X : ℝ) ^ α) :
    ∀ x S : ℕ, 1 ≤ x → 1 ≤ S → iterShortcut S x = x → ∃ t : ℕ, iterShortcut t x = 1 := by
  classical
  intro x S hx hS hcyc
  by_contra hno1
  push Not at hno1
  rcases nontrivial_cycle_exists_coprime3_seed hx hS hcyc hno1 with ⟨x₁, hx1, hx13, _, _, hsub1⟩
  rcases ho (cfn x₁) (hcfn_pos x₁ hx1) with ⟨X₀, hX0⟩
  let X := max x₁ X₀
  have hlb := hseed_lb (ReachesSeed x₁) x₁ X (reachesSeed_isBackwardClosed x₁)
    hx1 hx13 (reachesSeed_self x₁) (le_max_left x₁ X₀)
  have hsub_fin : (Finset.Icc 1 X).filter (ReachesSeed x₁) ⊆
      (Finset.Icc 1 X).filter (fun n => ∀ t : ℕ, iterShortcut t n ≠ 1) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hsub1 n hn.2⟩
  have hcard : (seedReachCount (ReachesSeed x₁) X : ℝ) ≤
      (seedReachCount (fun n => ∀ t : ℕ, iterShortcut t n ≠ 1) X : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_fin
  have hub := hX0 X (le_max_right x₁ X₀)
  linarith

private lemma two_neg_rpow_lt_ratio {N D p q : ℕ} (hN : 0 < N) (hD : 0 < D) (hq : 0 < q)
    (hpow : D ^ q < N ^ q * 2 ^ p) :
    (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) < (N : ℝ) / (D : ℝ) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpowR : (D : ℝ) ^ q < (N : ℝ) ^ q * (2 : ℝ) ^ p := by exact_mod_cast hpow
  have hlhs_pow : ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q = (1 : ℝ) / (2 : ℝ) ^ p := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) q, ← Real.rpow_mul (by norm_num)]
    have hmul : -((p : ℝ) / (q : ℝ)) * (q : ℝ) = -(p : ℝ) := by field_simp
    rw [hmul, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hlt : ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q < ((N : ℝ) / (D : ℝ)) ^ q := by
    rw [hlhs_pow, div_pow, div_lt_div_iff₀ (by positivity) (pow_pos hDR q), one_mul]
    exact hpowR
  exact (pow_lt_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (div_pos hNR hDR).le hq.ne').mp hlt

private lemma div_rpow_lt_ratio {a b N D p q : ℕ} (hb : 0 < b) (hN : 0 < N) (hD : 0 < D) (hq : 0 < q)
    (hpow : a ^ p * D ^ q < b ^ p * N ^ q) :
    ((a : ℝ) / (b : ℝ)) ^ ((p : ℝ) / (q : ℝ)) < (N : ℝ) / (D : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpowR : (a : ℝ) ^ p * (D : ℝ) ^ q < (b : ℝ) ^ p * (N : ℝ) ^ q := by exact_mod_cast hpow
  have hlhs_pow : (((a : ℝ) / (b : ℝ)) ^ ((p : ℝ) / (q : ℝ))) ^ q = ((a : ℝ) / (b : ℝ)) ^ p := by
    rw [← Real.rpow_natCast (((a : ℝ) / (b : ℝ)) ^ ((p : ℝ) / (q : ℝ))) q,
      ← Real.rpow_mul (by positivity)]
    have hmul : ((p : ℝ) / (q : ℝ)) * (q : ℝ) = (p : ℝ) := by field_simp
    rw [hmul, Real.rpow_natCast]
  have hlt : (((a : ℝ) / (b : ℝ)) ^ ((p : ℝ) / (q : ℝ))) ^ q < ((N : ℝ) / (D : ℝ)) ^ q := by
    rw [hlhs_pow, div_pow, div_pow, div_lt_div_iff₀ (pow_pos hbR p) (pow_pos hDR q)]
    linarith
  exact (pow_lt_pow_iff_left₀ (Real.rpow_nonneg (by positivity) _) (div_pos hNR hDR).le hq.ne').mp hlt

/-- **Foil `F_div5` (`5x + 1`) Mellin-Perron-Frobenius Obstruction (`< 1` at `α = 73/100`):**
the exact transfer-operator spectral curve `2^(-α) + (1/5) (5/2)^α` evaluates strictly below `1`
at the `k = 5` `3x + 1` certificate exponent `73/100` (and hence well below `81/100`), explaining
why the `5x + 1` backward tree grows only at `X^0.6509` and fails Krasikov-Lagarias dual closure. -/
theorem foil_f_div5_mellin_pf_strictly_below_one :
    (2 : ℝ) ^ (-(73 : ℝ) / 100) + (1 / 5 : ℝ) * ((5 : ℝ) / 2) ^ ((73 : ℝ) / 100) < 1 := by
  have h1_base : (2 : ℝ) ^ (-(((27 : ℕ) : ℝ) / ((37 : ℕ) : ℝ))) < (121 : ℝ) / (200 : ℝ) :=
    two_neg_rpow_lt_ratio (by decide) (by decide) (by decide) (by norm_num)
  have h1_exp : (-(73 : ℝ) / 100) ≤ -(((27 : ℕ) : ℝ) / ((37 : ℕ) : ℝ)) := by norm_num
  have h1_le : (2 : ℝ) ^ (-(73 : ℝ) / 100) ≤ (2 : ℝ) ^ (-(((27 : ℕ) : ℝ) / ((37 : ℕ) : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h1_exp
  have h2_base : ((5 : ℝ) / (2 : ℝ)) ^ (((19 : ℕ) : ℝ) / ((26 : ℕ) : ℝ)) < (49 : ℝ) / (25 : ℝ) :=
    div_rpow_lt_ratio (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have h2_exp : ((73 : ℝ) / 100) ≤ ((19 : ℕ) : ℝ) / ((26 : ℕ) : ℝ) := by norm_num
  have h2_le : ((5 : ℝ) / 2) ^ ((73 : ℝ) / 100) ≤
      ((5 : ℝ) / (2 : ℝ)) ^ (((19 : ℕ) : ℝ) / ((26 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h2_exp
  linarith

end ClassicalBackward

end CollatzAnalytic.SeedInvariantBackwardTree

-- APAF Bioinformatics | SeedInvariantBackwardTreeCore.lean | Approved | 2026-12-10
