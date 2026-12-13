/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.OneSidedCramerEscapeAndDualClockBase
import CollatzAnalytic.DualClockAlmostLinearBridge1Core

/-!
# Deterministic `{2, 3}`-Free Exhaustion & Standalone `natRadical` Base (`Track 43A` Part 1)

Modular foundation for Track 43A (`48x` sharper Bridge 1 contraction and classical `abc` reduction):

1. **Standalone Radical API (`natRadical`):**
   `natRadical (n : ℕ) := ∏ p ∈ n.primeFactors, p`, with `natRadical_pos`, `natRadical_dvd_self`,
   `natRadical_le_self`, `natRadical_dvd_le`, `natRadical_mul_le`, and `natRadical_pow_le`.
2. **Deterministic `3B`-Exhaustion (`deterministic_three_free_block_exit`):**
   Along any all-stubborn `B`-step path, `(3 : ℤ)^ΔA * s_B = s₀` forces `|threeFreePart s₀| ≤ |s_B|`.
   Consequently, the single-point `{2, 3}`-free floor
   `2^(L - 3r) < 160 * 2^(3B) * |threeFreePart s₀|` leaves **zero** surviving all-stubborn paths
   (`1 ≤ greedyNSCount`), cutting block loss from Campaign 42's `1 / 4860000` directly down to
   `1 / 101250` (`48x` stronger contraction) and multi-block decay `(1 - 1 / 101250)^k`.
-/

namespace CollatzAnalytic.DeterministicThreeFreeExhaustionBase

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.ValuationShellCore CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore CollatzAnalytic.EffectiveCorridorBridge1ClosureCore
open CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore
open CollatzAnalytic.CorridorEnvelopeDecayAndPureDiophantineCore
open CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore
open CollatzAnalytic.LadderLockPathAndZ3DualityBase
open CollatzAnalytic.LadderLockSupermartingaleAndZ3DualityCore
open CollatzAnalytic.PathConstrainedNonZeroQBase
open CollatzAnalytic.PathConstrainedNonZeroQBridge1Core
open CollatzAnalytic.CramerBinomialFourthMomentEscapeBase
open CollatzAnalytic.DiffusiveGamblersRuinBridge1Core
open CollatzAnalytic.OneSidedCramerEscapeAndDualClockBase

/-! ## 1. Standalone Natural-Number Radical (`natRadical`) API -/

/-- Product of distinct prime factors of `n` (`rad(n)` in standard Diophantine notation). -/
def natRadical (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

lemma natRadical_pos (n : ℕ) : 1 ≤ natRadical n := by
  unfold natRadical
  exact Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

lemma natRadical_dvd_self (n : ℕ) : natRadical n ∣ n := by
  unfold natRadical
  exact Nat.prod_primeFactors_dvd n

lemma natRadical_le_self {n : ℕ} (hn : n ≠ 0) : natRadical n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (natRadical_dvd_self n)

lemma natRadical_dvd_le {a b : ℕ} (hb : b ≠ 0) (hdvd : a ∣ b) : natRadical a ≤ natRadical b := by
  unfold natRadical
  exact Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono hdvd hb)
    fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le

lemma natRadical_mul_le (a b : ℕ) : natRadical (a * b) ≤ natRadical a * natRadical b := by
  by_cases ha : a = 0
  · subst ha
    have hb1 : 1 ≤ natRadical b := natRadical_pos b
    simpa [natRadical] using hb1
  by_cases hb : b = 0
  · subst hb
    have ha1 : 1 ≤ natRadical a := natRadical_pos a
    simpa [natRadical] using ha1
  unfold natRadical
  rw [Nat.primeFactors_mul ha hb]
  have hui := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := id)
  have hinter : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
    Finset.one_le_prod fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_lt.le
  calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, p
      ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) * ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
          Nat.le_mul_of_pos_right _ hinter
    _ = (∏ p ∈ a.primeFactors, p) * ∏ p ∈ b.primeFactors, p := hui

lemma natRadical_pow_le {p : ℕ} (hp : Nat.Prime p) (k : ℕ) : natRadical (p ^ k) ≤ p := by
  cases k with
  | zero => simp [natRadical, hp.one_lt.le]
  | succ k' =>
      unfold natRadical
      rw [Nat.primeFactors_pow p (Nat.succ_ne_zero k'), hp.primeFactors]
      simp

/-! ## 2. Deterministic `3B`-Exhaustion & `1 - 1 / 101250` Contraction -/

/-- **Deterministic `{2, 3}`-Free `B`-Step Exit (`Track 43A`):**
Along any all-stubborn `B`-step trajectory, `(3 : ℤ)^ΔA * s_B = s₀` and `ΔA ≤ v₃(|s₀|)`
force `|threeFreePart s₀| ≤ |s_B|`. Whenever `2^(L - 3r) < 160 * 2^(3B) * |threeFreePart s₀|`,
every path `ω : Fin (B + 3) → Fin 4` hits at least one non-stubborn greedy exit (`1 ≤ greedyNSCount`). -/
theorem deterministic_three_free_block_exit {L B r a : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2)) (hRB : r + B + 3 ≤ L / 6)
    (hfloor : IsStubbornState L ξ r a →
      (2 : ℤ) ^ (L - 3 * r) <
        160 * (2 : ℤ) ^ (3 * B) * |threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a))|)
    (ω : Fin (B + 3) → Fin 4) :
    1 ≤ greedyNSCount L ξ (B + 3) r a ω := by
  by_contra hlt1
  have hg0 : greedyNSCount L ξ (B + 3) r a ω = 0 := by omega
  let ω' : Fin B → Fin 4 := fun i => ω ⟨i.1, Nat.lt_add_right 3 i.isLt⟩
  have hall : ∀ t : ℕ, t ≤ B → IsStubbornState L ξ (r + t) (pathA a ω' t) := fun t ht => by
    rw [pathA_take_eq B t a ω ht]
    exact greedyNSCount_eq_zero_implies_all_stubborn L ξ B r a ω hg0 t ht
  have hst : IsStubbornState L ξ r a := by
    have h0 := hall 0 (Nat.zero_le B)
    have hpa0 : pathA a ω' 0 = a := by cases B <;> rfl
    rwa [Nat.add_zero, hpa0] at h0
  have hprodB := stubborn_b_step_ladder_product ξ hξ hdist (by omega : r + B ≤ L / 6) ω' hall
  have hv_cap := (stubborn_b_step_one_sided_lower_strip_and_v3_cap (T := 0) ξ hξ hdist
    (by omega : r + B ≤ L / 6) ω' hall).1
  let A_sum := ∑ i : Fin B, (ω' i).1
  let s₀ := srem (L - 3 * r) (proj3Residue L ξ r a)
  let sB := srem (L - 3 * (r + B)) (proj3Residue L ξ (r + B) (pathA a ω' B))
  change (3 : ℤ) ^ A_sum * sB = s₀ at hprodB
  have hs0_ne : s₀ ≠ 0 := srem_proj3Residue_ne_zero_of_circDist_lt (by omega) ξ hξ
    (lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) (by omega : L / 2 ≤ L - 3 * r)))
  have htf := threeFreePart_spec hs0_ne
  let v := padicValNat 3 s₀.natAbs
  have hv_sub : A_sum ≤ v := hv_cap
  have hsB_eq : sB = (3 : ℤ) ^ (v - A_sum) * threeFreePart s₀ := by
    have h3_ne : (3 : ℤ) ^ A_sum ≠ 0 := by positivity
    have hsplit : (3 : ℤ) ^ v * threeFreePart s₀ = (3 : ℤ) ^ A_sum * ((3 : ℤ) ^ (v - A_sum) * threeFreePart s₀) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hv_sub]
    have hmul : (3 : ℤ) ^ A_sum * sB = (3 : ℤ) ^ A_sum * ((3 : ℤ) ^ (v - A_sum) * threeFreePart s₀) :=
      hprodB.trans (htf.1.symm.trans hsplit)
    exact mul_left_cancel₀ h3_ne hmul
  have hm_le_sB : |threeFreePart s₀| ≤ |sB| := by
    have h1_le_3 : (1 : ℤ) ≤ (3 : ℤ) ^ (v - A_sum) :=
      by exact_mod_cast Nat.one_le_pow (v - A_sum) 3 (by decide)
    calc |threeFreePart s₀| = 1 * |threeFreePart s₀| := (one_mul _).symm
      _ ≤ (3 : ℤ) ^ (v - A_sum) * |threeFreePart s₀| := mul_le_mul_of_nonneg_right h1_le_3 (abs_nonneg _)
      _ = |sB| := by rw [hsB_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (v - A_sum))]
  have hsB_box : 160 * |sB| ≤ (2 : ℤ) ^ (L - 3 * (r + B)) := (hall B le_rfl).2.1
  have h2pow_split : (2 : ℤ) ^ (L - 3 * r) = (2 : ℤ) ^ (3 * B) * (2 : ℤ) ^ (L - 3 * (r + B)) := by
    rw [← pow_add, show 3 * B + (L - 3 * (r + B)) = L - 3 * r by omega]
  have h_le : 160 * (2 : ℤ) ^ (3 * B) * |threeFreePart s₀| ≤ (2 : ℤ) ^ (L - 3 * r) := calc
    160 * (2 : ℤ) ^ (3 * B) * |threeFreePart s₀|
        ≤ 160 * (2 : ℤ) ^ (3 * B) * |sB| := mul_le_mul_of_nonneg_left hm_le_sB (by positivity)
    _ = (2 : ℤ) ^ (3 * B) * (160 * |sB|) := by ring
    _ ≤ (2 : ℤ) ^ (3 * B) * (2 : ℤ) ^ (L - 3 * (r + B)) := mul_le_mul_of_nonneg_left hsB_box (by positivity)
    _ = (2 : ℤ) ^ (L - 3 * r) := h2pow_split.symm
  exact absurd (hfloor hst) (not_lt.mpr h_le)

/-- **Deterministic Single-Point Block Contraction (`1 - 1 / 101250`, `Track 43A`):** -/
theorem deterministic_three_free_block_contraction {L B r a : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2)) (hRB : r + B + 3 ≤ L / 6) (ha : a ≤ 3 * r)
    (hfloor : IsStubbornState L ξ r a →
      (2 : ℤ) ^ (L - 3 * r) <
        160 * (2 : ℤ) ^ (3 * B) * |threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a))|) :
    tailPathSum L ξ (B + 3) r a (fun _ => 1) ≤ 1 - 1 / 101250 := by
  have hc₀_pos : (0 : ℝ) < (1 - 1 / 101250 : ℝ) := by norm_num
  have hpt : ∀ ω : Fin (B + 3) → Fin 4,
      (1 : ℝ) ≤ (1 - 1 / 101250 : ℝ) * (1 - 1 / 101250 : ℝ) ^ (-(greedyNSCount L ξ (B + 3) r a ω : ℤ)) := fun ω => by
    have hg1 := deterministic_three_free_block_exit ξ hξ hdist hRB hfloor ω
    have hpow : (1 - 1 / 101250 : ℝ) ^ greedyNSCount L ξ (B + 3) r a ω ≤ (1 - 1 / 101250 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one hc₀_pos.le (by norm_num) hg1
    rw [pow_one] at hpow
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, one_le_div (pow_pos hc₀_pos _)]
    exact hpow
  have h1 := tailPathSum_le_of_le L ξ (B + 3) r a _ _ hpt
  rw [tailPathSum_const_mul] at h1
  have hsm := greedy_three_spaced_supermartingale_le_one L ξ (B + 3) r a (by omega) ha
  have hsm_mul : (1 - 1 / 101250 : ℝ) * tailPathSum L ξ (B + 3) r a
      (fun ω => (1 - 1 / 101250 : ℝ) ^ (-(greedyNSCount L ξ (B + 3) r a ω : ℤ))) ≤ (1 - 1 / 101250 : ℝ) :=
    (mul_le_mul_of_nonneg_left hsm hc₀_pos.le).trans_eq (mul_one _)
  exact h1.trans hsm_mul

/-- **Multi-Block Deterministic `{2, 3}`-Free Exponential Decay (`Track 43A`):** -/
theorem deterministic_three_free_multi_block_pow {L B : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2))
    (hfloor : ∀ r' a' : ℕ, L / 12 ≤ r' → r' < L / 6 → a' ≤ 3 * r' →
      Nat.log 3 (circDist L ξ) < a' → IsStubbornState L ξ r' a' →
      (2 : ℤ) ^ (L - 3 * r') <
        160 * (2 : ℤ) ^ (3 * B) * |threeFreePart (srem (L - 3 * r') (proj3Residue L ξ r' a'))|) :
    ∀ (k r a : ℕ), L / 12 ≤ r → r + k * (B + 3) ≤ L / 6 → a ≤ 3 * r →
      Nat.log 3 (circDist L ξ) < a →
      tailPathSum L ξ (k * (B + 3)) r a (fun _ => 1) ≤ (1 - 1 / 101250 : ℝ) ^ k
  | 0, r, a, _, _, _, _ => by rw [Nat.zero_mul]; simp [tailPathSum]
  | k + 1, r, a, hr_lo, hr_hi, ha, hlog_lt => by
      let blk := B + 3
      rw [show (k + 1) * blk = blk + k * blk by ring, tailPathSum_split]
      have hmul_expand : (k + 1) * blk = blk + k * blk := by ring
      have hrec : ∀ ω₁ : Fin blk → Fin 4,
          tailPathSum L ξ (k * blk) (r + blk) (pathA a ω₁ blk) (fun _ => 1) ≤
            (1 - 1 / 101250 : ℝ) ^ k := fun ω₁ => by
        have hpa_ge : a ≤ pathA a ω₁ blk := by
          have := pathA_mono a ω₁ (Nat.zero_le blk) le_rfl
          have h0 : pathA a ω₁ 0 = a := by dsimp [blk]; rfl
          linarith only [this, h0]
        have hpa_le : pathA a ω₁ blk ≤ 3 * (r + blk) := by
          have := pathA_le_add_three_mul a ω₁ blk le_rfl; omega
        have hr_next : (r + blk) + k * blk ≤ L / 6 := by
          dsimp [blk] at hr_hi ⊢; linarith only [hr_hi, hmul_expand]
        exact deterministic_three_free_multi_block_pow ξ hξ hdist hfloor k (r + blk) (pathA a ω₁ blk)
          (by omega) hr_next hpa_le (lt_of_lt_of_le hlog_lt hpa_ge)
      have h1 := tailPathSum_le_of_le L ξ blk r a _ _ hrec
      rw [show (fun _ : Fin blk → Fin 4 => (1 - 1 / 101250 : ℝ) ^ k) =
          (fun _ => (1 - 1 / 101250 : ℝ) ^ k * 1) from funext fun _ => by simp,
        tailPathSum_const_mul] at h1
      have hrb_le : r + B + 3 ≤ L / 6 := by
        have h1blk : blk ≤ (k + 1) * blk := Nat.le_mul_of_pos_left blk (Nat.succ_pos k)
        dsimp [blk] at hr_hi h1blk ⊢; omega
      have hblk := deterministic_three_free_block_contraction ξ hξ hdist hrb_le ha
        (hfloor r a hr_lo (by omega) ha hlog_lt)
      have hpow_nn : 0 ≤ (1 - 1 / 101250 : ℝ) ^ k := by positivity
      calc tailPathSum L ξ blk r a (fun ω₁ =>
              tailPathSum L ξ (k * blk) (r + blk) (pathA a ω₁ blk) (fun _ => 1))
          ≤ (1 - 1 / 101250 : ℝ) ^ k * tailPathSum L ξ blk r a (fun _ => 1) := h1
        _ ≤ (1 - 1 / 101250 : ℝ) ^ k * (1 - 1 / 101250 : ℝ) :=
            mul_le_mul_of_nonneg_left hblk hpow_nn
        _ = (1 - 1 / 101250 : ℝ) ^ (k + 1) := (pow_succ (1 - 1 / 101250 : ℝ) k).symm

/-! ## 3. `o(L / log L)` `{2, 3}`-Free Floor & Full Super-Polynomial Bridge 1 -/

/-- **`o(L / log L)` `{2, 3}`-Free Floor Hypothesis (`Track 43A`):**
For every polynomial degree `D` and every integer constant `C ≥ 1`, once `L` is sufficiently large,
every non-zero-`q` stubborn state on `r ∈ [L/12, L/6)` at `0 < circDist L ξ < L^D` satisfies
`2^(L - 3r) < 160 * 2^(3 * ⌊L / (C * (log₂ L + 1))⌋) * |threeFreePart s|`. -/
def SubLogLinearThreeFreeFloor : Prop :=
  ∀ D C : ℕ, 1 ≤ C → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D →
    ∀ r : ℕ, L / 12 ≤ r → r < L / 6 → ∀ a : ℕ, a ≤ 3 * r →
      IsStubbornState L ξ r a → ¬ isZeroQStubborn L ξ r a →
      (2 : ℤ) ^ (L - 3 * r) <
        160 * (2 : ℤ) ^ (3 * (L / (C * (Nat.log 2 L + 1)))) *
          |threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a))|

lemma abc_tilted_from_uniform_block {L B k_need D : ℕ}
    (h156 : 156 ≤ L) (hM_D : 100 * D + 200 ≤ Nat.log 2 L + 1)
    (_hM4 : (Nat.log 2 L + 1) ^ 4 ≤ L) (hL_half : L ^ (D + 1) < 2 ^ (L / 2))
    (hk_mul : k_need * (B + 3) ≤ L / 6 - L / 12)
    (hfloor : ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D →
      ∀ r' a' : ℕ, L / 12 ≤ r' → r' < L / 6 → a' ≤ 3 * r' →
        IsStubbornState L ξ r' a' → ¬ isZeroQStubborn L ξ r' a' →
        (2 : ℤ) ^ (L - 3 * r') <
          160 * (2 : ℤ) ^ (3 * B) * |threeFreePart (srem (L - 3 * r') (proj3Residue L ξ r' a'))|) :
    ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D →
      tiltedTransferDP L ξ ≤ (91 / 100 : ℝ) ^ (L / 12) + (1 - 1 / 101250 : ℝ) ^ k_need := by
  intro ξ hξ hdist
  have hL_pos : 1 ≤ L := by omega
  have hdist_half : circDist L ξ < 2 ^ (L / 2) :=
    lt_of_lt_of_le hdist ((Nat.pow_le_pow_right hL_pos (by omega : D ≤ D + 1)).trans hL_half.le)
  let r₁ := L / 12
  let R := L / 6
  let blk := B + 3
  have hdp_le : tiltedTransferDP L ξ ≤ tailPathSum L ξ R 0 0 (fun _ => 1) :=
    (tiltedTransferDP_le_sliceMass ξ (by dsimp [R]; omega)).trans_eq (tiltedSliceMass_eq_tailPathSum L ξ R)
  have hsplit_R : tailPathSum L ξ R 0 0 (fun _ => 1) =
      tailPathSum L ξ r₁ 0 0 (fun ω₁ => tailPathSum L ξ (R - r₁) r₁ (pathA 0 ω₁ r₁) (fun _ => 1)) := by
    have h1 := tailPathSum_split L ξ r₁ (R - r₁) 0 0
    rwa [show r₁ + (R - r₁) = R by dsimp [r₁, R]; omega, Nat.zero_add] at h1
  have hfloor_ok : ∀ r' a' : ℕ, L / 12 ≤ r' → r' < L / 6 → a' ≤ 3 * r' →
      Nat.log 3 (circDist L ξ) < a' → IsStubbornState L ξ r' a' →
      (2 : ℤ) ^ (L - 3 * r') <
        160 * (2 : ℤ) ^ (3 * B) * |threeFreePart (srem (L - 3 * r') (proj3Residue L ξ r' a'))| := by
    intro r' a' hr'1 hr'2 ha' hlog' hst'
    have hM_ge : L / 2 ≤ L - 3 * r' := by omega
    have hs_ne := srem_proj3Residue_ne_zero_of_circDist_lt (a := a') (by omega : 3 * r' ≤ L) ξ hξ
      (lt_of_lt_of_le hdist_half (Nat.pow_le_pow_right (by decide) hM_ge))
    exact hfloor ξ hξ hdist r' a' hr'1 hr'2 ha' hst' (dgr_q0_elim_of_log_lt (by omega) ξ hs_ne hst' hlog')
  have hsplit_pt : ∀ ω₁ : Fin r₁ → Fin 4,
      tailPathSum L ξ (R - r₁) r₁ (pathA 0 ω₁ r₁) (fun _ => 1) ≤
        (if 2 * pathA 0 ω₁ r₁ < 3 * r₁ then 1 else 0) + (1 - 1 / 101250 : ℝ) ^ k_need := fun ω₁ => by
    have ha1_le : pathA 0 ω₁ r₁ ≤ 3 * r₁ := by
      have := pathA_le_add_three_mul 0 ω₁ r₁ le_rfl; omega
    by_cases hlt : 2 * pathA 0 ω₁ r₁ < 3 * r₁
    · simp only [hlt, ↓reduceIte]
      have hle1 := tailPathSum_le_one_of_le L ξ (R - r₁) r₁ (pathA 0 ω₁ r₁) ha1_le
      linarith only [hle1, show (0 : ℝ) ≤ (1 - 1 / 101250 : ℝ) ^ k_need by positivity]
    · simp only [hlt, ↓reduceIte, zero_add]
      have htr := tailPathSum_truncate hk_mul ξ ha1_le
      have hk_end : r₁ + k_need * blk ≤ L / 6 := by dsimp [r₁, R, blk] at *; omega
      have hlog_b : Nat.log 3 (circDist L ξ) < pathA 0 ω₁ r₁ := by
        dsimp [r₁] at hlt ⊢
        exact dgr_log3_lt_of_circDist_lt_pow (by omega) hM_D hdist (by omega)
      exact htr.trans (deterministic_three_free_multi_block_pow ξ hξ hdist_half hfloor_ok k_need r₁
        (pathA 0 ω₁ r₁) le_rfl hk_end ha1_le hlog_b)
  have hsum_R : tailPathSum L ξ R 0 0 (fun _ => 1) ≤
      (91 / 100 : ℝ) ^ r₁ + (1 - 1 / 101250 : ℝ) ^ k_need := by
    rw [hsplit_R]
    have h1 := tailPathSum_le_of_le L ξ r₁ 0 0 _ _ hsplit_pt
    rw [tailPathSum_add] at h1
    have htail_eq : tailPathSum L ξ r₁ 0 0 (fun _ => (1 - 1 / 101250 : ℝ) ^ k_need) =
        (1 - 1 / 101250 : ℝ) ^ k_need * tailPathSum L ξ r₁ 0 0 (fun _ => 1) := by
      simpa [mul_one] using tailPathSum_const_mul L ξ ((1 - 1 / 101250 : ℝ) ^ k_need) r₁ 0 0 (fun _ => 1)
    rw [htail_eq] at h1
    have hr1_one := tailPathSum_le_one_of_le L ξ r₁ 0 0 (by omega)
    have hterm2 : (1 - 1 / 101250 : ℝ) ^ k_need * tailPathSum L ξ r₁ 0 0 (fun _ => 1) ≤
        (1 - 1 / 101250 : ℝ) ^ k_need := (mul_le_mul_of_nonneg_left hr1_one (by positivity)).trans_eq (mul_one _)
    linarith only [h1, hterm2, cramer_left_tail_chernoff_91_100 L r₁ ξ]
  exact hdp_le.trans hsum_R

lemma abc_log_params_exist (k_min : ℕ) :
    ∃ L₀ : ℕ, 156 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      k_min ≤ Nat.log 2 L + 1 ∧ (Nat.log 2 L + 1) ^ 4 ≤ L := by
  let k₁ := max 60 (max k_min 8)
  refine ⟨2 ^ k₁, le_trans (by decide : 156 ≤ 2 ^ 60)
      (Nat.pow_le_pow_right (by decide) (le_max_left 60 _)), fun L hL => ?_⟩
  have hLne : L ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (pow_pos (by decide) k₁) hL)
  have hlog : k₁ ≤ Nat.log 2 L := (Nat.le_log_iff_pow_le (by decide) hLne).mpr hL
  have hk_le : k_min ≤ Nat.log 2 L + 1 := by
    have : k_min ≤ k₁ := le_trans (le_max_left _ _) (le_max_right 60 _)
    omega
  have hM17 : 17 ≤ Nat.log 2 L := by
    have : 60 ≤ k₁ := le_max_left _ _
    omega
  have hM4 : (Nat.log 2 L + 1) ^ 4 ≤ L :=
    (dgr_log_cube_le_pow2 (Nat.log 2 L) hM17).trans (Nat.pow_log_le_self 2 hLne)
  exact ⟨hk_le, hM4⟩

lemma abc_pow_lt_half_of_log_ge {L D N : ℕ} (hM4 : (Nat.log 2 L + 1) ^ 4 ≤ L)
    (hL17 : 17 ≤ Nat.log 2 L) (hND : N + D + 1 ≤ Nat.log 2 L + 1) :
    L ^ (N + D + 1) < 2 ^ (L / 2) := by
  have hlt2 : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hpow_ND : L ^ (N + D + 1) < (2 ^ (Nat.log 2 L + 1)) ^ (N + D + 1) :=
    Nat.pow_lt_pow_left hlt2 (by omega)
  rw [← pow_mul] at hpow_ND
  have hmul_le : (Nat.log 2 L + 1) * (N + D + 1) ≤ (Nat.log 2 L + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ hND
  have hsq_le_half : (Nat.log 2 L + 1) ^ 2 ≤ L / 2 := by
    have hM2 : 2 ≤ Nat.log 2 L + 1 := by omega
    have h4 : 4 ≤ (Nat.log 2 L + 1) ^ 2 := by nlinarith only [hM2]
    have h4m : 4 * (Nat.log 2 L + 1) ^ 2 ≤ (Nat.log 2 L + 1) ^ 4 := by
      calc 4 * (Nat.log 2 L + 1) ^ 2 ≤ (Nat.log 2 L + 1) ^ 2 * (Nat.log 2 L + 1) ^ 2 :=
            Nat.mul_le_mul_right _ h4
        _ = (Nat.log 2 L + 1) ^ 4 := by ring
    omega
  exact lt_of_lt_of_le hpow_ND (Nat.pow_le_pow_right (by decide) (hmul_le.trans hsq_le_half))

private lemma dtf_div_sum {L : ℕ} (h : 156 ≤ L) : L / 24 + L / 48 ≤ L / 6 - L / 12 := by omega

private lemma dtf_le_div12 {L K : ℕ} (h : 12 * K ≤ L) : K ≤ L / 12 := by omega

private lemma abc_sublog_exists_poly_dp (hfloor : SubLogLinearThreeFreeFloor) :
    ∀ D N : ℕ, ∃ L₀ : ℕ, 156 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      L ^ N ≤ 2 ^ L ∧
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D →
        tiltedTransferDP L ξ ≤ 1 / (L : ℝ) ^ (N + 3) := by
  intro D N
  let C := 24 * 101250 * (N + 4)
  obtain ⟨L_d, hLd⟩ := hfloor D C (by omega)
  let k_min := max 60 (max (48 * 303750 * (N + 4) + 100) (max (100 * D + 200) (N + D + 1)))
  obtain ⟨L_big, h156, hL_log⟩ := abc_log_params_exist k_min
  refine ⟨max L_d L_big, le_trans h156 (le_max_right _ _), fun L hL => ?_⟩
  have hLdL : L_d ≤ L := le_trans (le_max_left _ _) hL
  have hLbL : L_big ≤ L := le_trans (le_max_right _ _) hL
  have hL156 : 156 ≤ L := h156.trans hLbL
  have hL_pos : 1 ≤ L := by omega
  obtain ⟨hk_log, hM4⟩ := hL_log L hLbL
  have hM17 : 17 ≤ Nat.log 2 L := by have : 60 ≤ k_min := le_max_left _ _; omega
  have hND : N + D + 1 ≤ Nat.log 2 L + 1 :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right 60 _))) hk_log
  have hpow_half := abc_pow_lt_half_of_log_ge hM4 hM17 hND
  have hLN_2L : L ^ N ≤ 2 ^ L := by
    have h1 : L ^ N ≤ L ^ (N + D + 1) := Nat.pow_le_pow_right hL_pos (by omega)
    exact (h1.trans hpow_half.le).trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self L 2))
  refine ⟨hLN_2L, fun ξ hξ hdist => ?_⟩
  let M := Nat.log 2 L + 1
  let B := L / (C * M)
  let k_need := 101250 * ((N + 4) * M)
  have hM_log : 48 * 303750 * (N + 4) + 100 ≤ M :=
    le_trans (le_trans (le_max_left _ _) (le_max_right 60 _)) hk_log
  have hM_D : 100 * D + 200 ≤ M :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right 60 _))) hk_log
  have hL_halfD : L ^ (D + 1) < 2 ^ (L / 2) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hL_pos (by omega : D + 1 ≤ N + D + 1)) hpow_half
  have hk_mul : k_need * (B + 3) ≤ L / 6 - L / 12 := by
    have ht1 : k_need * B ≤ L / 24 := by
      have hCM : C * M = 24 * k_need := by dsimp [C, k_need]; ring
      rw [show B = L / (24 * k_need) by dsimp [B]; rw [hCM]]
      have hmul := Nat.mul_div_le L (24 * k_need)
      rw [show 24 * k_need * (L / (24 * k_need)) = 24 * (k_need * (L / (24 * k_need))) by ring] at hmul
      omega
    have ht2 : k_need * 3 ≤ L / 48 := by
      have hM2_L : M ^ 2 ≤ L :=
        (Nat.pow_le_pow_right (by omega : 1 ≤ M) (by decide : 2 ≤ 4)).trans hM4
      have h48 : 48 * (k_need * 3) ≤ M * M := by
        have h1 : 48 * (101250 * ((N + 4) * M) * 3) = (48 * 303750 * (N + 4)) * M := by ring
        rw [show k_need = 101250 * ((N + 4) * M) by rfl, h1]
        exact Nat.mul_le_mul_right M (le_trans (Nat.le_add_right _ 100) hM_log)
      have h48L : 48 * (k_need * 3) ≤ L := h48.trans (by rwa [← sq])
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 48)).mpr (by linarith only [h48L])
    calc k_need * (B + 3) = k_need * B + k_need * 3 := by ring
      _ ≤ L / 24 + L / 48 := add_le_add ht1 ht2
      _ ≤ L / 6 - L / 12 := dtf_div_sum hL156
  have hdp := abc_tilted_from_uniform_block hL156 hM_D hM4 hL_halfD hk_mul
    (fun ξ' hξ' hdist' r' a' hr'1 hr'2 ha' hst' hnz' =>
      hLd L hLdL ξ' hξ' hdist' r' hr'1 hr'2 a' ha' hst' hnz') ξ hξ hdist
  have hLN4_le_2 : (L : ℝ) ^ (N + 4) ≤ (2 : ℝ) ^ ((N + 4) * M) := by
    have hLlt : (L : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) L).le
    rw [mul_comm (N + 4), pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hLlt (N + 4)
  have hk_term : (1 - 1 / 101250 : ℝ) ^ k_need ≤ 1 / (L : ℝ) ^ (N + 4) := by
    have hbase : (1 - 1 / 101250 : ℝ) ^ 101250 ≤ 1 / 2 := by
      have h1 : (1 - 1 / 101250 : ℝ) ≤ Real.exp (-(1 / 101250 : ℝ)) := by
        linarith only [Real.add_one_le_exp (-(1 / 101250 : ℝ))]
      have hpow := pow_le_pow_left₀ (by norm_num) h1 101250
      rw [← Real.exp_nat_mul] at hpow
      have harg : ((101250 : ℕ) : ℝ) * -(1 / 101250 : ℝ) = -1 := by norm_num
      rw [harg, Real.exp_neg] at hpow
      exact hpow.trans ((inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith only [Real.exp_one_gt_d9])).trans (by norm_num))
    calc (1 - 1 / 101250 : ℝ) ^ k_need
        = ((1 - 1 / 101250 : ℝ) ^ 101250) ^ ((N + 4) * M) := by dsimp [k_need]; rw [← pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ ((N + 4) * M) := pow_le_pow_left₀ (by positivity) hbase _
      _ = 1 / (2 : ℝ) ^ ((N + 4) * M) := one_div_pow (2 : ℝ) _
      _ ≤ 1 / (L : ℝ) ^ (N + 4) := one_div_le_one_div_of_le (by positivity) hLN4_le_2
  have hr1_term : (91 / 100 : ℝ) ^ (L / 12) ≤ 1 / (L : ℝ) ^ (N + 4) := by
    have hpow91 : (91 / 100 : ℝ) ^ 8 ≤ 1 / 2 := by norm_num
    have h8_le_r1 : 8 * ((N + 4) * M) ≤ L / 12 := by
      have hM2_le : M ^ 2 ≤ L :=
        (Nat.pow_le_pow_right (by omega : 1 ≤ M) (by decide : 2 ≤ 4)).trans hM4
      have h12M : 96 * (N + 4) ≤ M :=
        (Nat.mul_le_mul_right (N + 4) (by decide : 96 ≤ 48 * 303750)).trans
          (le_trans (Nat.le_add_right _ 100) hM_log)
      have h96_le_L : 96 * ((N + 4) * M) ≤ L := by
        have h1 : 96 * ((N + 4) * M) ≤ M * M := by
          rw [show 96 * ((N + 4) * M) = (96 * (N + 4)) * M by ring]
          exact Nat.mul_le_mul_right M h12M
        exact h1.trans (by rwa [← sq])
      exact dtf_le_div12 (by linarith only [h96_le_L])
    calc (91 / 100 : ℝ) ^ (L / 12) ≤ (91 / 100 : ℝ) ^ (8 * ((N + 4) * M)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h8_le_r1
      _ = ((91 / 100 : ℝ) ^ 8) ^ ((N + 4) * M) := by rw [pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ ((N + 4) * M) := pow_le_pow_left₀ (by positivity) hpow91 _
      _ = 1 / (2 : ℝ) ^ ((N + 4) * M) := one_div_pow (2 : ℝ) _
      _ ≤ 1 / (L : ℝ) ^ (N + 4) := one_div_le_one_div_of_le (by positivity) hLN4_le_2
  have h2_le_L : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 ≤ L)
  have hsum_L : (1 : ℝ) / (L : ℝ) ^ (N + 4) + 1 / (L : ℝ) ^ (N + 4) ≤ 1 / (L : ℝ) ^ (N + 3) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (L : ℝ) ^ (N + 4) = (L : ℝ) ^ (N + 3) * (L : ℝ) := by rw [pow_succ]
    rw [hpow]; nlinarith only [h2_le_L, show (0 : ℝ) ≤ (L : ℝ) ^ (N + 3) by positivity]
  exact hdp.trans ((add_le_add hr1_term hk_term).trans hsum_L)

/-- **`o(L / log L)` `{2, 3}`-Free Floor Closes Full Super-Polynomial Bridge 1 (`Track 43A`):** -/
theorem sublog_linear_three_free_floor_closes_superpoly_bridge1
    (hfloor : SubLogLinearThreeFreeFloor) :
    (∀ D N : ℕ, ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D → swap3Avg L ξ ≤ 1 / (L : ℝ) ^ N) ∧
    (∀ A : ℕ, ∃ C_A : ℝ, 0 < C_A ∧
      (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_A * (L : ℝ) ^ (-(A : ℝ))) ∧
      (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_A * (L : ℝ) ^ (-(A : ℝ)))) ∧
    (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
        ballotLiftIndH 1 1 (K + M) x ≤
        (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
          (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) := by
  obtain ⟨c₀, hc₀_pos, hspitzer⟩ := spitzer_ballot_k_inv_three_halves_lower_bound
  have hdiag : ∀ N : ℕ, ∃ L_N : ℕ, 64 ≤ L_N ∧ ∀ L : ℕ, L_N ≤ L →
      L ^ N ≤ 2 ^ L ∧
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ N → swap3Avg L ξ ≤ 1 / (L : ℝ) ^ N := by
    intro N
    obtain ⟨L₀, _, hdp⟩ := abc_sublog_exists_poly_dp hfloor N N
    refine ⟨max L₀ (Nat.ceil (1 / c₀) + 64), le_trans (by omega) (le_max_right _ _), fun L hL => ?_⟩
    have hL0 : L₀ ≤ L := le_trans (le_max_left _ _) hL
    have hLc0 : Nat.ceil (1 / c₀) + 64 ≤ L := le_trans (le_max_right _ _) hL
    have hL_pos : 1 ≤ L := by omega
    obtain ⟨hLN, hdpL⟩ := hdp L hL0
    refine ⟨hLN, fun ξ hξ hdist => ?_⟩
    have hdp_inv := hdpL ξ hξ hdist
    have hsp := hspitzer L hL_pos
    have h2H_pos : 0 < (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) := by positivity
    have hB_pos : 0 < ((SwapHypercubeCore.ballotWords L).card : ℝ) := lt_of_lt_of_le (by positivity) hsp
    have hdp_swap : swap3TransferDP L ξ ≤ (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (1 / (L : ℝ) ^ (N + 3)) :=
      (swap3TransferDP_le_two_pow_binEntropy_mul_tilted hL_pos ξ).trans (mul_le_mul_of_nonneg_left hdp_inv h2H_pos.le)
    have hlow_inv : (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ ≤
        ((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ))) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hB_pos (by positivity)]
      rw [div_le_iff₀ (show (0 : ℝ) < (L : ℝ) * Real.sqrt (L : ℝ) by positivity)] at hsp
      linarith only [hsp]
    have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hsq_le : (L : ℝ) * Real.sqrt (L : ℝ) ≤ (L : ℝ) ^ 2 := by
      have h1L : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
      nlinarith only [Real.sqrt_nonneg (L : ℝ), Real.mul_self_sqrt hLr_pos.le, h1L]
    have hc0L : 1 / c₀ ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / c₀) ≤ L))
    calc swap3Avg L ξ = swap3TransferDP L ξ * (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ := by
          rw [swap3Avg_eq_transfer_dp, div_eq_mul_inv]
      _ ≤ ((2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (1 / (L : ℝ) ^ (N + 3))) *
            (((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)))) :=
          mul_le_mul hdp_swap hlow_inv (inv_nonneg.mpr hB_pos.le) (by positivity)
      _ = ((L : ℝ) * Real.sqrt (L : ℝ) / c₀) * (1 / (L : ℝ) ^ (N + 3)) := by field_simp [hc₀_pos.ne', h2H_pos.ne']
      _ ≤ ((L : ℝ) ^ 2 * (L : ℝ)) * (1 / (L : ℝ) ^ (N + 3)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_eq_mul_inv, mul_comm _ c₀⁻¹]
          calc c₀⁻¹ * ((L : ℝ) * Real.sqrt (L : ℝ)) = (1 / c₀) * ((L : ℝ) * Real.sqrt (L : ℝ)) := by rw [one_div]
            _ ≤ (L : ℝ) * (L : ℝ) ^ 2 := mul_le_mul hc0L hsq_le (by positivity) (by positivity)
            _ = (L : ℝ) ^ 2 * (L : ℝ) := by ring
      _ = 1 / (L : ℝ) ^ N := by field_simp [hLr_pos.ne']; ring
  have hDN : ∀ D N : ℕ, ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D → swap3Avg L ξ ≤ 1 / (L : ℝ) ^ N := by
    intro D N
    let M := max D N
    obtain ⟨L_M, h64, hLM⟩ := hdiag M
    refine ⟨max L_M 1, le_trans h64 (le_max_left _ _), fun L hL ξ hξ hdist => ?_⟩
    have hL_M : L_M ≤ L := le_trans (le_max_left _ _) hL
    have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
    have hdist_M : circDist L ξ < L ^ M := lt_of_lt_of_le hdist (Nat.pow_le_pow_right hL1 (le_max_left D N))
    have havg := (hLM L hL_M).2 ξ hξ hdist_M
    have hpow_le : (L : ℝ) ^ N ≤ (L : ℝ) ^ M := pow_le_pow_right₀ (by exact_mod_cast hL1) (le_max_right D N)
    exact havg.trans (one_div_le_one_div_of_le (by positivity) hpow_le)
  have hsuper := swap3Avg_poly_band_closes_super_A_cellTV_and_w1 hdiag
  obtain ⟨L_9, _, hL9⟩ := hDN 8 9
  rcases poly_band_closes_of_swap3Avg_inv_nine (by norm_num) (max L_9 1) (fun L hL ξ hξ hdist =>
    hL9 L (le_trans (le_max_left _ _) hL) ξ hξ hdist) with ⟨_, _, _, _, hspitz⟩
  exact ⟨hDN, hsuper, hspitz⟩

end CollatzAnalytic.DeterministicThreeFreeExhaustionBase

-- APAF Bioinformatics | DeterministicThreeFreeExhaustionBase.lean | Approved | 2026-12-13