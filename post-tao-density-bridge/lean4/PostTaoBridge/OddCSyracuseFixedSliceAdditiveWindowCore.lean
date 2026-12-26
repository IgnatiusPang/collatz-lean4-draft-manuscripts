/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.SyracuseFixedSliceAdditiveWindowCore
import PostTaoBridge.OddCThreeAdicSimplexPinskerCore

/-!
# Odd-`c` Fixed-`S` Syracuse Affine Block Law & Additive Pair-Capacity Depth (`PT #271`)

Universal odd-`c` (`c : ℤ`, `c % 3 ≠ 0`, plus `c : ℕ` Syracuse bridge) lift of Track A6
Module 2A/2B (`SyracuseFixedSliceCombinatoricsBase` and `SyracuseFixedSliceAdditiveWindowCore`,
`#215`), completing the odd-`c` Track A6 trio alongside `OddCProjectiveRenewalDecayCore` (`#266`)
and `OddCThreeAdicSimplexPinskerCore` (`#267`):

1. **`syrAffineBlockC`, `syrFixedSliceSupportC`, `syrFixedSliceLawC`:**
   Exact multiplicative scaling `syrAffineBlockC c s ks = (c : ZMod (3 ^ s)) * syrAffineBlock s ks`
   via `foldSyrZModC_zero_eq_mul`, and `syrFixedSliceLawC_eq_pushLaw_mul` via `mulOddCEquiv`.
2. **Projective consistency, injectivity, & `k`-fold sumset ceiling:**
   `marginal3_syrFixedSliceLawC`, `syrAffineBlockC_injOn_central_slice`, and the `c`-independent
   sumset bound `syracuse_fixed_slice_sumset_bound_odd_c`.
3. **Conditional entropy & linear additive-window pair-capacity floor:**
   `syracuse_fixed_slice_condEntropy_ge_odd_c`, exact unit invariance `pairCap3_syrFixedSliceLawC_eq`
   via `odd_c_mul_topTrit_fibre_invariance`, and the `c`-independent lower bound
   `(1 / 2500 : ℝ) * n ≤ ∑_{ℓ ∈ Ico ((11 * n) / 10) (2 * n)} pairCap3 s ℓ _ (syrFixedSliceLawC c s n S)`
   for all `c : ℤ` with `c % 3 ≠ 0`, `6600 ≤ n`, `2 * n ≤ S ≤ 2 * n + n / 20`, and `2 * n ≤ s`.
4. **Non-vacuity, `3x + 5` trap-cycle compatibility, & `c = 3` collapse sharpness:**
   Exact `c = 5` link between `syrAffineBlockC 5 2 (syrHalvingTupleC 5 2 x)` and
   `((syrOddStepC 5)^[2] x : ZMod 9)` on trap cycles `x = 19 → 31 → 49` and `x = 23 → 37 → 29`,
   exact `(s = 2, n = 1, S = 2)` law value `syrFixedSliceLawC 5 2 1 2 8 = 1`, `fiveTrapSet`
   invariance, and `c = 3` non-injectivity collision `syrAffineBlockC 3 2 [1, 3] = syrAffineBlockC 3 2 [3, 1]`
   (separated at `c = 5`).

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSyracuseFixedSliceAdditiveWindowCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.ThreeAdicEntropyCalculusBase
open PostTaoBridge.FiniteCondEntropyCore
open PostTaoBridge.ThreeAdicEntropyPairCalculus
open PostTaoBridge.SyracuseFixedSliceCombinatoricsBase
open PostTaoBridge.SyracuseFixedSliceAdditiveWindowCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingCore
open PostTaoBridge.OddCStationaryMomentsAndCheckpointCore
open PostTaoBridge.OddCThreeAdicSimplexPinskerCore

noncomputable section

/-! ## 1. Odd-`c` Affine Block Law & Exact `mulOddCEquiv` Transport -/

/-- `ZMod (3 ^ s)` odd-`c` affine block offset induced by halving tuple `ks` from seed `0`. -/
def syrAffineBlockC (c : ℤ) (s : ℕ) (ks : List ℕ) : ZMod (3 ^ s) :=
  foldSyrZModC c s ks 0

/-- Finite support of the fixed-`S` odd-`c` block law on `ZMod (3 ^ s)`. -/
def syrFixedSliceSupportC (c : ℤ) (s n S : ℕ) : Finset (ZMod (3 ^ s)) :=
  (posTuplesEq n S).image (syrAffineBlockC c s)

/-- Empirical distribution on `ZMod (3 ^ s)` of uniform tuples `ks ∈ posTuplesEq n S` under `c`. -/
def syrFixedSliceLawC (c : ℤ) (s n S : ℕ) (w : ZMod (3 ^ s)) : ℝ :=
  (((posTuplesEq n S).filter (fun ks => syrAffineBlockC c s ks = w)).card : ℝ) /
    ((posTuplesEq n S).card : ℝ)

theorem syrAffineBlockC_eq_mul (c : ℤ) (s : ℕ) (ks : List ℕ) :
    syrAffineBlockC c s ks = (c : ZMod (3 ^ s)) * syrAffineBlock s ks :=
  foldSyrZModC_zero_eq_mul c s ks

theorem syrFixedSliceLawC_apply_mul {c : ℤ} (hc : c % 3 ≠ 0) (s n S : ℕ) (z : ZMod (3 ^ s)) :
    syrFixedSliceLawC c s n S (mulOddCEquiv c s hc z) = syrFixedSliceLaw s n S z := by
  unfold syrFixedSliceLawC syrFixedSliceLaw
  congr 2
  refine congrArg Finset.card (Finset.filter_congr fun ks _ => ?_)
  rw [syrAffineBlockC_eq_mul]
  change mulOddCEquiv c s hc (syrAffineBlock s ks) = mulOddCEquiv c s hc z ↔ _
  exact (mulOddCEquiv c s hc).injective.eq_iff

theorem syrFixedSliceLawC_eq_pushLaw_mul {c : ℤ} (hc : c % 3 ≠ 0) (s n S : ℕ) :
    syrFixedSliceLawC c s n S = pushLaw (syrFixedSliceLaw s n S) (mulOddCEquiv c s hc) := by
  let e := mulOddCEquiv c s hc
  funext w
  unfold pushLaw
  rw [Finset.sum_eq_single (e.symm w)]
  · have hsat : e (e.symm w) = w := e.apply_symm_apply w
    have hval := syrFixedSliceLawC_apply_mul hc s n S (e.symm w)
    rw [hsat] at hval
    split_ifs with h
    · exact hval
    · exact absurd hsat h
  · intro z _ hz
    have hne : e z ≠ w := fun heq => hz (e.injective (by rwa [e.apply_symm_apply]))
    split_ifs with h
    · exact absurd h hne
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem syrFixedSliceLawC_nonneg (c : ℤ) (s n S : ℕ) (w : ZMod (3 ^ s)) :
    0 ≤ syrFixedSliceLawC c s n S w := by
  unfold syrFixedSliceLawC; positivity

theorem syrFixedSliceLawC_sum_eq_one {c : ℤ} (hc : c % 3 ≠ 0) {s n S : ℕ}
    (hn : 1 ≤ n) (hS : n ≤ S) :
    ∑ w : ZMod (3 ^ s), syrFixedSliceLawC c s n S w = 1 := by
  rw [← Equiv.sum_comp (mulOddCEquiv c s hc)]
  have hrew : (∑ z : ZMod (3 ^ s), syrFixedSliceLawC c s n S (mulOddCEquiv c s hc z)) =
      ∑ z : ZMod (3 ^ s), syrFixedSliceLaw s n S z :=
    Finset.sum_congr rfl fun z _ => syrFixedSliceLawC_apply_mul hc s n S z
  rw [hrew]
  exact syrFixedSliceLaw_sum_eq_one hn hS

/-! ## 2. Projective Consistency, Central-Slice Injectivity, & Sumset Ceiling -/

/-- Exact projective marginal compatibility for `syrFixedSliceLawC` (`c % 3 ≠ 0`, `k ≤ s`). -/
theorem marginal3_syrFixedSliceLawC {c : ℤ} (hc : c % 3 ≠ 0) (s k n S : ℕ) (hk : k ≤ s) :
    marginal3 s k hk (syrFixedSliceLawC c s n S) = syrFixedSliceLawC c k n S := by
  let es := mulOddCEquiv c s hc
  let ek := mulOddCEquiv c k hc
  funext u
  have hu : u = ek (ek.symm u) := (ek.apply_symm_apply u).symm
  rw [hu, syrFixedSliceLawC_apply_mul hc k n S (ek.symm u), ← marginal3_syrFixedSliceLaw s k n S hk]
  unfold marginal3
  rw [← Equiv.sum_comp es]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hproj : ZMod.castHom (Nat.pow_dvd_pow 3 hk) (ZMod (3 ^ k)) (es z) =
      ek (ZMod.castHom (Nat.pow_dvd_pow 3 hk) (ZMod (3 ^ k)) z) :=
    projMod3Pow_mulOddC c k s hk z
  have hv : syrFixedSliceLawC c s n S (es z) = syrFixedSliceLaw s n S z :=
    syrFixedSliceLawC_apply_mul hc s n S z
  simp only [hproj, ek.injective.eq_iff, hv]

/-- Central-band injectivity of `syrAffineBlockC c s` for every `c : ℤ` with `c % 3 ≠ 0`. -/
theorem syrAffineBlockC_injOn_central_slice {c : ℤ} (hc : c % 3 ≠ 0) {s n S : ℕ}
    (hn : 1 ≤ n) (hS : S ≤ 2 * n + n / 20) (hs : 2 * n ≤ s) :
    Set.InjOn (syrAffineBlockC c s) (posTuplesEq n S : Set (List ℕ)) := by
  intro ks₁ hks₁ ks₂ hks₂ heq
  rw [syrAffineBlockC_eq_mul, syrAffineBlockC_eq_mul] at heq
  have hbase : syrAffineBlock s ks₁ = syrAffineBlock s ks₂ :=
    (mulOddCEquiv c s hc).injective heq
  exact syrAffineBlock_injOn_central_slice hn hS hs hks₁ hks₂ hbase

/-- `c`-independent `k`-fold sumset cardinality ceiling on `syrFixedSliceSupportC c s n S`
(holds for all `c : ℤ`, since multiplication by `c` commutes with finite sums). -/
theorem syracuse_fixed_slice_sumset_bound_odd_c (c : ℤ) (s n S k : ℕ) (hk : 1 ≤ k) :
    (kFoldSumset k (syrFixedSliceSupportC c s n S)).card ≤ k * 2 ^ (S - n) * 3 ^ n := by
  let scale : ZMod (3 ^ s) → ZMod (3 ^ s) := fun w => (c : ZMod (3 ^ s)) * w
  have hsub : kFoldSumset k (syrFixedSliceSupportC c s n S) ⊆
      (kFoldSumset k (syrFixedSliceSupport s n S)).image scale := by
    intro w hw
    unfold kFoldSumset at hw ⊢
    rcases Finset.mem_image.mp hw with ⟨f, hf, rfl⟩
    rw [Fintype.mem_piFinset] at hf
    have hpre : ∀ i : Fin k, ∃ z ∈ syrFixedSliceSupport s n S, scale z = f i := by
      intro i
      rcases Finset.mem_image.mp (hf i) with ⟨ks, hks, hfi⟩
      exact ⟨syrAffineBlock s ks, Finset.mem_image.mpr ⟨ks, hks, rfl⟩,
        by dsimp [scale]; rw [← syrAffineBlockC_eq_mul, hfi]⟩
    choose g hg_mem hg_eq using hpre
    refine Finset.mem_image.mpr ⟨∑ i : Fin k, g i,
      Finset.mem_image.mpr ⟨g, Fintype.mem_piFinset.mpr hg_mem, rfl⟩, ?_⟩
    dsimp [scale]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hg_eq i
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (syracuse_fixed_slice_sumset_bound s n S k hk))

/-! ## 3. Conditional Entropy, `pairCap3` Invariance, & Additive Pair-Capacity Floor -/

/-- Exact odd-`c` invariance of `condEntropy3` on `syrFixedSliceLawC` and central-slice lower bound. -/
theorem syracuse_fixed_slice_condEntropy_ge_odd_c {c : ℤ} (hc : c % 3 ≠ 0)
    {s ℓ₀ n S : ℕ} (hℓ₀ : ℓ₀ ≤ s) (hn : 1 ≤ n) (hnS : n ≤ S)
    (hS : S ≤ 2 * n + n / 20) (hs : 2 * n ≤ s) :
    condEntropy3 s ℓ₀ hℓ₀ (syrFixedSliceLawC c s n S) =
        condEntropy3 s ℓ₀ hℓ₀ (syrFixedSliceLaw s n S) ∧
      Real.log ((posTuplesEq n S).card : ℝ) - (ℓ₀ : ℝ) * Real.log 3 ≤
        condEntropy3 s ℓ₀ hℓ₀ (syrFixedSliceLawC c s n S) := by
  have hunit : IsUnit (c : ZMod (3 ^ s)) := isUnit_intCast_zmod_three_pow c s hc
  obtain ⟨uc, huc⟩ := hunit
  have hinv_law : syrFixedSliceLawC c s n S =
      fun x => syrFixedSliceLaw s n S ((↑(uc⁻¹) : ZMod (3 ^ s)) * x + 0) := by
    funext x
    rw [add_zero]
    have hx : x = mulOddCEquiv c s hc ((↑(uc⁻¹) : ZMod (3 ^ s)) * x) := by
      change x = (c : ZMod (3 ^ s)) * ((↑(uc⁻¹) : ZMod (3 ^ s)) * x)
      rw [← huc, ← mul_assoc, Units.mul_inv, one_mul]
    conv_lhs => rw [hx]
    exact syrFixedSliceLawC_apply_mul hc s n S _
  have hce_eq : condEntropy3 s ℓ₀ hℓ₀ (syrFixedSliceLawC c s n S) =
      condEntropy3 s ℓ₀ hℓ₀ (syrFixedSliceLaw s n S) := by
    rw [hinv_law]
    exact condEntropy3_translate_mul_unit s ℓ₀ hℓ₀ (syrFixedSliceLaw s n S)
      0 (↑(uc⁻¹) : ZMod (3 ^ s)) uc⁻¹.isUnit
  exact ⟨hce_eq, hce_eq ▸ syracuse_fixed_slice_condEntropy_ge hℓ₀ hn hnS hS hs⟩

/-- Exact odd-`c` invariance of `pairCap3` on `syrFixedSliceLawC` via
`odd_c_mul_topTrit_fibre_invariance` (`PT #267`). -/
theorem pairCap3_syrFixedSliceLawC_eq {c : ℤ} (hc : c % 3 ≠ 0)
    {s ℓ : ℕ} (hℓ : ℓ + 1 ≤ s) (n S : ℕ) :
    pairCap3 s ℓ hℓ (syrFixedSliceLawC c s n S) =
      pairCap3 s ℓ hℓ (syrFixedSliceLaw s n S) := by
  unfold pairCap3
  rw [marginal3_syrFixedSliceLawC hc s (ℓ + 1) n S hℓ,
    marginal3_syrFixedSliceLaw s (ℓ + 1) n S hℓ,
    syrFixedSliceLawC_eq_pushLaw_mul hc (ℓ + 1) n S]
  rw [← Equiv.sum_comp (mulOddCEquiv c ℓ hc)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hfib := odd_c_mul_topTrit_fibre_invariance hc ℓ (syrFixedSliceLaw (ℓ + 1) n S) u
  exact hfib.2.2.2

/-- **Universal Odd-`c` Fixed-`S` Additive Pair-Capacity Depth (`PT #271` lift of `#215`):**
For every `c : ℤ` with `c % 3 ≠ 0`, every `n ≥ 6600`, every `2 * n ≤ S ≤ 2 * n + n / 20`, and
every `s ≥ 2 * n`, the `c`-independent linear additive-window pair-capacity floor holds on
`syrFixedSliceLawC c s n S`. -/
theorem syracuse_fixed_slice_additive_pair_depth_odd_c {c : ℤ} (hc : c % 3 ≠ 0)
    {s n S : ℕ} (hn : 6600 ≤ n) (hS_lo : 2 * n ≤ S) (hS_hi : S ≤ 2 * n + n / 20)
    (hs : 2 * n ≤ s) :
    (1 / 2500 : ℝ) * (n : ℝ) ≤
      ∑ ℓ ∈ Finset.Ico ((11 * n) / 10) (2 * n),
        if h : ℓ + 1 ≤ s then pairCap3 s ℓ h (syrFixedSliceLawC c s n S) else 0 := by
  have heq : (∑ ℓ ∈ Finset.Ico ((11 * n) / 10) (2 * n),
      if h : ℓ + 1 ≤ s then pairCap3 s ℓ h (syrFixedSliceLawC c s n S) else 0) =
      ∑ ℓ ∈ Finset.Ico ((11 * n) / 10) (2 * n),
        if h : ℓ + 1 ≤ s then pairCap3 s ℓ h (syrFixedSliceLaw s n S) else 0 := by
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    split_ifs with h
    · exact pairCap3_syrFixedSliceLawC_eq hc h n S
    · rfl
  rw [heq]
  exact syracuse_fixed_slice_additive_pair_depth hn hS_lo hS_hi hs

/-! ## 4. Non-Vacuity (`3x + 5` Trap Cycles), `c = 3` Sharpness, & Principal `#271` -/

/-- Exact `c = 5` non-vacuity and trap-cycle compatibility checks paired with `c = 3` collapse
sharpness showing `c % 3 ≠ 0` is essential for injectivity of `syrAffineBlockC`. -/
theorem fixed_slice_five_trap_and_c3_sharpness_witness :
    (syrFixedSliceLawC 5 2 1 2 8 = 1 ∧
      syrAffineBlockC 5 2 (syrHalvingTupleC 5 2 19) = ((Nat.iterate (syrOddStepC 5) 2 19 : ℕ) : ZMod (3 ^ 2)) ∧
      syrAffineBlockC 5 2 (syrHalvingTupleC 5 2 23) = ((Nat.iterate (syrOddStepC 5) 2 23 : ℕ) : ZMod (3 ^ 2)) ∧
      (∀ x ∈ fiveTrapSet, syrOddStepC 5 x ∈ fiveTrapSet)) ∧
    ([1, 3] ∈ posTuplesEq 2 4 ∧ [3, 1] ∈ posTuplesEq 2 4 ∧ ([1, 3] : List ℕ) ≠ [3, 1] ∧
      syrAffineBlockC 3 2 [1, 3] = syrAffineBlockC 3 2 [3, 1] ∧
      syrAffineBlockC 5 2 [1, 3] ≠ syrAffineBlockC 5 2 [3, 1]) := by
  have h12 : posTuplesEq 1 2 = {[2]} := by
    ext ks
    simp only [posTuplesEq_mem_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, _, hsum⟩
      cases ks with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.length_cons] at hlen
        have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
        subst ht
        simp at hsum
        simp [hsum]
    · rintro rfl; exact ⟨rfl, fun c hc => by simp at hc; omega, by simp⟩
  have hblk5_2 : syrAffineBlockC 5 2 [2] = (8 : ZMod (3 ^ 2)) := by
    unfold syrAffineBlockC foldSyrZModC stepMapC syracusePeriod
    decide
  have hlaw5 : syrFixedSliceLawC 5 2 1 2 8 = 1 := by
    unfold syrFixedSliceLawC
    rw [h12]
    have hfilt : ({[2]} : Finset (List ℕ)).filter (fun ks => syrAffineBlockC 5 2 ks = 8) = {[2]} := by
      ext ks
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hblk5_2⟩⟩
    rw [hfilt, Finset.card_singleton]; norm_num
  have htrap := syrOddStepC_five_trap_cycles_inv
  have hv19 : PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 19 + 5) = 1 := by
    rw [show 3 * 19 + 5 = 2 ^ 1 * 31 by decide]
    exact PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2_pow_two_mul_odd 1 31 (by decide)
  have hv31 : PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 31 + 5) = 1 := by
    rw [show 3 * 31 + 5 = 2 ^ 1 * 49 by decide]
    exact PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2_pow_two_mul_odd 1 49 (by decide)
  have ht19 : syrHalvingTupleC 5 2 19 = [1, 1] := by
    change [PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 19 + 5),
      PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * syrOddStepC 5 19 + 5)] = [1, 1]
    rw [htrap.2.2.1.1, hv19, hv31]
  have h19_eq : syrAffineBlockC 5 2 (syrHalvingTupleC 5 2 19) =
      ((Nat.iterate (syrOddStepC 5) 2 19 : ℕ) : ZMod (3 ^ 2)) := by
    rw [ht19]
    have hiter : Nat.iterate (syrOddStepC 5) 2 19 = 49 := by
      change syrOddStepC 5 (syrOddStepC 5 19) = 49
      rw [htrap.2.2.1.1, htrap.2.2.1.2.1]
    rw [hiter]
    unfold syrAffineBlockC foldSyrZModC stepMapC syracusePeriod
    decide
  have hv23 : PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 23 + 5) = 1 := by
    rw [show 3 * 23 + 5 = 2 ^ 1 * 37 by decide]
    exact PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2_pow_two_mul_odd 1 37 (by decide)
  have hv37 : PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 37 + 5) = 2 := by
    rw [show 3 * 37 + 5 = 2 ^ 2 * 29 by decide]
    exact PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2_pow_two_mul_odd 2 29 (by decide)
  have ht23 : syrHalvingTupleC 5 2 23 = [1, 2] := by
    change [PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 23 + 5),
      PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * syrOddStepC 5 23 + 5)] = [1, 2]
    rw [htrap.2.2.2.1.1, hv23, hv37]
  have h23_eq : syrAffineBlockC 5 2 (syrHalvingTupleC 5 2 23) =
      ((Nat.iterate (syrOddStepC 5) 2 23 : ℕ) : ZMod (3 ^ 2)) := by
    rw [ht23]
    have hiter : Nat.iterate (syrOddStepC 5) 2 23 = 29 := by
      change syrOddStepC 5 (syrOddStepC 5 23) = 29
      rw [htrap.2.2.2.1.1, htrap.2.2.2.1.2.1]
    rw [hiter]
    unfold syrAffineBlockC foldSyrZModC stepMapC syracusePeriod
    decide
  have hmem13 : ([1, 3] : List ℕ) ∈ posTuplesEq 2 4 :=
    posTuplesEq_mem_iff.mpr ⟨rfl, by decide, by decide⟩
  have hmem31 : ([3, 1] : List ℕ) ∈ posTuplesEq 2 4 :=
    posTuplesEq_mem_iff.mpr ⟨rfl, by decide, by decide⟩
  have hcol3 : syrAffineBlockC 3 2 [1, 3] = syrAffineBlockC 3 2 [3, 1] := by
    unfold syrAffineBlockC foldSyrZModC stepMapC syracusePeriod
    decide
  have hsep5 : syrAffineBlockC 5 2 [1, 3] ≠ syrAffineBlockC 5 2 [3, 1] := by
    unfold syrAffineBlockC foldSyrZModC stepMapC syracusePeriod
    decide
  exact ⟨⟨hlaw5, h19_eq, h23_eq, htrap.2.2.2.2⟩,
    ⟨hmem13, hmem31, by decide, hcol3, hsep5⟩⟩

/-- **PT `#271` (`odd_c_syracuse_fixed_slice_additive_window_core`):**
Universal odd-`c` (`c : ℤ`, `c % 3 ≠ 0`) lift of Track A6 Module 2A/2B (`#215`), bundling
projective marginal consistency, central-slice injectivity, `c`-independent `k`-fold sumset
ceiling, conditional entropy lower bound, `pairCap3` unit invariance, linear additive-window
pair-capacity floor `(1 / 2500) * n` (`6600 ≤ n`), `3x + 5` trap-cycle compatibility, `c = 3`
collision sharpness, and `collatz_conjecture_closed = false`. -/
theorem odd_c_syracuse_fixed_slice_additive_window_core :
    (∀ (c : ℤ), c % 3 ≠ 0 → ∀ (s k n S : ℕ) (hk : k ≤ s),
      marginal3 s k hk (syrFixedSliceLawC c s n S) = syrFixedSliceLawC c k n S) ∧
    (∀ (c : ℤ), c % 3 ≠ 0 → ∀ (s n S : ℕ), 1 ≤ n → S ≤ 2 * n + n / 20 → 2 * n ≤ s →
      Set.InjOn (syrAffineBlockC c s) (posTuplesEq n S : Set (List ℕ))) ∧
    (∀ (c : ℤ) (s n S k : ℕ), 1 ≤ k →
      (kFoldSumset k (syrFixedSliceSupportC c s n S)).card ≤ k * 2 ^ (S - n) * 3 ^ n) ∧
    (∀ (c : ℤ), c % 3 ≠ 0 → ∀ (s ℓ₀ n S : ℕ) (hℓ₀ : ℓ₀ ≤ s),
      1 ≤ n → n ≤ S → S ≤ 2 * n + n / 20 → 2 * n ≤ s →
      Real.log ((posTuplesEq n S).card : ℝ) - (ℓ₀ : ℝ) * Real.log 3 ≤
        condEntropy3 s ℓ₀ hℓ₀ (syrFixedSliceLawC c s n S)) ∧
    (∀ (c : ℤ), c % 3 ≠ 0 → ∀ (s n S : ℕ), 6600 ≤ n →
      2 * n ≤ S → S ≤ 2 * n + n / 20 → 2 * n ≤ s →
      (1 / 2500 : ℝ) * (n : ℝ) ≤
        ∑ ℓ ∈ Finset.Ico ((11 * n) / 10) (2 * n),
          if h : ℓ + 1 ≤ s then pairCap3 s ℓ h (syrFixedSliceLawC c s n S) else 0) ∧
    (syrFixedSliceLawC 5 2 1 2 8 = 1 ∧
      syrAffineBlockC 3 2 [1, 3] = syrAffineBlockC 3 2 [3, 1] ∧
      syrAffineBlockC 5 2 [1, 3] ≠ syrAffineBlockC 5 2 [3, 1] ∧
      (∀ x ∈ fiveTrapSet, syrOddStepC 5 x ∈ fiveTrapSet)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ hc s k n S hk => marginal3_syrFixedSliceLawC hc s k n S hk,
   fun _ hc _ _ _ hn hS hs => syrAffineBlockC_injOn_central_slice hc hn hS hs,
   fun c s n S k hk => syracuse_fixed_slice_sumset_bound_odd_c c s n S k hk,
   fun _ hc _ _ _ _ hℓ₀ hn hnS hS hs =>
     (syracuse_fixed_slice_condEntropy_ge_odd_c hc hℓ₀ hn hnS hS hs).2,
   fun _ hc _ _ _ hn hSlo hShi hs =>
     syracuse_fixed_slice_additive_pair_depth_odd_c hc hn hSlo hShi hs,
   ⟨fixed_slice_five_trap_and_c3_sharpness_witness.1.1,
    fixed_slice_five_trap_and_c3_sharpness_witness.2.2.2.2.1,
    fixed_slice_five_trap_and_c3_sharpness_witness.2.2.2.2.2,
    fixed_slice_five_trap_and_c3_sharpness_witness.1.2.2.2⟩,
   ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCSyracuseFixedSliceAdditiveWindowCore

/- APAF Bioinformatics | OddCSyracuseFixedSliceAdditiveWindowCore.lean | Approved | 2026-12-26 -/
