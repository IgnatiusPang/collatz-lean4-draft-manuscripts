/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.Swap3MeanderTransferOperatorCore
import CollatzAnalytic.DualSyracuseMultiScaleFlatteningCore
import CollatzAnalytic.AboveValleyFiberAmplificationCore
import CollatzAnalytic.CycleIntegralPlusOneHeightCore

/-!
# Campaign 30 Structural Bridges: Chained Bi-Radix Transport Across Tier 3C & Tier 3A

Unifies the Campaign 30 formalisations (`Tracks 30A, 30B, 30C` and `Novel N21, N22, N23`):
1. **`campaign30_swap3_transfer_operator_and_dual_valuation_contraction` (`Track 30A` + `P1-2`):**
   Exact 1D `(r, a)` Markov transfer-operator factorisation `swap3Avg L ξ = swap3TransferDP L ξ / |ballotWords L|`,
   width-`2` Brownian-meander boundary-strip cardinality bound (`≤ 2`), `< 43 / 50` single-step
   dual-valuation row contraction on the meander-cushioned interior outside `3 ∣ srem`, and bulk
   constant-`Z` coupling to `GeneralKConstantZBulkUniquenessCore`.
2. **`campaign30_dual_syracuse_swap_hypercube_and_above_valley_horizon_split` (`Track 30B` + `P1-1`):**
   Bi-radix `2`-adic / `3`-adic adjacent halving-swap shift duality (`DE-0091`), multi-scale triadic
   depth reduction (`v₃(η) = d ↦ s - d`) onto suffix `ks.drop d`, `2^m` dual `3`-adic swap-hypercube
   DFT envelope `norm_dftZMod3_syrSlice_le_syrSwapCosAvg`, and short-horizon (`t ≤ L ⟹ ≤ 2 ^ (L + 1)`)
   prefix split on `AboveValleyReach y`.
3. **`campaign30_cycle_mod18_backward_transport_and_f1_refutation` (`Track 30C` + `P2-3` + `P1-3`):**
   Non-scale-invariant integral `+1` dynamical cycle height `H_{+1}` (`mod 18` + `mod 54`),
   parity-to-mod-`6` cycle bijection, bottom-band `1 mod 4` extinction, backward peak excursion
   `16 * x_min - 1 ≤ 3 * x t` at `x_min ≡ 7 (mod 18)`, and explicit refutation of all three
   positive odd `F1` (`3x - 1`) cycles (`min = 1, 5, 17`).
-/

namespace CollatzAnalytic.Campaign30ChainedBiRadixTransport

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.Tier3ASharpenedFrontierAndSyracuseLock
open CollatzAnalytic.AboveValleyFiberAmplificationCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.DualSyracuseMultiScaleFlatteningCore
open CollatzAnalytic.CycleIntegralPlusOneHeightCore

/-! ## Short-Horizon (`t ≤ L ⟹ ≤ 2 ^ (L + 1)`) Above-Valley Prefix Split -/

/-- `n` reaches `y` in `t ≤ L` `iterShortcut` steps without dropping strictly below `y`. -/
def AboveValleyReachWithin (L y n : ℕ) : Prop :=
  ∃ t ≤ L, iterShortcut t n = y ∧ ∀ s ≤ t, y ≤ iterShortcut s n

/-- `n` reaches `y` without dropping strictly below `y`, strictly beyond horizon `L` (`t > L`). -/
def AboveValleyReachBeyond (L y n : ℕ) : Prop :=
  AboveValleyReach y n ∧ ¬ AboveValleyReachWithin L y n

private lemma shortcutStep_inj_of_mod2 {a b : ℕ} (hstep : shortcutStep a = shortcutStep b)
    (hmod : a % 2 = b % 2) : a = b := by
  unfold shortcutStep at hstep
  split_ifs at hstep with ha hb <;> omega

private lemma iterShortcut_inj_of_parityVec :
    ∀ (t a b : ℕ), iterShortcut t a = iterShortcut t b → parityVec t a = parityVec t b → a = b
  | 0, a, b, hit, _ => hit
  | t + 1, a, b, hit, hpar => by
    simp only [parityVec, List.cons.injEq] at hpar
    have hmod : a % 2 = b % 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all
    exact shortcutStep_inj_of_mod2
      (iterShortcut_inj_of_parityVec t (shortcutStep a) (shortcutStep b) hit hpar.2) hmod

private lemma sigma_fin_bool_apply_eq {L : ℕ} :
    ∀ {p₁ p₂ : (t : Fin (L + 1)) × (Fin t.1 → Bool)} (_ : p₁ = p₂)
      (i : ℕ) (h1 : i < p₁.1.1) (h2 : i < p₂.1.1),
      p₁.2 ⟨i, h1⟩ = p₂.2 ⟨i, h2⟩ := by
  intro p₁ p₂ h i h1 h2; subst h; rfl

/-- **Short-Horizon Above-Valley Prefix Split (`Track 30B`):**
for every strict-valley target `y`, horizon `L`, and bound `X`, at most `2 ^ (L + 1)` integers
in `[1, X]` lie in `AboveValleyReachWithin L y`, partitioning `AboveValleyReach y ∩ [1, X]`
cleanly into short-horizon (`≤ L`) plus post-horizon (`> L`) fibers. -/
theorem card_aboveValleyReachWithin_le_two_pow_and_split (L y X : ℕ) :
    ((Finset.Icc 1 X).filter (AboveValleyReachWithin L y)).card ≤ 2 ^ (L + 1) ∧
    ((Finset.Icc 1 X).filter (AboveValleyReach y)).card =
      ((Finset.Icc 1 X).filter (AboveValleyReachWithin L y)).card +
      ((Finset.Icc 1 X).filter (AboveValleyReachBeyond L y)).card := by
  classical
  let Within := (Finset.Icc 1 X).filter (AboveValleyReachWithin L y)
  let Keys : Finset ((t : Fin (L + 1)) × (Fin t.1 → Bool)) := Finset.univ
  have hwithin_le : Within.card ≤ Keys.card := by
    have hinj : ∃ f : ℕ → (t : Fin (L + 1)) × (Fin t.1 → Bool),
        (∀ n ∈ Within, f n ∈ Keys) ∧ Set.InjOn f Within := by
      let tOf : ℕ → Fin (L + 1) := fun n =>
        if hn : AboveValleyReachWithin L y n then
          ⟨Nat.find hn, Nat.lt_succ_of_le (Nat.find_spec hn).1⟩
        else ⟨0, Nat.zero_lt_succ L⟩
      let wOf : (n : ℕ) → Fin (tOf n).1 → Bool := fun n i =>
        (parityVec (tOf n).1 n)[i.1]'(by rw [parityVec_length]; exact i.2)
      refine ⟨fun n => ⟨tOf n, wOf n⟩, fun n _ => Finset.mem_univ _, fun n₁ hn₁ n₂ hn₂ heq => ?_⟩
      have h1 : AboveValleyReachWithin L y n₁ := (Finset.mem_filter.mp hn₁).2
      have h2 : AboveValleyReachWithin L y n₂ := (Finset.mem_filter.mp hn₂).2
      have ht_eq : tOf n₁ = tOf n₂ := congrArg Sigma.fst heq
      have hlen_eq : (tOf n₁).1 = (tOf n₂).1 := congrArg Fin.val ht_eq
      have hpar_eq : parityVec (tOf n₁).1 n₁ = parityVec (tOf n₂).1 n₂ := by
        refine List.ext_getElem (by rw [parityVec_length, parityVec_length, hlen_eq]) fun i hi1 hi2 => ?_
        have hi_t1 : i < (tOf n₁).1 := by simpa [parityVec_length] using hi1
        have hi_t2 : i < (tOf n₂).1 := by simpa [parityVec_length] using hi2
        exact sigma_fin_bool_apply_eq heq i hi_t1 hi_t2
      have hy1 : iterShortcut (tOf n₁).1 n₁ = y := by
        have ht1 : tOf n₁ = ⟨Nat.find h1, Nat.lt_succ_of_le (Nat.find_spec h1).1⟩ := by simp [tOf, h1]
        rw [ht1]; exact (Nat.find_spec h1).2.1
      have hy2 : iterShortcut (tOf n₂).1 n₂ = y := by
        have ht2 : tOf n₂ = ⟨Nat.find h2, Nat.lt_succ_of_le (Nat.find_spec h2).1⟩ := by simp [tOf, h2]
        rw [ht2]; exact (Nat.find_spec h2).2.1
      rw [← hlen_eq] at hy2 hpar_eq
      exact iterShortcut_inj_of_parityVec (tOf n₁).1 n₁ n₂ (hy1.trans hy2.symm) hpar_eq
    rcases hinj with ⟨f, hf_mem, hf_inj⟩
    exact Finset.card_le_card_of_injOn f hf_mem hf_inj
  have hkeys_card : Keys.card ≤ 2 ^ (L + 1) := by
    have hcard_eq : Keys.card = ∑ t : Fin (L + 1), 2 ^ t.1 := by
      change Fintype.card ((t : Fin (L + 1)) × (Fin t.1 → Bool)) = _
      rw [Fintype.card_sigma]
      refine Finset.sum_congr rfl fun t _ => by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hgeom : ∀ N : ℕ, (∑ t : Fin N, 2 ^ t.1) ≤ 2 ^ N := by
      intro N; induction N with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc, Fin.val_last, pow_succ]
        simp only [Fin.val_castSucc]; have := ih; omega
    exact hcard_eq ▸ hgeom (L + 1)
  refine ⟨le_trans hwithin_le hkeys_card, ?_⟩
  have heq_part : ((Finset.Icc 1 X).filter (AboveValleyReach y)) =
      ((Finset.Icc 1 X).filter (AboveValleyReachWithin L y)) ∪
      ((Finset.Icc 1 X).filter (AboveValleyReachBeyond L y)) := by
    ext n; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hn, hreach⟩
      by_cases hw : AboveValleyReachWithin L y n
      · exact Or.inl ⟨hn, hw⟩
      · exact Or.inr ⟨hn, hreach, hw⟩
    · rintro (⟨hn, t, _, ht, hpre⟩ | ⟨hn, hr, _⟩)
      · exact ⟨hn, t, ht, hpre⟩
      · exact ⟨hn, hr⟩
  have hdisj : Disjoint ((Finset.Icc 1 X).filter (AboveValleyReachWithin L y))
      ((Finset.Icc 1 X).filter (AboveValleyReachBeyond L y)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter, AboveValleyReachBeyond] at h1 h2
    exact h2.2.2 h1.2
  rw [heq_part, Finset.card_union_of_disjoint hdisj]

/-! ## Campaign 30 Principal Declarations (`3` Audited Theorems) -/

/-- **Campaign 30 Principal Declaration 1 (`Track 30A` + `Novel N21` + `P1-2`):**
Unifies the exact 1D `(r, a)` transfer-operator factorisation of `swap3Avg L ξ`, the width-`2`
meander-boundary strip cardinality bound, the `< 43 / 50` single-step dual-valuation row contraction
outside `3 ∣ srem`, and bulk constant-`Z` coupling to `GeneralKConstantZBulkUniquenessCore`. -/
theorem campaign30_swap3_transfer_operator_and_dual_valuation_contraction :
    (∀ (L : ℕ) (ξ : ZMod (2 ^ L)), swap3Avg L ξ = swap3TransferDP L ξ / ((ballotWords L).card : ℝ)) ∧
    (∀ r : ℕ, ((Finset.range (3 * r + 3)).filter
      (fun a => 2 ^ (3 * r) < 3 ^ a ∧ 3 ^ a ≤ 2 ^ (3 * r + 2))).card ≤ 2) ∧
    (∀ {L r a : ℕ}, 3 * r < L → IsMeanderCushionedInterior r a → ∀ (ξ : ZMod (2 ^ L)),
      ¬ ((3 : ℤ) ∣ srem (L - 3 * r) (proj3Residue L ξ r a)) →
      (∑ a' ∈ Finset.range (L + 1), swap3StepMat L ξ r a a') / 8 ≤ (43 / 50 : ℝ)) ∧
    (∀ {L k r a : ℕ}, 3 * r < L → a ≤ 3 * r → 4 * (L + r + 2) < 2 ^ (L - 3 * r) →
      20 * |srem (L - 3 * r) (proj3Residue L (-((k : ℕ) : ZMod (2 ^ L))) r a)| ≤ (2 : ℤ) ^ (L - 3 * r) →
      let L' := L + r + 2
      let r' := 2 * r + 1
      let a' := a + 1
      (proj3Residue L (-((k : ℕ) : ZMod (2 ^ L))) r a).val = (gridResidue L' k r' a').val ∧
      srem (L - 3 * r) (proj3Residue L (-((k : ℕ) : ZMod (2 ^ L))) r a) = srem (L' - 2 * r') (gridResidue L' k r' a') ∧
      IsBadGridPoint L' k r' a' ∧
      (¬ (3 ^ a' ∣ k) → zGrid L' k r' a' ≠ -(k : ℤ)) ∧
      (k % 2 = 0 → ∀ v : ℕ, |zGrid L' k r' a'| ≠ (3 : ℤ) ^ v) ∧
      (∀ {w u : ℕ}, k = 2 ^ w * 3 ^ u → u < a' → ∀ v : ℕ, |zGrid L' k r' a'| ≠ (3 : ℤ) ^ v) ∧
      (∀ {r₂ a₂ v₁ v₂ : ℕ}, IsBadGridPoint L' k r₂ a₂ → a₂ ≤ 2 * r₂ → 4 * L' < 2 ^ (L' - 2 * r₂) →
        |zGrid L' k r' a'| = (3 : ℤ) ^ v₁ → |zGrid L' k r₂ a₂| = (3 : ℤ) ^ v₂ →
        v₁ = v₂ ∧ zGrid L' k r' a' = zGrid L' k r₂ a₂)) :=
  ⟨swap3Avg_eq_transfer_dp,
   meanderBoundaryStrip_card_le_two,
   fun hrL hcush ξ hndvd3 => dual_valuation_row_sum_le_43_div_50 hrL hcush ξ hndvd3,
   fun hrL ha hbulk hbad => noncontracting_bulk_row_constant_z_coupling hrL ha hbulk hbad⟩

/-- **Campaign 30 Principal Declaration 2 (`Track 30B` + `Novel N22` + `P1-1`):**
Unifies bi-radix adjacent halving-swap shift duality (`DE-0091`), multi-scale triadic depth reduction
(`v₃(η) = d ↦ s - d`), the `2^m` dual `3`-adic swap-hypercube DFT envelope, and the short-horizon
(`t ≤ L ⟹ ≤ 2 ^ (L + 1)`) `AboveValleyReach` prefix split. -/
theorem campaign30_dual_syracuse_swap_hypercube_and_above_valley_horizon_split :
    (∀ {s : ℕ} (r : ℕ) (hr : 2 * r + 1 < s) (ks : Fin s → ℕ),
      let preS := (List.ofFn (fun j : Fin (2 * r) => ks ⟨j.1, by omega⟩)).sum
      let sufS := (List.ofFn (fun j : Fin (s - 2 - 2 * r) => ks ⟨2 * r + 2 + j.1, by omega⟩)).sum
      let S := (List.ofFn ks).sum
      ((syrNumC (List.ofFn (swapHalvingPair r ks)) : ℤ) - (syrNumC (List.ofFn ks) : ℤ) =
          (3 : ℤ) ^ (s - 2 - 2 * r) * (2 : ℤ) ^ preS *
            ((2 : ℤ) ^ ks ⟨2 * r + 1, hr⟩ - (2 : ℤ) ^ ks ⟨2 * r, by omega⟩)) ∧
      (forwardSyrZMod s (List.ofFn (swapHalvingPair r ks)) 0 - forwardSyrZMod s (List.ofFn ks) 0 =
          (3 : ZMod (3 ^ s)) ^ (s - 2 - 2 * r) * ((2 : ZMod (3 ^ s)) ^ sufS)⁻¹ *
            (((2 : ZMod (3 ^ s)) ^ ks ⟨2 * r, by omega⟩)⁻¹ - ((2 : ZMod (3 ^ s)) ^ ks ⟨2 * r + 1, hr⟩)⁻¹)) ∧
      (-((inv3ZMod S) ^ s * (syrNumC (List.ofFn (swapHalvingPair r ks)) : ZMod (2 ^ S))) -
          (-((inv3ZMod S) ^ s * (syrNumC (List.ofFn ks) : ZMod (2 ^ S)))) =
          -((inv3ZMod S) ^ (2 + 2 * r) * (2 : ZMod (2 ^ S)) ^ preS *
            ((2 : ZMod (2 ^ S)) ^ ks ⟨2 * r + 1, hr⟩ - (2 : ZMod (2 ^ S)) ^ ks ⟨2 * r, by omega⟩)))) ∧
    (∀ {s d : ℕ}, d ≤ s → ∀ (η₀ : ℕ) (ks : List ℕ), ks.length = s →
      eZMod3 s (((3 ^ d * η₀ : ℕ) : ZMod (3 ^ s)) * forwardSyrZMod s ks 0) =
        eZMod3 (s - d) ((η₀ : ZMod (3 ^ (s - d))) * forwardSyrZMod (s - d) (ks.drop d) 0)) ∧
    (∀ (s S B : ℕ), 0 < (syrCompSlice s S B).card → ∀ η : ZMod (3 ^ s),
      ‖dftZMod3 s (syrSliceProb s S B) η‖ ≤ syrSwapCosAvg s S B η) ∧
    (∀ (L y X : ℕ),
      ((Finset.Icc 1 X).filter (AboveValleyReachWithin L y)).card ≤ 2 ^ (L + 1) ∧
      ((Finset.Icc 1 X).filter (AboveValleyReach y)).card =
        ((Finset.Icc 1 X).filter (AboveValleyReachWithin L y)).card +
        ((Finset.Icc 1 X).filter (AboveValleyReachBeyond L y)).card) :=
  ⟨fun r hr ks => biradix_halving_swap_shift_duality r hr ks,
   fun hd η₀ ks hlen => eZMod3_mul_three_pow_forwardSyr_eq_drop hd η₀ ks hlen,
   norm_dftZMod3_syrSlice_le_syrSwapCosAvg,
   card_aboveValleyReachWithin_le_two_pow_and_split⟩

/-- **Campaign 30 Principal Declaration 3 (`Track 30C` + `Novel N23` + `P2-3` + `P1-3`):**
Unifies the autonomous parity-to-mod-`6` cycle bijection, non-scale-invariant integral `+1`
dynamical height (`mod 18` + `mod 54`), bottom-band `1 mod 4` extinction, backward peak excursion
`16 * x_min - 1 ≤ 3 * x t`, and the explicit refutation of all three positive `F1` (`3x - 1`) cycles. -/
theorem campaign30_cycle_mod18_backward_transport_and_f1_refutation :
    (∀ {x₀ S : ℕ}, 1 ≤ x₀ → 1 ≤ S → iterShortcut S x₀ = x₀ → (∀ t : ℕ, iterShortcut t x₀ ≠ 1) →
      ∃ (x_min P m : ℕ) (_hm : 2 ≤ m) (x a : Fin m → ℕ),
        7 ≤ x_min ∧ m < P ∧ P ≤ S ∧ (∑ t : Fin m, a t) = P ∧
        (∀ t : Fin m, x_min ≤ x t ∧ 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1) ∧
        ((Finset.univ.filter (fun t : Fin m => x t % 6 = 1)).card =
          (Finset.univ.filter (fun t : Fin m => a t % 2 = 0)).card) ∧
        (m + (Finset.univ.filter (fun t : Fin m => x t % 18 = 1 ∨ x t % 18 = 13)).card +
            2 * (Finset.univ.filter (fun t : Fin m => x t % 18 = 5)).card +
            3 * (Finset.univ.filter (fun t : Fin m => x t % 18 = 7)).card ≤ P) ∧
        (∀ t : Fin m, x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ % 54 = 25 →
          7 ≤ a ⟨(t.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩ + a t) ∧
        (∀ t : Fin m, 3 * x t + 1 < 4 * x_min → x t % 4 = 3) ∧
        (x_min % 18 = 7 → ∃ t : Fin m, 16 * x_min - 1 ≤ 3 * x t)) ∧
    ((let x₁ : Fin 1 → ℕ := ![1]
      let a₁ : Fin 1 → ℕ := ![1]
      (∀ t : Fin 1, 2 ^ (a₁ t) * x₁ ⟨(t.1 + 1) % 1, Nat.mod_lt _ (by decide)⟩ = 3 * x₁ t - 1) ∧
        (∑ t : Fin 1, a₁ t) < 1 + ∑ t : Fin 1, mod18ExcessFloor (x₁ t)) ∧
     (let x₂ : Fin 2 → ℕ := ![5, 7]
      let a₂ : Fin 2 → ℕ := ![1, 2]
      (∀ t : Fin 2, 2 ^ (a₂ t) * x₂ ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ = 3 * x₂ t - 1) ∧
        (∑ t : Fin 2, a₂ t) < 2 + ∑ t : Fin 2, mod18ExcessFloor (x₂ t)) ∧
     (let x₃ : Fin 7 → ℕ := ![17, 25, 37, 55, 41, 61, 91]
      let a₃ : Fin 7 → ℕ := ![1, 1, 1, 2, 1, 1, 4]
      (∀ t : Fin 7, 2 ^ (a₃ t) * x₃ ⟨(t.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ = 3 * x₃ t - 1) ∧
        (∑ t : Fin 7, a₃ t) < 7 + ∑ t : Fin 7, mod18ExcessFloor (x₃ t) ∧
        x₃ ⟨1, by decide⟩ % 54 = 25 ∧ a₃ ⟨6, by decide⟩ + a₃ ⟨0, by decide⟩ < 7)) :=
  ⟨fun hx₀ hS hcyc hno1 => autonomous_cycle_integral_plus_one_height_and_excursion hx₀ hS hcyc hno1,
   f1_three_cycles_violate_mod18_height⟩

end CollatzAnalytic.Campaign30ChainedBiRadixTransport

-- APAF Bioinformatics | Campaign30ChainedBiRadixTransport.lean | Approved | 2026-12-11
