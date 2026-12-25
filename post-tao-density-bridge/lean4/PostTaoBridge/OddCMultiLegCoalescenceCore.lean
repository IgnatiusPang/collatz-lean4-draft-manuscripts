/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCHalvingTupleTransferBase

/-!
# Odd-`c` Multi-Leg Coalescence, Cylinder-Event Invariance, & Sharp `3 ∤ c` Fiber Core (`#233`)

Ports `MultiLegKorecPreExhaustionRelay.lean` to odd `c ≥ 1` (`c % 3 ≠ 0` where sharp cancellation
applies) on top of `OddCHalvingTupleTransferBase` (`#231`), staying strictly decoupled from
`OddCModularTwistedTransferCore`:
1. Reusable shared helpers: `syrHalvingTupleC_take`, `iterate_syrOddStepC_odd`,
   `dyadic_shell_halving_tuple_uniform_discrepancy_odd_c`,
   `oddDyadicShell_syrHalvingTupleC_pred_card_eq`, and
   `oddDyadicShell_syrHalvingTupleC_pred_not_card_eq`.
2. Sharp `3 ∤ c` cancellation (`modEq_cancel_left_three_pow`) eliminating `c`-inflation from
   `#231`'s pointwise `L^∞` fiber bound (`syracuse_pointwise_fiber_bound_odd_c_sharp`).
3. Full odd-`c` port of `syracuseTupleCC_injective_of_length_and_sum_eq`,
   `syracuseTupleCC_prefix_drift_archimedean_bound`,
   `same_k_collision_implies_three_pow_div_and_unique_partner_odd_c`,
   `mod_three_pow_collision_pairs_pigeonhole_bound_odd_c`, and
   `pre_exhaustion_slice_coalescence_contraction_bridge_odd_c`.
-/

namespace PostTaoBridge.OddCMultiLegCoalescenceCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracusePreExhaustionCoalescence
open PostTaoBridge.MultiLegKorecPreExhaustionRelay
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.OddCHalvingTupleTransferBase

/-! ## 1. Reusable Shared Helpers & Cylinder-Event Invariance -/

lemma syrHalvingTupleC_take (c t j x : ℕ) (hj : j ≤ t) :
    (syrHalvingTupleC c t x).take j = syrHalvingTupleC c j x := by
  induction t generalizing j x with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    rfl
  | succ t ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [syrHalvingTupleC, List.take_succ_cons]
      exact congrArg (List.cons _) (ih j (syrOddStepC c x) (Nat.le_of_succ_le_succ hj))

lemma iterate_syrOddStepC_odd (c t x : ℕ) (hx : 1 ≤ x) (hodd : x % 2 = 1) :
    (Nat.iterate (syrOddStepC c) t x) % 2 = 1 := by
  induction t generalizing x with
  | zero => simpa using hodd
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih (syrOddStepC c x) (syrOddStepC_pos hx) (syrOddStepC_odd hx)

/-- Odd-`c` uniform dyadic-shell cylinder count and exact `2^(-K)` ratio (`ks.sum ≤ k - 2`). -/
theorem dyadic_shell_halving_tuple_uniform_discrepancy_odd_c
    {c k : ℕ} (hc_odd : c % 2 = 1) (hk : 2 ≤ k) (ks : List ℕ)
    (hpos : ∀ a ∈ ks, 1 ≤ a) (hK : ks.sum ≤ k - 2) :
    let K := ks.sum
    let hits := (oddDyadicShell k).filter (fun x => syrHalvingTupleC c ks.length x = ks)
    hits.card = 2 ^ (k - 2 - K) ∧
    (hits.card : ℝ) / ((oddDyadicShell k).card : ℝ) = (2 : ℝ) ^ (-(K : ℝ)) := by
  intro K hits
  have hm : 1 ≤ k - 1 := by omega
  have hkm : k - 1 + 1 = k := by omega
  have hcard_eq : hits.card =
      ((oddDyadicShell k).filter (fun x => syrHalvingTuple ks.length x = ks)).card := by
    have h := oddDyadicShell_syrHalvingTupleC_card_eq (c := c) (m := k - 1) hc_odd hm ks (by omega)
    simpa only [hits, hkm] using h
  have hdisc := dyadic_shell_halving_tuple_uniform_discrepancy k hk ks hpos hK
  refine ⟨hcard_eq.trans hdisc.2.1, ?_⟩
  rw [hcard_eq]
  exact hdisc.2.2.1

/-- Exact cardinality invariance on `oddDyadicShell (m + 1)` for any predicate on halving tuples
whose true instances all satisfy `ks.sum ≤ m - 1`. -/
theorem oddDyadicShell_syrHalvingTupleC_pred_card_eq
    {c m j : ℕ} (hc_odd : c % 2 = 1) (hm : 1 ≤ m) (P : List ℕ → Prop)
    (hsupp : ∀ ks : List ℕ, ks.length = j → (∀ a ∈ ks, 1 ≤ a) → P ks → ks.sum ≤ m - 1) :
    ((oddDyadicShell (m + 1)).filter (fun x => P (syrHalvingTupleC c j x))).card =
      ((oddDyadicShell (m + 1)).filter (fun x => P (syrHalvingTuple j x))).card := by
  let S := oddDyadicShell (m + 1)
  let W := (posTuplesLe j (m - 1)).filter P
  have hpart : ∀ (f : ℕ → List ℕ),
      (∀ x ∈ S, (f x).length = j ∧ (∀ a ∈ f x, 1 ≤ a)) →
      S.filter (fun x => P (f x)) = W.biUnion (fun ks => S.filter (fun x => f x = ks)) := by
    intro f hf
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, W, posTuplesLe_mem_iff]
    constructor
    · rintro ⟨hx, hPx⟩
      obtain ⟨hl, hp⟩ := hf x hx
      exact ⟨f x, ⟨⟨hl, hp, hsupp (f x) hl hp hPx⟩, hPx⟩, hx, rfl⟩
    · rintro ⟨ks, ⟨_, hPks⟩, hx, heq⟩
      rw [heq]; exact ⟨hx, hPks⟩
  have hdisj : ∀ (f : ℕ → List ℕ),
      Set.PairwiseDisjoint (W : Set (List ℕ)) (fun ks => S.filter (fun x => f x = ks)) := by
    intro f ks₁ _ ks₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hpart (syrHalvingTupleC c j) (fun x hx => by
        dsimp only [S, oddDyadicShell] at hx
        rw [Finset.mem_filter, Finset.mem_Ico] at hx
        exact ⟨syrHalvingTupleC_length c j x,
          syrHalvingTupleC_pos hc_odd (le_trans (Nat.one_le_pow _ _ (by decide)) hx.1.1) hx.2⟩),
      hpart (syrHalvingTuple j) (fun x hx => by
        dsimp only [S, oddDyadicShell] at hx
        rw [Finset.mem_filter, Finset.mem_Ico] at hx
        exact ⟨syrHalvingTuple_length j x,
          syrHalvingTuple_pos (le_trans (Nat.one_le_pow _ _ (by decide)) hx.1.1) hx.2⟩),
      Finset.card_biUnion (hdisj _), Finset.card_biUnion (hdisj _)]
  refine Finset.sum_congr rfl fun ks hks => ?_
  rw [Finset.mem_filter, posTuplesLe_mem_iff] at hks
  rw [← hks.1.1]
  exact oddDyadicShell_syrHalvingTupleC_card_eq hc_odd hm ks hks.1.2.2

/-- Complement invariance corollary for events whose negated good event stays inside `ks.sum ≤ m - 1`. -/
theorem oddDyadicShell_syrHalvingTupleC_pred_not_card_eq
    {c m j : ℕ} (hc_odd : c % 2 = 1) (hm : 1 ≤ m) (P : List ℕ → Prop)
    (hsupp : ∀ ks : List ℕ, ks.length = j → (∀ a ∈ ks, 1 ≤ a) → P ks → ks.sum ≤ m - 1) :
    ((oddDyadicShell (m + 1)).filter (fun x => ¬ P (syrHalvingTupleC c j x))).card =
      ((oddDyadicShell (m + 1)).filter (fun x => ¬ P (syrHalvingTuple j x))).card := by
  have hc1 := Finset.card_filter_add_card_filter_not
    (s := oddDyadicShell (m + 1)) (p := fun x => P (syrHalvingTupleC c j x))
  have hc2 := Finset.card_filter_add_card_filter_not
    (s := oddDyadicShell (m + 1)) (p := fun x => P (syrHalvingTuple j x))
  have heq := oddDyadicShell_syrHalvingTupleC_pred_card_eq hc_odd hm P hsupp
  omega

/-! ## 2. Sharp `3 ∤ c` Cancellation & `c`-Free Pointwise `L^∞` Fiber Bound -/

/-- Exact left cancellation modulo `3 ^ t` for every `c` with `3 ∤ c`. -/
lemma modEq_cancel_left_three_pow {c t a b : ℕ} (hc3 : c % 3 ≠ 0)
    (h : c * a ≡ c * b [MOD 3 ^ t]) : a ≡ b [MOD 3 ^ t] := by
  have hcop3 : Nat.Coprime 3 c :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega)
  have hcop : Nat.Coprime (3 ^ t) c := hcop3.pow_left t
  exact Nat.ModEq.cancel_left_of_coprime hcop h

/-- **Sharp `c`-Free Pointwise `L^∞` Odd-`c` Fiber Bound (`3 ∤ c`):**
Cancelling `c` modulo `3 ^ t` makes `qMap x = syracuseTupleC (syrHalvingTupleC c t x) / 3 ^ t`
injective on every fiber under `syracuseTupleC ks < M * 3 ^ t` alone (zero `c`-inflation in `M`). -/
theorem syracuse_pointwise_fiber_bound_odd_c_sharp
    {c : ℕ} (hc3 : c % 3 ≠ 0)
    (S_slice Y_bad : Finset ℕ) (t S M : ℕ) (_hM : 1 ≤ M)
    (hS_pos : ∀ x ∈ S_slice, 1 ≤ x)
    (hS_sum : ∀ x ∈ S_slice, (syrHalvingTupleC c t x).sum = S)
    (hS_lt : ∀ x ∈ S_slice, syracuseTupleC (syrHalvingTupleC c t x) < M * 3 ^ t) :
    (∀ y : ℕ, (S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y)).card ≤ M) ∧
    (S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x ∈ Y_bad)).card ≤ M * Y_bad.card := by
  have hfib : ∀ y : ℕ, (S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y)).card ≤ M := by
    intro y
    let qMap : ℕ → ℕ := fun x => syracuseTupleC (syrHalvingTupleC c t x) / 3 ^ t
    have hmaps : ∀ x ∈ S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y),
        qMap x ∈ Finset.range M := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ t)).mpr (hS_lt x hx.1)
    have hinj : ∀ x₁ ∈ S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y),
        ∀ x₂ ∈ S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y),
        qMap x₁ = qMap x₂ → x₁ = x₂ := by
      intro x₁ hx₁ x₂ hx₂ hq
      rw [Finset.mem_filter] at hx₁ hx₂
      have haff1 := syracuse_tuple_affine_eq_c c t x₁ (hS_pos x₁ hx₁.1)
      have haff2 := syracuse_tuple_affine_eq_c c t x₂ (hS_pos x₂ hx₂.1)
      rw [hS_sum x₁ hx₁.1, hx₁.2] at haff1
      rw [hS_sum x₂ hx₂.1, hx₂.2] at haff2
      have hmod_c : c * syracuseTupleC (syrHalvingTupleC c t x₁) ≡
          c * syracuseTupleC (syrHalvingTupleC c t x₂) [MOD 3 ^ t] := by
        unfold syracuseTupleCC at haff1 haff2
        have h1 : (c * syracuseTupleC (syrHalvingTupleC c t x₁)) % 3 ^ t = (2 ^ S * y) % 3 ^ t := by
          have hm := congrArg (fun z => z % 3 ^ t) haff1
          simpa [Nat.mul_add_mod] using hm.symm
        have h2 : (c * syracuseTupleC (syrHalvingTupleC c t x₂)) % 3 ^ t = (2 ^ S * y) % 3 ^ t := by
          have hm := congrArg (fun z => z % 3 ^ t) haff2
          simpa [Nat.mul_add_mod] using hm.symm
        exact h1.trans h2.symm
      have hmod : syracuseTupleC (syrHalvingTupleC c t x₁) % 3 ^ t =
          syracuseTupleC (syrHalvingTupleC c t x₂) % 3 ^ t :=
        modEq_cancel_left_three_pow hc3 hmod_c
      have hC_eq : syracuseTupleC (syrHalvingTupleC c t x₁) =
          syracuseTupleC (syrHalvingTupleC c t x₂) := by
        calc syracuseTupleC (syrHalvingTupleC c t x₁)
            = syracuseTupleC (syrHalvingTupleC c t x₁) / 3 ^ t * 3 ^ t +
                syracuseTupleC (syrHalvingTupleC c t x₁) % 3 ^ t := (Nat.div_add_mod' _ _).symm
          _ = qMap x₂ * 3 ^ t + syracuseTupleC (syrHalvingTupleC c t x₂) % 3 ^ t := by
              change qMap x₁ * 3 ^ t + syracuseTupleC (syrHalvingTupleC c t x₁) % 3 ^ t = _
              rw [hq, hmod]
          _ = syracuseTupleC (syrHalvingTupleC c t x₂) := Nat.div_add_mod' _ _
      have hCC_eq : syracuseTupleCC c (syrHalvingTupleC c t x₁) =
          syracuseTupleCC c (syrHalvingTupleC c t x₂) := by
        unfold syracuseTupleCC; rw [hC_eq]
      have h3x : 3 ^ t * x₁ = 3 ^ t * x₂ := by
        calc 3 ^ t * x₁ = 2 ^ S * y - syracuseTupleCC c (syrHalvingTupleC c t x₁) := by omega
          _ = 2 ^ S * y - syracuseTupleCC c (syrHalvingTupleC c t x₂) := by rw [hCC_eq]
          _ = 3 ^ t * x₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ t) h3x
    have hcard := Finset.card_le_card_of_injOn qMap hmaps hinj
    simpa [Finset.card_range] using hcard
  refine ⟨hfib, ?_⟩
  have hsub : S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x ∈ Y_bad) ⊆
      Y_bad.biUnion (fun y => S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_biUnion]
    exact ⟨Nat.iterate (syrOddStepC c) t x, hx.2, Finset.mem_filter.mpr ⟨hx.1, rfl⟩⟩
  calc (S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x ∈ Y_bad)).card
      ≤ (Y_bad.biUnion (fun y => S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ y ∈ Y_bad, (S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ Y_bad, M := Finset.sum_le_sum (fun y _ => hfib y)
    _ = M * Y_bad.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ## 3. Odd-`c` Port of `MultiLegKorecPreExhaustionRelay` -/

theorem syracuseTupleCC_injective_of_length_and_sum_eq
    {c : ℕ} (hc : 1 ≤ c) (u v : List ℕ)
    (hu : ∀ a ∈ u, 1 ≤ a) (hv : ∀ a ∈ v, 1 ≤ a)
    (hlen : u.length = v.length) (hsum : u.sum = v.sum)
    (heq : syracuseTupleCC c u = syracuseTupleCC c v) : u = v := by
  unfold syracuseTupleCC at heq
  exact syracuseTupleC_injective_of_length_and_sum_eq u v hu hv hlen hsum
    (Nat.eq_of_mul_eq_mul_left (by omega : 0 < c) heq)

theorem syracuseTupleCC_prefix_drift_archimedean_bound
    {c : ℕ} (hc : 1 ≤ c) (ks : List ℕ) (B : ℕ)
    (hdrift : ∀ j < ks.length, (ks.take j).sum ≤ 2 * j + B) :
    syracuseTupleCC c ks + c * (3 ^ ks.length * 2 ^ B) ≤ c * (4 ^ ks.length * 2 ^ B) ∧
      syracuseTupleCC c ks < c * (4 ^ ks.length * 2 ^ B) := by
  obtain ⟨hle, hlt⟩ := syracuseTupleC_prefix_drift_archimedean_bound ks B hdrift
  unfold syracuseTupleCC
  constructor
  · calc c * syracuseTupleC ks + c * (3 ^ ks.length * 2 ^ B)
        = c * (syracuseTupleC ks + 3 ^ ks.length * 2 ^ B) := by ring
      _ ≤ c * (4 ^ ks.length * 2 ^ B) := Nat.mul_le_mul_left c hle
  · exact Nat.mul_lt_mul_of_pos_left hlt (by omega)

theorem same_k_collision_implies_three_pow_div_and_unique_partner_odd_c
    {c : ℕ} (hc3 : c % 3 ≠ 0) (t x x' : ℕ) (hx : 1 ≤ x) (hx' : 1 ≤ x')
    (hcoll : Nat.iterate (syrOddStepC c) t x = Nat.iterate (syrOddStepC c) t x')
    (hsum : (syrHalvingTupleC c t x).sum = (syrHalvingTupleC c t x').sum) :
    syracuseTupleCC c (syrHalvingTupleC c t x) ≡
      syracuseTupleCC c (syrHalvingTupleC c t x') [MOD 3 ^ t] ∧
    syracuseTupleC (syrHalvingTupleC c t x) ≡
      syracuseTupleC (syrHalvingTupleC c t x') [MOD 3 ^ t] ∧
    (∀ x'' : ℕ, 1 ≤ x'' →
      Nat.iterate (syrOddStepC c) t x'' = Nat.iterate (syrOddStepC c) t x →
      syrHalvingTupleC c t x'' = syrHalvingTupleC c t x' → x'' = x') := by
  have h1 := syracuse_tuple_affine_eq_c c t x hx
  have h2 := syracuse_tuple_affine_eq_c c t x' hx'
  rw [hcoll, hsum] at h1
  have hmod_cc : syracuseTupleCC c (syrHalvingTupleC c t x) ≡
      syracuseTupleCC c (syrHalvingTupleC c t x') [MOD 3 ^ t] := by
    have hm1 : syracuseTupleCC c (syrHalvingTupleC c t x) % 3 ^ t =
        (2 ^ (syrHalvingTupleC c t x').sum * Nat.iterate (syrOddStepC c) t x') % 3 ^ t := by
      have hm := congrArg (fun z => z % 3 ^ t) h1
      simpa [Nat.mul_add_mod] using hm.symm
    have hm2 : syracuseTupleCC c (syrHalvingTupleC c t x') % 3 ^ t =
        (2 ^ (syrHalvingTupleC c t x').sum * Nat.iterate (syrOddStepC c) t x') % 3 ^ t := by
      have hm := congrArg (fun z => z % 3 ^ t) h2
      simpa [Nat.mul_add_mod] using hm.symm
    exact hm1.trans hm2.symm
  refine ⟨hmod_cc, modEq_cancel_left_three_pow hc3 hmod_cc, ?_⟩
  intro x'' hx'' hcoll'' hks''
  have h3 := syracuse_tuple_affine_eq_c c t x'' hx''
  rw [hcoll'', hcoll, hks''] at h3
  have h3x : 3 ^ t * x'' = 3 ^ t * x' := by omega
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ t) h3x

theorem mod_three_pow_collision_pairs_pigeonhole_bound_odd_c
    (G : Finset (List ℕ)) (t S M : ℕ) (hM : 1 ≤ M)
    (hpos : ∀ ks ∈ G, ∀ a ∈ ks, 1 ≤ a)
    (hlen : ∀ ks ∈ G, ks.length = t)
    (hsum : ∀ ks ∈ G, ks.sum = S)
    (hlt : ∀ ks ∈ G, syracuseTupleC ks < M * 3 ^ t) :
    ((G ×ˢ G).filter (fun p => syracuseTupleC p.1 ≡ syracuseTupleC p.2 [MOD 3 ^ t])).card ≤
      G.card * (2 * M - 1) ∧
    (∀ c : ℕ, c % 3 ≠ 0 →
      ((G ×ˢ G).filter (fun p =>
        syracuseTupleCC c p.1 ≡ syracuseTupleCC c p.2 [MOD 3 ^ t])).card ≤
          G.card * (2 * M - 1)) := by
  have hbase := mod_three_pow_collision_pairs_pigeonhole_bound G t S M hM hpos hlen hsum hlt
  refine ⟨hbase, fun c hc3 => ?_⟩
  have hsub : (G ×ˢ G).filter (fun p =>
      syracuseTupleCC c p.1 ≡ syracuseTupleCC c p.2 [MOD 3 ^ t]) ⊆
      (G ×ˢ G).filter (fun p => syracuseTupleC p.1 ≡ syracuseTupleC p.2 [MOD 3 ^ t]) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, modEq_cancel_left_three_pow hc3 hp.2⟩
  exact (Finset.card_le_card hsub).trans hbase

theorem pre_exhaustion_slice_coalescence_contraction_bridge_odd_c
    {c : ℕ} (hc3 : c % 3 ≠ 0)
    (S_slice Y_bad : Finset ℕ) (G : Finset (List ℕ)) (t S M W : ℕ)
    (hM : 1 ≤ M)
    (hS_pos : ∀ x ∈ S_slice, 1 ≤ x)
    (hS_word : ∀ x ∈ S_slice, syrHalvingTupleC c t x ∈ G)
    (hG_pos : ∀ ks ∈ G, ∀ a ∈ ks, 1 ≤ a)
    (hG_len : ∀ ks ∈ G, ks.length = t)
    (hG_sum : ∀ ks ∈ G, ks.sum = S)
    (hG_lt : ∀ ks ∈ G, syracuseTupleC ks < M * 3 ^ t)
    (hcyl : ∀ ks ∈ G, (S_slice.filter (fun x => syrHalvingTupleC c t x = ks)).card ≤ W) :
    ((S_slice ×ˢ S_slice).filter
        (fun p => Nat.iterate (syrOddStepC c) t p.1 = Nat.iterate (syrOddStepC c) t p.2)).card ≤
      W * (G.card * (2 * M - 1)) ∧
    ((S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x ∈ Y_bad)).card : ℝ) ^ 2 ≤
      (Y_bad.card : ℝ) * ((W * (G.card * (2 * M - 1)) : ℕ) : ℝ) := by
  let C_pairs := (S_slice ×ˢ S_slice).filter
    (fun p => Nat.iterate (syrOddStepC c) t p.1 = Nat.iterate (syrOddStepC c) t p.2)
  let G_pairs := (G ×ˢ G).filter (fun q => syracuseTupleC q.1 ≡ syracuseTupleC q.2 [MOD 3 ^ t])
  let fiber : List ℕ × List ℕ → Finset (ℕ × ℕ) :=
    fun q => C_pairs.filter (fun p => (syrHalvingTupleC c t p.1, syrHalvingTupleC c t p.2) = q)
  have hsub_union : C_pairs ⊆ G_pairs.biUnion fiber := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, C_pairs] at hp
    have hks1 := hS_word p.1 hp.1.1
    have hks2 := hS_word p.2 hp.1.2
    have hsum_eq := (hG_sum _ hks1).trans (hG_sum _ hks2).symm
    have hmod := (same_k_collision_implies_three_pow_div_and_unique_partner_odd_c
      hc3 t p.1 p.2 (hS_pos p.1 hp.1.1) (hS_pos p.2 hp.1.2) hp.2 hsum_eq).2.1
    rw [Finset.mem_biUnion]
    exact ⟨(syrHalvingTupleC c t p.1, syrHalvingTupleC c t p.2),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hks1, hks2⟩, hmod⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hp.1, hp.2⟩, rfl⟩⟩
  have hfiber_le : ∀ q ∈ G_pairs, (fiber q).card ≤ W := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, G_pairs] at hq
    let target := S_slice.filter (fun x => syrHalvingTupleC c t x = q.1)
    have hmaps : ∀ p ∈ fiber q, p.1 ∈ target := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, C_pairs, fiber] at hp
      exact Finset.mem_filter.mpr ⟨hp.1.1.1, (Prod.ext_iff.mp hp.2).1⟩
    have hinj : ∀ p ∈ fiber q, ∀ p' ∈ fiber q, p.1 = p'.1 → p = p' := by
      intro p hp p' hp' h1
      simp only [Finset.mem_filter, Finset.mem_product, C_pairs, fiber] at hp hp'
      have hsum_eq := (hG_sum _ (hS_word p.1 hp.1.1.1)).trans (hG_sum _ (hS_word p.2 hp.1.1.2)).symm
      have huniq := (same_k_collision_implies_three_pow_div_and_unique_partner_odd_c
        hc3 t p.1 p.2 (hS_pos p.1 hp.1.1.1) (hS_pos p.2 hp.1.1.2) hp.1.2 hsum_eq).2.2
      have hcoll' : Nat.iterate (syrOddStepC c) t p'.2 = Nat.iterate (syrOddStepC c) t p.1 := by
        rw [h1, ← hp'.1.2]
      have hks' : syrHalvingTupleC c t p'.2 = syrHalvingTupleC c t p.2 :=
        (Prod.ext_iff.mp hp'.2).2.trans (Prod.ext_iff.mp hp.2).2.symm
      exact Prod.ext h1 (huniq p'.2 (hS_pos p'.2 hp'.1.1.2) hcoll' hks').symm
    exact (Finset.card_le_card_of_injOn Prod.fst hmaps hinj).trans (hcyl q.1 hq.1.1)
  have hC_le : C_pairs.card ≤ W * (G.card * (2 * M - 1)) := by
    have h1 := Finset.card_le_card hsub_union
    have h2 := Finset.card_biUnion_le (s := G_pairs) (t := fiber)
    have h3 : ∑ q ∈ G_pairs, (fiber q).card ≤ ∑ _q ∈ G_pairs, W := Finset.sum_le_sum hfiber_le
    have h4 : (∑ _q ∈ G_pairs, W) = G_pairs.card * W := by rw [Finset.sum_const, smul_eq_mul]
    have h5 := (mod_three_pow_collision_pairs_pigeonhole_bound_odd_c G t S M hM hG_pos hG_len hG_sum hG_lt).1
    calc C_pairs.card ≤ G_pairs.card * W := h1.trans (h2.trans (h3.trans h4.le))
      _ = W * G_pairs.card := Nat.mul_comm _ _
      _ ≤ W * (G.card * (2 * M - 1)) := Nat.mul_le_mul_left W h5
  refine ⟨hC_le, ?_⟩
  let E_slice := S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x ∈ Y_bad)
  have hcs := (combinatorial_cauchy_schwarz_collision_exceptional_bound
    S_slice E_slice Y_bad (Nat.iterate (syrOddStepC c) t)
    (Finset.filter_subset _ _) (fun x hx => (Finset.mem_filter.mp hx).2)).1
  exact hcs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hC_le) (Nat.cast_nonneg _))

/-! ## 4. Principal Declaration `#233` (`0` Axioms, Honest Scope) -/

/-- **Principal Declaration `#233` (`0` Axioms):**
Bundles odd-`c` cylinder-event invariance, sharp `3 ∤ c` `c`-free pointwise `L^∞` fiber bounds,
`2`-adic valuation-peeling injectivity, prefix-drift archimedean cap, collision-pair pigeonhole,
and the pre-exhaustion slice coalescence bridge, plus `syrOddStepC 5 1 = 1` and
`collatz_conjecture_closed = false`. -/
theorem odd_c_multileg_coalescence_and_sharp_fiber_core :
    (∀ (c m j : ℕ) (P : List ℕ → Prop), c % 2 = 1 → 1 ≤ m →
      (∀ ks : List ℕ, ks.length = j → (∀ a ∈ ks, 1 ≤ a) → P ks → ks.sum ≤ m - 1) →
      ((oddDyadicShell (m + 1)).filter (fun x => P (syrHalvingTupleC c j x))).card =
        ((oddDyadicShell (m + 1)).filter (fun x => P (syrHalvingTuple j x))).card ∧
      ((oddDyadicShell (m + 1)).filter (fun x => ¬ P (syrHalvingTupleC c j x))).card =
        ((oddDyadicShell (m + 1)).filter (fun x => ¬ P (syrHalvingTuple j x))).card) ∧
    (∀ (c : ℕ) (S_slice Y_bad : Finset ℕ) (t S M : ℕ), c % 3 ≠ 0 → 1 ≤ M →
      (∀ x ∈ S_slice, 1 ≤ x) →
      (∀ x ∈ S_slice, (syrHalvingTupleC c t x).sum = S) →
      (∀ x ∈ S_slice, syracuseTupleC (syrHalvingTupleC c t x) < M * 3 ^ t) →
      (∀ y : ℕ, (S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x = y)).card ≤ M) ∧
      (S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x ∈ Y_bad)).card ≤ M * Y_bad.card) ∧
    (∀ (c : ℕ) (S_slice Y_bad : Finset ℕ) (G : Finset (List ℕ)) (t S M W : ℕ),
      c % 3 ≠ 0 → 1 ≤ M →
      (∀ x ∈ S_slice, 1 ≤ x) →
      (∀ x ∈ S_slice, syrHalvingTupleC c t x ∈ G) →
      (∀ ks ∈ G, ∀ a ∈ ks, 1 ≤ a) →
      (∀ ks ∈ G, ks.length = t) →
      (∀ ks ∈ G, ks.sum = S) →
      (∀ ks ∈ G, syracuseTupleC ks < M * 3 ^ t) →
      (∀ ks ∈ G, (S_slice.filter (fun x => syrHalvingTupleC c t x = ks)).card ≤ W) →
      ((S_slice ×ˢ S_slice).filter
          (fun p => Nat.iterate (syrOddStepC c) t p.1 = Nat.iterate (syrOddStepC c) t p.2)).card ≤
        W * (G.card * (2 * M - 1)) ∧
      ((S_slice.filter (fun x => Nat.iterate (syrOddStepC c) t x ∈ Y_bad)).card : ℝ) ^ 2 ≤
        (Y_bad.card : ℝ) * ((W * (G.card * (2 * M - 1)) : ℕ) : ℝ)) ∧
    syrOddStepC 5 1 = 1 ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ _ _ P hc hm hsupp =>
     ⟨oddDyadicShell_syrHalvingTupleC_pred_card_eq hc hm P hsupp,
      oddDyadicShell_syrHalvingTupleC_pred_not_card_eq hc hm P hsupp⟩,
   fun _ S_slice Y_bad t S M hc3 hM hpos hsum hlt =>
     syracuse_pointwise_fiber_bound_odd_c_sharp hc3 S_slice Y_bad t S M hM hpos hsum hlt,
   fun _ S_slice Y_bad G t S M W hc3 hM hpos hword hGpos hGlen hGsum hGlt hcyl =>
     pre_exhaustion_slice_coalescence_contraction_bridge_odd_c
       hc3 S_slice Y_bad G t S M W hM hpos hword hGpos hGlen hGsum hGlt hcyl,
   syrOddStepC_five_one,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCMultiLegCoalescenceCore

-- APAF Bioinformatics | OddCMultiLegCoalescenceCore.lean | Approved | 2026-12-24
