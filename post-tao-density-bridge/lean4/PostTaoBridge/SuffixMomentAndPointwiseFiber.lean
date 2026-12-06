/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.EvenToOddShellAndBaseRelay

/-!
# Campaign 10 Part 1: Pointwise `L^∞` Fiber Bound & Subadditive `√` Suffix-Ratio Moment

Replaces cross-cylinder `L^2` Cauchy-Schwarz squaring and Gaussian prefix-sum confinement with:
1. `syracuse_pointwise_fiber_bound`: pointwise preimage cap `|F_y| ≤ M` via quotient-remainder
   injectivity `x ↦ syracuseTupleC (syrHalvingTuple t x) / 3^t ∈ [0, M)`, giving
   `|{x ∈ S_slice | T^t(x) ∈ Y_bad}| ≤ M * Y_bad.card`;
2. `oddDyadicShell_suffix_height_sqrt_moment_tail`: subadditive square-root geometric bound
   on `C(ks) / 2^S` (`≤ 14`) via Markov, yielding tail decay `14 / 2^H` linear in `H`;
3. `oddDyadicShell_sum_outside_window_tail` & `goodSuffixSlice_drop_and_odd_window` for the
   pure odd-shell single-exponential multi-leg relay.
-/

namespace PostTaoBridge.SuffixMomentAndPointwiseFiber

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracusePreExhaustionCoalescence
open PostTaoBridge.MultiLegKorecPreExhaustionRelay
open PostTaoBridge.SubpolynomialNaturalDensityRelay

/-! ## 1. Good Suffix Slice & Pointwise `L^∞` Quotient-Remainder Fiber Bound -/

/-- Positive `t`-tuples of total halving count `S` whose numerator height satisfies
`syracuseTupleC ks < 2 ^ (S + 2 * H)`. -/
def goodSuffixSlice (t S H : ℕ) : Finset (List ℕ) :=
  (posTuplesLe t S).filter (fun ks => ks.sum = S ∧ syracuseTupleC ks < 2 ^ (S + 2 * H))

/-- **Principal Declaration 1 (`syracuse_pointwise_fiber_bound`):**
On any finite set of positive odd-step seeds `S_slice` with constant `t`-step halving sum `S`
and numerator ceiling `syracuseTupleC (syrHalvingTuple t x) < M * 3 ^ t`:
(a) every target value `y` has at most `M` preimages `x ∈ S_slice` (via injective quotient-remainder
    coding `C(ks) / 3 ^ t ∈ Finset.range M`);
(b) exceptional seeds mapping into `Y_bad` obey `(filter (· ∈ Y_bad) S_slice).card ≤ M * Y_bad.card`. -/
theorem syracuse_pointwise_fiber_bound
    (S_slice Y_bad : Finset ℕ) (t S M : ℕ) (_hM : 1 ≤ M)
    (hS_pos : ∀ x ∈ S_slice, 1 ≤ x)
    (hS_sum : ∀ x ∈ S_slice, (syrHalvingTuple t x).sum = S)
    (hS_lt : ∀ x ∈ S_slice, syracuseTupleC (syrHalvingTuple t x) < M * 3 ^ t) :
    (∀ y : ℕ, (S_slice.filter (fun x => Nat.iterate syrOddStep t x = y)).card ≤ M) ∧
    (S_slice.filter (fun x => Nat.iterate syrOddStep t x ∈ Y_bad)).card ≤ M * Y_bad.card := by
  have hfib : ∀ y : ℕ, (S_slice.filter (fun x => Nat.iterate syrOddStep t x = y)).card ≤ M := by
    intro y
    let qMap : ℕ → ℕ := fun x => syracuseTupleC (syrHalvingTuple t x) / 3 ^ t
    have hmaps : ∀ x ∈ S_slice.filter (fun x => Nat.iterate syrOddStep t x = y),
        qMap x ∈ Finset.range M := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ t)).mpr (hS_lt x hx.1)
    have hinj : ∀ x₁ ∈ S_slice.filter (fun x => Nat.iterate syrOddStep t x = y),
        ∀ x₂ ∈ S_slice.filter (fun x => Nat.iterate syrOddStep t x = y),
        qMap x₁ = qMap x₂ → x₁ = x₂ := by
      intro x₁ hx₁ x₂ hx₂ hq
      rw [Finset.mem_filter] at hx₁ hx₂
      have haff1 := syracuse_word_affine_identity t x₁ (hS_pos x₁ hx₁.1)
      have haff2 := syracuse_word_affine_identity t x₂ (hS_pos x₂ hx₂.1)
      rw [hS_sum x₁ hx₁.1, hx₁.2] at haff1
      rw [hS_sum x₂ hx₂.1, hx₂.2] at haff2
      have hmod1 : syracuseTupleC (syrHalvingTuple t x₁) % 3 ^ t = (2 ^ S * y) % 3 ^ t := by
        have hm := congrArg (fun z => z % 3 ^ t) haff1
        simpa [Nat.mul_add_mod] using hm.symm
      have hmod2 : syracuseTupleC (syrHalvingTuple t x₂) % 3 ^ t = (2 ^ S * y) % 3 ^ t := by
        have hm := congrArg (fun z => z % 3 ^ t) haff2
        simpa [Nat.mul_add_mod] using hm.symm
      have hC_eq : syracuseTupleC (syrHalvingTuple t x₁) = syracuseTupleC (syrHalvingTuple t x₂) := by
        calc syracuseTupleC (syrHalvingTuple t x₁)
            = syracuseTupleC (syrHalvingTuple t x₁) / 3 ^ t * 3 ^ t +
                syracuseTupleC (syrHalvingTuple t x₁) % 3 ^ t := (Nat.div_add_mod' _ _).symm
          _ = qMap x₂ * 3 ^ t + syracuseTupleC (syrHalvingTuple t x₂) % 3 ^ t := by
              change qMap x₁ * 3 ^ t + syracuseTupleC (syrHalvingTuple t x₁) % 3 ^ t = _
              rw [hq, hmod1, hmod2]
          _ = syracuseTupleC (syrHalvingTuple t x₂) := Nat.div_add_mod' _ _
      have h3x : 3 ^ t * x₁ = 3 ^ t * x₂ := by
        calc 3 ^ t * x₁ = 2 ^ S * y - syracuseTupleC (syrHalvingTuple t x₁) := by omega
          _ = 2 ^ S * y - syracuseTupleC (syrHalvingTuple t x₂) := by rw [hC_eq]
          _ = 3 ^ t * x₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ t) h3x
    have hcard := Finset.card_le_card_of_injOn qMap hmaps hinj
    simpa [Finset.card_range] using hcard
  refine ⟨hfib, ?_⟩
  have hsub : S_slice.filter (fun x => Nat.iterate syrOddStep t x ∈ Y_bad) ⊆
      Y_bad.biUnion (fun y => S_slice.filter (fun x => Nat.iterate syrOddStep t x = y)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_biUnion]
    exact ⟨Nat.iterate syrOddStep t x, hx.2, Finset.mem_filter.mpr ⟨hx.1, rfl⟩⟩
  calc (S_slice.filter (fun x => Nat.iterate syrOddStep t x ∈ Y_bad)).card
      ≤ (Y_bad.biUnion (fun y => S_slice.filter (fun x => Nat.iterate syrOddStep t x = y))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ y ∈ Y_bad, (S_slice.filter (fun x => Nat.iterate syrOddStep t x = y)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ Y_bad, M := Finset.sum_le_sum (fun y _ => hfib y)
    _ = M * Y_bad.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ## 2. Subadditive Square-Root Suffix-Ratio Moment & Markov Tail -/

private lemma inv_two_sqrt_two_lt_one : (1 : ℝ) / (2 * Real.sqrt 2) < 1 := by
  have h2 : (1 : ℝ) < 2 * Real.sqrt 2 := by
    have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact (div_lt_one (by linarith)).mpr h2

private lemma geom_inv_two_sqrt_two_le_eleven_twentieths (M : ℕ) :
    ∑ c ∈ Finset.Icc 1 M, ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c ≤ (11 / 20 : ℝ) := by
  set r : ℝ := 1 / (2 * Real.sqrt 2)
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := inv_two_sqrt_two_lt_one
  have hg := geom_prefix_sum_eq r M hr_lt1.ne
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hrM_nn : 0 ≤ r ^ (M + 1) := pow_nonneg hr_pos.le _
  have hle_div : ∑ c ∈ Finset.Icc 1 M, r ^ c ≤ r / (1 - r) := by
    rw [le_div_iff₀' h1mr_pos]
    linarith
  have hrat_le : r / (1 - r) ≤ 11 / 20 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq_ge : (31 : ℝ) ≤ 22 * Real.sqrt 2 := by
      have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith
    have hden_pos : 0 < 2 * Real.sqrt 2 - 1 := by
      have hs : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
      linarith
    have hdiv_eq : r / (1 - r) = 1 / (2 * Real.sqrt 2 - 1) := by
      dsimp [r]
      have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
    rw [hdiv_eq, div_le_div_iff₀ hden_pos (by norm_num)]
    linarith
  exact hle_div.trans hrat_le

private lemma eleven_twentieths_mul_sqrt_three_le :
    (11 / 20 : ℝ) * Real.sqrt 3 ≤ 24 / 25 := by
  have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma posTuplesLe_inv_two_sqrt_two_sum :
    ∀ (j M : ℕ), ∑ ks ∈ posTuplesLe j M, ((1 : ℝ) / (2 * Real.sqrt 2)) ^ ks.sum ≤ (11 / 20 : ℝ) ^ j
  | 0, _ => by
      simp [posTuplesLe]
  | j + 1, M => by
      have hset : posTuplesLe (j + 1) M =
          (Finset.Icc 1 M).biUnion (fun c => (posTuplesLe j (M - c)).image (fun rest => c :: rest)) := rfl
      rw [hset, Finset.sum_biUnion]
      · calc ∑ c ∈ Finset.Icc 1 M, ∑ ks ∈ (posTuplesLe j (M - c)).image (fun rest => c :: rest),
              ((1 : ℝ) / (2 * Real.sqrt 2)) ^ ks.sum
            = ∑ c ∈ Finset.Icc 1 M, ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c *
                ∑ rest ∈ posTuplesLe j (M - c), ((1 : ℝ) / (2 * Real.sqrt 2)) ^ rest.sum := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_image]
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun rest _ => ?_
                rw [List.sum_cons, pow_add]
              · intro a _ b _ hab; exact (List.cons.inj hab).2
          _ ≤ ∑ c ∈ Finset.Icc 1 M, ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c * (11 / 20 : ℝ) ^ j := by
              refine Finset.sum_le_sum fun c _ => ?_
              exact mul_le_mul_of_nonneg_left (posTuplesLe_inv_two_sqrt_two_sum j (M - c)) (by positivity)
          _ = (∑ c ∈ Finset.Icc 1 M, ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c) * (11 / 20 : ℝ) ^ j := by
              rw [← Finset.sum_mul]
          _ ≤ (11 / 20 : ℝ) * (11 / 20 : ℝ) ^ j := by
              exact mul_le_mul_of_nonneg_right (geom_inv_two_sqrt_two_le_eleven_twentieths M) (by positivity)
          _ = (11 / 20 : ℝ) ^ (j + 1) := by rw [pow_succ']
      · intro c₁ _ c₂ _ hne
        refine Finset.disjoint_left.mpr ?_
        intro ks h1 h2
        simp only [Finset.mem_image] at h1 h2
        rcases h1 with ⟨r₁, _, rfl⟩
        rcases h2 with ⟨r₂, _, heq⟩
        exact hne (List.cons.inj heq).1.symm

private lemma sqrt_syracuseTupleC_cons_bound (c : ℕ) (rest : List ℕ) :
    (1 / 2 : ℝ) ^ (c + rest.sum) *
        Real.sqrt ((3 ^ rest.length + 2 ^ c * syracuseTupleC rest : ℕ) / (2 : ℝ) ^ (c + rest.sum)) ≤
      (Real.sqrt 3) ^ rest.length * ((1 : ℝ) / (2 * Real.sqrt 2)) ^ (c + rest.sum) +
        (1 / 2 : ℝ) ^ c * ((1 / 2 : ℝ) ^ rest.sum *
          Real.sqrt ((syracuseTupleC rest : ℝ) / (2 : ℝ) ^ rest.sum)) := by
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (c + rest.sum) := by positivity
  have h2c_pos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ rest.sum := by positivity
  have hsplit_div :
      ((3 ^ rest.length + 2 ^ c * syracuseTupleC rest : ℕ) : ℝ) / (2 : ℝ) ^ (c + rest.sum) =
        (3 : ℝ) ^ rest.length / (2 : ℝ) ^ (c + rest.sum) +
          (syracuseTupleC rest : ℝ) / (2 : ℝ) ^ rest.sum := by
    push_cast
    rw [pow_add]
    field_simp
  have hsqrt_le :
      Real.sqrt (((3 ^ rest.length + 2 ^ c * syracuseTupleC rest : ℕ) : ℝ) / (2 : ℝ) ^ (c + rest.sum)) ≤
        Real.sqrt ((3 : ℝ) ^ rest.length / (2 : ℝ) ^ (c + rest.sum)) +
          Real.sqrt ((syracuseTupleC rest : ℝ) / (2 : ℝ) ^ rest.sum) := by
    rw [hsplit_div, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have ha : 0 ≤ (3 : ℝ) ^ rest.length / (2 : ℝ) ^ (c + rest.sum) := by positivity
    have hb : 0 ≤ (syracuseTupleC rest : ℝ) / (2 : ℝ) ^ rest.sum := by positivity
    have hs1 : Real.sqrt ((3 : ℝ) ^ rest.length / (2 : ℝ) ^ (c + rest.sum)) ^ 2 =
        (3 : ℝ) ^ rest.length / (2 : ℝ) ^ (c + rest.sum) := Real.sq_sqrt ha
    have hs2 : Real.sqrt ((syracuseTupleC rest : ℝ) / (2 : ℝ) ^ rest.sum) ^ 2 =
        (syracuseTupleC rest : ℝ) / (2 : ℝ) ^ rest.sum := Real.sq_sqrt hb
    nlinarith [Real.sqrt_nonneg ((3 : ℝ) ^ rest.length / (2 : ℝ) ^ (c + rest.sum)),
      Real.sqrt_nonneg ((syracuseTupleC rest : ℝ) / (2 : ℝ) ^ rest.sum)]
  have hterm1 :
      (1 / 2 : ℝ) ^ (c + rest.sum) *
          Real.sqrt ((3 : ℝ) ^ rest.length / (2 : ℝ) ^ (c + rest.sum)) =
        (Real.sqrt 3) ^ rest.length * ((1 : ℝ) / (2 * Real.sqrt 2)) ^ (c + rest.sum) := by
    have hsqrt_pow : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → Real.sqrt (a ^ n) = Real.sqrt a ^ n := by
      intro a n ha
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Real.sqrt_mul (pow_nonneg ha n), ih, pow_succ]
    rw [Real.sqrt_div (by positivity), hsqrt_pow 3 rest.length (by norm_num),
      hsqrt_pow 2 (c + rest.sum) (by norm_num)]
    rw [div_pow, one_pow, div_pow, one_pow, mul_pow]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
  have hterm2 :
      (1 / 2 : ℝ) ^ (c + rest.sum) * Real.sqrt ((syracuseTupleC rest : ℝ) / (2 : ℝ) ^ rest.sum) =
        (1 / 2 : ℝ) ^ c * ((1 / 2 : ℝ) ^ rest.sum *
          Real.sqrt ((syracuseTupleC rest : ℝ) / (2 : ℝ) ^ rest.sum)) := by
    rw [pow_add]; ring
  calc (1 / 2 : ℝ) ^ (c + rest.sum) *
          Real.sqrt (((3 ^ rest.length + 2 ^ c * syracuseTupleC rest : ℕ) : ℝ) / (2 : ℝ) ^ (c + rest.sum))
      ≤ (1 / 2 : ℝ) ^ (c + rest.sum) *
          (Real.sqrt ((3 : ℝ) ^ rest.length / (2 : ℝ) ^ (c + rest.sum)) +
            Real.sqrt ((syracuseTupleC rest : ℝ) / (2 : ℝ) ^ rest.sum)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = (1 / 2 : ℝ) ^ (c + rest.sum) * Real.sqrt ((3 : ℝ) ^ rest.length / (2 : ℝ) ^ (c + rest.sum)) +
          (1 / 2 : ℝ) ^ (c + rest.sum) * Real.sqrt ((syracuseTupleC rest : ℝ) / (2 : ℝ) ^ rest.sum) := by
        ring
    _ = (Real.sqrt 3) ^ rest.length * ((1 : ℝ) / (2 * Real.sqrt 2)) ^ (c + rest.sum) +
          (1 / 2 : ℝ) ^ c * ((1 / 2 : ℝ) ^ rest.sum *
            Real.sqrt ((syracuseTupleC rest : ℝ) / (2 : ℝ) ^ rest.sum)) := by
        rw [hterm1, hterm2]

private lemma posTuplesLe_sqrt_suffix_ratio_sum :
    ∀ (j M : ℕ),
      ∑ ks ∈ posTuplesLe j M, (1 / 2 : ℝ) ^ ks.sum *
          Real.sqrt ((syracuseTupleC ks : ℝ) / (2 : ℝ) ^ ks.sum) ≤
        (55 / 4 : ℝ) * (1 - (24 / 25 : ℝ) ^ j)
  | 0, _ => by
      simp [posTuplesLe, syracuseTupleC]
  | j + 1, M => by
      let term : List ℕ → ℝ := fun ks =>
        (1 / 2 : ℝ) ^ ks.sum * Real.sqrt ((syracuseTupleC ks : ℝ) / (2 : ℝ) ^ ks.sum)
      have hset : posTuplesLe (j + 1) M =
          (Finset.Icc 1 M).biUnion (fun c => (posTuplesLe j (M - c)).image (fun rest => c :: rest)) := rfl
      have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ)
          (fun c => (posTuplesLe j (M - c)).image (fun rest => c :: rest)) := by
        intro c₁ _ c₂ _ hne
        refine Finset.disjoint_left.mpr ?_
        intro ks h1 h2
        simp only [Finset.mem_image] at h1 h2
        rcases h1 with ⟨r₁, _, rfl⟩
        rcases h2 with ⟨r₂, _, heq⟩
        exact hne (List.cons.inj heq).1.symm
      rw [hset, Finset.sum_biUnion hdisj]
      have hsplit_c : ∀ c ∈ Finset.Icc 1 M,
          ∑ ks ∈ (posTuplesLe j (M - c)).image (fun rest => c :: rest), term ks ≤
            ((Real.sqrt 3) ^ j * ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c) *
              ∑ rest ∈ posTuplesLe j (M - c), ((1 : ℝ) / (2 * Real.sqrt 2)) ^ rest.sum +
            (1 / 2 : ℝ) ^ c * ∑ rest ∈ posTuplesLe j (M - c), term rest := by
        intro c _
        rw [Finset.sum_image (fun _ _ _ _ hab => (List.cons.inj hab).2)]
        have hterm_le : ∀ rest ∈ posTuplesLe j (M - c),
            term (c :: rest) ≤
              ((Real.sqrt 3) ^ j * ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c) *
                ((1 : ℝ) / (2 * Real.sqrt 2)) ^ rest.sum +
              (1 / 2 : ℝ) ^ c * term rest := by
          intro rest hrest
          have hlen : rest.length = j := by
            have hr := hrest
            rw [posTuplesLe_mem_iff] at hr
            exact hr.1
          dsimp only [term]
          rw [List.sum_cons, syracuseTupleC, hlen]
          have hb := sqrt_syracuseTupleC_cons_bound c rest
          rw [hlen] at hb
          exact hb.trans_eq (by rw [pow_add]; ring)
        calc ∑ rest ∈ posTuplesLe j (M - c), term (c :: rest)
            ≤ ∑ rest ∈ posTuplesLe j (M - c),
                (((Real.sqrt 3) ^ j * ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c) *
                  ((1 : ℝ) / (2 * Real.sqrt 2)) ^ rest.sum + (1 / 2 : ℝ) ^ c * term rest) :=
              Finset.sum_le_sum hterm_le
          _ = ((Real.sqrt 3) ^ j * ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c) *
                ∑ rest ∈ posTuplesLe j (M - c), ((1 : ℝ) / (2 * Real.sqrt 2)) ^ rest.sum +
              (1 / 2 : ℝ) ^ c * ∑ rest ∈ posTuplesLe j (M - c), term rest := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hterm1 :
          ∑ c ∈ Finset.Icc 1 M, ((Real.sqrt 3) ^ j * ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c) *
              ∑ rest ∈ posTuplesLe j (M - c), ((1 : ℝ) / (2 * Real.sqrt 2)) ^ rest.sum ≤
            (11 / 20 : ℝ) * (24 / 25 : ℝ) ^ j := by
        have hc1 : ∀ c ∈ Finset.Icc 1 M,
            ((Real.sqrt 3) ^ j * ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c) *
                ∑ rest ∈ posTuplesLe j (M - c), ((1 : ℝ) / (2 * Real.sqrt 2)) ^ rest.sum ≤
              ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c * (24 / 25 : ℝ) ^ j := by
          intro c _
          have hsum_r := posTuplesLe_inv_two_sqrt_two_sum j (M - c)
          have hmul := mul_le_mul_of_nonneg_left hsum_r
            (by positivity : 0 ≤ (Real.sqrt 3) ^ j * ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c)
          have hpow24 : (Real.sqrt 3) ^ j * (11 / 20 : ℝ) ^ j ≤ (24 / 25 : ℝ) ^ j := by
            rw [← mul_pow, mul_comm (Real.sqrt 3)]
            exact pow_le_pow_left₀ (by positivity) eleven_twentieths_mul_sqrt_three_le j
          calc ((Real.sqrt 3) ^ j * ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c) *
                  ∑ rest ∈ posTuplesLe j (M - c), ((1 : ℝ) / (2 * Real.sqrt 2)) ^ rest.sum
              ≤ ((Real.sqrt 3) ^ j * ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c) * (11 / 20 : ℝ) ^ j := hmul
            _ = ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c * ((Real.sqrt 3) ^ j * (11 / 20 : ℝ) ^ j) := by ring
            _ ≤ ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c * (24 / 25 : ℝ) ^ j :=
                mul_le_mul_of_nonneg_left hpow24 (by positivity)
        calc ∑ c ∈ Finset.Icc 1 M, ((Real.sqrt 3) ^ j * ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c) *
                ∑ rest ∈ posTuplesLe j (M - c), ((1 : ℝ) / (2 * Real.sqrt 2)) ^ rest.sum
            ≤ ∑ c ∈ Finset.Icc 1 M, ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c * (24 / 25 : ℝ) ^ j :=
              Finset.sum_le_sum hc1
          _ = (∑ c ∈ Finset.Icc 1 M, ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c) * (24 / 25 : ℝ) ^ j := by
              rw [← Finset.sum_mul]
          _ ≤ (11 / 20 : ℝ) * (24 / 25 : ℝ) ^ j :=
              mul_le_mul_of_nonneg_right (geom_inv_two_sqrt_two_le_eleven_twentieths M) (by positivity)
      have hterm2 :
          ∑ c ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ c * ∑ rest ∈ posTuplesLe j (M - c), term rest ≤
            (55 / 4 : ℝ) * (1 - (24 / 25 : ℝ) ^ j) := by
        have hc2 : ∀ c ∈ Finset.Icc 1 M,
            (1 / 2 : ℝ) ^ c * ∑ rest ∈ posTuplesLe j (M - c), term rest ≤
              (1 / 2 : ℝ) ^ c * ((55 / 4 : ℝ) * (1 - (24 / 25 : ℝ) ^ j)) := by
          intro c _
          exact mul_le_mul_of_nonneg_left (posTuplesLe_sqrt_suffix_ratio_sum j (M - c)) (by positivity)
        have hgeom_le1 : ∑ c ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ c ≤ 1 := by
          rw [geom_half_prefix_sum M]
          linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M by positivity]
        have hrhs_nn : 0 ≤ (55 / 4 : ℝ) * (1 - (24 / 25 : ℝ) ^ j) := by
          have hpow1 : (24 / 25 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
        calc ∑ c ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ c * ∑ rest ∈ posTuplesLe j (M - c), term rest
            ≤ ∑ c ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ c * ((55 / 4 : ℝ) * (1 - (24 / 25 : ℝ) ^ j)) :=
              Finset.sum_le_sum hc2
          _ = (∑ c ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ c) * ((55 / 4 : ℝ) * (1 - (24 / 25 : ℝ) ^ j)) := by
              rw [← Finset.sum_mul]
          _ ≤ 1 * ((55 / 4 : ℝ) * (1 - (24 / 25 : ℝ) ^ j)) :=
              mul_le_mul_of_nonneg_right hgeom_le1 hrhs_nn
          _ = (55 / 4 : ℝ) * (1 - (24 / 25 : ℝ) ^ j) := one_mul _
      calc ∑ c ∈ Finset.Icc 1 M, ∑ ks ∈ (posTuplesLe j (M - c)).image (fun rest => c :: rest), term ks
          ≤ ∑ c ∈ Finset.Icc 1 M,
              (((Real.sqrt 3) ^ j * ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c) *
                ∑ rest ∈ posTuplesLe j (M - c), ((1 : ℝ) / (2 * Real.sqrt 2)) ^ rest.sum +
              (1 / 2 : ℝ) ^ c * ∑ rest ∈ posTuplesLe j (M - c), term rest) :=
            Finset.sum_le_sum hsplit_c
        _ = (∑ c ∈ Finset.Icc 1 M, ((Real.sqrt 3) ^ j * ((1 : ℝ) / (2 * Real.sqrt 2)) ^ c) *
                ∑ rest ∈ posTuplesLe j (M - c), ((1 : ℝ) / (2 * Real.sqrt 2)) ^ rest.sum) +
              (∑ c ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ c * ∑ rest ∈ posTuplesLe j (M - c), term rest) := by
            rw [Finset.sum_add_distrib]
        _ ≤ (11 / 20 : ℝ) * (24 / 25 : ℝ) ^ j + (55 / 4 : ℝ) * (1 - (24 / 25 : ℝ) ^ j) :=
            add_le_add hterm1 hterm2
        _ = (55 / 4 : ℝ) * (1 - (24 / 25 : ℝ) ^ (j + 1)) := by
            rw [pow_succ']; ring

/-- **Principal Declaration 2 (`oddDyadicShell_suffix_height_sqrt_moment_tail`):**
For every dyadic shell `oddDyadicShell (K + 1)`, step horizon `t`, sum bound `M ≤ K - 1`, and
excess exponent `H`, the fraction of seeds having `(syrHalvingTuple t x).sum ≤ M` and excess suffix
ratio `2 ^ ((syrHalvingTuple t x).sum + 2 * H) ≤ syracuseTupleC (syrHalvingTuple t x)` is at most
`14 / 2 ^ H`, proved linearly in `H` by Markov's inequality applied to the subadditive `√(C/2^S)`
moment. -/
theorem oddDyadicShell_suffix_height_sqrt_moment_tail
    (K t M H : ℕ) (hK : 1 ≤ K) (hM : M ≤ K - 1) :
    (((oddDyadicShell (K + 1)).filter (fun x =>
        (syrHalvingTuple t x).sum ≤ M ∧
        2 ^ ((syrHalvingTuple t x).sum + 2 * H) ≤
          syracuseTupleC (syrHalvingTuple t x))).card : ℝ) ≤
      ((oddDyadicShell (K + 1)).card : ℝ) * (14 / (2 : ℝ) ^ H) := by
  let S := oddDyadicShell (K + 1)
  let badWords := (posTuplesLe t M).filter (fun ks => 2 ^ (ks.sum + 2 * H) ≤ syracuseTupleC ks)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    have hc : S.card = 2 ^ (K - 1) := oddDyadicShell_card_local (by omega)
    rw [hc]; positivity
  have hbad_sub : S.filter (fun x => (syrHalvingTuple t x).sum ≤ M ∧
      2 ^ ((syrHalvingTuple t x).sum + 2 * H) ≤ syracuseTupleC (syrHalvingTuple t x)) ⊆
      badWords.biUnion (fun ks => S.filter (fun x => syrHalvingTuple t x = ks)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx_mem := hx.1
    dsimp only [S, oddDyadicShell] at hx_mem
    rw [Finset.mem_filter, Finset.mem_Ico] at hx_mem
    have hx_pos : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by decide)) hx_mem.1.1
    rw [Finset.mem_biUnion]
    refine ⟨syrHalvingTuple t x, ?_, Finset.mem_filter.mpr ⟨hx.1, rfl⟩⟩
    rw [Finset.mem_filter, posTuplesLe_mem_iff]
    exact ⟨⟨syrHalvingTuple_length t x, syrHalvingTuple_pos hx_pos hx_mem.2, hx.2.1⟩, hx.2.2⟩
  have hdisj : Set.PairwiseDisjoint (badWords : Set (List ℕ))
      (fun ks => S.filter (fun x => syrHalvingTuple t x = ks)) := by
    intro ks₁ _ ks₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hcard_eq : (∑ ks ∈ badWords, ((S.filter (fun x => syrHalvingTuple t x = ks)).card : ℝ)) =
      (S.card : ℝ) * ∑ ks ∈ badWords, (1 / 2 : ℝ) ^ ks.sum := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ks hks => ?_
    rw [Finset.mem_filter, posTuplesLe_mem_iff] at hks
    have hdisc := dyadic_shell_halving_tuple_uniform_discrepancy (K + 1) (by omega) ks hks.1.2.1
      (by omega)
    have hratio := hdisc.2.2.1
    rw [hks.1.1] at hratio
    have hpow : (2 : ℝ) ^ (-(ks.sum : ℝ)) = (1 / 2 : ℝ) ^ ks.sum := by
      rw [← Real.rpow_natCast (1 / 2 : ℝ) ks.sum, one_div, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
    rw [hpow] at hratio
    rw [div_eq_iff hS_pos.ne'] at hratio
    rw [hratio, mul_comm]
  have hmarkov_ks : ∀ ks ∈ badWords,
      (2 : ℝ) ^ H * (1 / 2 : ℝ) ^ ks.sum ≤
        (1 / 2 : ℝ) ^ ks.sum * Real.sqrt ((syracuseTupleC ks : ℝ) / (2 : ℝ) ^ ks.sum) := by
    intro ks hks
    rw [Finset.mem_filter] at hks
    have hpow2 : ((2 : ℝ) ^ H) ^ 2 * (2 : ℝ) ^ ks.sum ≤ (syracuseTupleC ks : ℝ) := by
      have hnat : (2 ^ H) ^ 2 * 2 ^ ks.sum = 2 ^ (ks.sum + 2 * H) := by
        rw [← pow_mul, mul_comm H 2, add_comm, pow_add]
      have hnat' : (2 ^ H) ^ 2 * 2 ^ ks.sum ≤ syracuseTupleC ks := hnat ▸ hks.2
      exact_mod_cast hnat'
    have hsqrt_ge : (2 : ℝ) ^ H ≤ Real.sqrt ((syracuseTupleC ks : ℝ) / (2 : ℝ) ^ ks.sum) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      rw [le_div_iff₀ (by positivity)]
      exact hpow2
    calc (2 : ℝ) ^ H * (1 / 2 : ℝ) ^ ks.sum = (1 / 2 : ℝ) ^ ks.sum * (2 : ℝ) ^ H := by ring
      _ ≤ (1 / 2 : ℝ) ^ ks.sum * Real.sqrt ((syracuseTupleC ks : ℝ) / (2 : ℝ) ^ ks.sum) :=
          mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
  have hbad_wt : ∑ ks ∈ badWords, (1 / 2 : ℝ) ^ ks.sum ≤ 14 / (2 : ℝ) ^ H := by
    have hsum_le1 : (2 : ℝ) ^ H * ∑ ks ∈ badWords, (1 / 2 : ℝ) ^ ks.sum ≤
        ∑ ks ∈ badWords, (1 / 2 : ℝ) ^ ks.sum *
          Real.sqrt ((syracuseTupleC ks : ℝ) / (2 : ℝ) ^ ks.sum) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hmarkov_ks
    have hsum_sub : ∑ ks ∈ badWords, (1 / 2 : ℝ) ^ ks.sum *
          Real.sqrt ((syracuseTupleC ks : ℝ) / (2 : ℝ) ^ ks.sum) ≤
        ∑ ks ∈ posTuplesLe t M, (1 / 2 : ℝ) ^ ks.sum *
          Real.sqrt ((syracuseTupleC ks : ℝ) / (2 : ℝ) ^ ks.sum) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro ks _ _; positivity
    have hmom : ∑ ks ∈ posTuplesLe t M, (1 / 2 : ℝ) ^ ks.sum *
        Real.sqrt ((syracuseTupleC ks : ℝ) / (2 : ℝ) ^ ks.sum) ≤ 14 := by
      have h1 := posTuplesLe_sqrt_suffix_ratio_sum t M
      have hnn : 0 ≤ (24 / 25 : ℝ) ^ t := by positivity
      linarith
    have hH_pos : (0 : ℝ) < (2 : ℝ) ^ H := by positivity
    rw [le_div_iff₀ hH_pos, mul_comm]
    exact hsum_le1.trans (hsum_sub.trans hmom)
  have hcard_nat : (S.filter (fun x => (syrHalvingTuple t x).sum ≤ M ∧
      2 ^ ((syrHalvingTuple t x).sum + 2 * H) ≤ syracuseTupleC (syrHalvingTuple t x))).card ≤
      ∑ ks ∈ badWords, (S.filter (fun x => syrHalvingTuple t x = ks)).card := by
    calc (S.filter (fun x => (syrHalvingTuple t x).sum ≤ M ∧
            2 ^ ((syrHalvingTuple t x).sum + 2 * H) ≤ syracuseTupleC (syrHalvingTuple t x))).card
        ≤ (badWords.biUnion (fun ks => S.filter (fun x => syrHalvingTuple t x = ks))).card :=
          Finset.card_le_card hbad_sub
      _ = ∑ ks ∈ badWords, (S.filter (fun x => syrHalvingTuple t x = ks)).card :=
          Finset.card_biUnion hdisj
  have hcard_R : ((S.filter (fun x => (syrHalvingTuple t x).sum ≤ M ∧
      2 ^ ((syrHalvingTuple t x).sum + 2 * H) ≤ syracuseTupleC (syrHalvingTuple t x))).card : ℝ) ≤
      (S.card : ℝ) * ∑ ks ∈ badWords, (1 / 2 : ℝ) ^ ks.sum := by
    have hr : ((S.filter (fun x => (syrHalvingTuple t x).sum ≤ M ∧
        2 ^ ((syrHalvingTuple t x).sum + 2 * H) ≤ syracuseTupleC (syrHalvingTuple t x))).card : ℝ) ≤
        ∑ ks ∈ badWords, ((S.filter (fun x => syrHalvingTuple t x = ks)).card : ℝ) := by
      exact_mod_cast hcard_nat
    exact hr.trans_eq hcard_eq
  exact hcard_R.trans (mul_le_mul_of_nonneg_left hbad_wt hS_pos.le)

/-! ## 3. Odd Target Invariance, Chernoff Sum-Window Tail, & Good-Suffix Drop Window -/

lemma iterate_syrOddStep_odd (t x : ℕ) (hx : 1 ≤ x) (hodd : x % 2 = 1) :
    (Nat.iterate syrOddStep t x) % 2 = 1 := by
  induction t generalizing x with
  | zero => simpa using hodd
  | succ t ih =>
      rw [Function.iterate_succ_apply]
      exact ih (syrOddStep x) (syrOddStep_pos hx) (syrOddStep_odd hx)

lemma oddDyadicShell_sum_outside_window_tail (K t : ℕ) (hK : 1 ≤ K)
    (hhorizon : 2 * t + (t / 16 + 1) ≤ K - 1) :
    let B0 := t / 16 + 1
    (((oddDyadicShell (K + 1)).filter
        (fun x => ¬ (2 * t - B0 ≤ (syrHalvingTuple t x).sum ∧
          (syrHalvingTuple t x).sum ≤ 2 * t + B0))).card : ℝ) ≤
      ((oddDyadicShell (K + 1)).card : ℝ) * (2 / (2 : ℝ) ^ (B0 / 128)) := by
  intro B0
  let S := oddDyadicShell (K + 1)
  let upBad := S.filter (fun x => 2 * t + B0 < (syrHalvingTuple t x).sum)
  let loBad := if B0 < 2 * t then S.filter (fun x => (syrHalvingTuple t x).sum ≤ 2 * t - B0) else ∅
  have hsub : S.filter (fun x => ¬ (2 * t - B0 ≤ (syrHalvingTuple t x).sum ∧
      (syrHalvingTuple t x).sum ≤ 2 * t + B0)) ⊆ upBad ∪ loBad := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_union]
    by_cases hhi : 2 * t + B0 < (syrHalvingTuple t x).sum
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx.1, hhi⟩)
    · have hlo : (syrHalvingTuple t x).sum < 2 * t - B0 := by omega
      have hBt : B0 < 2 * t := by omega
      dsimp only [loBad]
      simp only [hBt, ↓reduceIte, Finset.mem_filter]
      exact Or.inr ⟨hx.1, hlo.le⟩
  let u : ℝ := 1 / 32
  have htb : t ≤ 16 * B0 := by
    have hdiv := Nat.div_add_mod t 16
    have hmod := Nat.mod_lt t (by decide : 0 < 16)
    dsimp only [B0]
    omega
  have hbern := chernoff_bernoulli_exp_bound t B0 16 (by decide) htb
  have hup_bd : (upBad.card : ℝ) ≤ (S.card : ℝ) / (2 : ℝ) ^ (B0 / 128) := by
    have hch := oddDyadicShell_upper_chernoff_filter (K := K) (j := t) (M := 2 * t + B0)
      hK hhorizon (1 + u) (by dsimp [u]; norm_num) (by dsimp [u]; norm_num)
    have hnum_eq : ((1 + u) / (2 - (1 + u))) ^ t / (1 + u) ^ (2 * t + B0) =
        (1 / (1 - u ^ 2)) ^ t / (1 + u) ^ B0 := by
      have h2m : 2 - (1 + u) = 1 - u := by ring
      have h1mu : 1 - u ≠ 0 := by dsimp [u]; norm_num
      have h1pu : 1 + u ≠ 0 := by dsimp [u]; norm_num
      have h1mu2 : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
      rw [h2m, h1mu2, pow_add, div_pow, div_pow, one_pow]
      field_simp
      rw [mul_pow, two_mul, pow_add]
      ring
    rw [hnum_eq] at hch
    have hbern' : (1 / (1 - u ^ 2)) ^ t / (1 + u) ^ B0 ≤ (1 : ℝ) / (2 : ℝ) ^ (B0 / 128) := by
      have hu16 : u = 1 / (2 * ((16 : ℕ) : ℝ)) := by dsimp [u]; norm_num
      simpa [hu16, show 8 * 16 = 128 by decide] using hbern
    exact hch.trans (mul_le_mul_of_nonneg_left hbern' (Nat.cast_nonneg _)) |>.trans_eq (by ring)
  have hlo_bd : (loBad.card : ℝ) ≤ (S.card : ℝ) / (2 : ℝ) ^ (B0 / 128) := by
    by_cases hBt : B0 < 2 * t
    · dsimp only [loBad]
      simp only [hBt, ↓reduceIte]
      have hM_le : 2 * t - B0 ≤ K - 1 := by omega
      have hposLe := posTuplesLe_lower_tail_bound (1 - u) (by dsimp [u]; norm_num)
        (by dsimp [u]; norm_num) t (2 * t - B0)
      have hcard_eq := oddDyadicShell_posTuplesLe_card (j := t) hK hM_le
      have hmain : ((S.filter (fun x => (syrHalvingTuple t x).sum ≤ 2 * t - B0)).card : ℝ) ≤
          (S.card : ℝ) * (((1 - u) / (2 - (1 - u))) ^ t / (1 - u) ^ (2 * t - B0)) := by
        rw [hcard_eq]
        exact mul_le_mul_of_nonneg_left hposLe (Nat.cast_nonneg _)
      have hrew : ((1 - u) / (2 - (1 - u))) ^ t / (1 - u) ^ (2 * t - B0) =
          (1 / (1 - u ^ 2)) ^ t * (1 - u) ^ B0 := by
        have h2m : 2 - (1 - u) = 1 + u := by ring
        have h1mu : 1 - u ≠ 0 := by dsimp [u]; norm_num
        have h1pu : 1 + u ≠ 0 := by dsimp [u]; norm_num
        have h1mu2 : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
        have h2t_eq : (1 - u) ^ (2 * t) = (1 - u) ^ (2 * t - B0) * (1 - u) ^ B0 := by
          rw [← pow_add, Nat.sub_add_cancel hBt.le]
        have hs : (1 - u) ^ (2 * t) = (1 - u) ^ t * (1 - u) ^ t := by rw [two_mul, pow_add]
        rw [h2m, div_pow]
        calc ((1 - u) ^ t / (1 + u) ^ t) / (1 - u) ^ (2 * t - B0)
            = ((1 - u) ^ t * (1 - u) ^ B0) / (((1 - u) ^ (2 * t - B0) * (1 - u) ^ B0) * (1 + u) ^ t) := by
              field_simp
          _ = ((1 - u) ^ t * (1 - u) ^ B0) / (((1 - u) ^ t * (1 - u) ^ t) * (1 + u) ^ t) := by
              rw [← h2t_eq, hs]
          _ = (1 / (1 - u ^ 2)) ^ t * (1 - u) ^ B0 := by
              rw [h1mu2, div_pow, one_pow, mul_pow]
              field_simp
      have h1mu_le_inv : (1 - u) ^ B0 ≤ 1 / (1 + u) ^ B0 := by
        have h1 : 1 - u ≤ 1 / (1 + u) := by dsimp [u]; norm_num
        simpa [div_pow, one_pow] using pow_le_pow_left₀ (by dsimp [u]; norm_num) h1 B0
      have hmul_le : (1 / (1 - u ^ 2)) ^ t * (1 - u) ^ B0 ≤
          (1 / (1 - u ^ 2)) ^ t / (1 + u) ^ B0 := by
        have hpow_nn : 0 ≤ (1 / (1 - u ^ 2)) ^ t := by dsimp [u]; positivity
        calc (1 / (1 - u ^ 2)) ^ t * (1 - u) ^ B0
            ≤ (1 / (1 - u ^ 2)) ^ t * (1 / (1 + u) ^ B0) := mul_le_mul_of_nonneg_left h1mu_le_inv hpow_nn
          _ = (1 / (1 - u ^ 2)) ^ t / (1 + u) ^ B0 := by rw [mul_one_div]
      have hbern' : (1 / (1 - u ^ 2)) ^ t / (1 + u) ^ B0 ≤ (1 : ℝ) / (2 : ℝ) ^ (B0 / 128) := by
        have hu16 : u = 1 / (2 * ((16 : ℕ) : ℝ)) := by dsimp [u]; norm_num
        simpa [hu16, show 8 * 16 = 128 by decide] using hbern
      exact hmain.trans (by
        rw [hrew]
        exact (mul_le_mul_of_nonneg_left (hmul_le.trans hbern') (Nat.cast_nonneg _)).trans_eq (by ring))
    · dsimp only [loBad]; simp only [hBt, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
  have hcard_nat : (S.filter (fun x => ¬ (2 * t - B0 ≤ (syrHalvingTuple t x).sum ∧
      (syrHalvingTuple t x).sum ≤ 2 * t + B0))).card ≤ upBad.card + loBad.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcard_R : ((S.filter (fun x => ¬ (2 * t - B0 ≤ (syrHalvingTuple t x).sum ∧
      (syrHalvingTuple t x).sum ≤ 2 * t + B0))).card : ℝ) ≤ (upBad.card : ℝ) + (loBad.card : ℝ) := by
    exact_mod_cast hcard_nat
  calc ((S.filter (fun x => ¬ (2 * t - B0 ≤ (syrHalvingTuple t x).sum ∧
          (syrHalvingTuple t x).sum ≤ 2 * t + B0))).card : ℝ)
      ≤ (upBad.card : ℝ) + (loBad.card : ℝ) := hcard_R
    _ ≤ (S.card : ℝ) / (2 : ℝ) ^ (B0 / 128) + (S.card : ℝ) / (2 : ℝ) ^ (B0 / 128) :=
        add_le_add hup_bd hlo_bd
    _ = (S.card : ℝ) * (2 / (2 : ℝ) ^ (B0 / 128)) := by ring

lemma goodSuffixSlice_drop_and_odd_window (m_odd H : ℕ) (hm : 220 ≤ m_odd) (hH : 2 * H ≤ m_odd / 22) :
    let q := m_odd / 22
    let t := 10 * q
    let B0 := t / 16 + 1
    2 * t + B0 ≤ m_odd - 2 ∧
    19 * q ≤ 2 * t - B0 ∧
    (∀ S ∈ Finset.Icc (2 * t - B0) (2 * t + B0), ∀ x ∈ oddDyadicShell (m_odd + 1),
      syrHalvingTuple t x ∈ goodSuffixSlice t S H →
      let y := Nat.iterate syrOddStep t x
      let k_tgt := Nat.log 2 ((3 ^ t * 2 ^ m_odd) / 2 ^ S)
      y % 2 = 1 ∧
      (y : ℝ) < (2 : ℝ) ^ ((9 / 10 : ℝ) * (m_odd : ℝ)) ∧
      m_odd / 2 ≤ k_tgt ∧
      2 ^ k_tgt * 2 ^ S ≤ 3 ^ t * 2 ^ m_odd ∧
      y ∈ oddDyadicShell (k_tgt + 1) ∪ oddDyadicShell (k_tgt + 2) ∪ oddDyadicShell (k_tgt + 3)) := by
  intro q t B0
  have hB0_le : B0 ≤ q := by dsimp [B0, t, q]; omega
  have h2tB : 2 * t + B0 ≤ m_odd - 2 := by dsimp [t, q] at hB0_le ⊢; omega
  have h19q : 19 * q ≤ 2 * t - B0 := by dsimp [t, q] at hB0_le ⊢; omega
  refine ⟨h2tB, h19q, ?_⟩
  intro S hS x hx hgood y k_tgt
  rw [Finset.mem_Icc] at hS
  rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hx
  rw [goodSuffixSlice, Finset.mem_filter, posTuplesLe_mem_iff] at hgood
  rcases hgood with ⟨⟨hlen, _, _⟩, hsum_eq, hC_lt⟩
  have hx_pos : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by decide)) hx.1.1
  have hy_odd : y % 2 = 1 := iterate_syrOddStep_odd t x hx_pos hx.2
  have haff := syracuse_word_affine_identity t x hx_pos
  rw [hsum_eq] at haff
  have h3_10_hi : (3 ^ 10 : ℕ) < 2 ^ 16 := by decide
  have h3_10_lo : (2 ^ 15 : ℕ) < 3 ^ 10 := by decide
  have h3t_hi : 3 ^ t ≤ 2 ^ (16 * q) := by
    dsimp [t]
    calc 3 ^ (10 * q) = (3 ^ 10) ^ q := by rw [pow_mul]
      _ ≤ (2 ^ 16) ^ q := Nat.pow_le_pow_left h3_10_hi.le q
      _ = 2 ^ (16 * q) := by rw [← pow_mul]
  have h3t_lo : 2 ^ (15 * q) ≤ 3 ^ t := by
    dsimp [t]
    calc 2 ^ (15 * q) = (2 ^ 15) ^ q := by rw [pow_mul]
      _ ≤ (3 ^ 10) ^ q := Nat.pow_le_pow_left h3_10_lo.le q
      _ = 3 ^ (10 * q) := by rw [← pow_mul]
  have hS_le_m2 : S ≤ m_odd - 2 := le_trans hS.2 h2tB
  have h2SH_le : 2 ^ (S + 2 * H) ≤ 3 ^ t * 2 ^ m_odd := by
    have hexp : S + 2 * H ≤ 15 * q + m_odd := by omega
    calc 2 ^ (S + 2 * H) ≤ 2 ^ (15 * q + m_odd) := Nat.pow_le_pow_right (by decide) hexp
      _ = 2 ^ (15 * q) * 2 ^ m_odd := by rw [pow_add]
      _ ≤ 3 ^ t * 2 ^ m_odd := Nat.mul_le_mul_right _ h3t_lo
  have h2Sy_lt : 2 ^ S * y < 3 * (3 ^ t * 2 ^ m_odd) := by
    have h3x_lt : 3 ^ t * x < 3 ^ t * (2 * 2 ^ m_odd) := by
      have h2m1 : 2 ^ (m_odd + 1) = 2 * 2 ^ m_odd := by rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_left (by rw [← h2m1]; exact hx.1.2) (by positivity)
    calc 2 ^ S * y = 3 ^ t * x + syracuseTupleC (syrHalvingTuple t x) := haff
      _ < 3 ^ t * (2 * 2 ^ m_odd) + 2 ^ (S + 2 * H) := Nat.add_lt_add h3x_lt hC_lt
      _ ≤ 3 ^ t * (2 * 2 ^ m_odd) + 3 ^ t * 2 ^ m_odd := Nat.add_le_add_left h2SH_le _
      _ = 3 * (3 ^ t * 2 ^ m_odd) := by ring
  have hy_lt_nat : y < 2 ^ (m_odd - 3 * q + 2) := by
    have h19q_le : 19 * q ≤ S := le_trans h19q hS.1
    have hmul_lt : 2 ^ (19 * q) * y < 2 ^ (19 * q) * 2 ^ (m_odd - 3 * q + 2) := by
      calc 2 ^ (19 * q) * y ≤ 2 ^ S * y := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide) h19q_le)
        _ < 3 * (3 ^ t * 2 ^ m_odd) := h2Sy_lt
        _ < 4 * (2 ^ (16 * q) * 2 ^ m_odd) := by
            have h1 : 3 ^ t * 2 ^ m_odd ≤ 2 ^ (16 * q) * 2 ^ m_odd := Nat.mul_le_mul_right _ h3t_hi
            have hpos_m : 0 < 2 ^ (16 * q) * 2 ^ m_odd := by positivity
            omega
        _ = 2 ^ (m_odd + 16 * q + 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, ← pow_add]; congr 1; omega
        _ = 2 ^ (19 * q) * 2 ^ (m_odd - 3 * q + 2) := by
            rw [← pow_add]; congr 1; dsimp [q]; omega
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hy_lt_real : (y : ℝ) < (2 : ℝ) ^ ((9 / 10 : ℝ) * (m_odd : ℝ)) := by
    have h9 : 10 * (m_odd - 3 * q + 2) ≤ 9 * m_odd := by dsimp [q]; omega
    have hleR : ((m_odd - 3 * q + 2 : ℕ) : ℝ) ≤ (9 / 10 : ℝ) * (m_odd : ℝ) := by
      have h9R : (10 : ℝ) * ((m_odd - 3 * q + 2 : ℕ) : ℝ) ≤ 9 * (m_odd : ℝ) := by exact_mod_cast h9
      linarith
    have h2_lt : (y : ℝ) < (2 : ℝ) ^ (m_odd - 3 * q + 2) := by exact_mod_cast hy_lt_nat
    have hpow : (2 : ℝ) ^ (m_odd - 3 * q + 2) ≤ (2 : ℝ) ^ ((9 / 10 : ℝ) * (m_odd : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hleR
    exact lt_of_lt_of_le h2_lt hpow
  have hdiv_ge : 2 ^ (m_odd / 2) ≤ (3 ^ t * 2 ^ m_odd) / 2 ^ S := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have h2m2 : m_odd / 2 + S ≤ 15 * q + m_odd := by dsimp [q] at hS_le_m2 ⊢; omega
    calc 2 ^ (m_odd / 2) * 2 ^ S = 2 ^ (m_odd / 2 + S) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (15 * q + m_odd) := Nat.pow_le_pow_right (by decide) h2m2
      _ = 2 ^ (15 * q) * 2 ^ m_odd := by rw [pow_add]
      _ ≤ 3 ^ t * 2 ^ m_odd := Nat.mul_le_mul_right _ h3t_lo
  have hq_pos : 0 < (3 ^ t * 2 ^ m_odd) / 2 ^ S :=
    lt_of_lt_of_le (by positivity) hdiv_ge
  have hktgt_ge : m_odd / 2 ≤ k_tgt :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) hq_pos.ne').mpr hdiv_ge
  have hk2S_le : 2 ^ k_tgt * 2 ^ S ≤ 3 ^ t * 2 ^ m_odd := by
    exact (Nat.le_div_iff_mul_le (by positivity)).mp (Nat.pow_log_le_self 2 hq_pos.ne')
  have hy_mem : y ∈ Finset.Ico (2 ^ k_tgt) (2 ^ (k_tgt + 3)) := by
    have hlt_log1 : (3 ^ t * 2 ^ m_odd) / 2 ^ S < 2 ^ (k_tgt + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have hlt_num : 3 ^ t * 2 ^ m_odd < 2 ^ S * 2 ^ (k_tgt + 1) := by
      have hdm := Nat.div_add_mod (3 ^ t * 2 ^ m_odd) (2 ^ S)
      have hmod : (3 ^ t * 2 ^ m_odd) % 2 ^ S < 2 ^ S := Nat.mod_lt _ (by positivity)
      nlinarith
    have hy_lo : 2 ^ k_tgt ≤ y := by
      have hx_lo' : 2 ^ m_odd ≤ x := by simpa only [Nat.add_sub_cancel] using hx.1.1
      have hmul : 2 ^ S * 2 ^ k_tgt ≤ 2 ^ S * y := by
        calc 2 ^ S * 2 ^ k_tgt = 2 ^ k_tgt * 2 ^ S := by ring
          _ ≤ 3 ^ t * 2 ^ m_odd := hk2S_le
          _ ≤ 3 ^ t * x := Nat.mul_le_mul_left _ hx_lo'
          _ ≤ 3 ^ t * x + syracuseTupleC (syrHalvingTuple t x) := Nat.le_add_right _ _
          _ = 2 ^ S * y := haff.symm
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hy_hi : y < 2 ^ (k_tgt + 3) := by
      have hmul : 2 ^ S * y < 2 ^ S * 2 ^ (k_tgt + 3) := by
        calc 2 ^ S * y < 3 * (3 ^ t * 2 ^ m_odd) := h2Sy_lt
          _ < 4 * (2 ^ S * 2 ^ (k_tgt + 1)) := by nlinarith
          _ = 2 ^ S * 2 ^ (k_tgt + 3) := by
              rw [show k_tgt + 3 = (k_tgt + 1) + 2 by omega, pow_add]
              norm_num; ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact Finset.mem_Ico.mpr ⟨hy_lo, hy_hi⟩
  have hy_shells : y ∈ oddDyadicShell (k_tgt + 1) ∪ oddDyadicShell (k_tgt + 2) ∪
      oddDyadicShell (k_tgt + 3) := by
    rw [Finset.mem_Ico] at hy_mem
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h1 : y < 2 ^ (k_tgt + 1)
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by simpa using hy_mem.1, h1⟩, hy_odd⟩))
    · by_cases h2 : y < 2 ^ (k_tgt + 2)
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by simpa using Nat.not_lt.mp h1, h2⟩, hy_odd⟩))
      · exact Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by simpa using Nat.not_lt.mp h2, hy_mem.2⟩, hy_odd⟩)
  exact ⟨hy_odd, hy_lt_real, hktgt_ge, hk2S_le, hy_shells⟩

end PostTaoBridge.SuffixMomentAndPointwiseFiber

/- APAF Bioinformatics | SuffixMomentAndPointwiseFiber.lean | Approved | 2026-12-06 -/
