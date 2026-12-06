/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PostTaoBridge.TaoSyracuseRenewalCore
import PostTaoBridge.CondEntropyCarryFlattening
import PostTaoBridge.DyadicShellNaturalDensity
import PostTaoBridge.TwoThreeAdicCosetCore

/-!
# Campaign 4 Pillar 2 (Part B): Pre-Exhaustion `ℓ₁` Renewal Core (`TwoThreeAdicRenewalL1`)

Defines `shellSyrDist`, `posTuplesLe`, `foldSyrZMod`, and proves the pre-exhaustion
`posTuplesLe` lower bounds on `stationarySyracuseMeasure` and `shellSyrDist` in
`namespace PostTaoBridge.TwoThreeAdicResonanceDecoupling`.
-/

namespace PostTaoBridge.TwoThreeAdicResonanceDecoupling

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.ConditionalCycleFiniteness
open PostTaoBridge.DirichletOrbitMultiPrimeProbe
open PostTaoBridge.TaoSyracuseRenewalCore

/-! ## 3. Pre-Exhaustion `ℓ₁` Renewal Convergence & `1 → 1` Bias Barrier -/

/-- Exact `N`-step deterministic Syracuse shell distribution on `ZMod (3^N)` over `[2^(k-1), 2^k)`. -/
noncomputable def shellSyrDist (N k : ℕ) : ZMod (3 ^ N) → ℝ :=
  fun y => (((oddDyadicShell k).filter
    (fun x => ((Nat.iterate syrOddStep N x : ℕ) : ZMod (3 ^ N)) = y)).card : ℝ) /
    ((oddDyadicShell k).card : ℝ)

lemma shellSyrDist_prob (N k : ℕ) (hk : 2 ≤ k) :
    (∀ y, 0 ≤ shellSyrDist N k y) ∧ ∑ y : ZMod (3 ^ N), shellSyrDist N k y = 1 := by
  have hcard : 0 < (oddDyadicShell k).card := by rw [oddDyadicShell_card hk]; positivity
  refine ⟨fun y => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  unfold shellSyrDist
  rw [← Finset.sum_div]
  have hsum_card : (∑ y : ZMod (3 ^ N), ((oddDyadicShell k).filter
      (fun x => ((Nat.iterate syrOddStep N x : ℕ) : ZMod (3 ^ N)) = y)).card) =
      (oddDyadicShell k).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨_, hx, rfl⟩⟩
    · intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hcast : (∑ y : ZMod (3 ^ N), (((oddDyadicShell k).filter
      (fun x => ((Nat.iterate syrOddStep N x : ℕ) : ZMod (3 ^ N)) = y)).card : ℝ)) =
      ((oddDyadicShell k).card : ℝ) := by
    exact_mod_cast hsum_card
  rw [hcast, div_self (Nat.cast_ne_zero.mpr hcard.ne')]

/-- Finite collection of all positive `N`-tuples summing to at most `M`. -/
def posTuplesLe : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | N + 1, M =>
    (Finset.Icc 1 M).biUnion fun c =>
      (posTuplesLe N (M - c)).image (fun rest => c :: rest)

lemma posTuplesLe_mem_iff : ∀ (N M : ℕ) (ks : List ℕ),
    ks ∈ posTuplesLe N M ↔ (ks.length = N ∧ (∀ c ∈ ks, 1 ≤ c) ∧ ks.sum ≤ M)
  | 0, M, ks => by
    simp only [posTuplesLe, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨rfl, _⟩; rfl
  | N + 1, M, ks => by
    simp only [posTuplesLe, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨c, ⟨hc1, hcM⟩, rest, hrest, rfl⟩
      obtain ⟨hlen, hpos, hsum⟩ := (posTuplesLe_mem_iff N (M - c) rest).mp hrest
      refine ⟨by simp [hlen], ?_, by simp; omega⟩
      intro d hd
      rw [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hc1
      · exact hpos d hd
    · rintro ⟨hlen, hpos, hsum⟩
      rcases ks with _ | ⟨c, rest⟩
      · simp at hlen
      · simp only [List.length_cons, Nat.succ.injEq, List.sum_cons] at hlen hsum
        have hc1 : 1 ≤ c := hpos c (by simp)
        have hrest_pos : ∀ d ∈ rest, 1 ≤ d := fun d hd => hpos d (by simp [hd])
        refine ⟨c, ⟨hc1, by omega⟩, rest, ?_, rfl⟩
        exact (posTuplesLe_mem_iff N (M - c) rest).mpr ⟨hlen, hrest_pos, by omega⟩

lemma posTuplesLe_sum_weight (N M : ℕ) :
    (1 : ℝ) - ∑ ks ∈ posTuplesLe N M, (1 / 2 : ℝ) ^ ks.sum =
      (1 / 2 : ℝ) ^ M * ∑ j ∈ Finset.range N, (Nat.choose M j : ℝ) := by
  induction N generalizing M with
  | zero => simp [posTuplesLe]
  | succ N ih =>
    induction M with
    | zero =>
      simp only [posTuplesLe]
      rw [Finset.sum_range_succ']
      simp [Nat.choose_zero_succ]
    | succ M ihM =>
      have hsplit : posTuplesLe (N + 1) (M + 1) =
          (posTuplesLe N M).image (fun rest => 1 :: rest) ∪
          ((posTuplesLe (N + 1) M).image fun ks => match ks with | [] => [] | c :: r => (c + 1) :: r) := by
        ext ks
        simp only [Finset.mem_union, Finset.mem_image, posTuplesLe_mem_iff]
        constructor
        · rintro ⟨hlen, hpos, hsum⟩
          rcases ks with _ | ⟨c, rest⟩
          · simp at hlen
          · simp only [List.length_cons, Nat.succ.injEq, List.sum_cons] at hlen hsum
            have hc : 1 ≤ c := hpos c (by simp)
            have hrp : ∀ d ∈ rest, 1 ≤ d := fun d hd => hpos d (by simp [hd])
            by_cases hc1 : c = 1
            · subst hc1
              exact Or.inl ⟨rest, ⟨hlen, hrp, by omega⟩, rfl⟩
            · refine Or.inr ⟨(c - 1) :: rest, ⟨by simp [hlen], ?_, by simp; omega⟩, ?_⟩
              · intro d hd
                rw [List.mem_cons] at hd
                rcases hd with rfl | hd
                · omega
                · exact hrp d hd
              · simp [show c - 1 + 1 = c by omega]
        · rintro (⟨rest, ⟨hlen, hrp, hsum⟩, rfl⟩ | ⟨ks', ⟨hlen, hpos', hsum'⟩, hks⟩)
          · refine ⟨by simp [hlen], ?_, by simp; omega⟩
            intro d hd
            rw [List.mem_cons] at hd
            rcases hd with rfl | hd <;> [exact le_rfl; exact hrp d hd]
          · rcases ks' with _ | ⟨c, rest⟩
            · simp at hlen
            · dsimp only at hks
              rw [← hks]
              simp only [List.length_cons, List.sum_cons] at hlen hsum' ⊢
              refine ⟨hlen, ?_, by omega⟩
              intro d hd
              rw [List.mem_cons] at hd
              rcases hd with rfl | hd
              · omega
              · exact hpos' d (by simp [hd])
      have hdisj : Disjoint ((posTuplesLe N M).image (fun rest => 1 :: rest))
          ((posTuplesLe (N + 1) M).image fun ks => match ks with | [] => [] | c :: r => (c + 1) :: r) := by
        rw [Finset.disjoint_left]
        intro ks h1 h2
        simp only [Finset.mem_image, posTuplesLe_mem_iff] at h1 h2
        rcases h1 with ⟨rest, _, rfl⟩
        rcases h2 with ⟨ks', ⟨hlen, hpos', _⟩, hks⟩
        rcases ks' with _ | ⟨c, r⟩
        · simp at hlen
        · dsimp only at hks
          have hc1 : 1 ≤ c := hpos' c (by simp)
          injection hks with hc_eq _
          omega
      have hinj1 : Set.InjOn (fun rest => (1 :: rest : List ℕ)) (posTuplesLe N M) := by
        intro a _ b _ hab; injection hab
      have hinj2 : Set.InjOn (fun ks : List ℕ => match ks with | [] => [] | c :: r => (c + 1) :: r)
          (posTuplesLe (N + 1) M) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, posTuplesLe_mem_iff] at ha hb
        rcases a with _ | ⟨ca, ra⟩
        · simp at ha
        · rcases b with _ | ⟨cb, rb⟩
          · simp at hb
          · dsimp only at hab
            injection hab with hc hr
            congr 1; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun a ha b hb h => hinj1 ha hb h),
        Finset.sum_image (fun a ha b hb h => hinj2 ha hb h)]
      have hsum1 : ∑ rest ∈ posTuplesLe N M, (1 / 2 : ℝ) ^ (1 :: rest).sum =
          (1 / 2 : ℝ) * ∑ rest ∈ posTuplesLe N M, (1 / 2 : ℝ) ^ rest.sum := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun rest _ => ?_
        rw [List.sum_cons, pow_add, pow_one]
      have hsum2 : ∑ ks ∈ posTuplesLe (N + 1) M,
          (1 / 2 : ℝ) ^ (match ks with | [] => [] | c :: r => (c + 1) :: r).sum =
          (1 / 2 : ℝ) * ∑ ks ∈ posTuplesLe (N + 1) M, (1 / 2 : ℝ) ^ ks.sum := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ks hks => ?_
        rw [posTuplesLe_mem_iff] at hks
        rcases ks with _ | ⟨c, r⟩
        · simp at hks
        · dsimp only
          rw [List.sum_cons, List.sum_cons, add_assoc, add_comm 1 r.sum, ← add_assoc,
            pow_add, pow_one, mul_comm]
      rw [hsum1, hsum2]
      have ih_M := ih M
      have hpascal : ∑ j ∈ Finset.range (N + 1), (Nat.choose (M + 1) j : ℝ) =
          ∑ j ∈ Finset.range N, (Nat.choose M j : ℝ) +
          ∑ j ∈ Finset.range (N + 1), (Nat.choose M j : ℝ) := by
        have hstep : ∑ j ∈ Finset.range (N + 1), (Nat.choose (M + 1) j : ℝ) =
            1 + ∑ j ∈ Finset.range N, ((Nat.choose M (j + 1) : ℝ) + (Nat.choose M j : ℝ)) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, Nat.cast_one]
          rw [add_comm _ (1 : ℝ)]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.choose_succ_succ, add_comm (Nat.choose M j)]
          push_cast; rfl
        rw [hstep, Finset.sum_add_distrib]
        have hshift : 1 + ∑ j ∈ Finset.range N, (Nat.choose M (j + 1) : ℝ) =
            ∑ j ∈ Finset.range (N + 1), (Nat.choose M j : ℝ) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, Nat.cast_one]
          ring
        linarith
      rw [hpascal, pow_succ']
      linarith

lemma choose_le_pow_nat (M j : ℕ) : Nat.choose M j ≤ M ^ j := by
  have hdesc : Nat.descFactorial M j ≤ M ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le M j) ih
  have hmul : Nat.factorial j * Nat.choose M j = Nat.descFactorial M j :=
    (Nat.descFactorial_eq_factorial_mul_choose M j).symm
  have h1 : Nat.choose M j ≤ Nat.factorial j * Nat.choose M j :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
  omega

/-- Left-fold Syracuse step on `ZMod (3^N)` along halving tuple `ks`. -/
def foldSyrZMod (N : ℕ) (ks : List ℕ) (z : ZMod (3 ^ N)) : ZMod (3 ^ N) :=
  ks.foldl (fun acc c => stepMap N ((c - 1) % syracusePeriod N + 1) acc) z

lemma stepMap_modPeriod_eq (N : ℕ) (hN : 1 ≤ N) (c : ℕ) (hc : 1 ≤ c) (x : ℕ)
    (hstep : 2 ^ c * syrOddStep x = 3 * x + 1) :
    (syrOddStep x : ZMod (3 ^ N)) =
      stepMap N ((c - 1) % syracusePeriod N + 1) (x : ZMod (3 ^ N)) := by
  set L := syracusePeriod N
  have hL : 1 ≤ L := syracusePeriod_pos N
  have hmod_lt : (c - 1) % L + 1 ≤ L := Nat.succ_le_of_lt (Nat.mod_lt (c - 1) hL)
  have h2L : (2 : ZMod (3 ^ N)) ^ L = 1 := two_pow_syracusePeriod_eq_one hN
  have hsum_exp : c + (L - ((c - 1) % L + 1)) = ((c - 1) / L + 1) * L := by
    have hmod_lt' : (c - 1) % L < L := Nat.mod_lt (c - 1) hL
    have hdm := Nat.div_add_mod (c - 1) L
    calc c + (L - ((c - 1) % L + 1))
        = (c - 1) + 1 + L - ((c - 1) % L + 1) := by omega
      _ = (L * ((c - 1) / L) + (c - 1) % L) + 1 + L - ((c - 1) % L + 1) := by rw [hdm]
      _ = L * ((c - 1) / L) + L := by omega
      _ = ((c - 1) / L + 1) * L := by ring
  have h2_mul : (2 : ZMod (3 ^ N)) ^ c * (2 : ZMod (3 ^ N)) ^ (L - ((c - 1) % L + 1)) = 1 := by
    rw [← pow_add, hsum_exp, mul_comm, pow_mul, h2L, one_pow]
  have hu : IsUnit ((2 : ZMod (3 ^ N)) ^ c) := two_pow_isUnit_zmod c N
  have hlhs : (2 : ZMod (3 ^ N)) ^ c * (syrOddStep x : ZMod (3 ^ N)) =
      3 * (x : ZMod (3 ^ N)) + 1 := by
    have hcast : ((2 ^ c * syrOddStep x : ℕ) : ZMod (3 ^ N)) =
        ((3 * x + 1 : ℕ) : ZMod (3 ^ N)) := congrArg Nat.cast hstep
    push_cast at hcast
    exact hcast
  have hrhs : (2 : ZMod (3 ^ N)) ^ c * stepMap N ((c - 1) % L + 1) (x : ZMod (3 ^ N)) =
      3 * (x : ZMod (3 ^ N)) + 1 := by
    unfold stepMap
    calc (2 : ZMod (3 ^ N)) ^ c * ((3 * (x : ZMod (3 ^ N)) + 1) * (2 : ZMod (3 ^ N)) ^ (L - ((c - 1) % L + 1)))
        = (3 * (x : ZMod (3 ^ N)) + 1) * ((2 : ZMod (3 ^ N)) ^ c * (2 : ZMod (3 ^ N)) ^ (L - ((c - 1) % L + 1))) := by ring
      _ = 3 * (x : ZMod (3 ^ N)) + 1 := by rw [h2_mul, mul_one]
  exact hu.mul_left_cancel (hlhs.trans hrhs.symm)

lemma syrOddStep_iter_eq_foldSyrZMod (N : ℕ) (hN : 1 ≤ N) :
    ∀ (t x : ℕ), 1 ≤ x → x % 2 = 1 →
      ((Nat.iterate syrOddStep t x : ℕ) : ZMod (3 ^ N)) =
        foldSyrZMod N (syrHalvingTuple t x) (x : ZMod (3 ^ N))
  | 0, x, _, _ => by simp [syrHalvingTuple, foldSyrZMod]
  | t + 1, x, hx, hodd => by
    rw [Function.iterate_succ_apply, syrHalvingTuple, foldSyrZMod, List.foldl_cons]
    have h1 := syrOddStep_iter_eq_foldSyrZMod N hN t (syrOddStep x) (syrOddStep_pos hx) (syrOddStep_odd hx)
    have h2 := stepMap_modPeriod_eq N hN (v2 (3 * x + 1)) (v2_three_mul_add_one_pos hodd) x
      (two_pow_v2_mul_syrOddStep hx)
    rw [← h2]
    exact h1

lemma foldSyrZMod_sub (N : ℕ) (ks : List ℕ) (a b : ZMod (3 ^ N)) :
    ∃ u : ZMod (3 ^ N), foldSyrZMod N ks a - foldSyrZMod N ks b = (3 : ZMod (3 ^ N)) ^ ks.length * u * (a - b) := by
  induction ks generalizing a b with
  | nil =>
    refine ⟨1, ?_⟩
    simp [foldSyrZMod]
  | cons c rest ih =>
    simp only [foldSyrZMod, List.foldl_cons, List.length_cons]
    have hstep : stepMap N ((c - 1) % syracusePeriod N + 1) a -
        stepMap N ((c - 1) % syracusePeriod N + 1) b =
        3 * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - ((c - 1) % syracusePeriod N + 1)) * (a - b) := by
      unfold stepMap; ring
    obtain ⟨u, hu⟩ := ih (stepMap N ((c - 1) % syracusePeriod N + 1) a)
      (stepMap N ((c - 1) % syracusePeriod N + 1) b)
    refine ⟨u * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - ((c - 1) % syracusePeriod N + 1)), ?_⟩
    unfold foldSyrZMod at hu
    rw [hu, hstep, pow_succ']
    ring

lemma foldSyrZMod_eq_zero_seed (N : ℕ) (ks : List ℕ) (hlen : ks.length = N)
    (z : ZMod (3 ^ N)) :
    foldSyrZMod N ks z = foldSyrZMod N ks 0 := by
  obtain ⟨u, hu⟩ := foldSyrZMod_sub N ks z 0
  rw [hlen, zmod_three_pow_self N, zero_mul, zero_mul] at hu
  exact sub_eq_zero.mp hu

lemma foldSyrZMod_modPeriod (N : ℕ) (ks : List ℕ) (z : ZMod (3 ^ N)) :
    foldSyrZMod N (ks.map fun c => (c - 1) % syracusePeriod N + 1) z = foldSyrZMod N ks z := by
  induction ks generalizing z with
  | nil => rfl
  | cons c rest ih =>
    simp only [foldSyrZMod, List.map_cons, List.foldl_cons, Nat.add_sub_cancel]
    have hL : 0 < syracusePeriod N := syracusePeriod_pos N
    rw [Nat.mod_eq_of_lt (Nat.mod_lt (c - 1) hL)]
    exact ih _

lemma syracuseRenewalOp_iter_eq_fin (N t : ℕ) (p : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ N)) :
    (syracuseRenewalOp N)^[t] p y =
      ∑ w : Fin t → Fin (syracusePeriod N),
        ∑ x : ZMod (3 ^ N), p x *
          if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x = y
          then ∏ i : Fin t, syracuseWeight N ((w i).1 + 1) else 0 := by
  induction t generalizing y with
  | zero =>
    simp only [Function.iterate_zero, id_eq, List.ofFn_zero, foldSyrZMod, List.foldl_nil,
      Finset.univ_unique, mul_ite, mul_zero]
    simp [eq_comm]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hop : syracuseRenewalOp N ((syracuseRenewalOp N)^[t] p) y =
        ∑ z : ZMod (3 ^ N), (syracuseRenewalOp N)^[t] p z *
          ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
            if stepMap N k z = y then syracuseWeight N k else 0 := rfl
    rw [hop]
    simp_rw [ih]
    have hIcc : ∀ z : ZMod (3 ^ N),
        (∑ k ∈ Finset.Icc 1 (syracusePeriod N),
          if stepMap N k z = y then syracuseWeight N k else 0) =
        ∑ a : Fin (syracusePeriod N),
          if stepMap N (a.1 + 1) z = y then syracuseWeight N (a.1 + 1) else 0 := by
      intro z
      rw [← Finset.sum_coe_sort (Finset.Icc 1 (syracusePeriod N))]
      let e : Fin (syracusePeriod N) ≃ Finset.Icc 1 (syracusePeriod N) :=
        { toFun := fun a => ⟨a.1 + 1, Finset.mem_Icc.mpr ⟨by omega, a.isLt⟩⟩
          invFun := fun k => ⟨k.1 - 1, by have hk := Finset.mem_Icc.mp k.2; omega⟩
          left_inv := fun a => by ext; simp
          right_inv := fun k => by ext; have hk := Finset.mem_Icc.mp k.2; simp; omega }
      exact (Fintype.sum_equiv e
        (fun a => if stepMap N (a.1 + 1) z = y then syracuseWeight N (a.1 + 1) else 0)
        (fun k => if stepMap N k.1 z = y then syracuseWeight N k.1 else 0) (fun _ => rfl)).symm
    simp_rw [hIcc]
    let hsnoc : (Fin (t + 1) → Fin (syracusePeriod N)) ≃
        (Fin t → Fin (syracusePeriod N)) × Fin (syracusePeriod N) :=
      { toFun := fun w => (fun i => w (Fin.castSucc i), w (Fin.last t))
        invFun := fun p => Fin.snoc (α := fun _ => Fin (syracusePeriod N)) p.1 p.2
        left_inv := fun w => by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last]
          · intro j; simp [Fin.snoc_castSucc]
        right_inv := fun p => by
          ext i
          · simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last] }
    rw [Fintype.sum_equiv hsnoc
      (fun (w : Fin (t + 1) → Fin (syracusePeriod N)) =>
        ∑ x : ZMod (3 ^ N), p x *
          if foldSyrZMod N (List.ofFn fun i : Fin (t + 1) => (w i).1 + 1) x = y
          then ∏ i : Fin (t + 1), syracuseWeight N ((w i).1 + 1) else 0)
      (fun (wa : (Fin t → Fin (syracusePeriod N)) × Fin (syracusePeriod N)) =>
        ∑ x : ZMod (3 ^ N), p x *
          if foldSyrZMod N (List.ofFn fun i : Fin (t + 1) =>
              (Fin.snoc (α := fun _ => Fin (syracusePeriod N)) wa.1 wa.2 i).1 + 1) x = y
          then ∏ i : Fin (t + 1), syracuseWeight N
              ((Fin.snoc (α := fun _ => Fin (syracusePeriod N)) wa.1 wa.2 i).1 + 1) else 0)
      (fun w => by
        have hsn : Fin.snoc (α := fun _ => Fin (syracusePeriod N)) (hsnoc w).1 (hsnoc w).2 = w := by
          ext i; refine Fin.lastCases ?_ ?_ i
          · simp [hsnoc, Fin.snoc_last]
          · intro j; simp [hsnoc, Fin.snoc_castSucc]
        rw [hsn])]
    rw [Fintype.sum_prod_type]
    have hfold_snoc : ∀ (w : Fin t → Fin (syracusePeriod N)) (a : Fin (syracusePeriod N)) (x : ZMod (3 ^ N)),
        foldSyrZMod N (List.ofFn fun i : Fin (t + 1) =>
            (Fin.snoc (α := fun _ => Fin (syracusePeriod N)) w a i).1 + 1) x =
          stepMap N (a.1 + 1) (foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x) := by
      intro w a x
      have hlist : (List.ofFn fun i : Fin (t + 1) =>
            (Fin.snoc (α := fun _ => Fin (syracusePeriod N)) w a i).1 + 1) =
          (List.ofFn fun i : Fin t => (w i).1 + 1) ++ [a.1 + 1] := by
        rw [List.ofFn_succ']
        have hcomp : (fun i : Fin t =>
            (Fin.snoc (α := fun _ => Fin (syracusePeriod N)) w a (Fin.castSucc i)).1 + 1) =
            (fun i : Fin t => (w i).1 + 1) := by
          ext i; simp [Fin.snoc_castSucc]
        have hlast : (Fin.snoc (α := fun _ => Fin (syracusePeriod N)) w a (Fin.last t)).1 + 1 =
            a.1 + 1 := by simp [Fin.snoc_last]
        rw [hcomp, hlast, List.concat_eq_append]
      have hL : 0 < syracusePeriod N := syracusePeriod_pos N
      unfold foldSyrZMod
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.add_sub_cancel,
        Nat.mod_eq_of_lt a.isLt]
    have hprod_snoc : ∀ (w : Fin t → Fin (syracusePeriod N)) (a : Fin (syracusePeriod N)),
        (∏ i : Fin (t + 1), syracuseWeight N
            ((Fin.snoc (α := fun _ => Fin (syracusePeriod N)) w a i).1 + 1)) =
          (∏ i : Fin t, syracuseWeight N ((w i).1 + 1)) * syracuseWeight N (a.1 + 1) := by
      intro w a
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hfold_snoc, hprod_snoc]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hinner_swap : (∑ x : ZMod (3 ^ N), ∑ z : ZMod (3 ^ N), ∑ a : Fin (syracusePeriod N),
        (p x * if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x = z
            then ∏ i : Fin t, syracuseWeight N ((w i).1 + 1) else 0) *
          if stepMap N (a.1 + 1) z = y then syracuseWeight N (a.1 + 1) else 0) =
        ∑ a : Fin (syracusePeriod N), ∑ x : ZMod (3 ^ N), ∑ z : ZMod (3 ^ N),
        (p x * if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x = z
            then ∏ i : Fin t, syracuseWeight N ((w i).1 + 1) else 0) *
          if stepMap N (a.1 + 1) z = y then syracuseWeight N (a.1 + 1) else 0 := by
      have h1 : ∀ x : ZMod (3 ^ N),
          (∑ z : ZMod (3 ^ N), ∑ a : Fin (syracusePeriod N),
            (p x * if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x = z
                then ∏ i : Fin t, syracuseWeight N ((w i).1 + 1) else 0) *
              if stepMap N (a.1 + 1) z = y then syracuseWeight N (a.1 + 1) else 0) =
          ∑ a : Fin (syracusePeriod N), ∑ z : ZMod (3 ^ N),
            (p x * if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x = z
                then ∏ i : Fin t, syracuseWeight N ((w i).1 + 1) else 0) *
              if stepMap N (a.1 + 1) z = y then syracuseWeight N (a.1 + 1) else 0 :=
        fun x => Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    rw [Finset.sum_comm, hinner_swap]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
    have hterm : ∀ z : ZMod (3 ^ N),
        p x * (if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x = z
            then ∏ i : Fin t, syracuseWeight N ((w i).1 + 1) else 0) *
          (if stepMap N (a.1 + 1) z = y then syracuseWeight N (a.1 + 1) else 0) =
        if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x = z then
          p x * ((∏ i : Fin t, syracuseWeight N ((w i).1 + 1)) *
            if stepMap N (a.1 + 1) z = y then syracuseWeight N (a.1 + 1) else 0)
        else 0 := by
      intro z
      split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    split_ifs <;> ring

lemma syracuseWeight_ge_geom_prefix (N c M : ℕ) (_hc : 1 ≤ c) (hcL : c ≤ syracusePeriod N) :
    ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ (c + j * syracusePeriod N) ≤ syracuseWeight N c := by
  set L := syracusePeriod N
  have hL : 1 ≤ L := syracusePeriod_pos N
  have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ L := by
    have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL
    linarith
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ L - 1 := by linarith
  have hgeom : (∑ j ∈ Finset.range (M + 1), ((1 / 2 : ℝ) ^ L) ^ j) * ((2 : ℝ) ^ L - 1) =
      (2 : ℝ) ^ L * (1 - ((1 / 2 : ℝ) ^ L) ^ (M + 1)) := by
    have hne : (1 / 2 : ℝ) ^ L ≠ 1 := by
      have hlt : (1 / 2 : ℝ) ^ L < 1 := pow_lt_one₀ (by positivity) (by norm_num) (by omega)
      linarith
    rw [geom_sum_eq hne]
    have h2L_ne : (2 : ℝ) ^ L ≠ 0 := by positivity
    have hpow_inv : (1 / 2 : ℝ) ^ L = 1 / (2 : ℝ) ^ L := by rw [one_div, inv_pow, one_div]
    rw [hpow_inv]
    field_simp [h2L_ne, show (1 - (2 : ℝ) ^ L) ≠ 0 by linarith]
    ring
  have hgeom_le : (∑ j ∈ Finset.range (M + 1), ((1 / 2 : ℝ) ^ L) ^ j) * ((2 : ℝ) ^ L - 1) ≤
      (2 : ℝ) ^ L := by
    rw [hgeom]
    have hnn : 0 ≤ ((1 / 2 : ℝ) ^ L) ^ (M + 1) := by positivity
    nlinarith
  have hsum_le : ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ (c + j * L) ≤
      (1 / 2 : ℝ) ^ c * ((2 : ℝ) ^ L / ((2 : ℝ) ^ L - 1)) := by
    have hfac : ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ (c + j * L) =
        (1 / 2 : ℝ) ^ c * ∑ j ∈ Finset.range (M + 1), ((1 / 2 : ℝ) ^ L) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add, mul_comm j L, pow_mul]
    rw [hfac]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (le_div_iff₀ hden_pos).mpr hgeom_le
  refine hsum_le.trans_eq ?_
  unfold syracuseWeight
  have hc_sub : (2 : ℝ) ^ L * (1 / 2 : ℝ) ^ c = (2 : ℝ) ^ (L - c) := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_eq_iff (by positivity : (2 : ℝ) ^ c ≠ 0),
      ← pow_add, Nat.sub_add_cancel hcL]
  calc (1 / 2 : ℝ) ^ c * ((2 : ℝ) ^ L / ((2 : ℝ) ^ L - 1))
      = ((2 : ℝ) ^ L * (1 / 2 : ℝ) ^ c) / ((2 : ℝ) ^ L - 1) := by ring
    _ = (2 : ℝ) ^ (L - c) / ((2 : ℝ) ^ L - 1) := by rw [hc_sub]

lemma stationarySyracuseMeasure_ge_posTuplesLe (N M : ℕ) (_hN : 1 ≤ N)
    (y : ZMod (3 ^ N)) :
    (∑ ks ∈ posTuplesLe N M, if foldSyrZMod N ks 0 = y then (1 / 2 : ℝ) ^ ks.sum else 0) ≤
      stationarySyracuseMeasure N y := by
  have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  unfold stationarySyracuseMeasure
  rw [syracuseRenewalOp_iter_eq_fin]
  have hdelta : ∀ (w : Fin N → Fin (syracusePeriod N)),
      (∑ x : ZMod (3 ^ N), (if x = 0 then (1 : ℝ) else 0) *
        if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) x = y
        then ∏ i : Fin N, syracuseWeight N ((w i).1 + 1) else 0) =
      if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) 0 = y
      then ∏ i : Fin N, syracuseWeight N ((w i).1 + 1) else 0 := by
    intro w
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x _ hx; simp [hx]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  simp_rw [hdelta]
  set L := syracusePeriod N
  have hL : 1 ≤ L := syracusePeriod_pos N
  have hprod_ge : ∀ w : Fin N → Fin L,
      (∑ j : Fin N → Fin (M + 1), (1 / 2 : ℝ) ^ (∑ i : Fin N, ((w i).1 + 1 + (j i).1 * L))) ≤
        ∏ i : Fin N, syracuseWeight N ((w i).1 + 1) := by
    intro w
    have hprod_sum : (∑ j : Fin N → Fin (M + 1), (1 / 2 : ℝ) ^ (∑ i : Fin N, ((w i).1 + 1 + (j i).1 * L))) =
        ∏ i : Fin N, ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ ((w i).1 + 1 + j * L) := by
      have h1 : ∀ j : Fin N → Fin (M + 1),
          (1 / 2 : ℝ) ^ (∑ i : Fin N, ((w i).1 + 1 + (j i).1 * L)) =
          ∏ i : Fin N, (1 / 2 : ℝ) ^ ((w i).1 + 1 + (j i).1 * L) := by
        intro j
        have hpow_fin : ∀ s : Finset (Fin N),
            (1 / 2 : ℝ) ^ (∑ i ∈ s, ((w i).1 + 1 + (j i).1 * L)) =
            ∏ i ∈ s, (1 / 2 : ℝ) ^ ((w i).1 + 1 + (j i).1 * L) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]
        exact hpow_fin Finset.univ
      simp_rw [h1]
      rw [← Fintype.prod_sum (fun i (j : Fin (M + 1)) => (1 / 2 : ℝ) ^ ((w i).1 + 1 + j.1 * L))]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ ((w i).1 + 1 + j * L)) (M + 1)
    rw [hprod_sum]
    have hprod_ind : ∀ s : Finset (Fin N),
        (∏ i ∈ s, ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ ((w i).1 + 1 + j * L)) ≤
          ∏ i ∈ s, syracuseWeight N ((w i).1 + 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (syracuseWeight_ge_geom_prefix N ((w a).1 + 1) M (by omega) (w a).isLt)
          ih (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity)
          (syracuseWeight_nonneg N ((w a).1 + 1))
    exact hprod_ind Finset.univ
  have hsum_le : (∑ w : Fin N → Fin L,
        if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) 0 = y
        then ∑ j : Fin N → Fin (M + 1), (1 / 2 : ℝ) ^ (∑ i : Fin N, ((w i).1 + 1 + (j i).1 * L))
        else 0) ≤
      ∑ w : Fin N → Fin L,
        if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) 0 = y
        then ∏ i : Fin N, syracuseWeight N ((w i).1 + 1) else 0 := by
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact hprod_ge w
    · exact le_rfl
  refine le_trans ?_ hsum_le
  let g : (Fin N → Fin L) × (Fin N → Fin (M + 1)) → List ℕ := fun p =>
    List.ofFn fun i : Fin N => (p.1 i).1 + 1 + (p.2 i).1 * L
  have hg_inj : Function.Injective g := by
    intro ⟨w₁, j₁⟩ ⟨w₂, j₂⟩ heq
    have hget : ∀ i : Fin N, (w₁ i).1 + 1 + (j₁ i).1 * L = (w₂ i).1 + 1 + (j₂ i).1 * L := by
      intro i
      have hi := congrArg (fun l : List ℕ => l[i.1]?) heq
      simpa [g] using hi
    have hw : w₁ = w₂ := by
      ext i
      have hi := hget i
      have hmod : ((w₁ i).1 + (j₁ i).1 * L) % L = ((w₂ i).1 + (j₂ i).1 * L) % L := by
        congr 1; omega
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (w₁ i).isLt, Nat.mod_eq_of_lt (w₂ i).isLt] at hmod
      exact hmod
    have hj : j₁ = j₂ := by
      ext i
      have hi := hget i
      have hw_i : (w₁ i).1 = (w₂ i).1 := congrArg (fun f : Fin N → Fin L => (f i).1) hw
      have hmul : (j₁ i).1 * L = (j₂ i).1 * L := by omega
      exact Nat.mul_right_cancel hL hmul
    exact Prod.ext hw hj
  have hg_fold : ∀ p : (Fin N → Fin L) × (Fin N → Fin (M + 1)),
      foldSyrZMod N (g p) 0 = foldSyrZMod N (List.ofFn fun i => (p.1 i).1 + 1) 0 := by
    intro ⟨w, j⟩
    rw [← foldSyrZMod_modPeriod N (g (w, j)) 0]
    congr 1
    dsimp [g]
    rw [List.map_ofFn]
    congr 1
    ext i
    simp only [Function.comp_apply]
    have hmod : ((w i).1 + 1 + (j i).1 * L - 1) % L + 1 = (w i).1 + 1 := by
      rw [show (w i).1 + 1 + (j i).1 * L - 1 = (w i).1 + (j i).1 * L by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (w i).isLt]
    exact hmod
  have hg_sum : ∀ p : (Fin N → Fin L) × (Fin N → Fin (M + 1)),
      (g p).sum = ∑ i : Fin N, ((p.1 i).1 + 1 + (p.2 i).1 * L) := by
    intro ⟨w, j⟩
    dsimp [g]
    rw [List.sum_ofFn]
  have hsub_img : posTuplesLe N M ⊆ (Finset.univ : Finset ((Fin N → Fin L) × (Fin N → Fin (M + 1)))).image g := by
    intro ks hks
    rw [posTuplesLe_mem_iff] at hks
    obtain ⟨hlen, hpos, hsum⟩ := hks
    have hlt_M1 : ∀ i : Fin N, (ks[i.1]'(by omega) - 1) / L < M + 1 := by
      intro i
      have hle_sum : ks[i.1]'(by omega) ≤ ks.sum :=
        List.le_sum_of_mem (List.getElem_mem (by omega))
      have h1 : ks[i.1]'(by omega) - 1 < M + 1 := by omega
      exact lt_of_le_of_lt (Nat.div_le_self _ _) h1
    let w : Fin N → Fin L := fun i => ⟨(ks[i.1]'(by omega) - 1) % L, Nat.mod_lt _ hL⟩
    let j : Fin N → Fin (M + 1) := fun i => ⟨(ks[i.1]'(by omega) - 1) / L, hlt_M1 i⟩
    refine Finset.mem_image.mpr ⟨(w, j), Finset.mem_univ _, ?_⟩
    apply List.ext_getElem
    · simp [g, hlen]
    · intro i hi1 hi2
      dsimp only [g, w, j]
      rw [List.getElem_ofFn]
      have hk_pos : 1 ≤ ks[i] := hpos _ (List.getElem_mem hi2)
      have hdm := Nat.div_add_mod (ks[i] - 1) L
      have hmc : (ks[i] - 1) / L * L = L * ((ks[i] - 1) / L) := mul_comm _ _
      change (ks[i] - 1) % L + 1 + (ks[i] - 1) / L * L = ks[i]
      rw [hmc]
      omega
  calc (∑ ks ∈ posTuplesLe N M, if foldSyrZMod N ks 0 = y then (1 / 2 : ℝ) ^ ks.sum else 0)
      ≤ ∑ ks ∈ (Finset.univ : Finset ((Fin N → Fin L) × (Fin N → Fin (M + 1)))).image g,
          if foldSyrZMod N ks 0 = y then (1 / 2 : ℝ) ^ ks.sum else 0 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun ks _ _ => ?_
        split_ifs <;> positivity
    _ = ∑ p : (Fin N → Fin L) × (Fin N → Fin (M + 1)),
          if foldSyrZMod N (g p) 0 = y then (1 / 2 : ℝ) ^ (g p).sum else 0 := by
        rw [Finset.sum_image (fun a _ b _ hab => hg_inj hab)]
    _ = ∑ w : Fin N → Fin L, ∑ j : Fin N → Fin (M + 1),
          if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) 0 = y
          then (1 / 2 : ℝ) ^ (∑ i : Fin N, ((w i).1 + 1 + (j i).1 * L)) else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hg_fold (w, j), hg_sum (w, j)]
    _ = ∑ w : Fin N → Fin L,
          if foldSyrZMod N (List.ofFn fun i => (w i).1 + 1) 0 = y
          then ∑ j : Fin N → Fin (M + 1), (1 / 2 : ℝ) ^ (∑ i : Fin N, ((w i).1 + 1 + (j i).1 * L))
          else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs with hw
        · rfl
        · simp


end PostTaoBridge.TwoThreeAdicResonanceDecoupling
