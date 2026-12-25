/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCMultiLegCoalescenceCore
import PostTaoBridge.OddCModularTwistedTransferCore
import PostTaoBridge.ThreeAdicClimbingCore

/-!
# Odd-`c` Pre-Exhaustion `ℓ₁` Renewal Convergence & `3`-Adic Climbing Cantor Core (`#232`)

Ports `TwoThreeAdicRenewalL1.lean` (plus the full `ℓ₁` renewal convergence theorem from
`TwoThreeAdicResonanceDecoupling.lean`) and `ThreeAdicClimbingCore.lean` (Declarations 37–39)
to odd `c ≥ 1` (`c % 3 ≠ 0`), certifying sharpness at `c = 17, x = 1` and `c = 3`:
1. `shellSyrDistC`, `shellSyrDistC_prob`, `stepMapC_modPeriod_eq`, `syrOddStepC_iter_eq_foldSyrZModC`,
   `foldSyrZModC_eq_zero_seed`, `stationarySyracuseMeasureC_prob`,
   `stationarySyracuseMeasureC_ge_posTuplesLe`, `shellSyrDistC_ge_posTuplesLe`, and
   `pre_exhaustion_dyadic_shell_exponential_renewal_convergence_odd_c`.
2. `syracuse_halving_tuple_locks_three_adic_state_odd_c`, `cantorTupleStateC`,
   `strictClimbingCantorSetC`, `strictClimbingCantorSetC_mem_units`,
   `strict_climbing_cantor_c_binomial_exponential_sparsity`, and
   `cycle_min_to_max_segment_strict_cantor_membership_odd_c` (both gap-controlled
   `3 * y r + c < 3 * y (r + 1)` — automatic for `c ≤ 5` — and universal exact product spread).
3. Certified sharpness witnesses `strict_climb_gap_sharpness_c17` and `cantor_units_sharpness_c3`.
-/

namespace PostTaoBridge.OddCRenewalAndClimbingCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.ThreeAdicClimbingCantorPinch
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCMultiLegCoalescenceCore

/-! ## 1. Odd-`c` Shell Distribution, `foldSyrZModC`, & `ℓ₁` Renewal Convergence -/

/-- Exact `N`-step deterministic odd-`c` Syracuse shell distribution on `ZMod (3^N)` over `[2^(k-1), 2^k)`. -/
noncomputable def shellSyrDistC (c N k : ℕ) : ZMod (3 ^ N) → ℝ :=
  fun y => (((oddDyadicShell k).filter
    (fun x => ((Nat.iterate (syrOddStepC c) N x : ℕ) : ZMod (3 ^ N)) = y)).card : ℝ) /
    ((oddDyadicShell k).card : ℝ)

lemma shellSyrDistC_prob (c N k : ℕ) (hk : 2 ≤ k) :
    (∀ y, 0 ≤ shellSyrDistC c N k y) ∧ ∑ y : ZMod (3 ^ N), shellSyrDistC c N k y = 1 := by
  have hcard : 0 < (oddDyadicShell k).card := by rw [oddDyadicShell_card hk]; positivity
  refine ⟨fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  unfold shellSyrDistC
  rw [← Finset.sum_div]
  have hsum_card : (∑ y : ZMod (3 ^ N), ((oddDyadicShell k).filter
      (fun x => ((Nat.iterate (syrOddStepC c) N x : ℕ) : ZMod (3 ^ N)) = y)).card) =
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
      (fun x => ((Nat.iterate (syrOddStepC c) N x : ℕ) : ZMod (3 ^ N)) = y)).card : ℝ)) =
      ((oddDyadicShell k).card : ℝ) := by
    exact_mod_cast hsum_card
  rw [hcast, div_self (Nat.cast_ne_zero.mpr hcard.ne')]

lemma stepMapC_modPeriod_eq (c N : ℕ) (hN : 1 ≤ N) (a : ℕ) (ha : 1 ≤ a) (x : ℕ)
    (hstep : 2 ^ a * syrOddStepC c x = 3 * x + c) :
    (syrOddStepC c x : ZMod (3 ^ N)) =
      stepMapC (c : ℤ) N ((a - 1) % syracusePeriod N + 1) (x : ZMod (3 ^ N)) := by
  set L := syracusePeriod N
  have hL : 1 ≤ L := syracusePeriod_pos N
  have h2L : (2 : ZMod (3 ^ N)) ^ L = 1 := two_pow_syracusePeriod_eq_one hN
  have hsum_exp : a + (L - ((a - 1) % L + 1)) = ((a - 1) / L + 1) * L := by
    have hmod_lt' : (a - 1) % L < L := Nat.mod_lt (a - 1) hL
    have hdm := Nat.div_add_mod (a - 1) L
    calc a + (L - ((a - 1) % L + 1))
        = (a - 1) + 1 + L - ((a - 1) % L + 1) := by omega
      _ = (L * ((a - 1) / L) + (a - 1) % L) + 1 + L - ((a - 1) % L + 1) := by rw [hdm]
      _ = L * ((a - 1) / L) + L := by omega
      _ = ((a - 1) / L + 1) * L := by ring
  have h2_mul : (2 : ZMod (3 ^ N)) ^ a * (2 : ZMod (3 ^ N)) ^ (L - ((a - 1) % L + 1)) = 1 := by
    rw [← pow_add, hsum_exp, mul_comm, pow_mul, h2L, one_pow]
  have hu : IsUnit ((2 : ZMod (3 ^ N)) ^ a) := two_pow_isUnit_zmod a N
  have hlhs : (2 : ZMod (3 ^ N)) ^ a * (syrOddStepC c x : ZMod (3 ^ N)) =
      3 * (x : ZMod (3 ^ N)) + (c : ZMod (3 ^ N)) := by
    have hcast : ((2 ^ a * syrOddStepC c x : ℕ) : ZMod (3 ^ N)) =
        ((3 * x + c : ℕ) : ZMod (3 ^ N)) := congrArg Nat.cast hstep
    push_cast at hcast
    exact hcast
  have hrhs : (2 : ZMod (3 ^ N)) ^ a * stepMapC (c : ℤ) N ((a - 1) % L + 1) (x : ZMod (3 ^ N)) =
      3 * (x : ZMod (3 ^ N)) + (c : ZMod (3 ^ N)) := by
    unfold stepMapC
    simp only [Int.cast_natCast]
    calc (2 : ZMod (3 ^ N)) ^ a *
          ((3 * (x : ZMod (3 ^ N)) + (c : ZMod (3 ^ N))) *
            (2 : ZMod (3 ^ N)) ^ (L - ((a - 1) % L + 1)))
        = (3 * (x : ZMod (3 ^ N)) + (c : ZMod (3 ^ N))) *
            ((2 : ZMod (3 ^ N)) ^ a * (2 : ZMod (3 ^ N)) ^ (L - ((a - 1) % L + 1))) := by ring
      _ = 3 * (x : ZMod (3 ^ N)) + (c : ZMod (3 ^ N)) := by rw [h2_mul, mul_one]
  exact hu.mul_left_cancel (hlhs.trans hrhs.symm)

lemma syrOddStepC_iter_eq_foldSyrZModC {c : ℕ} (hc_odd : c % 2 = 1) (N : ℕ) (hN : 1 ≤ N) :
    ∀ (t x : ℕ), 1 ≤ x → x % 2 = 1 →
      ((Nat.iterate (syrOddStepC c) t x : ℕ) : ZMod (3 ^ N)) =
        foldSyrZModC (c : ℤ) N (syrHalvingTupleC c t x) (x : ZMod (3 ^ N))
  | 0, x, _, _ => by simp [syrHalvingTupleC, foldSyrZModC]
  | t + 1, x, hx, hodd => by
    rw [Function.iterate_succ_apply, syrHalvingTupleC, foldSyrZModC, List.foldl_cons]
    have h1 := syrOddStepC_iter_eq_foldSyrZModC hc_odd N hN t (syrOddStepC c x)
      (syrOddStepC_pos hx) (syrOddStepC_odd hx)
    have h2 := stepMapC_modPeriod_eq c N hN (v2 (3 * x + c))
      (v2_three_mul_add_odd_pos hc_odd hodd) x (two_pow_v2_mul_syrOddStepC hx)
    rw [← h2]
    exact h1

lemma foldSyrZModC_sub (c : ℤ) (N : ℕ) (ks : List ℕ) (a b : ZMod (3 ^ N)) :
    ∃ u : ZMod (3 ^ N),
      foldSyrZModC c N ks a - foldSyrZModC c N ks b =
        (3 : ZMod (3 ^ N)) ^ ks.length * u * (a - b) := by
  induction ks generalizing a b with
  | nil => refine ⟨1, ?_⟩; simp [foldSyrZModC]
  | cons k rest ih =>
    simp only [foldSyrZModC, List.foldl_cons, List.length_cons]
    have hstep : stepMapC c N ((k - 1) % syracusePeriod N + 1) a -
        stepMapC c N ((k - 1) % syracusePeriod N + 1) b =
        3 * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - ((k - 1) % syracusePeriod N + 1)) * (a - b) := by
      unfold stepMapC; ring
    obtain ⟨u, hu⟩ := ih (stepMapC c N ((k - 1) % syracusePeriod N + 1) a)
      (stepMapC c N ((k - 1) % syracusePeriod N + 1) b)
    refine ⟨u * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - ((k - 1) % syracusePeriod N + 1)), ?_⟩
    unfold foldSyrZModC at hu
    rw [hu, hstep, pow_succ']
    ring

lemma foldSyrZModC_eq_zero_seed (c : ℤ) (N : ℕ) (ks : List ℕ) (hlen : ks.length = N)
    (z : ZMod (3 ^ N)) :
    foldSyrZModC c N ks z = foldSyrZModC c N ks 0 := by
  obtain ⟨u, hu⟩ := foldSyrZModC_sub c N ks z 0
  rw [hlen, zmod_three_pow_self N, zero_mul, zero_mul] at hu
  exact sub_eq_zero.mp hu

lemma stationarySyracuseMeasureC_prob {c : ℕ} (hc3 : c % 3 ≠ 0) (N : ℕ) :
    (∀ y, 0 ≤ stationarySyracuseMeasureC (c : ℤ) N y) ∧
    ∑ y : ZMod (3 ^ N), stationarySyracuseMeasureC (c : ℤ) N y = 1 := by
  have hcZ : (c : ℤ) % 3 ≠ 0 := by omega
  let e := mulOddCEquiv (c : ℤ) N hcZ
  have hpi := stationarySyracuseMeasure_prob N
  have hpt : ∀ y : ZMod (3 ^ N),
      stationarySyracuseMeasureC (c : ℤ) N (e y) = stationarySyracuseMeasure N y :=
    stationarySyracuseMeasureC_mul (c : ℤ) N hcZ
  refine ⟨fun y => ?_, ?_⟩
  · have h := hpt (e.symm y)
    rw [e.apply_symm_apply] at h
    rw [h]
    exact hpi.1 _
  · rw [← Equiv.sum_comp e]
    simp_rw [hpt]
    exact hpi.2

lemma stationarySyracuseMeasureC_ge_posTuplesLe {c : ℕ} (hc3 : c % 3 ≠ 0) (N M : ℕ) (hN : 1 ≤ N)
    (y : ZMod (3 ^ N)) :
    (∑ ks ∈ posTuplesLe N M,
      if foldSyrZModC (c : ℤ) N ks 0 = y then (1 / 2 : ℝ) ^ ks.sum else 0) ≤
      stationarySyracuseMeasureC (c : ℤ) N y := by
  have hcZ : (c : ℤ) % 3 ≠ 0 := by omega
  let e := mulOddCEquiv (c : ℤ) N hcZ
  let y₀ := e.symm y
  have hy : e y₀ = y := e.apply_symm_apply y
  have hmeas_eq : stationarySyracuseMeasureC (c : ℤ) N (e y₀) = stationarySyracuseMeasure N y₀ :=
    stationarySyracuseMeasureC_mul (c : ℤ) N hcZ y₀
  rw [← hy, hmeas_eq]
  have hcongr : (∑ ks ∈ posTuplesLe N M,
      if foldSyrZModC (c : ℤ) N ks 0 = e y₀ then (1 / 2 : ℝ) ^ ks.sum else 0) =
      ∑ ks ∈ posTuplesLe N M,
        if foldSyrZMod N ks 0 = y₀ then (1 / 2 : ℝ) ^ ks.sum else 0 := by
    refine Finset.sum_congr rfl fun ks _ => ?_
    have hmul : foldSyrZModC (c : ℤ) N ks 0 = e (foldSyrZMod N ks 0) :=
      foldSyrZModC_zero_eq_mul (c : ℤ) N ks
    rw [hmul]
    simp only [e.injective.eq_iff]
  rw [hcongr]
  exact stationarySyracuseMeasure_ge_posTuplesLe N M hN y₀

lemma shellSyrDistC_ge_posTuplesLe {c : ℕ} (hc_odd : c % 2 = 1) (N k : ℕ)
    (hN : 1 ≤ N) (_hk4 : 4 ≤ k) (_h2N : 2 * N ≤ k) (y : ZMod (3 ^ N)) :
    (∑ ks ∈ posTuplesLe N (k / 2),
      if foldSyrZModC (c : ℤ) N ks 0 = y then (1 / 2 : ℝ) ^ ks.sum else 0) ≤
      shellSyrDistC c N k y := by
  have hk2 : 2 ≤ k := by omega
  let M := k / 2
  let T := (posTuplesLe N M).filter (fun ks => foldSyrZModC (c : ℤ) N ks 0 = y)
  let hits : List ℕ → Finset ℕ := fun ks =>
    (oddDyadicShell k).filter (fun x => syrHalvingTupleC c N x = ks)
  have hsub : T.biUnion hits ⊆
      (oddDyadicShell k).filter (fun x => ((Nat.iterate (syrOddStepC c) N x : ℕ) : ZMod (3 ^ N)) = y) := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨ks, hks, hx_hit⟩ := hx
    rw [Finset.mem_filter, posTuplesLe_mem_iff] at hks
    rw [Finset.mem_filter] at hx_hit ⊢
    refine ⟨hx_hit.1, ?_⟩
    have hx_odd := Finset.mem_filter.mp hx_hit.1
    have hx_ico := Finset.mem_Ico.mp hx_odd.1
    have hx_pos : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by decide)) hx_ico.1
    rw [syrOddStepC_iter_eq_foldSyrZModC hc_odd N hN N x hx_pos hx_odd.2, hx_hit.2,
      foldSyrZModC_eq_zero_seed (c : ℤ) N ks hks.1.1 (x : ZMod (3 ^ N)), hks.2]
  have hdisj : (T : Set (List ℕ)).PairwiseDisjoint hits := by
    intro ks₁ _ ks₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [hits, Finset.mem_filter] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  have hcard_le : ∑ ks ∈ T, (hits ks).card ≤
      ((oddDyadicShell k).filter (fun x => ((Nat.iterate (syrOddStepC c) N x : ℕ) : ZMod (3 ^ N)) = y)).card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hcard_pos : (0 : ℝ) < ((oddDyadicShell k).card : ℝ) := by
    rw [oddDyadicShell_card hk2]; positivity
  have hterm_eq : ∀ ks ∈ T, ((hits ks).card : ℝ) / ((oddDyadicShell k).card : ℝ) =
      (1 / 2 : ℝ) ^ ks.sum := by
    intro ks hks
    rw [Finset.mem_filter, posTuplesLe_mem_iff] at hks
    have hdisc := dyadic_shell_halving_tuple_uniform_discrepancy_odd_c hc_odd hk2 ks hks.1.2.1 (by omega)
    have hhit_eq : (oddDyadicShell k).filter (fun x => syrHalvingTupleC c ks.length x = ks) = hits ks := by
      congr 1; ext x; rw [hks.1.1]
    have hrat := hdisc.2
    rw [hhit_eq] at hrat
    rw [hrat, ← Real.rpow_natCast (1 / 2 : ℝ) ks.sum, one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
  rw [← Finset.sum_filter (p := fun ks => foldSyrZModC (c : ℤ) N ks 0 = y)
    (f := fun ks => (1 / 2 : ℝ) ^ ks.sum)]
  calc (∑ ks ∈ T, (1 / 2 : ℝ) ^ ks.sum)
      = ∑ ks ∈ T, ((hits ks).card : ℝ) / ((oddDyadicShell k).card : ℝ) :=
        Finset.sum_congr rfl fun ks hks => (hterm_eq ks hks).symm
    _ = (∑ ks ∈ T, ((hits ks).card : ℝ)) / ((oddDyadicShell k).card : ℝ) := (Finset.sum_div ..).symm
    _ ≤ shellSyrDistC c N k y :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hcard_pos.le

/-- **Bonus Odd-`c` Pre-Exhaustion `ℓ₁` Exponential Renewal Convergence:**
For every odd `c ≥ 1` with `3 ∤ c`, `1 ≤ N`, and `2 ≤ k`,
`∑ y, |shellSyrDistC c N k y - stationarySyracuseMeasureC c N y| ≤ 4 * k^N * 2^(-k / 2)`. -/
theorem pre_exhaustion_dyadic_shell_exponential_renewal_convergence_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (N : ℕ) (hN : 1 ≤ N) :
    ∀ k : ℕ, 2 ≤ k →
      ∑ y : ZMod (3 ^ N), |shellSyrDistC c N k y - stationarySyracuseMeasureC (c : ℤ) N y| ≤
        4 * (k : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
  intro k hk
  have hp := shellSyrDistC_prob c N k hk
  have hpi := stationarySyracuseMeasureC_prob hc3 N
  have htriv : ∑ y : ZMod (3 ^ N), |shellSyrDistC c N k y - stationarySyracuseMeasureC (c : ℤ) N y| ≤ 2 := by
    calc ∑ y : ZMod (3 ^ N), |shellSyrDistC c N k y - stationarySyracuseMeasureC (c : ℤ) N y|
        ≤ ∑ y : ZMod (3 ^ N), (shellSyrDistC c N k y + stationarySyracuseMeasureC (c : ℤ) N y) :=
          Finset.sum_le_sum fun y _ =>
            (abs_sub _ _).trans (by rw [abs_of_nonneg (hp.1 y), abs_of_nonneg (hpi.1 y)])
      _ = (∑ y, shellSyrDistC c N k y) + (∑ y, stationarySyracuseMeasureC (c : ℤ) N y) :=
          Finset.sum_add_distrib
      _ = 2 := by rw [hp.2, hpi.2]; norm_num
  by_cases hpre : 4 ≤ k ∧ 2 * N ≤ k
  · obtain ⟨hk4, h2N⟩ := hpre
    let M := k / 2
    let q : ZMod (3 ^ N) → ℝ := fun y =>
      ∑ ks ∈ posTuplesLe N M, if foldSyrZModC (c : ℤ) N ks 0 = y then (1 / 2 : ℝ) ^ ks.sum else 0
    have hq_p : ∀ y, q y ≤ shellSyrDistC c N k y := shellSyrDistC_ge_posTuplesLe hc_odd N k hN hk4 h2N
    have hq_pi : ∀ y, q y ≤ stationarySyracuseMeasureC (c : ℤ) N y :=
      stationarySyracuseMeasureC_ge_posTuplesLe hc3 N M hN
    have hq_sum : ∑ y : ZMod (3 ^ N), q y = ∑ ks ∈ posTuplesLe N M, (1 / 2 : ℝ) ^ ks.sum := by
      unfold q; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ks _ => by simp [eq_comm]
    have hl1_le : ∑ y : ZMod (3 ^ N), |shellSyrDistC c N k y - stationarySyracuseMeasureC (c : ℤ) N y| ≤
        2 * (1 - ∑ ks ∈ posTuplesLe N M, (1 / 2 : ℝ) ^ ks.sum) := by
      have hpt : ∀ y, |shellSyrDistC c N k y - stationarySyracuseMeasureC (c : ℤ) N y| ≤
          (shellSyrDistC c N k y - q y) + (stationarySyracuseMeasureC (c : ℤ) N y - q y) := by
        intro y; have h1 := hq_p y; have h2 := hq_pi y; rw [abs_le]; constructor <;> linarith
      calc ∑ y, |shellSyrDistC c N k y - stationarySyracuseMeasureC (c : ℤ) N y|
          ≤ ∑ y, ((shellSyrDistC c N k y - q y) + (stationarySyracuseMeasureC (c : ℤ) N y - q y)) :=
            Finset.sum_le_sum fun y _ => hpt y
        _ = (∑ y, shellSyrDistC c N k y - ∑ y, q y) +
              (∑ y, stationarySyracuseMeasureC (c : ℤ) N y - ∑ y, q y) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = 2 * (1 - ∑ ks ∈ posTuplesLe N M, (1 / 2 : ℝ) ^ ks.sum) := by
            rw [hp.2, hpi.2, hq_sum]; ring
    rw [posTuplesLe_sum_weight] at hl1_le
    have hM_ge1 : 1 ≤ M := by dsimp [M]; omega
    have hM_le_k : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.div_le_self k 2
    have hN_le_k : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N ≤ k)
    have hbinom_le : ∑ j ∈ Finset.range N, (Nat.choose M j : ℝ) ≤ (k : ℝ) ^ N := by
      have hterm : ∀ j ∈ Finset.range N, (Nat.choose M j : ℝ) ≤ (k : ℝ) ^ (N - 1) := by
        intro j hj; rw [Finset.mem_range] at hj
        exact (by exact_mod_cast choose_le_pow_nat M j : (Nat.choose M j : ℝ) ≤ (M : ℝ) ^ j).trans
          ((pow_le_pow_right₀ (by exact_mod_cast hM_ge1) (by omega)).trans
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le_k _))
      have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
      rw [Finset.card_range, nsmul_eq_mul] at hsum
      refine hsum.trans ?_
      have h1 := mul_le_mul_of_nonneg_right hN_le_k (by positivity : 0 ≤ (k : ℝ) ^ (N - 1))
      rwa [← pow_succ', show N - 1 + 1 = N by omega] at h1
    have hhalf_le : (1 / 2 : ℝ) ^ M ≤ 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast 2 M, ← Real.rpow_neg (by norm_num)]
      have h2_eq : (2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) = (2 : ℝ) ^ (1 - (k : ℝ) / 2) := by
        calc (2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2)
            = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ (1 + -(k : ℝ) / 2) := (Real.rpow_add (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ (1 - (k : ℝ) / 2) := by congr 1; ring
      rw [h2_eq]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hdmR : (k : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast (by dsimp [M]; omega : k ≤ 2 * M + 1)
      linarith
    calc ∑ y, |shellSyrDistC c N k y - stationarySyracuseMeasureC (c : ℤ) N y|
        ≤ 2 * ((1 / 2 : ℝ) ^ M * ∑ j ∈ Finset.range N, (Nat.choose M j : ℝ)) := hl1_le
      _ ≤ 2 * ((2 * (2 : ℝ) ^ (-(k : ℝ) / 2)) * (k : ℝ) ^ N) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hhalf_le hbinom_le (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))
            (by norm_num)
      _ = 4 * (k : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ) / 2) := by ring
  · have hcases : k < 4 ∨ k < 2 * N := by omega
    have hge_half : (1 / 2 : ℝ) ≤ (k : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
      rcases hcases with hk4 | hk2N
      · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h1 : (2 : ℝ) ≤ (k : ℝ) ^ N :=
          le_trans hk2 (by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ k) hN)
        have h2 : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) := by
          rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ)) by norm_num]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hkle : (k : ℝ) ≤ 4 := by exact_mod_cast hk4.le
          linarith
        nlinarith
      · have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h2_le_k : (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (k : ℝ) ^ N := by
          have h1 : (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (2 : ℝ) ^ (N : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hkle : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hk2N.le
            linarith
          rw [Real.rpow_natCast] at h1
          exact h1.trans (pow_le_pow_left₀ (by norm_num) hk_ge2 N)
        have hprod : (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add (by norm_num), show (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 by ring, Real.rpow_zero]
        nlinarith [mul_le_mul_of_nonneg_right h2_le_k (by positivity : 0 ≤ (2 : ℝ) ^ (-(k : ℝ) / 2))]
    linarith

/-! ## 2. Odd-`c` `3`-Adic State Lock, Climbing Cantor Set, & Sharpness Witnesses -/

theorem syracuse_halving_tuple_locks_three_adic_state_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (t x₀ N : ℕ)
    (hx₀ : 1 ≤ x₀) (hodd : x₀ % 2 = 1) (hNt : N ≤ t) :
    let ks := syrHalvingTupleC c t x₀
    let K := ks.sum
    let x_t := Nat.iterate (syrOddStepC c) t x₀
    ks.length = t ∧ (∀ a ∈ ks, 1 ≤ a) ∧
      2 ^ K * x_t = 3 ^ t * x₀ + syracuseTupleCC c ks ∧
      (x_t : ZMod (3 ^ N)) = ((2 : ZMod (3 ^ N)) ^ K)⁻¹ * (syracuseTupleCC c ks : ZMod (3 ^ N)) := by
  intro ks K x_t
  have haff := syracuse_tuple_affine_eq_c c t x₀ hx₀
  refine ⟨syrHalvingTupleC_length c t x₀, syrHalvingTupleC_pos hc_odd hx₀ hodd, haff, ?_⟩
  have hcast : ((2 ^ K * x_t : ℕ) : ZMod (3 ^ N)) =
      ((3 ^ t * x₀ + syracuseTupleCC c ks : ℕ) : ZMod (3 ^ N)) := congrArg Nat.cast haff
  push_cast at hcast
  have h3t0 : (3 : ZMod (3 ^ N)) ^ t = 0 := by
    rw [show t = N + (t - N) by omega, pow_add, zmod_three_pow_self N, zero_mul]
  rw [h3t0, zero_mul, zero_add] at hcast
  have hu2 : IsUnit ((2 : ZMod (3 ^ N)) ^ K) := two_pow_isUnit_zmod K N
  have hinv := congrArg (fun z : ZMod (3 ^ N) => ((2 : ZMod (3 ^ N)) ^ K)⁻¹ * z) hcast
  have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu2, one_mul] at hinv
  exact hinv

/-- Odd-`c` Cantor residue map `ks ↦ c * cantorTupleState N ks`. -/
def cantorTupleStateC (c N : ℕ) (ks : List ℕ) : ZMod (3 ^ N) :=
  (c : ZMod (3 ^ N)) * cantorTupleState N ks

/-- Odd-`c` strict climbing Cantor subset of `ZMod (3^N)`. -/
noncomputable def strictClimbingCantorSetC (c N : ℕ) : Finset (ZMod (3 ^ N)) :=
  (strictClimbingCantorSet N).image (fun z => (c : ZMod (3 ^ N)) * z)

lemma strictClimbingCantorSetC_eq_image_tuples (c N : ℕ) :
    strictClimbingCantorSetC c N = (posTuplesLe N (strictMaxHalvingBudget N)).image (cantorTupleStateC c N) := by
  unfold strictClimbingCantorSetC strictClimbingCantorSet cantorTupleStateC
  rw [Finset.image_image]
  rfl

theorem strictClimbingCantorSetC_mem_units {c : ℕ} (hc3 : c % 3 ≠ 0) (N : ℕ) (hN : 1 ≤ N) :
    ∀ y ∈ strictClimbingCantorSetC c N, IsUnit y := by
  intro y hy
  rw [strictClimbingCantorSetC, Finset.mem_image] at hy
  rcases hy with ⟨z, hz, rfl⟩
  have huc : IsUnit (c : ZMod (3 ^ N)) := by
    simpa only [Int.cast_natCast] using isUnit_intCast_zmod_three_pow (c : ℤ) N (by omega)
  exact huc.mul (strictClimbingCantorSet_mem_units N hN z hz)

theorem strict_climbing_cantor_c_binomial_exponential_sparsity {c : ℕ} (hc3 : c % 3 ≠ 0) :
    (∀ N : ℕ, (strictClimbingCantorSetC c N).card = (strictClimbingCantorSet N).card) ∧
    (∀ N : ℕ, (strictClimbingCantorSetC c N).card ≤ Nat.choose (strictMaxHalvingBudget N) N) ∧
    (∀ N : ℕ, 1 ≤ N →
      ((strictClimbingCantorSetC c N).card : ℝ) / (2 * (3 : ℝ) ^ (N - 1)) ≤
        (3 / 2 : ℝ) * (3 : ℝ) ^ (-(50 / 1000 : ℝ) * (N : ℝ))) := by
  have hcard_eq : ∀ N : ℕ, (strictClimbingCantorSetC c N).card = (strictClimbingCantorSet N).card := by
    intro N
    unfold strictClimbingCantorSetC
    have huc : IsUnit (c : ZMod (3 ^ N)) := by
      simpa only [Int.cast_natCast] using isUnit_intCast_zmod_three_pow (c : ℤ) N (by omega)
    exact Finset.card_image_of_injective _ fun _ _ h => huc.mul_left_cancel h
  have hbase := strict_climbing_cantor_binomial_exponential_sparsity
  refine ⟨hcard_eq, fun N => by rw [hcard_eq]; exact hbase.1 N,
    fun N hN => by rw [hcard_eq]; exact hbase.2 N hN⟩

private lemma syr_orbit_telescoping_prod_odd_c (c : ℕ) :
    ∀ (t x : ℕ), 1 ≤ x →
      2 ^ (syrHalvingTupleC c t x).sum *
          (∏ r ∈ Finset.range t, Nat.iterate (syrOddStepC c) (r + 1) x) =
        ∏ r ∈ Finset.range t, (3 * Nat.iterate (syrOddStepC c) r x + c) := by
  intro t
  induction t with
  | zero => intro _ _; simp [syrHalvingTupleC]
  | succ t ih =>
    intro x hx
    have hih := ih (syrOddStepC c x) (syrOddStepC_pos hx)
    have hdy := two_pow_v2_mul_syrOddStepC (c := c) hx
    have hprod_y : (∏ r ∈ Finset.range (t + 1), Nat.iterate (syrOddStepC c) (r + 1) x) =
        syrOddStepC c x * ∏ r ∈ Finset.range t, Nat.iterate (syrOddStepC c) (r + 1) (syrOddStepC c x) := by
      rw [Finset.prod_range_succ']; simp [Function.iterate_succ_apply, mul_comm]
    have hprod_rhs : (∏ r ∈ Finset.range (t + 1), (3 * Nat.iterate (syrOddStepC c) r x + c)) =
        (3 * x + c) * ∏ r ∈ Finset.range t, (3 * Nat.iterate (syrOddStepC c) r (syrOddStepC c x) + c) := by
      rw [Finset.prod_range_succ']; simp [Function.iterate_succ_apply, mul_comm]
    rw [syrHalvingTupleC, List.sum_cons, pow_add, hprod_y, hprod_rhs]
    calc (2 ^ v2 (3 * x + c) * 2 ^ (syrHalvingTupleC c t (syrOddStepC c x)).sum) *
          (syrOddStepC c x * ∏ r ∈ Finset.range t, Nat.iterate (syrOddStepC c) (r + 1) (syrOddStepC c x))
        = (2 ^ v2 (3 * x + c) * syrOddStepC c x) *
            (2 ^ (syrHalvingTupleC c t (syrOddStepC c x)).sum *
              ∏ r ∈ Finset.range t, Nat.iterate (syrOddStepC c) (r + 1) (syrOddStepC c x)) := by ring
      _ = (3 * x + c) * ∏ r ∈ Finset.range t, (3 * Nat.iterate (syrOddStepC c) r (syrOddStepC c x) + c) := by
            rw [hdy, hih]

private lemma syr_prod_shift_eq_c (c t x : ℕ) :
    x * (∏ r ∈ Finset.range t, Nat.iterate (syrOddStepC c) (r + 1) x) =
      Nat.iterate (syrOddStepC c) t x * (∏ r ∈ Finset.range t, Nat.iterate (syrOddStepC c) r x) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, ih]; ring

private lemma syr_gap_climb_sum_lt {c : ℕ} :
    ∀ (t x : ℕ), 1 ≤ t → 1 ≤ x →
      (∀ r < t, 3 * Nat.iterate (syrOddStepC c) r x + c < 3 * Nat.iterate (syrOddStepC c) (r + 1) x) →
      2 ^ (syrHalvingTupleC c t x).sum < 3 ^ t := by
  intro t
  induction t with
  | zero => intro _ h1; omega
  | succ t ih =>
    intro x _ hx hgap
    rw [syrHalvingTupleC, List.sum_cons, pow_add]
    have hstep0 := hgap 0 (by omega)
    simp only [Nat.iterate] at hstep0
    have hdy := two_pow_v2_mul_syrOddStepC (c := c) hx
    have h2k0 : 2 ^ v2 (3 * x + c) < 3 :=
      lt_of_mul_lt_mul_right (by omega : 2 ^ v2 (3 * x + c) * syrOddStepC c x < 3 * syrOddStepC c x)
        (Nat.zero_le _)
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simpa [syrHalvingTupleC] using h2k0
    · have hgap' : ∀ r < t, 3 * Nat.iterate (syrOddStepC c) r (syrOddStepC c x) + c <
          3 * Nat.iterate (syrOddStepC c) (r + 1) (syrOddStepC c x) := fun r hr => by
        simpa [Function.iterate_succ_apply] using hgap (r + 1) (by omega)
      rw [pow_succ']
      exact Nat.mul_lt_mul'' h2k0 (ih (syrOddStepC c x) ht_pos (syrOddStepC_pos hx) hgap')

private lemma syrHalvingTupleC_mem_cantor_of_sum_lt {c : ℕ} (hc_odd : c % 2 = 1)
    (N_star x_min : ℕ) (hN : 1 ≤ N_star) (hx_pos : 1 ≤ x_min) (hodd : x_min % 2 = 1)
    (hsum : 2 ^ (syrHalvingTupleC c N_star x_min).sum < 3 ^ N_star) :
    (syrHalvingTupleC c N_star x_min).sum ≤ strictMaxHalvingBudget N_star ∧
      ((Nat.iterate (syrOddStepC c) N_star x_min : ℕ) : ZMod (3 ^ N_star)) ∈
        strictClimbingCantorSetC c N_star := by
  have hle := le_strictMaxHalvingBudget_of_pow_lt N_star _ hN hsum
  refine ⟨hle, ?_⟩
  have hlock := syracuse_halving_tuple_locks_three_adic_state_odd_c hc_odd N_star x_min N_star hx_pos hodd le_rfl
  rw [hlock.2.2.2, strictClimbingCantorSetC_eq_image_tuples]
  refine Finset.mem_image.mpr ⟨syrHalvingTupleC c N_star x_min,
    (posTuplesLe_mem_iff _ _ _).mpr ⟨hlock.1, hlock.2.1, hle⟩, ?_⟩
  unfold cantorTupleStateC cantorTupleState syracuseTupleCC
  push_cast; ring

theorem cycle_min_to_max_segment_strict_cantor_membership_odd_c {c : ℕ} (hc_odd : c % 2 = 1) :
    (∀ (N_star x_min : ℕ), 1 ≤ N_star →
      let y : ℕ → ℕ := fun r => Nat.iterate (syrOddStepC c) r x_min
      x_min % 2 = 1 → 1 ≤ x_min →
      (∀ r < N_star, 3 * y r + c < 3 * y (r + 1)) →
      2 ^ (syrHalvingTupleC c N_star x_min).sum < 3 ^ N_star ∧
        (syrHalvingTupleC c N_star x_min).sum ≤ strictMaxHalvingBudget N_star ∧
        ((y N_star : ℕ) : ZMod (3 ^ N_star)) ∈ strictClimbingCantorSetC c N_star) ∧
    (∀ (N_star x_min x_max : ℕ), 1 ≤ N_star →
      let y : ℕ → ℕ := fun r => Nat.iterate (syrOddStepC c) r x_min
      x_min % 2 = 1 → 1 ≤ x_min →
      y N_star = x_max →
      x_min * (∏ r ∈ Finset.range N_star, (3 * y r + c)) <
        3 ^ N_star * x_max * (∏ r ∈ Finset.range N_star, y r) →
      2 ^ (syrHalvingTupleC c N_star x_min).sum < 3 ^ N_star ∧
        (syrHalvingTupleC c N_star x_min).sum ≤ strictMaxHalvingBudget N_star ∧
        (x_max : ZMod (3 ^ N_star)) ∈ strictClimbingCantorSetC c N_star) := by
  constructor
  · intro N_star x_min hN y hodd hx_pos hgap
    have hsum := syr_gap_climb_sum_lt (c := c) N_star x_min hN hx_pos hgap
    exact ⟨hsum, syrHalvingTupleC_mem_cantor_of_sum_lt hc_odd N_star x_min hN hx_pos hodd hsum⟩
  · intro N_star x_min x_max hN y hodd hx_pos hyN hspread
    have htel := syr_orbit_telescoping_prod_odd_c c N_star x_min hx_pos
    have hsh := syr_prod_shift_eq_c c N_star x_min
    have hlhs : 2 ^ (syrHalvingTupleC c N_star x_min).sum * (x_max * ∏ r ∈ Finset.range N_star, y r) =
        x_min * ∏ r ∈ Finset.range N_star, (3 * y r + c) := by
      rw [← hyN]
      calc 2 ^ (syrHalvingTupleC c N_star x_min).sum * (y N_star * ∏ r ∈ Finset.range N_star, y r)
          = 2 ^ (syrHalvingTupleC c N_star x_min).sum * (x_min * ∏ r ∈ Finset.range N_star, y (r + 1)) := by
              rw [← hsh]
        _ = x_min * (2 ^ (syrHalvingTupleC c N_star x_min).sum * ∏ r ∈ Finset.range N_star, y (r + 1)) := by ring
        _ = x_min * ∏ r ∈ Finset.range N_star, (3 * y r + c) := by rw [htel]
    have hmul_lt :
        2 ^ (syrHalvingTupleC c N_star x_min).sum * (x_max * ∏ r ∈ Finset.range N_star, y r) <
        3 ^ N_star * (x_max * ∏ r ∈ Finset.range N_star, y r) := by
      rw [hlhs]
      calc x_min * ∏ r ∈ Finset.range N_star, (3 * y r + c)
          < 3 ^ N_star * x_max * ∏ r ∈ Finset.range N_star, y r := hspread
        _ = 3 ^ N_star * (x_max * ∏ r ∈ Finset.range N_star, y r) := by ring
    have hsum : 2 ^ (syrHalvingTupleC c N_star x_min).sum < 3 ^ N_star :=
      lt_of_mul_lt_mul_right hmul_lt (Nat.zero_le _)
    have hmem := syrHalvingTupleC_mem_cantor_of_sum_lt hc_odd N_star x_min hN hx_pos hodd hsum
    subst hyN
    exact ⟨hsum, hmem⟩

/-- Sharpness witness 1 (`c = 17, x = 1`): strictly climbing step fails `2 ^ K < 3 ^ t` without the gap hypothesis. -/
theorem strict_climb_gap_sharpness_c17 :
    syrOddStepC 17 1 = 5 ∧ 1 < syrOddStepC 17 1 ∧
      2 ^ (syrHalvingTupleC 17 1 1).sum = 4 ∧ ¬ (2 ^ (syrHalvingTupleC 17 1 1).sum < 3 ^ 1) := by
  have hv2_20 : v2 20 = 2 := by
    rw [show (20 : ℕ) = 2 * 10 by decide, v2_two_mul (by decide),
      show (10 : ℕ) = 2 * 5 by decide, v2_two_mul (by decide), v2_odd (by decide)]
  have hstep : syrOddStepC 17 1 = 5 := by unfold syrOddStepC; simp [hv2_20]
  have hsum : (syrHalvingTupleC 17 1 1).sum = 2 := by simp [syrHalvingTupleC, hv2_20]
  refine ⟨hstep, by omega, by rw [hsum]; decide, by rw [hsum]; decide⟩

/-- Sharpness witness 2 (`c = 3`): `c % 3 ≠ 0` is sharp for `strictClimbingCantorSetC_mem_units`. -/
theorem cantor_units_sharpness_c3 :
    cantorTupleStateC 3 1 [1] = 0 ∧ ¬ IsUnit (cantorTupleStateC 3 1 [1]) := by
  have h0 : cantorTupleStateC 3 1 [1] = 0 := by
    unfold cantorTupleStateC
    simp [show (3 : ZMod (3 ^ 1)) = 0 by decide]
  exact ⟨h0, by rw [h0]; exact not_isUnit_zero⟩

/-! ## 3. Principal Declaration `#232` (`0` Axioms, Honest Scope) -/

/-- **Principal Declaration `#232` (`0` Axioms):**
Bundles odd-`c` pre-exhaustion `ℓ₁` exponential renewal convergence, `3`-adic state lock,
`strictClimbingCantorSetC` unit property and binomial exponential sparsity, gap-controlled and
universal product-spread Cantor membership, `c = 17` / `c = 3` sharpness witnesses, and
`collatz_conjecture_closed = false`. -/
theorem odd_c_renewal_l1_and_three_adic_climbing_cantor_core :
    (∀ (c N k : ℕ), c % 2 = 1 → c % 3 ≠ 0 → 1 ≤ N → 2 ≤ k →
      ∑ y : ZMod (3 ^ N), |shellSyrDistC c N k y - stationarySyracuseMeasureC (c : ℤ) N y| ≤
        4 * (k : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ) / 2)) ∧
    (∀ (c N : ℕ), c % 3 ≠ 0 → 1 ≤ N →
      (∀ y ∈ strictClimbingCantorSetC c N, IsUnit y) ∧
      ((strictClimbingCantorSetC c N).card : ℝ) / (2 * (3 : ℝ) ^ (N - 1)) ≤
        (3 / 2 : ℝ) * (3 : ℝ) ^ (-(50 / 1000 : ℝ) * (N : ℝ))) ∧
    (∀ (c N_star x_min : ℕ), c % 2 = 1 → 1 ≤ N_star → x_min % 2 = 1 → 1 ≤ x_min →
      (∀ r < N_star,
        3 * Nat.iterate (syrOddStepC c) r x_min + c <
          3 * Nat.iterate (syrOddStepC c) (r + 1) x_min) →
      2 ^ (syrHalvingTupleC c N_star x_min).sum < 3 ^ N_star ∧
        ((Nat.iterate (syrOddStepC c) N_star x_min : ℕ) : ZMod (3 ^ N_star)) ∈
          strictClimbingCantorSetC c N_star) ∧
    (syrOddStepC 17 1 = 5 ∧ ¬ (2 ^ (syrHalvingTupleC 17 1 1).sum < 3 ^ 1)) ∧
    (cantorTupleStateC 3 1 [1] = 0 ∧ ¬ IsUnit (cantorTupleStateC 3 1 [1])) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ _ _ hc h3 hN hk =>
     pre_exhaustion_dyadic_shell_exponential_renewal_convergence_odd_c hc h3 _ hN _ hk,
   fun _ N hc3 hN =>
     ⟨strictClimbingCantorSetC_mem_units hc3 N hN,
      (strict_climbing_cantor_c_binomial_exponential_sparsity hc3).2.2 N hN⟩,
   fun _ N_star x_min hc hN hodd hx hgap =>
     let h := (cycle_min_to_max_segment_strict_cantor_membership_odd_c hc).1
       N_star x_min hN hodd hx hgap
     ⟨h.1, h.2.2⟩,
   ⟨strict_climb_gap_sharpness_c17.1, strict_climb_gap_sharpness_c17.2.2.2⟩,
   cantor_units_sharpness_c3,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCRenewalAndClimbingCore

-- APAF Bioinformatics | OddCRenewalAndClimbingCore.lean | Approved | 2026-12-24
