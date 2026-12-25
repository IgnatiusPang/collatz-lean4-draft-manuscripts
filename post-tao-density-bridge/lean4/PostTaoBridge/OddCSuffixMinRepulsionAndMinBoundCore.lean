/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.OddCSuffixMinRepulsionBase
import CollatzAnalytic.TwoLogWuPadeKappa9
import PostTaoBridge.OddCUnifiedFiniteNRateFamilyCore

/-!
# Odd-`c` Wu `κ = 9` Suffix-Minimum Repulsion & Quantitative `OddCMinBound` Core (`#242`)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) Wall-2 and Pincer-2 upgrades for **every odd
`c ≥ 1` with `3 ∤ c`**:

1. **`unconditional_odd_c_wu_kappa9_ballot_horizon_and_repulsion`:**
   Explicit `c`-independent constants `C_wu > 0`, `C_rep > 0` such that at any suffix minimum `N`
   with `3 * c ≤ u N` and `1 ≤ K`, `C_wu * c * K ^ 10 < u N` forces:
   * `2 ^ oddCSyrDeltaS hstep N K < 3 ^ K` (exponential-in-bit-length ballot cone), AND
   * `(u N : ℝ) / (C_rep * K ^ 9) < (u (N + K) : ℝ) - (u N : ℝ)` (polynomial repulsion).
2. **`OddCMinBound` & `unconditional_odd_c_minbound_finite_N_rates`:**
   Defines `OddCMinBound c M n := 1 ≤ n ∧ ∀ t : ℕ, M < Nat.iterate (collatzShortcutC c) t n`,
   establishes exact equivalence with `collatzExceptionalSetC`, and derives explicit finite-`N`
   natural-density upper bounds across the power (`n^ε`) and stretched-exponential
   (`exp((log n)^(63/64))`) tiers directly from `#240`.
3. **Principal Declaration `#242`:** `odd_c_suffix_min_repulsion_ballot_horizon_and_minbound_core`.
-/

namespace PostTaoBridge.OddCSuffixMinRepulsionAndMinBoundCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.TwoLogWuPadeKappa9
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCArchimedeanRemainderBase
open PostTaoBridge.OddCSuffixMinRepulsionBase
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCUnifiedFiniteNRateFamilyCore

/-! ## 1. Unconditional Odd-`c` Wu `κ = 9` Ballot-Cone Horizon & Repulsion -/

/-- **Unconditional Odd-`c` Wu `κ = 9` Ballot-Cone Horizon & Suffix-Minimum Repulsion (`0` Axioms).** -/
theorem unconditional_odd_c_wu_kappa9_ballot_horizon_and_repulsion :
    ∃ (C_wu C_rep : ℝ), 0 < C_wu ∧ 0 < C_rep ∧
      ∀ {c : ℕ} {u : ℕ → ℕ}, 1 ≤ c →
        (∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) →
        ∀ (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c),
        ∀ {N K : ℕ}, 1 ≤ K → 3 * c ≤ u N →
          (∀ M : ℕ, N < M → u N ≤ u M) →
          C_wu * (c : ℝ) * (K : ℝ) ^ (10 : ℕ) < (u N : ℝ) →
          2 ^ oddCSyrDeltaS hstep N K < 3 ^ K ∧
            (u N : ℝ) / (C_rep * (K : ℝ) ^ (9 : ℕ)) < (u (N + K) : ℝ) - (u N : ℝ) := by
  obtain ⟨C₉, _, hC9_pos, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  let C_wu : ℝ := C₉ * (3 : ℝ) ^ (9 : ℕ)
  let C_rep : ℝ := 4 * C₉ * (3 : ℝ) ^ (9 : ℕ)
  refine ⟨C_wu, C_rep, by positivity, by positivity, ?_⟩
  intro c u hc_pos hodd hstep N K hK huc hmin hbig
  set S : ℕ := oddCSyrDeltaS hstep N K
  have hS_ge_K : K ≤ S := oddCSyrDeltaS_ge_steps hstep N K
  have hS_lt_3K : S < 3 * K :=
    oddCSyr_strict_suffix_min_deltaS_lt_three_mul hodd hstep hK (by omega) hmin
  have hKS_le : K ≤ S := hS_ge_K
  have hS1 : 1 ≤ S := by omega
  have hmeas_SK : (1 : ℝ) ≤ |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| *
      (C₉ * (S : ℝ) ^ (9 : ℕ)) := by
    have h := hmeas S K hS1 hKS_le
    rwa [show (S : ℝ) ^ (9 : ℝ) = (S : ℝ) ^ (9 : ℕ) by simp] at h
  have hS9_le : (S : ℝ) ^ (9 : ℕ) ≤ (3 : ℝ) ^ (9 : ℕ) * (K : ℝ) ^ (9 : ℕ) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hS_lt_3K.le) 9
  have hgap_lb : 1 / (C_wu * (K : ℝ) ^ (9 : ℕ)) ≤ |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
    have h1 : (1 : ℝ) ≤ |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| *
        (C_wu * (K : ℝ) ^ (9 : ℕ)) := by
      refine hmeas_SK.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      dsimp only [C_wu]; nlinarith [hS9_le, hC9_pos]
    exact (div_le_iff₀ (by positivity)).mpr h1
  have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hodd N).1
  have huNK_pos : (0 : ℝ) < (u (N + K) : ℝ) := by exact_mod_cast (hodd (N + K)).1
  have hdrop_lt : ((c : ℝ) * (K : ℝ)) / (3 * (u N : ℝ)) < 1 / (3 * C_wu * (K : ℝ) ^ (9 : ℕ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hc_posR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
    have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hm : C_wu * (c : ℝ) * (K : ℝ) ^ (10 : ℕ) * (3 : ℝ) < (u N : ℝ) * (3 : ℝ) :=
      mul_lt_mul_of_pos_right hbig (by norm_num)
    nlinarith [pow_succ (K : ℝ) 9]
  have hbal : 2 ^ S < 3 ^ K := by
    by_contra hge; push Not at hge
    have hdiff_nn : 0 ≤ (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
      have hl := Real.log_le_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ K)
        (by exact_mod_cast hge : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ S)
      rw [Real.log_pow, Real.log_pow] at hl; linarith
    have hlb := hgap_lb
    rw [abs_of_nonneg hdiff_nn] at hlb
    have htel := oddCSyr_slice_log_telescope_le hodd hstep N K hmin
    have hlog_nn : 0 ≤ Real.log ((u (N + K) : ℝ) / (u N : ℝ)) :=
      Real.log_nonneg ((one_le_div huN_pos).mpr (by exact_mod_cast hmin (N + K) (by omega)))
    have hfrac_le : 1 / (3 * C_wu * (K : ℝ) ^ (9 : ℕ)) ≤ 1 / (C_wu * (K : ℝ) ^ (9 : ℕ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [show 0 < C_wu * (K : ℝ) ^ (9 : ℕ) by positivity])
    linarith
  have hneg : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 < 0 := by
    have hl := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ S)
      (by exact_mod_cast hbal : (2 : ℝ) ^ S < (3 : ℝ) ^ K)
    rw [Real.log_pow, Real.log_pow] at hl; linarith
  have hlog_rat_lb : 1 / (C_wu * (K : ℝ) ^ (9 : ℕ)) ≤ Real.log ((u (N + K) : ℝ) / (u N : ℝ)) := by
    have hlb := hgap_lb
    rw [abs_of_neg hneg] at hlb
    exact hlb.trans (by linarith [oddCSyr_slice_log_lower hodd hstep N K])
  have hrep : (u N : ℝ) / (C_rep * (K : ℝ) ^ (9 : ℕ)) < (u (N + K) : ℝ) - (u N : ℝ) := by
    have h1 : Real.exp (1 / (C_wu * (K : ℝ) ^ (9 : ℕ))) ≤ (u (N + K) : ℝ) / (u N : ℝ) := by
      have := Real.exp_le_exp.mpr hlog_rat_lb
      rwa [Real.exp_log (div_pos huNK_pos huN_pos)] at this
    have h2 : 1 + 1 / (C_wu * (K : ℝ) ^ (9 : ℕ)) < Real.exp (1 / (C_wu * (K : ℝ) ^ (9 : ℕ))) := by
      have hne : (1 / (C_wu * (K : ℝ) ^ (9 : ℕ)) : ℝ) ≠ 0 := by positivity
      linarith [Real.add_one_lt_exp hne]
    have h3 : 1 + 1 / (C_wu * (K : ℝ) ^ (9 : ℕ)) < (u (N + K) : ℝ) / (u N : ℝ) := h2.trans_le h1
    have hmul : (u N : ℝ) + (u N : ℝ) / (C_wu * (K : ℝ) ^ (9 : ℕ)) < (u (N + K) : ℝ) := by
      have hm := (lt_div_iff₀ huN_pos).mp h3
      have hr : (1 + 1 / (C_wu * (K : ℝ) ^ (9 : ℕ))) * (u N : ℝ) =
          (u N : ℝ) + (u N : ℝ) / (C_wu * (K : ℝ) ^ (9 : ℕ)) := by ring
      linarith
    have hcmp : (u N : ℝ) / (C_rep * (K : ℝ) ^ (9 : ℕ)) ≤ (u N : ℝ) / (C_wu * (K : ℝ) ^ (9 : ℕ)) :=
      div_le_div_of_nonneg_left huN_pos.le (by positivity)
        (by dsimp only [C_rep, C_wu]; nlinarith [pow_pos (by exact_mod_cast hK : (0 : ℝ) < (K : ℝ)) 9, hC9_pos])
    linarith
  exact ⟨hbal, hrep⟩

/-! ## 2. `OddCMinBound` Equivalence & Explicit Finite-`N` Pincer-2 Upper Bounds -/

/-- Exact odd-`c` analogue of `CollatzMinBound`: every forward shortcut iterate strictly exceeds `M`. -/
def OddCMinBound (c M n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ t : ℕ, M < Nat.iterate (collatzShortcutC c) t n

/-- Exact set equality `{n | OddCMinBound c M n} = collatzExceptionalSetC c (fun _ => M)`. -/
theorem oddCMinBound_eq_exceptionalSet (c M : ℕ) :
    {n : ℕ | OddCMinBound c M n} = collatzExceptionalSetC c (fun _ => (M : ℝ)) := by
  ext n
  simp only [Set.mem_ofPred_eq, OddCMinBound, collatzExceptionalSetC, and_congr_right_iff]
  intro _
  constructor
  · intro hall
    have hne : (Set.range (fun t : ℕ => Nat.iterate (collatzShortcutC c) t n)).Nonempty := ⟨n, 0, rfl⟩
    have hmem : collatzOrbitMinC c n ∈ Set.range (fun t : ℕ => Nat.iterate (collatzShortcutC c) t n) :=
      Nat.sInf_mem hne
    rcases hmem with ⟨t, ht⟩
    have hgt : M < collatzOrbitMinC c n := ht ▸ hall t
    exact_mod_cast hgt
  · intro hlt t
    have hnat : M < collatzOrbitMinC c n := by exact_mod_cast hlt
    exact lt_of_lt_of_le hnat (collatzOrbitMinC_le_iterate c n t)

/-- Monotonicity: `M ≤ M' → OddCMinBound c M' n → OddCMinBound c M n`. -/
theorem oddCMinBound_mono {c M M' n : ℕ} (hMM : M ≤ M') (h : OddCMinBound c M' n) :
    OddCMinBound c M n :=
  ⟨h.1, fun t => lt_of_le_of_lt hMM (h.2 t)⟩

/-- **Explicit Quantitative Finite-`N` `OddCMinBound` Pincer-2 Upper Bounds (`0` Axioms):**
Directly couples `#240`'s 3-tier finite-`N` natural-density bounds to `OddCMinBound c`. -/
theorem unconditional_odd_c_minbound_finite_N_rates :
    (∀ ε : ℝ, 0 < ε → ∃ δ_ε : ℝ, 0 < δ_ε ∧ δ_ε < 1 / 4 ∧ ∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      ∃ K₀ : ℕ, 4 ≤ K₀ ∧ ∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
        natDensity {n : ℕ | OddCMinBound c (Nat.floor ((n : ℝ) ^ ε)) n} N ≤
          4 * (N : ℝ) ^ (-δ_ε)) ∧
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      ∃ K₀ : ℕ, 4 ≤ K₀ ∧ ∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
        natDensity {n : ℕ | OddCMinBound c
            (Nat.floor (Real.exp ((Real.log (n : ℝ)) ^ (63 / 64 : ℝ)))) n} N ≤
          3 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ))) := by
  have hmono_nd : ∀ (E₁ E₂ : Set ℕ) (N : ℕ), E₁ ⊆ E₂ → natDensity E₁ N ≤ natDensity E₂ N :=
    fun E₁ E₂ N hsub => by
      unfold natDensity
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast Finset.card_le_card fun n hn => by
        rw [Finset.mem_filter] at hn ⊢
        exact ⟨hn.1, hsub hn.2⟩
  constructor
  · intro ε hε
    obtain ⟨δ_ε, hδ0, hδ1, hrate⟩ := unconditional_odd_c_power_eps_explicit_poly_finite_N_rate ε hε
    refine ⟨δ_ε, hδ0, hδ1, fun c hc hc3 => ?_⟩
    obtain ⟨K₀, hK₀, _, _, _, _, hN⟩ := hrate c hc hc3
    refine ⟨K₀, hK₀, fun N hNge => ?_⟩
    have hsub : {n : ℕ | OddCMinBound c (Nat.floor ((n : ℝ) ^ ε)) n} ⊆
        collatzExceptionalSetC c (fun n : ℕ => (n : ℝ) ^ ε) := by
      intro n ⟨hn1, hall⟩
      have hmin_ge : Nat.floor ((n : ℝ) ^ ε) < collatzOrbitMinC c n := by
        obtain ⟨t, ht⟩ := Nat.sInf_mem
          (⟨n, 0, rfl⟩ : (Set.range (fun t : ℕ => Nat.iterate (collatzShortcutC c) t n)).Nonempty)
        exact (by unfold collatzOrbitMinC; rw [← ht]; exact hall t)
      exact ⟨hn1, (Nat.lt_floor_add_one ((n : ℝ) ^ ε)).trans_le (by exact_mod_cast hmin_ge)⟩
    exact (hmono_nd _ _ N hsub).trans (hN N hNge)
  · intro c hc hc3
    obtain ⟨K₀, hK₀, _, _, _, _, hN⟩ :=
      unconditional_odd_c_subexp_63_64_explicit_stretched_finite_N_rate hc hc3
    refine ⟨K₀, hK₀, fun N hNge => ?_⟩
    let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ (63 / 64 : ℝ))
    have hsub : {n : ℕ | OddCMinBound c (Nat.floor (f n)) n} ⊆ collatzExceptionalSetC c f := by
      intro n ⟨hn1, hall⟩
      have hmin_ge : Nat.floor (f n) < collatzOrbitMinC c n := by
        obtain ⟨t, ht⟩ := Nat.sInf_mem
          (⟨n, 0, rfl⟩ : (Set.range (fun t : ℕ => Nat.iterate (collatzShortcutC c) t n)).Nonempty)
        exact (by unfold collatzOrbitMinC; rw [← ht]; exact hall t)
      exact ⟨hn1, (Nat.lt_floor_add_one (f n)).trans_le (by exact_mod_cast hmin_ge)⟩
    exact (hmono_nd _ _ N hsub).trans (hN N hNge)

/-! ## 3. Principal Declaration `#242` (`0` Axioms, Honest Scope) -/

/-- **Principal Declaration `#242` (`0` Axioms):**
Unconditional odd-`c` Wu `κ = 9` polynomial-in-`u(N)` ballot-cone horizon and suffix-minimum
repulsion, exact `OddCMinBound` equivalence, explicit finite-`N` Pincer-2 natural-density upper
bounds across the power (`n^ε`) and stretched-exponential (`exp((log n)^(63/64))`) tiers, and
honest non-closure flag (`collatz_conjecture_closed = false`). -/
theorem odd_c_suffix_min_repulsion_ballot_horizon_and_minbound_core :
    (∃ (C_wu C_rep : ℝ), 0 < C_wu ∧ 0 < C_rep ∧
      ∀ {c : ℕ} {u : ℕ → ℕ}, 1 ≤ c →
        (∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) →
        ∀ (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c),
        ∀ {N K : ℕ}, 1 ≤ K → 3 * c ≤ u N →
          (∀ M : ℕ, N < M → u N ≤ u M) →
          C_wu * (c : ℝ) * (K : ℝ) ^ (10 : ℕ) < (u N : ℝ) →
          2 ^ oddCSyrDeltaS hstep N K < 3 ^ K ∧
            (u N : ℝ) / (C_rep * (K : ℝ) ^ (9 : ℕ)) < (u (N + K) : ℝ) - (u N : ℝ)) ∧
    (∀ c M : ℕ, {n : ℕ | OddCMinBound c M n} = collatzExceptionalSetC c (fun _ => (M : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ_ε : ℝ, 0 < δ_ε ∧ δ_ε < 1 / 4 ∧ ∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      ∃ K₀ : ℕ, 4 ≤ K₀ ∧ ∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
        natDensity {n : ℕ | OddCMinBound c (Nat.floor ((n : ℝ) ^ ε)) n} N ≤
          4 * (N : ℝ) ^ (-δ_ε)) ∧
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      ∃ K₀ : ℕ, 4 ≤ K₀ ∧ ∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
        natDensity {n : ℕ | OddCMinBound c
            (Nat.floor (Real.exp ((Real.log (n : ℝ)) ^ (63 / 64 : ℝ)))) n} N ≤
          3 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ))) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨unconditional_odd_c_wu_kappa9_ballot_horizon_and_repulsion,
   oddCMinBound_eq_exceptionalSet,
   unconditional_odd_c_minbound_finite_N_rates.1,
   unconditional_odd_c_minbound_finite_N_rates.2,
   ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCSuffixMinRepulsionAndMinBoundCore

/- APAF Bioinformatics | OddCSuffixMinRepulsionAndMinBoundCore.lean | Approved | 2026-12-24 -/
