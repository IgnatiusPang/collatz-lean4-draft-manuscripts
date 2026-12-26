/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.OddCBohmValleyDriftBase
import PostTaoBridge.PeriodFreeValleySparsity
import PostTaoBridge.SubQuinticNecklaceCollapse

/-!
# Odd-`c` Forward Valley-Cone Decay, Explicit Period-Free Sparsity, & Cycle Collapse (`#258`)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) universal odd-`c` (`3 ∤ c`) closure lifting
`PeriodFreeValleySparsity.lean`, `SubQuinticNecklaceCollapse.lean`,
`CycleWordEntropyAnnihilation.lean`, and `StrictValleyDriftBase.lean`:

1. **`odd_c_forward_dyadic_valley_cone_decay`:**
   For every odd `c ≥ 1` and horizon `M ≥ 1`, every `x ≥ c * M * 2^M` remaining `≥ x` for `M`
   steps of `collatzShortcutC c` maps via `terrasVecC c M` into `valleyWords M`, whose exact
   binomial count satisfies `|(valleyWords M)| ≤ 2^((19 / 20) * M)`.
2. **`odd_c_explicit_period_free_global_sparsity`:**
   Completely explicit (no hidden existential `∃ k₀` or `∃ C`) shell and global bounds for every
   odd `c ≥ 1`:
   - For every `k` with `Nat.log 2 (c * k) + 2 ≤ k`, the `k`-th dyadic shell holds at most
     `(2 * c * k)^(1 / 20) * 2^((19 / 20) * k)` globally non-dropping seeds.
   - For every `X ≥ 2`:
     `|(oddCNonDroppingSeedsIn c X)| ≤ 64 * c^2 + 3 * (2 * c * (Nat.log 2 X + 1))^(1 / 20) * X^(19 / 20)`.
3. **`odd_c_brox_exponential_denom_implies_finitely_many_nontrivial_cycles`:**
   Universal odd-`c` Brox exponential-denominator finiteness criterion via the exact
   `c`-scaled suffix-excess numerator bound.
4. **`odd_c_kappa_cycle_min_and_necklace_count`:**
   For every odd `c ≥ 1` and any `HasTwoLogMeasure κ C_κ`, every `S`-step cycle minimum `x₀`
   satisfies `x₀ ≤ (c * C_κ / 3) * S^(κ + 1)`, yielding sub-`(κ + 1)` necklace bounds.
5. **`odd_c_five_trap_cycles_and_c3_sharpness_cert`:**
   Explicit verification that the disjoint `3x + 5` trap cycles `{1, 19, 23}` satisfy the exact
   Böhm–Sontacchi equation (`5 ∣ 2^S - 3^m`, `3 ∤ x₀`) and belong to `oddCNonDroppingSeedsIn 5 25`,
   while `c = 3` admits `3 → 6 → 3` showing `3 ∤ c` is sharp.
-/

namespace PostTaoBridge.OddCValleySparsityAndCycleCollapseCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.StrictValleyDriftBase
open PostTaoBridge.PeriodFreeValleySparsity
open PostTaoBridge.SubQuinticNecklaceCollapse
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCBohmValleyDriftBase
open CollatzAnalytic

/-! ## 1. Odd-`c` Non-Dropping Sets & Forward Valley-Cone Measure Decay -/

/-- Predicate stating that `x ≥ 1` stays `≥ x` for the first `M` steps of `collatzShortcutC c`. -/
def IsNonDroppingForC (c M x : ℕ) : Prop :=
  1 ≤ x ∧ ∀ t ≤ M, x ≤ Nat.iterate (collatzShortcutC c) t x

/-- Finset of integers in `[1, X]` whose full forward `collatzShortcutC c` orbit stays `≥ x`. -/
noncomputable def oddCNonDroppingSeedsIn (c X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter fun x => ∀ t : ℕ, x ≤ Nat.iterate (collatzShortcutC c) t x

/-- Linearised upper Bernoulli bound `(1 + u)^n ≤ 1 + 2 n u` for `0 ≤ u` and `n u ≤ 1 / 2`. -/
private lemma one_add_pow_le_linear_half (u : ℝ) (hu0 : 0 ≤ u) :
    ∀ n : ℕ, (n : ℝ) * u ≤ 1 / 2 → (1 + u) ^ n ≤ 1 + 2 * (n : ℝ) * u
  | 0, _ => by norm_num
  | n + 1, hn => by
    have hn_prev : (n : ℝ) * u ≤ 1 / 2 := by
      have hle : (n : ℝ) * u ≤ ((n + 1 : ℕ) : ℝ) * u :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hu0
      linarith
    have ih := one_add_pow_le_linear_half u hu0 n hn_prev
    have hmul : (1 + u) ^ (n + 1) ≤ (1 + 2 * (n : ℝ) * u) * (1 + u) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hquad : (1 + 2 * (n : ℝ) * u) * (1 + u) =
        1 + 2 * (n : ℝ) * u + u + 2 * ((n : ℝ) * u) * u := by ring
    have hlast : 2 * ((n : ℝ) * u) * u ≤ u := by nlinarith
    have hrhs : 1 + 2 * (n : ℝ) * u + u + u = 1 + 2 * ((n + 1 : ℕ) : ℝ) * u := by
      push_cast; ring
    linarith

private lemma shortcutItineraryC_succ (c : ℕ) :
    ∀ (k x : ℕ),
      shortcutItineraryC c (k + 1) x =
        shortcutItineraryC c k x ++ [decide (Nat.iterate (collatzShortcutC c) k x % 2 = 1)]
  | 0, x => by simp [shortcutItineraryC]; by_cases h : x % 2 = 1 <;> simp [h]
  | k + 1, x => by
    simp only [shortcutItineraryC, Function.iterate_succ_apply, List.cons_append]
    congr 1
    exact shortcutItineraryC_succ c k (collatzShortcutC c x)

/-- Multiplicative upper envelope along `M` non-dropping odd-`c` shortcut steps. -/
lemma odd_c_nonDropping_mul_upper {c : ℕ} (hc_odd : c % 2 = 1) (M x : ℕ)
    (hx1 : 1 ≤ x) (hge : ∀ t < M, x ≤ Nat.iterate (collatzShortcutC c) t x) :
    (2 : ℝ) ^ M * ((Nat.iterate (collatzShortcutC c) M x : ℕ) : ℝ) ≤
      (3 : ℝ) ^ wordOnes (shortcutItineraryC c M x) * (x : ℝ) *
        (1 + (c : ℝ) / (3 * (x : ℝ))) ^ wordOnes (shortcutItineraryC c M x) := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  suffices hgen : ∀ k : ℕ, k ≤ M →
      (2 : ℝ) ^ k * ((Nat.iterate (collatzShortcutC c) k x : ℕ) : ℝ) ≤
        (3 : ℝ) ^ wordOnes (shortcutItineraryC c k x) * (x : ℝ) *
          (1 + (c : ℝ) / (3 * (x : ℝ))) ^ wordOnes (shortcutItineraryC c k x) from
    hgen M le_rfl
  intro k
  induction k with
  | zero => intro _; simp [shortcutItineraryC, wordOnes]
  | succ k ih =>
    intro hk
    have ihk := ih (by omega)
    set y := Nat.iterate (collatzShortcutC c) k x
    have hy_ge : x ≤ y := hge k (by omega)
    have hy_pos : (0 : ℝ) < (y : ℝ) := lt_of_lt_of_le hxpos (by exact_mod_cast hy_ge)
    have hstep_rw : Nat.iterate (collatzShortcutC c) (k + 1) x = collatzShortcutC c y :=
      Function.iterate_succ_apply' _ k x
    have hlist_app : shortcutItineraryC c (k + 1) x =
        shortcutItineraryC c k x ++ [decide (y % 2 = 1)] :=
      shortcutItineraryC_succ c k x
    have hones_succ : wordOnes (shortcutItineraryC c (k + 1) x) =
        wordOnes (shortcutItineraryC c k x) + (if y % 2 = 1 then 1 else 0) := by
      rw [hlist_app, wordOnes_append]
      by_cases hy : y % 2 = 1 <;> simp [hy, wordOnes]
    have htwo := collatzShortcutC_two_mul_eq_of_odd hc_odd y
    rw [hstep_rw, hones_succ]
    have hpow2 : (2 : ℝ) ^ (k + 1) * (collatzShortcutC c y : ℝ) =
        (2 : ℝ) ^ k * (2 * (collatzShortcutC c y : ℝ)) := by ring
    rw [hpow2]
    by_cases hy : y % 2 = 1
    · simp only [hy, decide_true, ↓reduceIte] at htwo ⊢
      have hstep_r : (2 : ℝ) * (collatzShortcutC c y : ℝ) ≤
          (3 : ℝ) * (1 + (c : ℝ) / (3 * (x : ℝ))) * (y : ℝ) := by
        have hcast : (2 : ℝ) * (collatzShortcutC c y : ℝ) = 3 * (y : ℝ) + (c : ℝ) := by
          exact_mod_cast htwo
        rw [hcast]
        have hfrac : (c : ℝ) ≤ (c : ℝ) * ((y : ℝ) / (x : ℝ)) := by
          have h1 : (1 : ℝ) ≤ (y : ℝ) / (x : ℝ) := (le_div_iff₀ hxpos).mpr (by rw [one_mul]; exact_mod_cast hy_ge)
          nlinarith [show (0 : ℝ) ≤ (c : ℝ) by positivity]
        have hrhs : (3 : ℝ) * (1 + (c : ℝ) / (3 * (x : ℝ))) * (y : ℝ) =
            3 * (y : ℝ) + (c : ℝ) * ((y : ℝ) / (x : ℝ)) := by field_simp
        linarith
      calc (2 : ℝ) ^ k * (2 * (collatzShortcutC c y : ℝ))
          ≤ (2 : ℝ) ^ k * ((3 : ℝ) * (1 + (c : ℝ) / (3 * (x : ℝ))) * (y : ℝ)) :=
            mul_le_mul_of_nonneg_left hstep_r (by positivity)
        _ = (3 : ℝ) * (1 + (c : ℝ) / (3 * (x : ℝ))) * ((2 : ℝ) ^ k * (y : ℝ)) := by ring
        _ ≤ (3 : ℝ) * (1 + (c : ℝ) / (3 * (x : ℝ))) *
              ((3 : ℝ) ^ wordOnes (shortcutItineraryC c k x) * (x : ℝ) *
                (1 + (c : ℝ) / (3 * (x : ℝ))) ^ wordOnes (shortcutItineraryC c k x)) :=
            mul_le_mul_of_nonneg_left ihk (by positivity)
        _ = (3 : ℝ) ^ (wordOnes (shortcutItineraryC c k x) + 1) * (x : ℝ) *
              (1 + (c : ℝ) / (3 * (x : ℝ))) ^ (wordOnes (shortcutItineraryC c k x) + 1) := by
            rw [pow_succ, pow_succ]; ring
    · simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero] at htwo ⊢
      have hcast : (2 : ℝ) * (collatzShortcutC c y : ℝ) = (y : ℝ) := by
        exact_mod_cast (by omega : 2 * collatzShortcutC c y = y)
      rw [hcast]
      exact ihk

/-- Any `x ≥ c * M * 2^M` staying `≥ x` for `M` steps of `collatzShortcutC c` lies in `valleyWords M`. -/
lemma nonDroppingForC_mem_valleyWords {c : ℕ} (hc_odd : c % 2 = 1) (M x : ℕ)
    (hM : 1 ≤ M) (hnd : IsNonDroppingForC c M x) (hx : c * M * 2 ^ M ≤ x) :
    terrasVecC c M x ∈ valleyWords M := by
  set A := wordOnes (shortcutItineraryC c M x)
  have hA_le : A ≤ M := by
    have hlen : (shortcutItineraryC c M x).length = M := shortcutItineraryC_length c M x
    calc A = (shortcutItineraryC c M x).count true := rfl
      _ ≤ (shortcutItineraryC c M x).length := List.count_le_length
      _ = M := hlen
  have hmul := odd_c_nonDropping_mul_upper hc_odd M x hnd.1 (fun t ht => hnd.2 t ht.le)
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hnd.1)
  have hstep1 : (2 : ℝ) ^ M * (x : ℝ) ≤
      (3 : ℝ) ^ A * (x : ℝ) * (1 + (c : ℝ) / (3 * (x : ℝ))) ^ A :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hnd.2 M le_rfl) (by positivity)) hmul
  have hstep2 : (2 : ℝ) ^ M ≤ (3 : ℝ) ^ A * (1 + (c : ℝ) / (3 * (x : ℝ))) ^ A := by
    have : (x : ℝ) * (2 : ℝ) ^ M ≤
        (x : ℝ) * ((3 : ℝ) ^ A * (1 + (c : ℝ) / (3 * (x : ℝ))) ^ A) := by linarith
    exact le_of_mul_le_mul_left this hxpos
  have h2M_ge : 2 ≤ 2 ^ M := by
    have : 2 ^ 1 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM
    simpa using this
  have hx_cast : (c : ℝ) * (M : ℝ) * (2 : ℝ) ^ M ≤ (x : ℝ) := by exact_mod_cast hx
  have hAu_le : (A : ℝ) * ((c : ℝ) / (3 * (x : ℝ))) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have hA_r : (A : ℝ) ≤ (M : ℝ) := by exact_mod_cast hA_le
    have h2M_r : (2 : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast h2M_ge
    have hAc : (A : ℝ) * (c : ℝ) ≤ (M : ℝ) * (c : ℝ) := by gcongr
    have h2cm : 2 * ((c : ℝ) * (M : ℝ)) ≤ (c : ℝ) * (M : ℝ) * (2 : ℝ) ^ M := by
      nlinarith [show (0 : ℝ) ≤ (c : ℝ) * (M : ℝ) by positivity]
    nlinarith
  have hbern := one_add_pow_le_linear_half ((c : ℝ) / (3 * (x : ℝ))) (by positivity) A hAu_le
  have hstep3 : (2 : ℝ) ^ M ≤
      (3 : ℝ) ^ A + (3 : ℝ) ^ A * (2 * (A : ℝ) * ((c : ℝ) / (3 * (x : ℝ)))) := by
    have h1 := le_trans hstep2 (mul_le_mul_of_nonneg_left hbern (by positivity))
    linarith
  have hA_gt : 2 ^ M < 3 ^ A := by
    by_contra hle
    have h3le2 : 3 ^ A ≤ 2 ^ M := Nat.le_of_not_lt hle
    have hne : 3 ^ A ≠ 2 ^ M := by
      have h3odd : 3 ^ A % 2 = 1 := by
        induction A with
        | zero => decide
        | succ k ihk => rw [pow_succ]; omega
      have h2even : 2 ^ M % 2 = 0 := by
        rw [show M = (M - 1) + 1 by omega, pow_succ']; omega
      omega
    have hgap : (1 : ℝ) ≤ (2 : ℝ) ^ M - (3 : ℝ) ^ A := by
      have : 3 ^ A + 1 ≤ 2 ^ M := by omega
      have hc_r : (3 : ℝ) ^ A + 1 ≤ (2 : ℝ) ^ M := by exact_mod_cast this
      linarith
    have herr_lt : (3 : ℝ) ^ A * (2 * (A : ℝ) * ((c : ℝ) / (3 * (x : ℝ)))) < 1 := by
      have h3_r : (3 : ℝ) ^ A ≤ (2 : ℝ) ^ M := by exact_mod_cast h3le2
      have hA_r : (A : ℝ) ≤ (M : ℝ) := by exact_mod_cast hA_le
      calc (3 : ℝ) ^ A * (2 * (A : ℝ) * ((c : ℝ) / (3 * (x : ℝ))))
          ≤ (2 : ℝ) ^ M * (2 * (M : ℝ) * ((c : ℝ) / (3 * (x : ℝ)))) := by gcongr
        _ = (2 * ((c : ℝ) * (M : ℝ) * (2 : ℝ) ^ M)) / (3 * (x : ℝ)) := by ring
        _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  rw [valleyWords, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [← wordOnes_shortcutItineraryC_eq_filter_true c M x]
  exact hA_gt

/-- **Principal Theorem 1 (`odd_c_forward_dyadic_valley_cone_decay`):**
For every odd `c ≥ 1` and horizon `M ≥ 1`:
1. `(valleyWords M).card = ∑_{2^M < 3^A} choose M A`;
2. `((valleyWords M).card : ℝ) ≤ 2^((19 / 20) * M)`;
3. Every `x ≥ c * M * 2^M` staying `≥ x` for `M` steps of `collatzShortcutC c` maps into
   `valleyWords M` via `terrasVecC c M`. -/
theorem odd_c_forward_dyadic_valley_cone_decay {c : ℕ} (hc_odd : c % 2 = 1)
    (M : ℕ) (hM : 1 ≤ M) :
    (valleyWords M).card =
        ∑ A ∈ (Finset.range (M + 1)).filter (fun A => 2 ^ M < 3 ^ A), Nat.choose M A ∧
      ((valleyWords M).card : ℝ) ≤ (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) ∧
      (∀ x : ℕ, IsNonDroppingForC c M x → c * M * 2 ^ M ≤ x →
        terrasVecC c M x ∈ valleyWords M) := by
  have hbase := forward_dyadic_valley_cone_exponential_measure_decay M hM
  exact ⟨hbase.1, hbase.2.1, fun x hnd hx => nonDroppingForC_mem_valleyWords hc_odd M x hM hnd hx⟩

/-! ## 2. Explicit Odd-`c` Period-Free Shell & Global `O_c((log X)^(1/20) X^(19/20))` Sparsity -/

private lemma div_and_terrasVecC_inj {c : ℕ} (hc_odd : c % 2 = 1) (M x y : ℕ)
    (hdiv : x / 2 ^ M = y / 2 ^ M) (hter : terrasVecC c M x = terrasVecC c M y) : x = y := by
  have hmod_vec : terrasVecC c M (x % 2 ^ M) = terrasVecC c M (y % 2 ^ M) := by
    rw [terrasVecC_mod_pow2 hc_odd M x, terrasVecC_mod_pow2 hc_odd M y, hter]
  have hbij := (terras_parity_vector_bijection_mod_pow2_odd_c hc_odd M).2.injective
  have hx_lt : x % 2 ^ M < 2 ^ M := Nat.mod_lt x (pow_pos (by decide) M)
  have hy_lt : y % 2 ^ M < 2 ^ M := Nat.mod_lt y (pow_pos (by decide) M)
  have hfin : (⟨x % 2 ^ M, hx_lt⟩ : Fin (2 ^ M)) = ⟨y % 2 ^ M, hy_lt⟩ := hbij hmod_vec
  have hmod : x % 2 ^ M = y % 2 ^ M := Fin.mk.inj hfin
  rw [← Nat.div_add_mod x (2 ^ M), ← Nat.div_add_mod y (2 ^ M), hdiv, hmod]

/-- **Principal Theorem 2 (`odd_c_explicit_dyadic_shell_nonDrop_bound`):**
For every odd `c ≥ 1` and every `k` with `Nat.log 2 (c * k) + 2 ≤ k`, the `k`-th dyadic shell
contains at most `(2 * c * k)^(1/20) * 2^((19/20) * k)` globally non-dropping seeds (explicit in
both `c` and `k`, with zero hidden constants). -/
theorem odd_c_explicit_dyadic_shell_nonDrop_bound {c : ℕ} (hc_odd : c % 2 = 1)
    (k : ℕ) (hk : Nat.log 2 (c * k) + 2 ≤ k) :
    let M := k - (Nat.log 2 (c * k) + 1)
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun x => ∀ t : ℕ, x ≤ Nat.iterate (collatzShortcutC c) t x)).card ≤
      2 ^ (k - M) * (valleyWords M).card ∧
    (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun x => ∀ t : ℕ, x ≤ Nat.iterate (collatzShortcutC c) t x)).card : ℝ) ≤
      (2 * (c : ℝ) * (k : ℝ)) ^ (1 / 20 : ℝ) * (2 : ℝ) ^ ((19 / 20 : ℝ) * (k : ℝ)) := by
  intro M
  have hM_ge : 1 ≤ M := by dsimp [M]; omega
  have hMk : M ≤ k := Nat.sub_le k _
  let φ : ℕ → ℕ × (Fin M → Bool) := fun x => (x / 2 ^ M, terrasVecC c M x)
  let S_k := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
    (fun x => ∀ t : ℕ, x ≤ Nat.iterate (collatzShortcutC c) t x)
  let T_k := Finset.Ico (2 ^ (k - M)) (2 * 2 ^ (k - M)) ×ˢ valleyWords M
  have hcard_nat : S_k.card ≤ 2 ^ (k - M) * (valleyWords M).card := by
    have hinj : Set.InjOn φ (S_k : Set ℕ) := by
      intro x _ y _ hxy
      exact div_and_terrasVecC_inj hc_odd M x y (Prod.ext_iff.mp hxy).1 (Prod.ext_iff.mp hxy).2
    have hsub : S_k.image φ ⊆ T_k := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Ico] at hx
      rw [Finset.mem_product, Finset.mem_Ico]
      have h2M_pos : 0 < 2 ^ M := pow_pos (by decide) M
      have h2k_eq : 2 ^ k = 2 ^ (k - M) * 2 ^ M := by
        rw [← pow_add, Nat.sub_add_cancel hMk]
      have h2k1_eq : 2 ^ (k + 1) = (2 * 2 ^ (k - M)) * 2 ^ M := by
        rw [pow_succ', h2k_eq]; ring
      have hdiv_lo : 2 ^ (k - M) ≤ x / 2 ^ M := by
        rw [Nat.le_div_iff_mul_le h2M_pos, ← h2k_eq]; exact hx.1.1
      have hdiv_hi : x / 2 ^ M < 2 * 2 ^ (k - M) := by
        rw [Nat.div_lt_iff_lt_mul h2M_pos, ← h2k1_eq]; exact hx.1.2
      have hx1 : 1 ≤ x := le_trans (Nat.one_le_pow k 2 (by decide)) hx.1.1
      have hck_lt : c * k < 2 ^ (Nat.log 2 (c * k) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) (c * k)
      have hM_x : c * M * 2 ^ M ≤ x := by
        calc c * M * 2 ^ M ≤ c * k * 2 ^ M :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c hMk)
          _ ≤ 2 ^ (Nat.log 2 (c * k) + 1) * 2 ^ M :=
              Nat.mul_le_mul_right _ hck_lt.le
          _ = 2 ^ k := by rw [← pow_add]; congr 1; dsimp [M]; omega
          _ ≤ x := hx.1.1
      exact ⟨⟨hdiv_lo, hdiv_hi⟩, nonDroppingForC_mem_valleyWords hc_odd M x hM_ge ⟨hx1, fun t _ => hx.2 t⟩ hM_x⟩
    have hT_card : T_k.card = 2 ^ (k - M) * (valleyWords M).card := by
      simp [T_k, Finset.card_product, Nat.card_Ico, Nat.two_mul]
    calc S_k.card = (S_k.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ T_k.card := Finset.card_le_card hsub
      _ = 2 ^ (k - M) * (valleyWords M).card := hT_card
  refine ⟨hcard_nat, ?_⟩
  have hval := (forward_dyadic_valley_cone_exponential_measure_decay M hM_ge).2.1
  have hkM : k - M = Nat.log 2 (c * k) + 1 := by dsimp [M]; omega
  have hck_pos : 1 ≤ c * k := Nat.mul_pos (by omega) (by omega)
  have h2_kM_le : (2 : ℝ) ^ (k - M) ≤ 2 * (c : ℝ) * (k : ℝ) := by
    have h1 : 2 ^ (Nat.log 2 (c * k)) ≤ c * k := Nat.pow_log_le_self 2 (by omega)
    have h2 : 2 ^ (k - M) ≤ 2 * (c * k) := by
      rw [hkM, pow_succ']; exact Nat.mul_le_mul_left 2 h1
    exact_mod_cast (show 2 ^ (k - M) ≤ 2 * c * k by linarith)
  have hsplit_r : (2 : ℝ) ^ (k - M) * (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) =
      ((2 : ℝ) ^ (k - M)) ^ (1 / 20 : ℝ) * (2 : ℝ) ^ ((19 / 20 : ℝ) * (k : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (k - M), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    have hM_r : ((k - M : ℕ) : ℝ) = (k : ℝ) - (M : ℝ) := Nat.cast_sub hMk
    rw [hM_r]; ring
  calc (S_k.card : ℝ)
      ≤ (2 : ℝ) ^ (k - M) * ((valleyWords M).card : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ (2 : ℝ) ^ (k - M) * (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hval (by positivity)
    _ = ((2 : ℝ) ^ (k - M)) ^ (1 / 20 : ℝ) * (2 : ℝ) ^ ((19 / 20 : ℝ) * (k : ℝ)) := hsplit_r
    _ ≤ (2 * (c : ℝ) * (k : ℝ)) ^ (1 / 20 : ℝ) * (2 : ℝ) ^ ((19 / 20 : ℝ) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) h2_kM_le (by norm_num)) (by positivity)

private lemma two_mul_lt_two_pow_of_three_le : ∀ m : ℕ, 3 ≤ m → 2 * m < 2 ^ m
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | m + 4, _ => by
    have ih := two_mul_lt_two_pow_of_three_le (m + 3) (by omega)
    rw [pow_succ']
    omega

private lemma log_ck_add_two_le {c k : ℕ} (hc : 1 ≤ c) (hk : 2 * (Nat.log 2 c + 3) ≤ k) :
    Nat.log 2 (c * k) + 2 ≤ k := by
  set a := Nat.log 2 c + 3
  set r := k - a
  have hr_ge : 3 ≤ r := by dsimp [r, a]; omega
  have ha_le_r : a ≤ r := by dsimp [r]; omega
  have hk_lt : k < 2 ^ r := by
    have h1 : k ≤ 2 * r := by dsimp [r]; omega
    exact lt_of_le_of_lt h1 (two_mul_lt_two_pow_of_three_le r hr_ge)
  have hc_lt : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by decide) c
  have hck_lt : c * k < 2 ^ (k - 2) := by
    calc c * k < 2 ^ (Nat.log 2 c + 1) * 2 ^ r := Nat.mul_lt_mul_of_lt_of_lt hc_lt hk_lt
      _ = 2 ^ (Nat.log 2 c + 1 + r) := (pow_add _ _ _).symm
      _ = 2 ^ (k - 2) := by congr 1; dsimp [r, a]; omega
  have hlog : Nat.log 2 (c * k) < k - 2 :=
    (Nat.log_lt_iff_lt_pow (by decide) (Nat.ne_of_gt (Nat.mul_pos hc (by omega)))).mpr hck_lt
  omega

/-- **Principal Theorem 3 (`odd_c_explicit_period_free_global_sparsity`):**
For every odd `c ≥ 1` and every `X ≥ 2`, an explicit closed-form `O_c((log X)^(1/20) X^(19/20))`
bound on all globally non-dropping seeds in `[1, X]` (zero hidden constants). -/
theorem odd_c_explicit_period_free_global_sparsity {c : ℕ} (hc_odd : c % 2 = 1)
    (X : ℕ) (_hX : 2 ≤ X) :
    ((oddCNonDroppingSeedsIn c X).card : ℝ) ≤
      64 * (c : ℝ) ^ 2 +
        3 * (2 * (c : ℝ) * (Nat.log 2 X + 1 : ℝ)) ^ (1 / 20 : ℝ) *
          (X : ℝ) ^ (19 / 20 : ℝ) := by
  have hc_pos : 1 ≤ c := by omega
  set k₀ := 2 * (Nat.log 2 c + 3)
  set L := Nat.log 2 X
  let shell := fun k : ℕ =>
    (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun x => ∀ t : ℕ, x ≤ Nat.iterate (collatzShortcutC c) t x)
  have hsub : oddCNonDroppingSeedsIn c X ⊆ (Finset.range (L + 1)).biUnion shell := by
    intro x hx
    rw [oddCNonDroppingSeedsIn, Finset.mem_filter, Finset.mem_Icc] at hx
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 x, ?_, ?_⟩
    · rw [Finset.mem_range]
      have : Nat.log 2 x ≤ Nat.log 2 X := Nat.log_mono_right hx.1.2
      omega
    · rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) x⟩, hx.2⟩
  have hcard_sum : ((oddCNonDroppingSeedsIn c X).card : ℝ) ≤
      ∑ k ∈ Finset.range (L + 1), ((shell k).card : ℝ) := by
    have hnat : (oddCNonDroppingSeedsIn c X).card ≤
        ∑ k ∈ Finset.range (L + 1), (shell k).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    exact_mod_cast hnat
  set r : ℝ := (2 : ℝ) ^ (19 / 20 : ℝ)
  have hr_ge : (3 / 2 : ℝ) ≤ r := by
    have hpow20 : ((3 / 2 : ℝ)) ^ 20 ≤ r ^ 20 := by
      have hr20 : r ^ 20 = (2 : ℝ) ^ 19 := by
        dsimp [r]
        rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hr20]; norm_num
    exact (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (Real.rpow_nonneg (by norm_num) _) (by decide : 20 ≠ 0)).mp hpow20
  have hsplit_sum : ∑ k ∈ Finset.range (L + 1), ((shell k).card : ℝ) ≤
      (∑ k ∈ (Finset.range (L + 1)).filter (fun k => k < k₀), (2 : ℝ) ^ k) +
      (∑ k ∈ (Finset.range (L + 1)).filter (fun k => ¬ k < k₀),
        (2 * (c : ℝ) * (L + 1 : ℝ)) ^ (1 / 20 : ℝ) * r ^ k) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range (L + 1)) (p := fun k => k < k₀)]
    refine add_le_add (Finset.sum_le_sum fun k _ => ?_) (Finset.sum_le_sum fun k hk => ?_)
    · have hnat : (shell k).card ≤ 2 ^ k := by
        calc (shell k).card ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card := Finset.card_filter_le _ _
          _ = 2 ^ (k + 1) - 2 ^ k := Nat.card_Ico _ _
          _ = 2 ^ k := by rw [pow_succ']; omega
      exact_mod_cast hnat
    · rw [Finset.mem_filter, Finset.mem_range] at hk
      have hge : k₀ ≤ k := Nat.le_of_not_lt hk.2
      have hsh := (odd_c_explicit_dyadic_shell_nonDrop_bound hc_odd k
        (log_ck_add_two_le hc_pos hge)).2
      have hrk : r ^ k = (2 : ℝ) ^ ((19 / 20 : ℝ) * (k : ℝ)) := by
        dsimp [r]; rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num)]
      have hfac : (2 * (c : ℝ) * (k : ℝ)) ^ (1 / 20 : ℝ) ≤
          (2 * (c : ℝ) * (L + 1 : ℝ)) ^ (1 / 20 : ℝ) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        have hkl : (k : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast hk.1.le
        nlinarith [show (0 : ℝ) ≤ (c : ℝ) by positivity]
      rw [hrk]
      exact hsh.trans (mul_le_mul_of_nonneg_right hfac (by positivity))
  have hlow_le : (∑ k ∈ (Finset.range (L + 1)).filter (fun k => k < k₀), (2 : ℝ) ^ k) ≤ 64 * (c : ℝ) ^ 2 := by
    have hsub_low : (Finset.range (L + 1)).filter (· < k₀) ⊆ Finset.range k₀ := by
      intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    have hsum_geom : ∑ k ∈ Finset.range k₀, (2 : ℝ) ^ k = (2 : ℝ) ^ k₀ - 1 := by
      induction k₀ with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
    have h2k0 : (2 : ℝ) ^ k₀ ≤ 64 * (c : ℝ) ^ 2 := by
      have h1 : 2 ^ Nat.log 2 c ≤ c := Nat.pow_log_le_self 2 (by omega)
      have hnat : 2 ^ k₀ ≤ 64 * c ^ 2 := by
        have heq : 2 ^ k₀ = 64 * (2 ^ Nat.log 2 c) ^ 2 := by
          dsimp [k₀]
          calc 2 ^ (2 * (Nat.log 2 c + 3)) = 2 ^ 6 * 2 ^ (2 * Nat.log 2 c) := by
                rw [← pow_add]; congr 1; ring
            _ = 64 * (2 ^ Nat.log 2 c) ^ 2 := by
                rw [show (2 ^ 6 : ℕ) = 64 by decide, mul_comm 2 (Nat.log 2 c), pow_mul]
        rw [heq]
        exact Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left h1 2)
      exact_mod_cast hnat
    calc ∑ k ∈ (Finset.range (L + 1)).filter (· < k₀), (2 : ℝ) ^ k
        ≤ ∑ k ∈ Finset.range k₀, (2 : ℝ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_low fun _ _ _ => by positivity
      _ = (2 : ℝ) ^ k₀ - 1 := hsum_geom
      _ ≤ 64 * (c : ℝ) ^ 2 := by linarith
  have hhigh_le :
      (∑ k ∈ (Finset.range (L + 1)).filter (fun k => ¬ k < k₀),
        (2 * (c : ℝ) * (L + 1 : ℝ)) ^ (1 / 20 : ℝ) * r ^ k) ≤
        3 * (2 * (c : ℝ) * (L + 1 : ℝ)) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ) := by
    have hgeom : ∑ k ∈ Finset.range (L + 1), r ^ k ≤ 3 * r ^ L := by
      have hsum_eq : ∑ k ∈ Finset.range (L + 1), r ^ k = (r ^ (L + 1) - 1) / (r - 1) := by
        have hr1 : r ≠ 1 := by linarith
        exact geom_sum_eq hr1 (L + 1)
      rw [hsum_eq, div_le_iff₀ (by linarith)]
      rw [pow_succ]
      nlinarith [show (0 : ℝ) ≤ r ^ L by positivity]
    have hrL_le : r ^ L ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
      have h2L : (2 : ℝ) ^ L ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have heq : r ^ L = ((2 : ℝ) ^ L) ^ (19 / 20 : ℝ) := by
        dsimp [r]
        rw [← Real.rpow_natCast _ L, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [heq]
      exact Real.rpow_le_rpow (by positivity) h2L (by norm_num)
    calc ∑ k ∈ (Finset.range (L + 1)).filter (fun k => ¬ k < k₀),
            (2 * (c : ℝ) * (L + 1 : ℝ)) ^ (1 / 20 : ℝ) * r ^ k
        ≤ ∑ k ∈ Finset.range (L + 1), (2 * (c : ℝ) * (L + 1 : ℝ)) ^ (1 / 20 : ℝ) * r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (2 * (c : ℝ) * (L + 1 : ℝ)) ^ (1 / 20 : ℝ) * ∑ k ∈ Finset.range (L + 1), r ^ k := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * (c : ℝ) * (L + 1 : ℝ)) ^ (1 / 20 : ℝ) * (3 * (X : ℝ) ^ (19 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hgeom.trans (by nlinarith)) (by positivity)
      _ = 3 * (2 * (c : ℝ) * (L + 1 : ℝ)) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (19 / 20 : ℝ) := by ring
  linarith

/-! ## 3. Odd-`c` Brox Finiteness Criterion & `HasTwoLogMeasure` Cycle-Min Bounds -/

/-- **Principal Theorem 4 (`odd_c_brox_exponential_denom_implies_finitely_many_nontrivial_cycles`):**
Exact odd-`c` lift of Brox's exponential-denominator finiteness criterion. -/
theorem odd_c_brox_exponential_denom_implies_finitely_many_nontrivial_cycles
    {c : ℕ} (hc_odd : c % 2 = 1)
    (c_den η c_ex : ℝ) (hc_den : 0 < c_den) (hc_gap : η < c_ex) (S₁ : ℕ)
    (hbrox : ∀ w : List Bool, S₁ ≤ w.length → 3 ^ wordOnes w < 2 ^ w.length →
      (∃ x₀ : ℕ, 1 ≤ x₀ ∧ w = shortcutItineraryC c w.length x₀ ∧
        Nat.iterate (collatzShortcutC c) w.length x₀ = x₀) →
      c_den * (2 : ℝ) ^ ((1 - η) * (w.length : ℝ)) ≤
        ((2 ^ w.length - 3 ^ wordOnes w : ℕ) : ℝ))
    (hsuf : ∀ w : List Bool, S₁ ≤ w.length → 3 ^ wordOnes w < 2 ^ w.length →
      (∃ x₀ : ℕ, 1 ≤ x₀ ∧ w = shortcutItineraryC c w.length x₀ ∧
        Nat.iterate (collatzShortcutC c) w.length x₀ = x₀) →
      ∃ Δ : ℝ, (Real.log 3 / Real.log 2) * Δ ≤ -c_ex * (w.length : ℝ) ∧
        ∀ j < w.length,
          (wordOnes (w.drop (j + 1)) : ℝ) -
            (Real.log 2 / Real.log 3) * ((w.length - 1 - j : ℕ) : ℝ) ≤ Δ) :
    ∃ S₀ : ℕ, ∀ w : List Bool, S₀ ≤ w.length → 3 ^ wordOnes w < 2 ^ w.length →
      ¬ ∃ x₀ : ℕ, 1 ≤ x₀ ∧ w = shortcutItineraryC c w.length x₀ ∧
        Nat.iterate (collatzShortcutC c) w.length x₀ = x₀ := by
  let δ : ℝ := (2 : ℝ) ^ (c_ex - η) - 1
  have hδ_pos : 0 < δ := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (c_ex - η) :=
      Real.one_lt_rpow (by norm_num) (sub_pos.mpr hc_gap)
    linarith
  let N_thr : ℕ := Nat.ceil (2 * (c : ℝ) / (c_den * δ ^ 2)) + 2
  refine ⟨max S₁ (max 2 N_thr), fun w hSlen hlt hcyc => ?_⟩
  rcases hcyc with ⟨x₀, hx₀, hw_it, hper⟩
  set S := w.length
  have hS1 : S₁ ≤ S := le_trans (le_max_left _ _) hSlen
  have hS2 : 2 ≤ S := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hSlen
  have hSN : N_thr ≤ S :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hSlen
  have hden := hbrox w hS1 hlt ⟨x₀, hx₀, hw_it, hper⟩
  obtain ⟨Δ, hΔ_exp, hΔ_suf⟩ := hsuf w hS1 hlt ⟨x₀, hx₀, hw_it, hper⟩
  have hbs := (shortcut_bohm_sontacchi_iff_cycle_odd_c hc_odd w x₀ hlt).mp ⟨hw_it, hper⟩
  have hbohm := suffix_excess_bohm_numerator_upper_bound_odd_c c w Δ hΔ_suf
  have h2pow_le : (2 : ℝ) ^ ((S : ℝ) + (Real.log 3 / Real.log 2) * Δ) ≤
      (2 : ℝ) ^ ((1 - c_ex) * (S : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hones_le : (wordOnes w : ℝ) ≤ (S : ℝ) := by
    exact_mod_cast (List.count_le_length (a := true) (l := w))
  have hlhs_ge : ((2 ^ S - 3 ^ wordOnes w : ℕ) : ℝ) ≤ ((c * bohmShortNum w : ℕ) : ℝ) := by
    have h1 : 1 * (2 ^ S - 3 ^ wordOnes w) ≤ x₀ * (2 ^ S - 3 ^ wordOnes w) :=
      Nat.mul_le_mul_right _ hx₀
    rw [one_mul, hbs.2] at h1
    exact_mod_cast h1
  have hchain : c_den * (2 : ℝ) ^ ((1 - η) * (S : ℝ)) ≤
      (c : ℝ) * (S : ℝ) * (2 : ℝ) ^ ((1 - c_ex) * (S : ℝ)) := by
    calc c_den * (2 : ℝ) ^ ((1 - η) * (S : ℝ))
        ≤ ((2 ^ S - 3 ^ wordOnes w : ℕ) : ℝ) := hden
      _ ≤ ((c * bohmShortNum w : ℕ) : ℝ) := hlhs_ge
      _ ≤ (c : ℝ) * (wordOnes w : ℝ) * (2 : ℝ) ^ ((S : ℝ) + (Real.log 3 / Real.log 2) * Δ) :=
          hbohm
      _ ≤ (c : ℝ) * (S : ℝ) * (2 : ℝ) ^ ((1 - c_ex) * (S : ℝ)) := by
          gcongr
  have hdiv_pow : c_den * (2 : ℝ) ^ ((c_ex - η) * (S : ℝ)) ≤ (c : ℝ) * (S : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 - c_ex) * (S : ℝ)) := by positivity
    have hsplit : (2 : ℝ) ^ ((1 - η) * (S : ℝ)) =
        (2 : ℝ) ^ ((c_ex - η) * (S : ℝ)) * (2 : ℝ) ^ ((1 - c_ex) * (S : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [hsplit] at hchain
    nlinarith
  have hquad : (S : ℝ) * ((S : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ S := by
    have hchoose : (Nat.choose S 2 : ℝ) * δ ^ 2 ≤ (1 + δ) ^ S := by
      have hbin := add_pow δ 1 S
      have hmem : 2 ∈ Finset.range (S + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum
        (f := fun k => δ ^ k * (1 : ℝ) ^ (S - k) * (Nat.choose S k : ℝ))
        (fun k _ => by positivity) hmem
      simp only [one_pow, mul_one] at hle hbin
      rw [add_comm 1 δ, hbin]
      linarith
    have hc2 : (Nat.choose S 2 : ℝ) = (S : ℝ) * ((S : ℝ) - 1) / 2 := by
      have : 2 * Nat.choose S 2 = S * (S - 1) := by
        rw [Nat.choose_two_right]
        have hdvd : 2 ∣ S * (S - 1) := Nat.even_mul_pred_self S |>.two_dvd
        exact Nat.mul_div_cancel' hdvd
      have hr : (2 : ℝ) * (Nat.choose S 2 : ℝ) = (S : ℝ) * ((S : ℝ) - 1) := by
        have := congrArg (fun n : ℕ => (n : ℝ)) this
        push_cast [Nat.cast_sub (by omega : 1 ≤ S)] at this
        linarith
      linarith
    rwa [← hc2]
  have h1d : (1 + δ) ^ S = (2 : ℝ) ^ ((c_ex - η) * (S : ℝ)) := by
    have hbase : 1 + δ = (2 : ℝ) ^ (c_ex - η) := by dsimp [δ]; ring
    rw [hbase, ← Real.rpow_natCast _ S, ← Real.rpow_mul (by norm_num)]
  rw [h1d] at hquad
  have hcontra : (c : ℝ) * (S : ℝ) < c_den * ((S : ℝ) * ((S : ℝ) - 1) / 2 * δ ^ 2) := by
    have hS_gt : 2 * (c : ℝ) / (c_den * δ ^ 2) < (S : ℝ) - 1 := by
      have h1 : 2 * (c : ℝ) / (c_den * δ ^ 2) ≤ (Nat.ceil (2 * (c : ℝ) / (c_den * δ ^ 2)) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (2 * (c : ℝ) / (c_den * δ ^ 2)) : ℝ) + 2 ≤ (S : ℝ) := by
        exact_mod_cast (show Nat.ceil (2 * (c : ℝ) / (c_den * δ ^ 2)) + 2 ≤ S from hSN)
      linarith
    have hmul : 2 * (c : ℝ) < c_den * δ ^ 2 * ((S : ℝ) - 1) := by
      have hp : 0 < c_den * δ ^ 2 := by positivity
      rw [div_lt_iff₀ hp] at hS_gt
      linarith
    have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
    nlinarith
  have hle_tot : c_den * ((S : ℝ) * ((S : ℝ) - 1) / 2 * δ ^ 2) ≤ (c : ℝ) * (S : ℝ) :=
    (mul_le_mul_of_nonneg_left hquad hc_den.le).trans hdiv_pow
  linarith

/-- **Principal Theorem 5 (`odd_c_kappa_cycle_min_and_necklace_count`):**
For every odd `c ≥ 1` and any `HasTwoLogMeasure κ C_κ`, every `S`-step odd-`c` cycle minimum `x₀`
satisfies `x₀ ≤ (c * C_κ / 3) * S^(κ + 1)`, yielding sub-`(κ + 1)` necklace/seed caps. -/
theorem odd_c_kappa_cycle_min_and_necklace_count {c : ℕ} (hc_odd : c % 2 = 1)
    (κ C_κ : ℝ) (hκ : HasTwoLogMeasure κ C_κ) (S : ℕ) (hS : 1 ≤ S)
    (realizedSeeds : Finset ℕ)
    (hcyc : ∀ n ∈ realizedSeeds, ∃ A, HasOddCCycleWith c n A S ∧
      ∀ t < S, n ≤ Nat.iterate (collatzShortcutC c) t n)
    (K_s γ : ℝ) (_hK : 0 < K_s)
    (hsurv : (realizedSeeds.card : ℝ) ≤ K_s * (2 : ℝ) ^ (γ * (S : ℝ))) :
    (∀ n ∈ realizedSeeds, 1 ≤ n ∧ (n : ℝ) ≤ ((c : ℝ) * C_κ / 3) * (S : ℝ) ^ (κ + 1)) ∧
      (realizedSeeds.card : ℝ) ≤
        min (((c : ℝ) * C_κ / 3) * (S : ℝ) ^ (κ + 1)) (K_s * (2 : ℝ) ^ (γ * (S : ℝ))) := by
  have hcap : ∀ n ∈ realizedSeeds,
      1 ≤ n ∧ (n : ℝ) ≤ ((c : ℝ) * C_κ / 3) * (S : ℝ) ^ (κ + 1) := by
    intro n hn
    obtain ⟨A, hC, hmin⟩ := hcyc n hn
    refine ⟨hC.1, ?_⟩
    have hA_le : A ≤ S := by
      rw [← hC.2.2.2]
      calc wordOnes (shortcutItineraryC c S n) ≤ (shortcutItineraryC c S n).length :=
            List.count_le_length
        _ = S := shortcutItineraryC_length c S n
    have hmul := odd_c_nonDropping_mul_upper hc_odd S n hC.1 hmin
    rw [hC.2.2.1, hC.2.2.2] at hmul
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hC.1)
    have h23_le : (2 : ℝ) ^ S ≤ (3 : ℝ) ^ A * (1 + (c : ℝ) / (3 * (n : ℝ))) ^ A := by
      have : (n : ℝ) * (2 : ℝ) ^ S ≤
          (n : ℝ) * ((3 : ℝ) ^ A * (1 + (c : ℝ) / (3 * (n : ℝ))) ^ A) := by linarith
      exact le_of_mul_le_mul_left this hn_pos
    have hlog_step : (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 ≤
        (S : ℝ) * (c : ℝ) / (3 * (n : ℝ)) := by
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ S) h23_le
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        at hlog
      have hlog1 : Real.log (1 + (c : ℝ) / (3 * (n : ℝ))) ≤ (c : ℝ) / (3 * (n : ℝ)) := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (c : ℝ) / (3 * (n : ℝ)))
        linarith
      have hA_r : (A : ℝ) ≤ (S : ℝ) := by exact_mod_cast hA_le
      calc (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3
          ≤ (A : ℝ) * Real.log (1 + (c : ℝ) / (3 * (n : ℝ))) := by linarith
        _ ≤ (A : ℝ) * ((c : ℝ) / (3 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg A)
        _ ≤ (S : ℝ) * ((c : ℝ) / (3 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hA_r (by positivity)
        _ = (S : ℝ) * (c : ℝ) / (3 * (n : ℝ)) := by ring
    have h3lt2 : 3 ^ A < 2 ^ S := by
      have haff := collatz_orbit_affine_eq_odd_c hc_odd S n
      rw [hC.2.2.1, hC.2.2.2] at haff
      by_cases hA0 : A = 0
      · subst hA0
        have h1 : 1 < 2 ^ S := by
          calc 1 < 2 ^ 1 := by decide
            _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
        simpa using h1
      · have hBpos : 1 ≤ bohmShortNum (shortcutItineraryC c S n) := by
          have h3 := three_not_dvd_bohmShortNum_of_wordOnes_pos (shortcutItineraryC c S n)
            (by rw [hC.2.2.2]; omega)
          omega
        have hc_pos : 1 ≤ c := by omega
        have hcb : 1 ≤ c * bohmShortNum (shortcutItineraryC c S n) := Nat.mul_pos hc_pos hBpos
        have hlt_mul : 3 ^ A * n < 2 ^ S * n := by omega
        exact Nat.lt_of_mul_lt_mul_right hlt_mul
    have hdiff_nn : 0 ≤ (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
      have hlt_r : (3 : ℝ) ^ A < (2 : ℝ) ^ S := by exact_mod_cast h3lt2
      have := Real.log_lt_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ A) hlt_r
      rw [Real.log_pow, Real.log_pow] at this
      linarith
    have hmeas := hκ.2.2 S A hS hA_le
    rw [abs_of_nonneg hdiff_nn] at hmeas
    have h1_le : (1 : ℝ) ≤ ((S : ℝ) * (c : ℝ) / (3 * (n : ℝ))) * (C_κ * (S : ℝ) ^ κ) :=
      hmeas.trans (mul_le_mul_of_nonneg_right hlog_step (by
        have hC := hκ.2.1; positivity))
    have hS_pow : (S : ℝ) * (S : ℝ) ^ κ = (S : ℝ) ^ (κ + 1) := by
      rw [Real.rpow_add (by exact_mod_cast (by omega : 0 < S)), Real.rpow_one, mul_comm]
    have h3n : 3 * (n : ℝ) ≤ (c : ℝ) * C_κ * (S : ℝ) ^ (κ + 1) := by
      have h1 : (1 : ℝ) * (3 * (n : ℝ)) ≤
          ((S : ℝ) * (c : ℝ) / (3 * (n : ℝ))) * (C_κ * (S : ℝ) ^ κ) * (3 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right h1_le (by positivity)
      have heq : ((S : ℝ) * (c : ℝ) / (3 * (n : ℝ))) * (C_κ * (S : ℝ) ^ κ) * (3 * (n : ℝ)) =
          (c : ℝ) * C_κ * ((S : ℝ) * (S : ℝ) ^ κ) := by field_simp
      rw [heq, hS_pow] at h1
      linarith
    linarith
  have hcard_cap : (realizedSeeds.card : ℝ) ≤ ((c : ℝ) * C_κ / 3) * (S : ℝ) ^ (κ + 1) := by
    set B : ℕ := Nat.floor (((c : ℝ) * C_κ / 3) * (S : ℝ) ^ (κ + 1))
    have hsub : realizedSeeds ⊆ Finset.Icc 1 B := by
      intro n hn
      have ⟨h1, h2⟩ := hcap n hn
      exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩
    have hle_B : (realizedSeeds.card : ℝ) ≤ (B : ℝ) := by
      have hnat : realizedSeeds.card ≤ B := by
        calc realizedSeeds.card ≤ (Finset.Icc 1 B).card := Finset.card_le_card hsub
          _ = B := by rw [Nat.card_Icc]; omega
      exact_mod_cast hnat
    have hB_le : (B : ℝ) ≤ ((c : ℝ) * C_κ / 3) * (S : ℝ) ^ (κ + 1) :=
      Nat.floor_le (by have hC := hκ.2.1; positivity)
    exact hle_B.trans hB_le
  exact ⟨hcap, le_min hcard_cap hsurv⟩

/-! ## 4. Explicit `3x + 5` Disjoint Trap Cycles & `c = 3` Sharpness Certification -/

/-- **Principal Theorem 6 (`odd_c_five_trap_cycles_and_c3_sharpness_cert`):**
Verifies exact compatibility with the three disjoint `3x + 5` trap cycles `{1, 19, 23}` (each
with `5 ∣ 2^S - 3^m`, `3 ∤ x₀`, and exact Böhm–Sontacchi equation `x₀ * D = 5 * bohmShortNum w`)
and proves sharpness of `3 ∤ c` at `c = 3` (`3 → 6 → 3`). -/
theorem odd_c_five_trap_cycles_and_c3_sharpness_cert :
    (HasOddCCycleWith 5 1 1 3 ∧ 1 ∈ oddCNonDroppingSeedsIn 5 25 ∧
      bohmShortNum [true, false, false] = 1 ∧ 5 ∣ (2 ^ 3 - 3 ^ 1) ∧ 1 % 3 ≠ 0) ∧
    (HasOddCCycleWith 5 19 3 5 ∧ 19 ∈ oddCNonDroppingSeedsIn 5 25 ∧
      bohmShortNum [true, true, true, false, false] = 19 ∧ 5 ∣ (2 ^ 5 - 3 ^ 3) ∧ 19 % 3 ≠ 0) ∧
    (HasOddCCycleWith 5 23 3 5 ∧ 23 ∈ oddCNonDroppingSeedsIn 5 25 ∧
      bohmShortNum [true, true, false, true, false] = 23 ∧ 5 ∣ (2 ^ 5 - 3 ^ 3) ∧ 23 % 3 ≠ 0) ∧
    (HasOddCCycleWith 3 3 1 2 ∧ 3 % 3 = 0) := by
  have hmin_of_per : ∀ (c S x : ℕ), 1 ≤ S →
      Nat.iterate (collatzShortcutC c) S x = x →
      (∀ r < S, x ≤ Nat.iterate (collatzShortcutC c) r x) →
      ∀ t : ℕ, x ≤ Nat.iterate (collatzShortcutC c) t x := by
    intro c S x hS hper hmin t
    have hdiv : ∀ q : ℕ, Nat.iterate (collatzShortcutC c) (S * q) x = x := fun q => by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
    have hred : t = t % S + S * (t / S) := (Nat.mod_add_div t S).symm
    rw [hred, Function.iterate_add_apply, hdiv]
    exact hmin (t % S) (Nat.mod_lt t (by omega))
  have h1 : HasOddCCycleWith 5 1 1 3 := by
    refine ⟨by decide, by decide, by decide, by decide⟩
  have h1_mem : 1 ∈ oddCNonDroppingSeedsIn 5 25 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩,
      hmin_of_per 5 3 1 (by decide) h1.2.2.1 (fun r hr => by interval_cases r <;> decide)⟩
  have h19 : HasOddCCycleWith 5 19 3 5 := by
    refine ⟨by decide, by decide, by decide, by decide⟩
  have h19_mem : 19 ∈ oddCNonDroppingSeedsIn 5 25 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩,
      hmin_of_per 5 5 19 (by decide) h19.2.2.1 (fun r hr => by interval_cases r <;> decide)⟩
  have h23 : HasOddCCycleWith 5 23 3 5 := by
    refine ⟨by decide, by decide, by decide, by decide⟩
  have h23_mem : 23 ∈ oddCNonDroppingSeedsIn 5 25 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩,
      hmin_of_per 5 5 23 (by decide) h23.2.2.1 (fun r hr => by interval_cases r <;> decide)⟩
  have h3 : HasOddCCycleWith 3 3 1 2 := ⟨by decide, by decide, by decide, by decide⟩
  exact ⟨⟨h1, h1_mem, by decide, by decide, by decide⟩,
    ⟨h19, h19_mem, by decide, by decide, by decide⟩,
    ⟨h23, h23_mem, by decide, by decide, by decide⟩,
    ⟨h3, by decide⟩⟩

/-! ## 5. Unified Principal Declaration (`#258`) -/

/-- **PT `#258` (`odd_c_bohm_valley_drift_period_free_sparsity_and_cycle_collapse_core`):**
Unified unconditional (`0` axioms; `collatz_conjecture_closed = false`) universal odd-`c` (`3 ∤ c`)
closure uniting:
1. Exact `c`-linear Böhm–Sontacchi cycle equivalence, `3 ∤ x₀`, and primitive denominator law;
2. Odd-`c` Terras bijection mod `2^S`, endpoint lock, prefix uniqueness, and non-coalescence;
3. Explicit forward valley-cone `2^(19M/20)` decay and global
   `64 c^2 + 3 (2 c (log₂ X + 1))^(1/20) X^(19/20)` period-free non-dropping sparsity;
4. Universal `HasTwoLogMeasure κ C_κ` cycle-minimum cap `(c C_κ / 3) S^(κ + 1)` and Brox
   exponential-denominator finiteness criterion;
5. Certified compatibility with the disjoint `3x + 5` trap cycles `{1, 19, 23}` and `c = 3`
   sharpness (`3 → 6 → 3`). -/
theorem odd_c_bohm_valley_drift_period_free_sparsity_and_cycle_collapse_core :
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      (∀ S x₀ : ℕ,
        2 ^ S * Nat.iterate (collatzShortcutC c) S x₀ =
          3 ^ wordOnes (shortcutItineraryC c S x₀) * x₀ +
            c * bohmShortNum (shortcutItineraryC c S x₀)) ∧
      (∀ (w : List Bool) (x₀ : ℕ), 3 ^ wordOnes w < 2 ^ w.length →
        ((w = shortcutItineraryC c w.length x₀ ∧
            Nat.iterate (collatzShortcutC c) w.length x₀ = x₀) ↔
          ((2 ^ w.length - 3 ^ wordOnes w) ∣ c * bohmShortNum w ∧
            x₀ * (2 ^ w.length - 3 ^ wordOnes w) = c * bohmShortNum w)) ∧
        ((w = shortcutItineraryC c w.length x₀ ∧
            Nat.iterate (collatzShortcutC c) w.length x₀ = x₀) →
          (1 ≤ wordOnes w → x₀ % 3 ≠ 0) ∧
          (c / Nat.gcd c x₀) ∣ (2 ^ w.length - 3 ^ wordOnes w) ∧
          (Nat.gcd c (2 ^ w.length - 3 ^ wordOnes w) = 1 →
            c ∣ x₀ ∧ w = shortcutItinerary w.length (x₀ / c) ∧
              Nat.iterate collatzShortcut w.length (x₀ / c) = x₀ / c))) ∧
      (∀ S : ℕ, Function.Bijective (fun x : Fin (2 ^ S) => terrasVecC c S x.1)) ∧
      (∀ X : ℕ, 2 ≤ X →
        ((oddCNonDroppingSeedsIn c X).card : ℝ) ≤
          64 * (c : ℝ) ^ 2 +
            3 * (2 * (c : ℝ) * (Nat.log 2 X + 1 : ℝ)) ^ (1 / 20 : ℝ) *
              (X : ℝ) ^ (19 / 20 : ℝ))) ∧
    ((HasOddCCycleWith 5 1 1 3 ∧ 1 ∈ oddCNonDroppingSeedsIn 5 25) ∧
     (HasOddCCycleWith 5 19 3 5 ∧ 19 ∈ oddCNonDroppingSeedsIn 5 25) ∧
     (HasOddCCycleWith 5 23 3 5 ∧ 23 ∈ oddCNonDroppingSeedsIn 5 25) ∧
     (HasOddCCycleWith 3 3 1 2 ∧ 3 % 3 = 0)) := by
  refine ⟨fun c hc_odd hc_three => ?_, ?_⟩
  · refine ⟨collatz_orbit_affine_eq_odd_c hc_odd, fun w x₀ hlt => ?_, fun S => ?_, fun X hX => ?_⟩
    · exact ⟨shortcut_bohm_sontacchi_iff_cycle_odd_c hc_odd w x₀ hlt,
        odd_c_cycle_coprime_three_and_primitive_dvd hc_odd hc_three w x₀ hlt⟩
    · exact (terras_parity_vector_bijection_mod_pow2_odd_c hc_odd S).2
    · exact odd_c_explicit_period_free_global_sparsity hc_odd X hX
  · have hcert := odd_c_five_trap_cycles_and_c3_sharpness_cert
    exact ⟨⟨hcert.1.1, hcert.1.2.1⟩, ⟨hcert.2.1.1, hcert.2.1.2.1⟩,
      ⟨hcert.2.2.1.1, hcert.2.2.1.2.1⟩, hcert.2.2.2⟩

end PostTaoBridge.OddCValleySparsityAndCycleCollapseCore

/- APAF Bioinformatics | OddCValleySparsityAndCycleCollapseCore.lean | Approved | 2026-12-26 -/
