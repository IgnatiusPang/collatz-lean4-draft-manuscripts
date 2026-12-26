/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import PostTaoBridge.OddCShortIntervalBranchReturnCore
import PostTaoBridge.OddCPeriodicSeedFrontierCore

/-!
# Odd-`c` Dirichlet `κ ≥ 1` Barrier, `p`-Adic Elimination, CRT Sieve, & Horner Tail (`PT #260`)

Unconditional (`0` extra axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) uniform lift of the non-redundant core of
`DirichletOrbitMultiPrimeProbe.lean` to every odd `c : ℕ` (`c % 2 = 1`, `c % 3 ≠ 0`), reusing
`OddCBohmValleyDriftBase.lean`, `OddCValleySparsityAndCycleCollapseCore.lean`,
`OddCShortIntervalBranchReturnCore.lean`, `OddCPeriodicSeedFrontierCore.lean`, and
`CondEntropyCarryFlattening.lean` with zero duplicated helpers and zero direct `CollatzAnalytic`
imports:

1. **`dirichlet_box_forbids_sublinear_two_log_kappa_odd_c`:**
   Dirichlet pigeonhole box on `{j * (log 2 / log 3)}` forbids both `HasTwoLogMeasure κ (c * C_κ)`
   and `HasTwoLogMeasure κ C_κ` for every `c ≥ 1` and `0 < κ < 1`, producing arbitrarily large
   `Q`-bounded witnesses `(S, A)` with `c * C_κ * S^κ * |S log 2 - A log 3| < 1`.
2. **`orbit_return_divisibility_eliminates_padic_valuation_odd_c`:**
   Exact `ℕ` Böhm-Sontacchi orbit-return elimination for every odd `c` with `3 ∤ c`, deriving
   exact seed reconstruction `x₀ = (c * bohmShortNum w) / D`, reduced primitive divisibility
   `(D / gcd c D) ∣ bohmShortNum w`, `3 ∤ x₀` (for `m ≥ 1`), `gcd D 2 = 1`, `gcd D 3 = 1`
   (for `m ≥ 1`), `gcd c D = 1` descent to `3x + 1`, and exact `multiplicity` balance with
   multiplicity transfer for every prime `p` coprime to `c`.
3. **`multi_prime_crt_sieve_implies_cycle_exclusion_odd_c`:**
   Short-interval multi-prime CRT uniqueness on `[1, X]` (`X < ∏ p ∈ P, p`), unreduced `c`-scaled
   and sharper `c`-coprime primitive cycle-equation exclusion, periodic-orbit exclusion for
   odd `c`, and unique residue-class pinning modulo denominators coprime to `∏ P`.
4. **`power_saving_horner_equidistribution_implies_stopping_tail_odd_c`:**
   Power-saving `L²` collision energy on `ZMod (3^N)` bridging to `condEntropy3` flattening,
   `HasNatDensityOne` for non-globally-non-dropping `3x + c` orbits, and global bounds
   `minimalShortcutPeriodC c n ≤ S_max` and `n ≤ X_max` across every positive periodic seed.
5. **`odd_c_dirichlet_five_trap_and_sharpness_cert`:**
   Certifies all three disjoint `3x + 5` trap cycles `{1, 19, 23}`, the `c = 3` sharpness cycle
   `3 → 6 → 3`, a primitive CRT exclusion witness at `(c = 5, P = {23}, S = 5)`, a small-`D` /
   short-interval boundary witness (`P = {5, 7}`, `X = 35`), and the `δ ≤ 1` tail barrier.

Note: `LogPowerSubexpNaturalDensityRelay.lean` (`c = 1`, `exp((log n)^(63/64))`) is already
strictly subsumed for every odd `c` (`3 ∤ c`) by `OddCUnifiedFiniteNRateFamilyCore.lean` (`#240`)
and therefore not duplicated here.
-/

namespace PostTaoBridge.OddCDirichletMultiPrimeAndCrtCore

open scoped Classical BigOperators
open Real
open CollatzAnalytic
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCBohmValleyDriftBase
open PostTaoBridge.OddCValleySparsityAndCycleCollapseCore
open PostTaoBridge.OddCPeriodicSeedFrontierCore

/-! ## 1. Dirichlet Sublinear Two-Log Barrier for Arbitrary `c ≥ 1` -/

/-- Pure Dirichlet pigeonhole box on `{j * (log 2 / log 3)}` for any `Q ≥ 2`. -/
private lemma dirichlet_box_two_log_witness (Q : ℕ) (hQ_ge2 : 2 ≤ Q) :
    ∃ S A : ℕ, 1 ≤ S ∧ S ≤ Q ∧ A ≤ S ∧
      |(S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3| < Real.log 3 / (Q : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let θ : ℝ := Real.log 2 / Real.log 3
  have hθ_pos : 0 < θ := div_pos hlog2_pos hlog3_pos
  have hθ_lt_one : θ < 1 := by
    rw [div_lt_one hlog3_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hQ_ge2
  let bucket : Fin (Q + 1) → Fin Q := fun j =>
    ⟨Nat.floor ((Q : ℝ) * Int.fract ((j.1 : ℝ) * θ)), by
      have hf0 : 0 ≤ Int.fract ((j.1 : ℝ) * θ) := Int.fract_nonneg _
      have hf1 : Int.fract ((j.1 : ℝ) * θ) < 1 := Int.fract_lt_one _
      have hmul_lt : (Q : ℝ) * Int.fract ((j.1 : ℝ) * θ) < (Q : ℝ) := by nlinarith
      exact Nat.floor_lt (mul_nonneg hQ_posR.le hf0) |>.mpr hmul_lt⟩
  have hlt_card : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨i₁, i₂, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hlt_card
  wlog hlt_i : i₁.1 < i₂.1 generalizing i₁ i₂
  · have hlt_rev : i₂.1 < i₁.1 := by
      have : i₁.1 ≠ i₂.1 := fun h => hne (Fin.ext h)
      omega
    exact this i₂ i₁ hne.symm hbeq.symm hlt_rev
  let S : ℕ := i₂.1 - i₁.1
  have hS_pos : 1 ≤ S := by omega
  have hS_le_Q : S ≤ Q := by omega
  let k : ℕ := (bucket i₁).1
  have hk1 : (k : ℝ) ≤ (Q : ℝ) * Int.fract ((i₁.1 : ℝ) * θ) ∧
      (Q : ℝ) * Int.fract ((i₁.1 : ℝ) * θ) < (k : ℝ) + 1 := by
    have hf0 : 0 ≤ Int.fract ((i₁.1 : ℝ) * θ) := Int.fract_nonneg _
    exact ⟨Nat.floor_le (mul_nonneg hQ_posR.le hf0), Nat.lt_floor_add_one _⟩
  have hk2 : (k : ℝ) ≤ (Q : ℝ) * Int.fract ((i₂.1 : ℝ) * θ) ∧
      (Q : ℝ) * Int.fract ((i₂.1 : ℝ) * θ) < (k : ℝ) + 1 := by
    have hk_eq : k = Nat.floor ((Q : ℝ) * Int.fract ((i₂.1 : ℝ) * θ)) := congrArg Fin.val hbeq
    rw [hk_eq]
    have hf0 : 0 ≤ Int.fract ((i₂.1 : ℝ) * θ) := Int.fract_nonneg _
    exact ⟨Nat.floor_le (mul_nonneg hQ_posR.le hf0), Nat.lt_floor_add_one _⟩
  have hdiff_fract : |Int.fract ((i₂.1 : ℝ) * θ) - Int.fract ((i₁.1 : ℝ) * θ)| < 1 / (Q : ℝ) := by
    have hmul_lt : |(Q : ℝ) * Int.fract ((i₂.1 : ℝ) * θ) -
        (Q : ℝ) * Int.fract ((i₁.1 : ℝ) * θ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith [hk1.1, hk1.2, hk2.1, hk2.2]
    rw [abs_lt] at hmul_lt ⊢
    constructor
    · rw [neg_lt, lt_div_iff₀ hQ_posR]; linarith [hmul_lt.1]
    · rw [lt_div_iff₀ hQ_posR]; linarith [hmul_lt.2]
  let n₁ : ℤ := Int.floor ((i₁.1 : ℝ) * θ)
  let n₂ : ℤ := Int.floor ((i₂.1 : ℝ) * θ)
  have hn_le : n₁ ≤ n₂ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt_i.le) hθ_pos.le)
  have hSθ_eq : (S : ℝ) * θ - ((n₂ - n₁ : ℤ) : ℝ) =
      Int.fract ((i₂.1 : ℝ) * θ) - Int.fract ((i₁.1 : ℝ) * θ) := by
    have hS_R : (S : ℝ) = (i₂.1 : ℝ) - (i₁.1 : ℝ) := by exact_mod_cast Nat.cast_sub hlt_i.le
    have hf1 := Int.self_sub_floor ((i₁.1 : ℝ) * θ)
    have hf2 := Int.self_sub_floor ((i₂.1 : ℝ) * θ)
    change Int.fract ((i₁.1 : ℝ) * θ) = (i₁.1 : ℝ) * θ - (n₁ : ℝ) at hf1
    change Int.fract ((i₂.1 : ℝ) * θ) = (i₂.1 : ℝ) * θ - (n₂ : ℝ) at hf2
    push_cast
    rw [hS_R, hf1, hf2]
    ring
  let A : ℕ := (n₂ - n₁).toNat
  have hA_R : (A : ℝ) = ((n₂ - n₁ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hn_le)
  have hSA_abs : |(S : ℝ) * θ - (A : ℝ)| < 1 / (Q : ℝ) := by
    rw [hA_R, hSθ_eq]; exact hdiff_fract
  have hA_le_S : A ≤ S := by
    have hlt_S1 : (A : ℝ) < (S : ℝ) + 1 := by
      have h1 : (A : ℝ) < (S : ℝ) * θ + 1 / (Q : ℝ) := by linarith [(abs_lt.mp hSA_abs).1]
      have h2 : (S : ℝ) * θ ≤ (S : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) hθ_lt_one.le
      have h3 : 1 / (Q : ℝ) < 1 := by rw [div_lt_one hQ_posR]; exact_mod_cast hQ_ge2
      linarith
    have hltN : A < S + 1 := by exact_mod_cast hlt_S1
    omega
  refine ⟨S, A, hS_pos, hS_le_Q, hA_le_S, ?_⟩
  have heq : (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 =
      Real.log 3 * ((S : ℝ) * θ - (A : ℝ)) := by
    dsimp [θ]; field_simp
  rw [heq, abs_mul, abs_of_pos hlog3_pos]
  calc Real.log 3 * |(S : ℝ) * θ - (A : ℝ)|
      < Real.log 3 * (1 / (Q : ℝ)) := mul_lt_mul_of_pos_left hSA_abs hlog3_pos
    _ = Real.log 3 / (Q : ℝ) := by ring

/-- **Theorem 1 (`dirichlet_box_forbids_sublinear_two_log_kappa_odd_c`):**
For every `c ≥ 1`, `0 < κ < 1`, and `C_κ : ℝ`:
1. No `c`-scaled sublinear two-log measure `HasTwoLogMeasure κ (c * C_κ)` can hold.
2. No unscaled sublinear two-log measure `HasTwoLogMeasure κ C_κ` can hold.
3. Whenever `0 < C_κ`, for every cutoff `Q₀ : ℕ`, Dirichlet pigeonhole produces `Q ≥ max Q₀ 2`,
   `1 ≤ S ≤ Q`, and `A ≤ S` with `|S * log 2 - A * log 3| < log 3 / Q` and
   `|S * log 2 - A * log 3| * (c * C_κ * S^κ) < 1`. -/
theorem dirichlet_box_forbids_sublinear_two_log_kappa_odd_c
    (c : ℕ) (hc : 1 ≤ c) (κ C_κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ¬ HasTwoLogMeasure κ ((c : ℝ) * C_κ) ∧
      ¬ HasTwoLogMeasure κ C_κ ∧
      (0 < C_κ → ∀ Q₀ : ℕ, ∃ Q S A : ℕ,
        max Q₀ 2 ≤ Q ∧ 1 ≤ S ∧ S ≤ Q ∧ A ≤ S ∧
          |(S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3| < Real.log 3 / (Q : ℝ) ∧
          |(S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3| * ((c : ℝ) * C_κ * (S : ℝ) ^ κ) < 1) := by
  have hc_posR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hc)
  have hwitness : 0 < C_κ → ∀ Q₀ : ℕ, ∃ Q S A : ℕ,
      max Q₀ 2 ≤ Q ∧ 1 ≤ S ∧ S ≤ Q ∧ A ≤ S ∧
        |(S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3| < Real.log 3 / (Q : ℝ) ∧
        |(S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3| * ((c : ℝ) * C_κ * (S : ℝ) ^ κ) < 1 := by
    intro hC_pos Q₀
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hdiff_pos : 0 < 1 - κ := sub_pos.mpr hκ1
    have htend : Filter.Tendsto (fun Q : ℕ => (Q : ℝ) ^ (1 - κ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop
    rw [Filter.tendsto_atTop_atTop] at htend
    obtain ⟨Q₁, hQ₁⟩ := htend ((c : ℝ) * C_κ * Real.log 3 + 1)
    let Q : ℕ := max (max Q₀ 2) Q₁
    have hQ_base : max Q₀ 2 ≤ Q := le_max_left _ _
    have hQ_ge2 : 2 ≤ Q := le_trans (le_max_right Q₀ 2) hQ_base
    have hQ_geQ1 : Q₁ ≤ Q := le_max_right _ _
    have hQ_posR : (0 : ℝ) < (Q : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hQ_ge2
    obtain ⟨S, A, hS_pos, hS_le_Q, hA_le_S, hlin_lt⟩ := dirichlet_box_two_log_witness Q hQ_ge2
    refine ⟨Q, S, A, hQ_base, hS_pos, hS_le_Q, hA_le_S, hlin_lt, ?_⟩
    have hSk_le : (S : ℝ) ^ κ ≤ (Q : ℝ) ^ κ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hS_le_Q) hκ0.le
    have hprod_lt : |(S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3| *
        ((c : ℝ) * C_κ * (S : ℝ) ^ κ) <
        (Real.log 3 / (Q : ℝ)) * ((c : ℝ) * C_κ * (Q : ℝ) ^ κ) := by
      have hm1 := mul_lt_mul_of_pos_right hlin_lt
        (mul_pos (mul_pos hc_posR hC_pos)
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < S)) κ))
      have hm2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hSk_le (mul_pos hc_posR hC_pos).le)
        (div_nonneg hlog3_pos.le hQ_posR.le)
      exact lt_of_lt_of_le hm1 hm2
    have hrhs_eq : (Real.log 3 / (Q : ℝ)) * ((c : ℝ) * C_κ * (Q : ℝ) ^ κ) =
        ((c : ℝ) * C_κ * Real.log 3) / (Q : ℝ) ^ (1 - κ) := by
      have hqpow : (Q : ℝ) ^ (1 : ℝ) / (Q : ℝ) ^ κ = (Q : ℝ) ^ (1 - κ) :=
        (Real.rpow_sub hQ_posR 1 κ).symm
      rw [← hqpow, Real.rpow_one]
      field_simp
    have hrhs_lt1 : ((c : ℝ) * C_κ * Real.log 3) / (Q : ℝ) ^ (1 - κ) < 1 := by
      rw [div_lt_one (Real.rpow_pos_of_pos hQ_posR _)]
      linarith [hQ₁ Q hQ_geQ1]
    exact hprod_lt.trans (hrhs_eq ▸ hrhs_lt1)
  have hnot_scaled : ¬ HasTwoLogMeasure κ ((c : ℝ) * C_κ) := by
    intro ⟨_, hcC_pos, hmeas⟩
    have hC_pos : 0 < C_κ := by nlinarith
    obtain ⟨_, S, A, _, hS_pos, _, hA_le_S, _, hlt1⟩ := hwitness hC_pos 2
    linarith [hmeas S A hS_pos hA_le_S]
  have hnot_unscaled : ¬ HasTwoLogMeasure κ C_κ := by
    intro ⟨hκ_eq, hC_pos, hmeas⟩
    apply hnot_scaled
    refine ⟨hκ_eq, mul_pos hc_posR hC_pos, fun S A hS hA => ?_⟩
    have hc_ge1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hle : C_κ * (S : ℝ) ^ κ ≤ (c : ℝ) * C_κ * (S : ℝ) ^ κ := by
      have hnn : 0 ≤ C_κ * (S : ℝ) ^ κ := mul_nonneg hC_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      nlinarith
    exact (hmeas S A hS hA).trans (mul_le_mul_of_nonneg_left hle (abs_nonneg _))
  exact ⟨hnot_scaled, hnot_unscaled, hwitness⟩

/-! ## 2. Exact `ℕ` Orbit-Return Divisibility & `p`-Adic Valuation Elimination -/

/-- **Theorem 2 (`orbit_return_divisibility_eliminates_padic_valuation_odd_c`):**
For every odd `c ≥ 1` with `3 ∤ c`, once a shortcut orbit returns at step `S ≥ 1` with
`3^(wordOnes w) < 2^S` (`w = shortcutItineraryC c S x₀`, `m = wordOnes w`, `D = 2^S - 3^m`,
`g = gcd c D`), direct `ℕ` Böhm-Sontacchi divisibility determines `x₀` exactly without
archimedean or `p`-adic truncation, enforces reduced primitive divisibility `(D / g) ∣ bohmShortNum w`,
separates `D` from `2` and `3` (for `m ≥ 1`), descends to `3x + 1` whenever `gcd c D = 1`, and
gives the exact `multiplicity` balance across every prime `p`. -/
theorem orbit_return_divisibility_eliminates_padic_valuation_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (hc_three : c % 3 ≠ 0)
    (S x₀ : ℕ) (hS : 1 ≤ S) (hx₀ : 1 ≤ x₀)
    (hper : Nat.iterate (collatzShortcutC c) S x₀ = x₀)
    (hlt : 3 ^ wordOnes (shortcutItineraryC c S x₀) < 2 ^ S) :
    let w := shortcutItineraryC c S x₀
    let m := wordOnes w
    let D := 2 ^ S - 3 ^ m
    let g := Nat.gcd c D
    D ∣ c * bohmShortNum w ∧
      x₀ = (c * bohmShortNum w) / D ∧
      (D / g) ∣ bohmShortNum w ∧
      (1 ≤ m → x₀ % 3 ≠ 0) ∧
      (c / Nat.gcd c x₀) ∣ D ∧
      Nat.Coprime D 2 ∧
      (1 ≤ m → Nat.Coprime D 3) ∧
      (g = 1 → c ∣ x₀ ∧ w = shortcutItinerary S (x₀ / c) ∧
        Nat.iterate collatzShortcut S (x₀ / c) = x₀ / c) ∧
      (∀ p : ℕ, Nat.Prime p →
        (1 ≤ m → multiplicity p D + multiplicity p x₀ = multiplicity p (c * bohmShortNum w)) ∧
        (1 ≤ m → Nat.Coprime p c → multiplicity p D ≤ multiplicity p (bohmShortNum w))) := by
  intro w m D g
  have hlen : w.length = S := shortcutItineraryC_length c S x₀
  have hlt_w : 3 ^ wordOnes w < 2 ^ w.length := by simpa [hlen] using hlt
  have hcyc : w = shortcutItineraryC c w.length x₀ ∧
      Nat.iterate (collatzShortcutC c) w.length x₀ = x₀ :=
    ⟨by simp [w, hlen], by simpa [hlen] using hper⟩
  have hbs := (shortcut_bohm_sontacchi_iff_cycle_odd_c hc_odd w x₀ hlt_w).mp hcyc
  have hD_pos : 0 < D := Nat.sub_pos_of_lt hlt
  have hmul : x₀ * D = c * bohmShortNum w := by simpa [hlen] using hbs.2
  have hdvd : D ∣ c * bohmShortNum w := by simpa [hlen] using hbs.1
  have hx_eq : x₀ = (c * bohmShortNum w) / D := by rw [← hmul, Nat.mul_div_cancel _ hD_pos]
  have hprim := odd_c_cycle_coprime_three_and_primitive_dvd hc_odd hc_three w x₀ hlt_w hcyc
  have hDg_dvd : (D / g) ∣ bohmShortNum w := by
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left D (by omega)
    have hcop_cg : Nat.Coprime (D / g) (c / g) := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
    have hc_fac : c = g * (c / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left c D)).symm
    have hD_fac : D = g * (D / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right c D)).symm
    have hred : (D / g) * x₀ = (c / g) * bohmShortNum w := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * ((D / g) * x₀) = (g * (D / g)) * x₀ := by ring
        _ = D * x₀ := by rw [← hD_fac]
        _ = x₀ * D := Nat.mul_comm _ _
        _ = c * bohmShortNum w := hmul
        _ = (g * (c / g)) * bohmShortNum w := by congr 1
        _ = g * ((c / g) * bohmShortNum w) := by ring
    exact hcop_cg.dvd_of_dvd_mul_left ⟨x₀, hred.symm⟩
  have hcop2 : Nat.Coprime D 2 := by
    rw [Nat.coprime_comm]
    refine Nat.prime_two.coprime_iff_not_dvd.mpr fun h2D => ?_
    have h2pow : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
    have h2_3 : 2 ∣ 3 ^ m := by
      have hD_add : D + 3 ^ m = 2 ^ S := Nat.sub_add_cancel hlt.le
      have hsub : 3 ^ m = 2 ^ S - D := (Nat.add_sub_cancel_left D (3 ^ m)).symm.trans (by rw [hD_add])
      rw [hsub]
      exact Nat.dvd_sub h2pow h2D
    have h23 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h2_3
    norm_num at h23
  have hcop3 : 1 ≤ m → Nat.Coprime D 3 := by
    intro hm
    rw [Nat.coprime_comm]
    refine Nat.prime_three.coprime_iff_not_dvd.mpr fun h3D => ?_
    have h3pow : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
    have h3_2 : 3 ∣ 2 ^ S := by
      have hadd : 2 ^ S = D + 3 ^ m := (Nat.sub_add_cancel hlt.le).symm
      rw [hadd]
      exact dvd_add h3D h3pow
    have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3_2
    norm_num at h32
  have hdesc : g = 1 → c ∣ x₀ ∧ w = shortcutItinerary S (x₀ / c) ∧
      Nat.iterate collatzShortcut S (x₀ / c) = x₀ / c := by
    intro hg1
    simpa [hlen, g, D] using hprim.2.2 (by simpa [hlen] using hg1)
  have hpadic : ∀ p : ℕ, Nat.Prime p →
      (1 ≤ m → multiplicity p D + multiplicity p x₀ = multiplicity p (c * bohmShortNum w)) ∧
      (1 ≤ m → Nat.Coprime p c → multiplicity p D ≤ multiplicity p (bohmShortNum w)) := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have hbal : 1 ≤ m →
        multiplicity p D + multiplicity p x₀ = multiplicity p (c * bohmShortNum w) := by
      intro _hm
      rw [← hmul, mul_comm x₀ D, Nat.multiplicity_mul (by omega) (by omega)]
    refine ⟨hbal, fun hm hpc => ?_⟩
    have hB_ne : bohmShortNum w ≠ 0 := by
      have h3 := three_not_dvd_bohmShortNum_of_wordOnes_pos w hm
      intro h0; simp [h0] at h3
    have hb := hbal hm
    rw [Nat.multiplicity_mul (by omega) hB_ne] at hb
    have hvc0 : multiplicity p c = 0 :=
      multiplicity_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hpc)
    omega
  exact ⟨hdvd, hx_eq, hDg_dvd, hprim.1, by simpa [hlen] using hprim.2.1,
    hcop2, hcop3, hdesc, hpadic⟩

/-! ## 3. Multi-Prime CRT Short-Interval Sieve & Primitive Odd-`c` Exclusion -/

private lemma pairwise_coprime_prod_dvd (S : Finset ℕ) (hcopS : (S : Set ℕ).Pairwise Nat.Coprime)
    (z : ℕ) (hz : ∀ p ∈ S, p ∣ z) : (∏ p ∈ S, p) ∣ z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have hcop_s : (s : Set ℕ).Pairwise Nat.Coprime :=
      hcopS.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hs_dvd : (∏ p ∈ s, p) ∣ z := ih hcop_s (fun p hp => hz p (Finset.mem_insert_of_mem hp))
    have ha_dvd : a ∣ z := hz a (Finset.mem_insert_self a s)
    have ha_cop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.coprime_prod_right_iff.mpr fun p hp =>
        hcopS (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp)) (fun h => has (h ▸ hp))
    exact ha_cop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

/-- **Theorem 3 (`multi_prime_crt_sieve_implies_cycle_exclusion_odd_c`):**
Short-interval multi-prime CRT sieve on `[1, X]` (`X < ∏ p ∈ P, p`) for every odd `c`:
1. Any two candidates in `[1, X]` agreeing modulo every `p ∈ P` are equal.
2. Unreduced exclusion: if `∀ p ∈ P, p ∣ D` and `(∏ P) ∤ c * bohmShortNum w`, then
   `x₀ * D = c * bohmShortNum w` has no `ℕ` solution.
3. Primitive odd-`c` exclusion: if additionally `∀ p ∈ P, Nat.Coprime p c`, then
   `(∏ P) ∤ bohmShortNum w` alone rules out `x₀ * D = c * bohmShortNum w`.
4. Odd-`c` periodic-orbit exclusion: rules out any `3x + c` cycle realising word `w` under (3).
5. Unique residue-class pinning: if `∀ p ∈ P, Nat.Coprime p D`, at most one `x₀ ∈ [1, X]`
   satisfies `x₀ * D ≡ c * bohmShortNum w [MOD p]` for all `p ∈ P`. -/
theorem multi_prime_crt_sieve_implies_cycle_exclusion_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1)
    (P : Finset ℕ) (hcop : (P : Set ℕ).Pairwise Nat.Coprime) (X : ℕ)
    (hX : X < ∏ p ∈ P, p) :
    (∀ x₀ x₁ : ℕ, x₀ ∈ Finset.Icc 1 X → x₁ ∈ Finset.Icc 1 X →
      (∀ p ∈ P, x₀ ≡ x₁ [MOD p]) → x₀ = x₁) ∧
    (∀ w : List Bool, ∀ D : ℕ, (∀ p ∈ P, p ∣ D) →
      ¬ ((∏ p ∈ P, p) ∣ c * bohmShortNum w) →
      ¬ ∃ x₀ : ℕ, x₀ * D = c * bohmShortNum w) ∧
    (∀ w : List Bool, ∀ D : ℕ, (∀ p ∈ P, Nat.Coprime p c) → (∀ p ∈ P, p ∣ D) →
      ¬ ((∏ p ∈ P, p) ∣ bohmShortNum w) →
      ¬ ∃ x₀ : ℕ, x₀ * D = c * bohmShortNum w) ∧
    (∀ w : List Bool, 3 ^ wordOnes w < 2 ^ w.length →
      (∀ p ∈ P, Nat.Coprime p c) → (∀ p ∈ P, p ∣ 2 ^ w.length - 3 ^ wordOnes w) →
      ¬ ((∏ p ∈ P, p) ∣ bohmShortNum w) →
      ¬ ∃ x₀ : ℕ, w = shortcutItineraryC c w.length x₀ ∧
        Nat.iterate (collatzShortcutC c) w.length x₀ = x₀) ∧
    (∀ w : List Bool, ∀ D : ℕ, (∀ p ∈ P, Nat.Coprime p D) →
      ∀ x₀ x₁ : ℕ, x₀ ∈ Finset.Icc 1 X → x₁ ∈ Finset.Icc 1 X →
        (∀ p ∈ P, x₀ * D ≡ c * bohmShortNum w [MOD p]) →
        (∀ p ∈ P, x₁ * D ≡ c * bohmShortNum w [MOD p]) →
        x₀ = x₁) := by
  have huniq : ∀ x₀ x₁ : ℕ, x₀ ∈ Finset.Icc 1 X → x₁ ∈ Finset.Icc 1 X →
      (∀ p ∈ P, x₀ ≡ x₁ [MOD p]) → x₀ = x₁ := by
    intro x₀ x₁ hx₀ hx₁ hmod
    rw [Finset.mem_Icc] at hx₀ hx₁
    let M := ∏ p ∈ P, p
    wlog hle : x₀ ≤ x₁ generalizing x₀ x₁
    · exact (this x₁ x₀ hx₁ hx₀ (fun p hp => (hmod p hp).symm) (Nat.le_of_not_ge hle)).symm
    have hM_dvd : M ∣ x₁ - x₀ :=
      pairwise_coprime_prod_dvd P hcop (x₁ - x₀) (fun p hp => (Nat.modEq_iff_dvd' hle).mp (hmod p hp))
    have hzero : x₁ - x₀ = 0 := Nat.eq_zero_of_dvd_of_lt hM_dvd (by omega)
    omega
  have hunred : ∀ w : List Bool, ∀ D : ℕ, (∀ p ∈ P, p ∣ D) →
      ¬ ((∏ p ∈ P, p) ∣ c * bohmShortNum w) →
      ¬ ∃ x₀ : ℕ, x₀ * D = c * bohmShortNum w := by
    rintro w D hD hndvd ⟨x₀, hx⟩
    apply hndvd
    rw [← hx]
    exact dvd_mul_of_dvd_right (pairwise_coprime_prod_dvd P hcop D hD) x₀
  have hprim : ∀ w : List Bool, ∀ D : ℕ, (∀ p ∈ P, Nat.Coprime p c) → (∀ p ∈ P, p ∣ D) →
      ¬ ((∏ p ∈ P, p) ∣ bohmShortNum w) →
      ¬ ∃ x₀ : ℕ, x₀ * D = c * bohmShortNum w := by
    rintro w D hpc hD hndvd ⟨x₀, hx⟩
    have hMc : Nat.Coprime (∏ p ∈ P, p) c := Nat.coprime_prod_left_iff.mpr hpc
    have hMdvd : (∏ p ∈ P, p) ∣ c * bohmShortNum w := by
      rw [← hx]
      exact dvd_mul_of_dvd_right (pairwise_coprime_prod_dvd P hcop D hD) x₀
    exact hndvd (hMc.dvd_of_dvd_mul_left hMdvd)
  have horbit : ∀ w : List Bool, 3 ^ wordOnes w < 2 ^ w.length →
      (∀ p ∈ P, Nat.Coprime p c) → (∀ p ∈ P, p ∣ 2 ^ w.length - 3 ^ wordOnes w) →
      ¬ ((∏ p ∈ P, p) ∣ bohmShortNum w) →
      ¬ ∃ x₀ : ℕ, w = shortcutItineraryC c w.length x₀ ∧
        Nat.iterate (collatzShortcutC c) w.length x₀ = x₀ := by
    rintro w hlt hpc hD hndvd ⟨x₀, hcyc⟩
    have hbs := (shortcut_bohm_sontacchi_iff_cycle_odd_c hc_odd w x₀ hlt).mp hcyc
    exact hprim w (2 ^ w.length - 3 ^ wordOnes w) hpc hD hndvd ⟨x₀, hbs.2⟩
  have hpin : ∀ w : List Bool, ∀ D : ℕ, (∀ p ∈ P, Nat.Coprime p D) →
      ∀ x₀ x₁ : ℕ, x₀ ∈ Finset.Icc 1 X → x₁ ∈ Finset.Icc 1 X →
        (∀ p ∈ P, x₀ * D ≡ c * bohmShortNum w [MOD p]) →
        (∀ p ∈ P, x₁ * D ≡ c * bohmShortNum w [MOD p]) →
        x₀ = x₁ := by
    intro w D hcopD x₀ x₁ hx₀ hx₁ h0 h1
    refine huniq x₀ x₁ hx₀ hx₁ fun p hp => ?_
    exact Nat.ModEq.cancel_right_of_coprime (hcopD p hp) ((h0 p hp).trans (h1 p hp).symm)
  exact ⟨huniq, hunred, hprim, horbit, hpin⟩

/-! ## 4. Power-Saving Horner Equidistribution Tail & Odd-`c` Effective Cycle Frontier -/

/-- **Theorem 4 (`power_saving_horner_equidistribution_implies_stopping_tail_odd_c`):**
For every `c : ℕ`, a power-saving `L²` collision energy
`collisionEnergy p ≤ (1 + 3^(-η * N)) / 3^N` on `ZMod (3^N)` yields explicit `condEntropy3`
flattening `((N - k : ℝ) * log 3 - 3^(-η * N))`; coupled with a super-dyadic (`δ > 1`)
non-dropping `3x + c` shell transfer rate, this gives `HasNatDensityOne` for dropping orbits
and explicit global bounds `(S_max, X_max)` bounding both `minimalShortcutPeriodC c n` and `n`
across every positive periodic `3x + c` seed. -/
theorem power_saving_horner_equidistribution_implies_stopping_tail_odd_c
    (c N k : ℕ) (hk : k ≤ N) (p : ZMod (3 ^ N) → ℝ)
    (hnonneg : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (η : ℝ) (hE : collisionEnergy p ≤ (1 + (3 : ℝ) ^ (-η * (N : ℝ))) / (3 : ℝ) ^ N)
    (k₁ : ℕ) (δ : ℝ) (hδ : 1 < δ)
    (hflat : ∀ m ≥ k₁,
      (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
        (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)).card : ℝ) ≤
        (2 : ℝ) ^ ((1 - δ) * (m : ℝ))) :
    ((N - k : ℕ) : ℝ) * Real.log 3 - (3 : ℝ) ^ (-η * (N : ℝ)) ≤ condEntropy3 N k hk p ∧
      HasNatDensityOne
        (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)) ∧
      ∃ S_max X_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
        Nat.iterate (collatzShortcutC c) S n = n →
        minimalShortcutPeriodC c n ≤ S_max ∧ n ≤ X_max := by
  have hε0 : (0 : ℝ) ≤ (3 : ℝ) ^ (-η * (N : ℝ)) := by positivity
  have hce := condEntropy3_ge_of_collisionEnergy hk p hnonneg hsum hε0 hE
  have hlog_le : Real.log (1 + (3 : ℝ) ^ (-η * (N : ℝ))) ≤ (3 : ℝ) ^ (-η * (N : ℝ)) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  have hdensity_arm :
      HasNatDensityOne
        (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)) := by
    let err : ℕ → ℝ := fun m => if m < k₁ then 1 else (2 : ℝ) ^ (-δ * (m : ℝ))
    have htend_neg : Filter.Tendsto (fun m : ℕ => (2 : ℝ) ^ (-δ * (m : ℝ)))
        Filter.atTop (nhds 0) := by
      have hbase_lt : (2 : ℝ) ^ (-δ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have htend_pow := tendsto_pow_atTop_nhds_zero_of_lt_one
        (Real.rpow_nonneg (by norm_num) _) hbase_lt
      refine htend_pow.congr fun m => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have herr_tend : Filter.Tendsto err Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop] at htend_neg ⊢
      intro r hr
      obtain ⟨M, hM⟩ := htend_neg r hr
      refine ⟨max M k₁, fun m hm => ?_⟩
      have hnot : ¬ (m < k₁) := by have := le_trans (le_max_right M k₁) hm; omega
      dsimp [err]
      simp only [hnot, ↓reduceIte]
      exact hM m (le_trans (le_max_left M k₁) hm)
    let Q : ℕ → Prop := fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)
    refine (hasNatDensityOne_of_shell_energy_flattening Q err herr_tend fun m => ?_).2
    generalize hEset : ({n : ℕ | ¬ Q n} : Set ℕ) = E
    dsimp [err]
    by_cases hm : m < k₁
    · simp only [hm, ↓reduceIte]
      unfold dyadicShellDensity
      have hcard : (dyadicShell E m).card ≤ 2 ^ m := by
        calc (dyadicShell E m).card
            ≤ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card := Finset.card_filter_le _ _
          _ = 2 ^ m := by simp [Nat.pow_succ, Nat.mul_two]
      rw [div_le_one (by positivity)]
      exact_mod_cast hcard
    · push Not at hm
      simp only [show ¬ (m < k₁) by omega, ↓reduceIte]
      unfold dyadicShellDensity
      rw [div_le_iff₀ (by positivity)]
      have hsub : dyadicShell E m ⊆
          (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
            (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n) := by
        intro x hx
        rw [dyadicShell, Finset.mem_filter] at hx
        rw [Finset.mem_filter]
        refine ⟨hx.1, ?_⟩
        have hx2 : x ∈ E := hx.2
        rw [← hEset] at hx2
        dsimp [Q] at hx2
        push Not at hx2
        exact hx2.2
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) ?_
      refine (hflat m hm).trans_eq ?_
      rw [← Real.rpow_natCast 2 m, ← Real.rpow_add (by norm_num)]
      congr 1; ring
  have hfront := odd_c_post_exhaustion_super_dyadic_discharges_effective_frontier c k₁ δ hδ hflat
  exact ⟨by linarith, hdensity_arm, hfront⟩

/-! ## 5. `3x + 5` Trap-Cycle Compatibility & Sharpness Witnesses (`c = 3`, Small-`D`, `δ ≤ 1`) -/

/-- **Theorem 5 (`odd_c_dirichlet_five_trap_and_sharpness_cert`):**
Certifies:
1. All three disjoint `3x + 5` trap cycles `{1, 19, 23}` satisfy exact `ℕ` orbit-return
   reconstruction `x₀ = (5 * bohmShortNum w) / (2^S - 3^m)` with reduced denominator
   `(2^S - 3^m) / gcd 5 (2^S - 3^m) = 1`.
2. `c = 3` sharpness: `3 → 6 → 3` violates `3 ∤ x₀` despite `1 ≤ wordOnes (shortcutItineraryC 3 2 3)`.
3. Primitive CRT exclusion witness: `(c = 5, P = {23}, w = shortcutItineraryC 5 5 1)` rules out
   any `3x + 5` cycle realising word `w`.
4. Short-interval boundary sharpness (`P = {5, 7}`, `X = 35`): `1, 36 ∈ [1, 36]` agree modulo
   both `5` and `7` yet `1 ≠ 36`.
5. `δ ≤ 1` barrier: for every `δ ≤ 1` and `k : ℕ`, `1 ≤ 2^((1 - δ) * k)`. -/
theorem odd_c_dirichlet_five_trap_and_sharpness_cert :
    ((HasOddCCycleWith 5 1 1 3 ∧
        1 = (5 * bohmShortNum (shortcutItineraryC 5 3 1)) / (2 ^ 3 - 3 ^ 1) ∧
        (2 ^ 3 - 3 ^ 1) / Nat.gcd 5 (2 ^ 3 - 3 ^ 1) = 1) ∧
     (HasOddCCycleWith 5 19 3 5 ∧
        19 = (5 * bohmShortNum (shortcutItineraryC 5 5 19)) / (2 ^ 5 - 3 ^ 3) ∧
        (2 ^ 5 - 3 ^ 3) / Nat.gcd 5 (2 ^ 5 - 3 ^ 3) = 1) ∧
     (HasOddCCycleWith 5 23 3 5 ∧
        23 = (5 * bohmShortNum (shortcutItineraryC 5 5 23)) / (2 ^ 5 - 3 ^ 3) ∧
        (2 ^ 5 - 3 ^ 3) / Nat.gcd 5 (2 ^ 5 - 3 ^ 3) = 1)) ∧
    (collatzShortcutC 3 3 = 6 ∧ collatzShortcutC 3 6 = 3 ∧
      3 % 3 = 0 ∧ 1 ≤ wordOnes (shortcutItineraryC 3 2 3)) ∧
    (¬ ∃ x₀ : ℕ, shortcutItineraryC 5 5 1 = shortcutItineraryC 5 5 x₀ ∧
        Nat.iterate (collatzShortcutC 5) 5 x₀ = x₀) ∧
    ((1 : ℕ) ∈ Finset.Icc 1 36 ∧ (36 : ℕ) ∈ Finset.Icc 1 36 ∧
      1 ≡ 36 [MOD 5] ∧ 1 ≡ 36 [MOD 7] ∧ 1 ≠ 36) ∧
    (∀ δ : ℝ, δ ≤ 1 → ∀ k : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - δ) * (k : ℝ))) := by
  have htrap := odd_c_five_trap_cycles_and_c3_sharpness_cert
  have hret1 := orbit_return_divisibility_eliminates_padic_valuation_odd_c
    (c := 5) (by decide) (by decide) 3 1 (by decide) (by decide) (by decide) (by decide)
  have hm1 : wordOnes (shortcutItineraryC 5 3 1) = 1 := by decide
  have hret19 := orbit_return_divisibility_eliminates_padic_valuation_odd_c
    (c := 5) (by decide) (by decide) 5 19 (by decide) (by decide) (by decide) (by decide)
  have hm19 : wordOnes (shortcutItineraryC 5 5 19) = 3 := by decide
  have hret23 := orbit_return_divisibility_eliminates_padic_valuation_odd_c
    (c := 5) (by decide) (by decide) 5 23 (by decide) (by decide) (by decide) (by decide)
  have hm23 : wordOnes (shortcutItineraryC 5 5 23) = 3 := by decide
  have hcrt := (multi_prime_crt_sieve_implies_cycle_exclusion_odd_c (c := 5) (by decide)
    {23} (by simp) 22 (by decide)).2.2.2.1 (shortcutItineraryC 5 5 1)
    (by decide) (by decide) (by decide) (by decide)
  have hlen1 : (shortcutItineraryC 5 5 1).length = 5 := shortcutItineraryC_length 5 5 1
  refine ⟨⟨⟨htrap.1.1, by simpa [hm1] using hret1.2.1, by decide⟩,
    ⟨htrap.2.1.1, by simpa [hm19] using hret19.2.1, by decide⟩,
    ⟨htrap.2.2.1.1, by simpa [hm23] using hret23.2.1, by decide⟩⟩,
    ⟨by decide, by decide, by decide, by decide⟩,
    by simpa [hlen1] using hcrt,
    ⟨by decide, by decide, by decide, by decide, by decide⟩,
    fun δ hδ k => Real.one_le_rpow (by norm_num)
      (mul_nonneg (sub_nonneg.mpr hδ) (Nat.cast_nonneg k))⟩

/-! ## 6. Unified Principal Declaration (`PT #260`) -/

/-- **PT `#260` (`odd_c_dirichlet_multi_prime_crt_and_horner_tail_core`):**
Unified unconditional (`0` extra axioms; `collatz_conjecture_closed = false`) universal odd-`c`
(`c % 2 = 1`, `c % 3 ≠ 0`) closure uniting:
1. Dirichlet pigeonhole prohibition of sublinear `κ ∈ (0, 1)` two-log measures (both
   `c`-scaled and unscaled);
2. Exact `ℕ` Böhm-Sontacchi orbit-return reconstruction, reduced primitive divisibility
   `(D / gcd c D) ∣ bohmShortNum w`, `3 ∤ x₀`, and exact `multiplicity` balance;
3. Short-interval multi-prime CRT uniqueness and `c`-coprime primitive cycle exclusion;
4. Power-saving Horner `L²` collision energy bridging to `condEntropy3` flattening,
   `HasNatDensityOne`, and global periodic bounds `(S_max, X_max)`;
5. Certified compatibility with all three disjoint `3x + 5` trap cycles `{1, 19, 23}`, the
   `c = 3` sharpness cycle, primitive CRT exclusion at `(5, {23}, S = 5)`, short-interval CRT
   boundary sharpness (`{5, 7}`, `X = 35`), and the `δ ≤ 1` tail barrier. -/
theorem odd_c_dirichlet_multi_prime_crt_and_horner_tail_core :
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      (∀ κ C_κ : ℝ, 0 < κ → κ < 1 →
        ¬ HasTwoLogMeasure κ ((c : ℝ) * C_κ) ∧ ¬ HasTwoLogMeasure κ C_κ) ∧
      (∀ S x₀ : ℕ, 1 ≤ S → 1 ≤ x₀ →
        Nat.iterate (collatzShortcutC c) S x₀ = x₀ →
        3 ^ wordOnes (shortcutItineraryC c S x₀) < 2 ^ S →
        let w := shortcutItineraryC c S x₀
        let m := wordOnes w
        let D := 2 ^ S - 3 ^ m
        D ∣ c * bohmShortNum w ∧
          x₀ = (c * bohmShortNum w) / D ∧
          (D / Nat.gcd c D) ∣ bohmShortNum w ∧
          (1 ≤ m → ∀ p : ℕ, Nat.Prime p →
            multiplicity p D + multiplicity p x₀ = multiplicity p (c * bohmShortNum w))) ∧
      (∀ (P : Finset ℕ) (X : ℕ), (P : Set ℕ).Pairwise Nat.Coprime → X < ∏ p ∈ P, p →
        (∀ x₀ x₁ : ℕ, x₀ ∈ Finset.Icc 1 X → x₁ ∈ Finset.Icc 1 X →
          (∀ p ∈ P, x₀ ≡ x₁ [MOD p]) → x₀ = x₁) ∧
        (∀ w : List Bool, 3 ^ wordOnes w < 2 ^ w.length →
          (∀ p ∈ P, Nat.Coprime p c) → (∀ p ∈ P, p ∣ 2 ^ w.length - 3 ^ wordOnes w) →
          ¬ ((∏ p ∈ P, p) ∣ bohmShortNum w) →
          ¬ ∃ x₀ : ℕ, w = shortcutItineraryC c w.length x₀ ∧
            Nat.iterate (collatzShortcutC c) w.length x₀ = x₀)) ∧
      (∀ (N k : ℕ) (hk : k ≤ N) (p : ZMod (3 ^ N) → ℝ),
        (∀ x, 0 ≤ p x) → (∑ x, p x = 1) →
        ∀ η : ℝ, collisionEnergy p ≤ (1 + (3 : ℝ) ^ (-η * (N : ℝ))) / (3 : ℝ) ^ N →
        ∀ (k₁ : ℕ) (δ : ℝ), 1 < δ →
        (∀ m ≥ k₁,
          (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
            (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)).card : ℝ) ≤
            (2 : ℝ) ^ ((1 - δ) * (m : ℝ))) →
        ((N - k : ℕ) : ℝ) * Real.log 3 - (3 : ℝ) ^ (-η * (N : ℝ)) ≤ condEntropy3 N k hk p ∧
          HasNatDensityOne
            (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)) ∧
          ∃ S_max X_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
            Nat.iterate (collatzShortcutC c) S n = n →
            minimalShortcutPeriodC c n ≤ S_max ∧ n ≤ X_max)) ∧
    (((HasOddCCycleWith 5 1 1 3 ∧
        1 = (5 * bohmShortNum (shortcutItineraryC 5 3 1)) / (2 ^ 3 - 3 ^ 1)) ∧
      (HasOddCCycleWith 5 19 3 5 ∧
        19 = (5 * bohmShortNum (shortcutItineraryC 5 5 19)) / (2 ^ 5 - 3 ^ 3)) ∧
      (HasOddCCycleWith 5 23 3 5 ∧
        23 = (5 * bohmShortNum (shortcutItineraryC 5 5 23)) / (2 ^ 5 - 3 ^ 3))) ∧
     (collatzShortcutC 3 3 = 6 ∧ collatzShortcutC 3 6 = 3 ∧ 3 % 3 = 0) ∧
     (∀ δ : ℝ, δ ≤ 1 → ∀ k : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - δ) * (k : ℝ)))) := by
  refine ⟨fun c hc_odd hc_three => ?_, ?_⟩
  · refine ⟨fun κ C_κ hκ0 hκ1 => ?_, fun S x₀ hS hx₀ hper hlt => ?_,
      fun P X hcop hX => ?_, fun N k hk p hnn hsum η hE k₁ δ hδ hflat => ?_⟩
    · have hd := dirichlet_box_forbids_sublinear_two_log_kappa_odd_c c (by omega) κ C_κ hκ0 hκ1
      exact ⟨hd.1, hd.2.1⟩
    · have hr := orbit_return_divisibility_eliminates_padic_valuation_odd_c
        hc_odd hc_three S x₀ hS hx₀ hper hlt
      exact ⟨hr.1, hr.2.1, hr.2.2.1, fun hm p hp => (hr.2.2.2.2.2.2.2.2 p hp).1 hm⟩
    · have hc := multi_prime_crt_sieve_implies_cycle_exclusion_odd_c hc_odd P hcop X hX
      exact ⟨hc.1, hc.2.2.2.1⟩
    · exact power_saving_horner_equidistribution_implies_stopping_tail_odd_c
        c N k hk p hnn hsum η hE k₁ δ hδ hflat
  · have hcert := odd_c_dirichlet_five_trap_and_sharpness_cert
    exact ⟨⟨⟨hcert.1.1.1, hcert.1.1.2.1⟩,
      ⟨hcert.1.2.1.1, hcert.1.2.1.2.1⟩,
      ⟨hcert.1.2.2.1, hcert.1.2.2.2.1⟩⟩,
      ⟨hcert.2.1.1, hcert.2.1.2.1, hcert.2.1.2.2.1⟩,
      hcert.2.2.2.2⟩

end PostTaoBridge.OddCDirichletMultiPrimeAndCrtCore

/- APAF Bioinformatics | OddCDirichletMultiPrimeAndCrtCore.lean | Approved | 2026-12-26 -/
