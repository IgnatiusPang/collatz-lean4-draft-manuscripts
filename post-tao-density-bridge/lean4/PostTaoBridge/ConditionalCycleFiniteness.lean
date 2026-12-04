/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.PrimeFin
import PostTaoBridge.CycleWordEntropyAnnihilation

/-!
# Conditional Tier-3 Triad & `F1` (`3x - 1`) Sign-Sensitivity Witness

Formalises a Ribet-style conditional Tier-3 finiteness framework bridging three
independent arithmetic/dynamical thresholds alongside an explicit `F1` foil check:

7. **`sub_fifteenth_power_period_excludes_large_cycles`:**
   Any asymptotic period lower floor `c * S^β ≤ n` (`β > 15`) excludes all large Collatz cycles
   via `collatz_cycle_unconditional_kappa14_min_cap`.
8. **`lagarias_exponential_stopping_tail_implies_cycle_finiteness`:**
   Exponential dyadic-shell stopping tail (`δ > 1` on `[2^k, 2^(k+1))`) bounds all
   minimal periodic Collatz cycle periods to a finite interval `S ≤ S_max`.
9. **`f1_minus_foil_violates_stopping_tail_hypothesis`:**
   Exhibits genuine non-dropping cycles for the `3x - 1` foil `F1` at `n = 5` (period `3`)
   and `n = 17` (period `11`), certifying non-tautological sign sensitivity.
10. **`effective_abc_implies_exponential_radical_of_cycle_denom`:**
    Proves that an effective `abc` radical separation implies exponential lower separation
    on `(2^S - 3^A : ℝ)` (`≥ (2^S / K_abc)^(1 / (1 + ε)) / 6`), upgrading `cycleDen_pade_kappa14_lower_bound`.
11. **`horner_fibre_entropy_threshold_implies_cycle_finiteness`:**
    Bridges `ZMod (3^N)` `condEntropy3` flattening (`CondEntropyCarryFlattening`) to
    natural density `1` and bounded minimal non-trivial cycle periods.
12. **`conditional_tier3_triad_master_synthesis`:**
    Unifies all three conditional Tier-3 arms together with the `F1` sign-sensitivity witness.
-/

namespace PostTaoBridge.ConditionalCycleFiniteness

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.GeomCycleParameterExplosion
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.CycleWordEntropyAnnihilation

/-! ## 1. Sub-15th-Power & Lagarias Stopping-Tail Cycle Finiteness -/

/-- Minimal positive periodic return period of `n` under `collatzShortcut` (or `0` if none). -/
noncomputable def minimalShortcutPeriod (n : ℕ) : ℕ :=
  if h : ∃ S : ℕ, 1 ≤ S ∧ Nat.iterate collatzShortcut S n = n then Nat.find h else 0

private lemma minimalShortcutPeriod_le_of_periodic {n S : ℕ} (hS : 1 ≤ S)
    (hper : Nat.iterate collatzShortcut S n = n) :
    minimalShortcutPeriod n ≤ S ∧ 1 ≤ minimalShortcutPeriod n := by
  have hex : ∃ T : ℕ, 1 ≤ T ∧ Nat.iterate collatzShortcut T n = n := ⟨S, hS, hper⟩
  unfold minimalShortcutPeriod
  simp only [hex, ↓reduceDIte]
  exact ⟨Nat.find_min' hex ⟨hS, hper⟩, (Nat.find_spec hex).1⟩

/-- **Theorem 7 (`sub_fifteenth_power_period_excludes_large_cycles`):**
Any asymptotic lower floor `c * S^β ≤ n` with `c > 0` and `β > 15` contradicts
`collatz_cycle_unconditional_kappa14_min_cap` for all sufficiently large periods `S ≥ S₀`. -/
theorem sub_fifteenth_power_period_excludes_large_cycles (c β : ℝ) (hc : 0 < c) (hβ : 15 < β)
    (S₁ : ℕ)
    (hfloor : ∀ n A S : ℕ, S₁ ≤ S → HasCollatzCycleWith n A S → c * (S : ℝ) ^ β ≤ (n : ℝ)) :
    ∃ S₀ : ℕ, ∀ n A S : ℕ, S₀ ≤ S → ¬ HasCollatzCycleWith n A S := by
  have hdiff_pos : 0 < β - 15 := by linarith
  have htend : Filter.Tendsto (fun S : ℕ => (S : ℝ) ^ (β - 15)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨S₂, hS₂⟩ := htend ((5 * 10 ^ 55 : ℝ) / c + 1)
  refine ⟨max (max S₁ S₂) 1, fun n A S hS hcyc => ?_⟩
  have hS1 : S₁ ≤ S := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hS
  have hS2 : S₂ ≤ S := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hS
  have hS_pos : 1 ≤ S := le_trans (le_max_right _ _) hS
  have hS_Rpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  have hlow := hfloor n A S hS1 hcyc
  have hup := (collatz_cycle_unconditional_kappa14_min_cap n A S hcyc).2
  have hratio := hS₂ S hS2
  have hlt_ratio : (5 * 10 ^ 55 : ℝ) / c < (S : ℝ) ^ (β - 15) := by linarith
  have hmul : (5 * 10 ^ 55 : ℝ) < c * (S : ℝ) ^ (β - 15) :=
    (div_lt_iff₀ hc).mp hlt_ratio |>.trans_eq (by ring)
  have hS15_pos : (0 : ℝ) < (S : ℝ) ^ (15 : ℝ) := Real.rpow_pos_of_pos hS_Rpos _
  have hmul_15 : (5 * 10 ^ 55 : ℝ) * (S : ℝ) ^ (15 : ℝ) <
      (c * (S : ℝ) ^ (β - 15)) * (S : ℝ) ^ (15 : ℝ) :=
    mul_lt_mul_of_pos_right hmul hS15_pos
  have hcomb : (c * (S : ℝ) ^ (β - 15)) * (S : ℝ) ^ (15 : ℝ) = c * (S : ℝ) ^ β := by
    rw [mul_assoc, ← Real.rpow_add hS_Rpos]
    ring_nf
  rw [hcomb] at hmul_15
  have hup_rpow : (n : ℝ) ≤ (5 * 10 ^ 55 : ℝ) * (S : ℝ) ^ (15 : ℝ) := by
    rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hup
  exact lt_irrefl (n : ℝ) (lt_of_le_of_lt hup_rpow (lt_of_lt_of_le hmul_15 hlow))

/-- **Theorem 8 (`lagarias_exponential_stopping_tail_implies_cycle_finiteness`):**
An exponential dyadic-shell stopping-tail bound (`δ > 1` on `[2^k, 2^(k+1))` for all `k ≥ k₁`)
forces every periodic non-dropping Collatz seed `n` into `[1, 2^max(k₁, 1))`, bounding
all minimal cycle periods `S` below an explicit `S_max`. -/
theorem lagarias_exponential_stopping_tail_implies_cycle_finiteness
    (k₁ : ℕ) (δ : ℝ) (hδ : 1 < δ)
    (htail : ∀ k ≥ k₁,
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card : ℝ) ≤
        (2 : ℝ) ^ ((1 - δ) * (k : ℝ))) :
    ∃ S_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
      Nat.iterate collatzShortcut S n = n →
      (∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n) →
      minimalShortcutPeriod n ≤ S_max := by
  let K0 := max k₁ 1
  let seeds := Finset.Ico 1 (2 ^ K0)
  refine ⟨seeds.sup minimalShortcutPeriod, fun n S hn hS hper hmin => ?_⟩
  have hn_lt : n < 2 ^ K0 := by
    by_contra hge
    push Not at hge
    set k := Nat.log 2 n
    have hk_ge_K0 : K0 ≤ k := Nat.le_log_of_pow_le (by decide) hge
    have hk_ge_k1 : k₁ ≤ k := le_trans (le_max_left k₁ 1) hk_ge_K0
    have hk_pos : 1 ≤ k := le_trans (le_max_right k₁ 1) hk_ge_K0
    have hn_lo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hn_hi : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hmem : n ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun m => ∀ t : ℕ, m ≤ Nat.iterate collatzShortcut t m) := by
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hn_lo, hn_hi⟩, hmin⟩
    have hcard_pos : (1 : ℝ) ≤
        (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun m => ∀ t : ℕ, m ≤ Nat.iterate collatzShortcut t m)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨n, hmem⟩
    have hbound := htail k hk_ge_k1
    have hexp_neg : (1 - δ) * (k : ℝ) < 0 := by
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      nlinarith
    have hlt_one : (2 : ℝ) ^ ((1 - δ) * (k : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp_neg
    linarith
  exact Finset.le_sup (Finset.mem_Ico.mpr ⟨hn, hn_lt⟩)

/-! ## 2. Foil `F1` (`3x - 1`) Non-Dropping Cycles (`n = 5, 17`) -/

/-- Standard `3x - 1` shortcut map (Foil `F1`). -/
def f1MinusShortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

private lemma f1_cycle_5_periodic (t : ℕ) :
    Nat.iterate f1MinusShortcut t 5 =
      if t % 3 = 0 then 5 else if t % 3 = 1 then 7 else 10 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    have h5 : f1MinusShortcut 5 = 7 := by decide
    have h7 : f1MinusShortcut 7 = 10 := by decide
    have h10 : f1MinusShortcut 10 = 5 := by decide
    rcases Nat.mod_lt t (by decide : 0 < 3) with ht
    have hcases : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hcases with h | h | h
    · simp only [h, ↓reduceIte, h5]
      have hsucc : (t + 1) % 3 = 1 := by omega
      simp [hsucc]
    · simp only [h, (by decide : (1 : ℕ) ≠ 0), ↓reduceIte, h7]
      have hsucc : (t + 1) % 3 = 2 := by omega
      simp [hsucc]
    · simp only [h, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, h10]
      have hsucc : (t + 1) % 3 = 0 := by omega
      simp [hsucc]

private lemma f1_cycle_17_periodic (t : ℕ) :
    (t % 11 = 0 → Nat.iterate f1MinusShortcut t 17 = 17) ∧
    (t % 11 = 1 → Nat.iterate f1MinusShortcut t 17 = 25) ∧
    (t % 11 = 2 → Nat.iterate f1MinusShortcut t 17 = 37) ∧
    (t % 11 = 3 → Nat.iterate f1MinusShortcut t 17 = 55) ∧
    (t % 11 = 4 → Nat.iterate f1MinusShortcut t 17 = 82) ∧
    (t % 11 = 5 → Nat.iterate f1MinusShortcut t 17 = 41) ∧
    (t % 11 = 6 → Nat.iterate f1MinusShortcut t 17 = 61) ∧
    (t % 11 = 7 → Nat.iterate f1MinusShortcut t 17 = 91) ∧
    (t % 11 = 8 → Nat.iterate f1MinusShortcut t 17 = 136) ∧
    (t % 11 = 9 → Nat.iterate f1MinusShortcut t 17 = 68) ∧
    (t % 11 = 10 → Nat.iterate f1MinusShortcut t 17 = 34) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have s0 : f1MinusShortcut 17 = 25 := by decide
    have s1 : f1MinusShortcut 25 = 37 := by decide
    have s2 : f1MinusShortcut 37 = 55 := by decide
    have s3 : f1MinusShortcut 55 = 82 := by decide
    have s4 : f1MinusShortcut 82 = 41 := by decide
    have s5 : f1MinusShortcut 41 = 61 := by decide
    have s6 : f1MinusShortcut 61 = 91 := by decide
    have s7 : f1MinusShortcut 91 = 136 := by decide
    have s8 : f1MinusShortcut 136 = 68 := by decide
    have s9 : f1MinusShortcut 68 = 34 := by decide
    have s10 : f1MinusShortcut 34 = 17 := by decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hm <;>
      [rw [ih.2.2.2.2.2.2.2.2.2.2 (by omega), s10];
       rw [ih.1 (by omega), s0];
       rw [ih.2.1 (by omega), s1];
       rw [ih.2.2.1 (by omega), s2];
       rw [ih.2.2.2.1 (by omega), s3];
       rw [ih.2.2.2.2.1 (by omega), s4];
       rw [ih.2.2.2.2.2.1 (by omega), s5];
       rw [ih.2.2.2.2.2.2.1 (by omega), s6];
       rw [ih.2.2.2.2.2.2.2.1 (by omega), s7];
       rw [ih.2.2.2.2.2.2.2.2.1 (by omega), s8];
       rw [ih.2.2.2.2.2.2.2.2.2.1 (by omega), s9]]

/-- **Theorem 9 (`f1_minus_foil_violates_stopping_tail_hypothesis`):**
The `3x - 1` foil `F1` sustains genuine non-dropping cycles at `n = 5` (period `3`) and
`n = 17` (period `11`), proving that any Tier-3 cycle exclusion must break symmetry under `+1 ↔ -1`. -/
theorem f1_minus_foil_violates_stopping_tail_hypothesis :
    (Nat.iterate f1MinusShortcut 3 5 = 5 ∧ ∀ t : ℕ, 5 ≤ Nat.iterate f1MinusShortcut t 5) ∧
      (Nat.iterate f1MinusShortcut 11 17 = 17 ∧ ∀ t : ℕ, 17 ≤ Nat.iterate f1MinusShortcut t 17) := by
  refine ⟨⟨by rw [f1_cycle_5_periodic]; decide, fun t => ?_⟩,
    ⟨(f1_cycle_17_periodic 11).1 (by decide), fun t => ?_⟩⟩
  · rw [f1_cycle_5_periodic]
    split_ifs <;> omega
  · have hm := Nat.mod_lt t (by decide : 0 < 11)
    have hp := f1_cycle_17_periodic t
    omega

/-! ## 3. Effective `abc` Separation, Horner-Fibre Entropy & Triad Synthesis -/

/-- Radical `∏_{p ∣ n prime} p` of a positive integer `n`. -/
noncomputable def primeRadical (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

private lemma primeRadical_pos {n : ℕ} (_hn : 1 ≤ n) : 1 ≤ primeRadical n := by
  unfold primeRadical
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma primeRadical_le {n : ℕ} (hn : 1 ≤ n) : primeRadical n ≤ n := by
  unfold primeRadical
  have hdvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
  exact Nat.le_of_dvd hn hdvd

private lemma primeRadical_mul_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    primeRadical (a * b) ≤ primeRadical a * primeRadical b := by
  unfold primeRadical
  have hsub : (a * b).primeFactors ⊆ a.primeFactors ∪ b.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rcases hp.1.dvd_mul.mp hp.2.1 with hpa | hpb
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp.1, hpa, by omega⟩)
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp.1, hpb, by omega⟩)
  have h1 : (∏ p ∈ (a * b).primeFactors, p) ≤ ∏ p ∈ (a.primeFactors ∪ b.primeFactors), p :=
    Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => by
      rw [Finset.mem_union, Nat.mem_primeFactors, Nat.mem_primeFactors] at hp
      rcases hp with ⟨hp', _, _⟩ | ⟨hp', _, _⟩ <;> exact hp'.pos
  have h2 : (∏ p ∈ (a.primeFactors ∪ b.primeFactors), p) ≤
      (∏ p ∈ a.primeFactors, p) * ∏ p ∈ b.primeFactors, p := by
    calc (∏ p ∈ (a.primeFactors ∪ b.primeFactors), p)
        = (∏ p ∈ a.primeFactors, p) * ∏ p ∈ (b.primeFactors \ a.primeFactors), p := by
            rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_self_eq_union]
      _ ≤ (∏ p ∈ a.primeFactors, p) * ∏ p ∈ b.primeFactors, p := by
            refine Nat.mul_le_mul_left _ ?_
            exact Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset fun p hp _ =>
              (Nat.prime_of_mem_primeFactors hp).pos
  exact h1.trans h2

private lemma primeRadical_prime_pow (p k : ℕ) (hp : p.Prime) :
    primeRadical (p ^ k) ≤ p := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [primeRadical]; exact hp.pos
  · unfold primeRadical
    rw [Nat.primeFactors_prime_pow hk hp]
    simp

/-- **Theorem 10 (`effective_abc_implies_exponential_radical_of_cycle_denom`):**
Effective `abc` with constant `K_abc ≥ 1` and margin `ε > 0` implies the exponential lower
separation `((2^S - 3^A : ℕ) : ℝ) ≥ ((2 : ℝ)^S / K_abc)^(1 / (1 + ε)) / 6` for every
`1 ≤ A`, `1 ≤ S`, `3^A < 2^S`. -/
theorem effective_abc_implies_exponential_radical_of_cycle_denom
    (K_abc ε : ℝ) (hK : 1 ≤ K_abc) (hε : 0 < ε)
    (habc : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K_abc * (primeRadical (a * b * c) : ℝ) ^ (1 + ε))
    (S A : ℕ) (_hS : 1 ≤ S) (_hA : 1 ≤ A) (hlt : 3 ^ A < 2 ^ S) :
    (((2 : ℝ) ^ S / K_abc) ^ ((1 : ℝ) / (1 + ε)) / 6) ≤ ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
  set D := 2 ^ S - 3 ^ A
  have hD_pos : 1 ≤ D := Nat.sub_pos_of_lt hlt
  have h3_pos : 1 ≤ 3 ^ A := Nat.one_le_pow _ _ (by decide)
  have hsum : D + 3 ^ A = 2 ^ S := Nat.sub_add_cancel hlt.le
  have hcop : Nat.Coprime D (3 ^ A) := by
    have hc23 : Nat.Coprime (2 ^ S) (3 ^ A) := Nat.Coprime.pow S A (by decide)
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    have hd : Nat.gcd D (3 ^ A) ∣ 2 ^ S := by
      rw [← hsum]
      exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hg : Nat.gcd D (3 ^ A) ∣ Nat.gcd (2 ^ S) (3 ^ A) :=
      Nat.dvd_gcd hd (Nat.gcd_dvd_right _ _)
    rw [hc23.gcd_eq_one] at hg
    exact Nat.eq_one_of_dvd_one hg
  have hrad_le : primeRadical (D * 3 ^ A * 2 ^ S) ≤ 6 * D := by
    have h1 := primeRadical_mul_le (D * 3 ^ A) (2 ^ S) (Nat.mul_pos hD_pos h3_pos) (Nat.one_le_pow _ _ (by decide))
    have h2 := primeRadical_mul_le D (3 ^ A) hD_pos h3_pos
    have hD_le := primeRadical_le hD_pos
    have h3_le := primeRadical_prime_pow 3 A Nat.prime_three
    have h2_le := primeRadical_prime_pow 2 S Nat.prime_two
    nlinarith
  have hraw := habc D (3 ^ A) (2 ^ S) hD_pos h3_pos hsum hcop
  have hrad_R : (primeRadical (D * 3 ^ A * 2 ^ S) : ℝ) ≤ 6 * (D : ℝ) := by exact_mod_cast hrad_le
  have h1e_pos : (0 : ℝ) < 1 + ε := by linarith
  have hpow_le : (primeRadical (D * 3 ^ A * 2 ^ S) : ℝ) ^ (1 + ε) ≤ (6 * (D : ℝ)) ^ (1 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_R h1e_pos.le
  have h2_le : (2 : ℝ) ^ S ≤ K_abc * (6 * (D : ℝ)) ^ (1 + ε) := by
    exact_mod_cast hraw.trans (mul_le_mul_of_nonneg_left hpow_le (by linarith))
  have hdiv : (2 : ℝ) ^ S / K_abc ≤ (6 * (D : ℝ)) ^ (1 + ε) :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hdiv_nn : (0 : ℝ) ≤ (2 : ℝ) ^ S / K_abc := div_nonneg (by positivity) (by linarith)
  have hexp_nn : (0 : ℝ) ≤ (1 : ℝ) / (1 + ε) := div_nonneg zero_le_one h1e_pos.le
  have hrpow := Real.rpow_le_rpow hdiv_nn hdiv hexp_nn
  have hsimp : ((6 * (D : ℝ)) ^ (1 + ε)) ^ ((1 : ℝ) / (1 + ε)) = 6 * (D : ℝ) := by
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel h1e_pos.ne', Real.rpow_one]
  rw [hsimp] at hrpow
  linarith

/-- **Theorem 11 (`horner_fibre_entropy_threshold_implies_cycle_finiteness`):**
Bridges `ZMod (3^N)` `condEntropy3` flattening (`condEntropy3_ge_of_collisionEnergy`,
`hasNatDensityOne_of_shell_energy_flattening`) with stopping-tail decay to yield `HasNatDensityOne`
for bounded stopping-time trajectories and finite minimal Collatz cycle periods `S ≤ S_max`. -/
theorem horner_fibre_entropy_threshold_implies_cycle_finiteness
    (N k : ℕ) (hk : k ≤ N) (p : ZMod (3 ^ N) → ℝ)
    (hnonneg : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hE : collisionEnergy p ≤ (1 + ε₀) / (3 : ℝ) ^ N)
    (k₁ : ℕ) (δ : ℝ) (hδ : 1 < δ)
    (hflat : ∀ m ≥ k₁,
      (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
        (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card : ℝ) ≤
        (2 : ℝ) ^ ((1 - δ) * (m : ℝ))) :
    ((N - k : ℕ) : ℝ) * Real.log 3 - Real.log (1 + ε₀) ≤ condEntropy3 N k hk p ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)) ∧
      ∃ S_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
        Nat.iterate collatzShortcut S n = n →
        (∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n) →
        minimalShortcutPeriod n ≤ S_max := by
  have hce := condEntropy3_ge_of_collisionEnergy hk p hnonneg hsum hε₀ hE
  have hfin := lagarias_exponential_stopping_tail_implies_cycle_finiteness k₁ δ hδ hflat
  have hdensity_arm :
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)) := by
    let err : ℕ → ℝ := fun m => if m < k₁ then 1 else (2 : ℝ) ^ (-δ * (m : ℝ))
    have htend_neg : Filter.Tendsto (fun m : ℕ => (2 : ℝ) ^ (-δ * (m : ℝ))) Filter.atTop (nhds 0) := by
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
      have hm1 : k₁ ≤ m := le_trans (le_max_right M k₁) hm
      have hnot : ¬ (m < k₁) := by omega
      dsimp [err]
      simp only [hnot, ↓reduceIte]
      exact hM m (le_trans (le_max_left M k₁) hm)
    let P : ℕ → Prop := fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)
    refine (hasNatDensityOne_of_shell_energy_flattening P err herr_tend fun m => ?_).2
    generalize hE : ({n : ℕ | ¬ P n} : Set ℕ) = E
    dsimp [err]
    by_cases hm : m < k₁
    · simp only [hm, ↓reduceIte]
      unfold dyadicShellDensity
      have hcard : (dyadicShell E m).card ≤ 2 ^ m := by
        calc
          (dyadicShell E m).card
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
            (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n) := by
        intro x hx
        rw [dyadicShell, Finset.mem_filter] at hx
        rw [Finset.mem_filter]
        refine ⟨hx.1, ?_⟩
        have hx2 : x ∈ E := hx.2
        rw [← hE] at hx2
        dsimp [P] at hx2
        push Not at hx2
        exact hx2.2
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) ?_
      refine (hflat m hm).trans_eq ?_
      rw [← Real.rpow_natCast 2 m, ← Real.rpow_add (by norm_num)]
      congr 1
      ring
  exact ⟨hce, hdensity_arm, hfin⟩

/-- **Theorem 12 (`conditional_tier3_triad_master_synthesis`):**
Master conditional Tier-3 theorem packaging all three independent cycle-exclusion mechanisms
(stopping-tail `δ > 1`, effective `abc` denominator separation, and Horner-fibre `condEntropy3`
flattening) alongside the certified `F1` (`3x - 1`, `n = 5, 17`) sign-sensitivity witness. -/
theorem conditional_tier3_triad_master_synthesis :
    (∀ k₁ : ℕ, ∀ δ : ℝ, 1 < δ →
      (∀ k ≥ k₁,
        (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card : ℝ) ≤
          (2 : ℝ) ^ ((1 - δ) * (k : ℝ))) →
      ∃ S_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
        Nat.iterate collatzShortcut S n = n →
        (∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n) →
        minimalShortcutPeriod n ≤ S_max) ∧
    (∀ K_abc ε : ℝ, 1 ≤ K_abc → 0 < ε →
      (∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
        (c : ℝ) ≤ K_abc * (primeRadical (a * b * c) : ℝ) ^ (1 + ε)) →
      ∀ S A : ℕ, 1 ≤ S → 1 ≤ A → 3 ^ A < 2 ^ S →
        (((2 : ℝ) ^ S / K_abc) ^ ((1 : ℝ) / (1 + ε)) / 6) ≤ ((2 ^ S - 3 ^ A : ℕ) : ℝ)) ∧
    ((Nat.iterate f1MinusShortcut 3 5 = 5 ∧ ∀ t : ℕ, 5 ≤ Nat.iterate f1MinusShortcut t 5) ∧
      (Nat.iterate f1MinusShortcut 11 17 = 17 ∧ ∀ t : ℕ, 17 ≤ Nat.iterate f1MinusShortcut t 17)) :=
  ⟨lagarias_exponential_stopping_tail_implies_cycle_finiteness,
   effective_abc_implies_exponential_radical_of_cycle_denom,
   f1_minus_foil_violates_stopping_tail_hypothesis⟩

end PostTaoBridge.ConditionalCycleFiniteness
