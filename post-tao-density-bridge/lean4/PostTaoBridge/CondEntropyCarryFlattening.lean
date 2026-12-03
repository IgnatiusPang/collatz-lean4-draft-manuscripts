/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PostTaoBridge.DyadicShellNaturalDensity

/-!
# Track `R2.3`: `condEntropy3` Energy Flattening, `HasNatDensityOne` & Base-2/3 Carry Asymmetry

Targets Wall 2 (`HasLogDensityOne → HasNatDensityOne`) via Rényi collision-energy flattening
and universal (`∀ n`) base-2/3 carry asymmetry (`I2-a`, `I2-b`):

1. **Rényi `H₂ ≤ H₁` & `condEntropy3` Flattening (`neg_log_collisionEnergy_le_finEntropy`,
   `condEntropy3_ge_of_collisionEnergy`):**
   For every probability distribution `p : ZMod (3^N) → ℝ` with collision energy
   `collisionEnergy p ≤ (1 + ε) / 3^N`, Shannon entropy satisfies `finEntropy p ≥ N * log 3 - log (1 + ε)`,
   forcing the `ZMod (3^k)` conditional entropy to obey
   `condEntropy3 N k hk p ≥ (N - k) * Real.log 3 - Real.log (1 + ε)`.
2. **Dyadic-Shell Natural Density Upgrade (`HasNatDensityOne`,
   `hasNatDensityOne_of_shell_energy_flattening`):**
   Every predicate whose dyadic-shell exceptions track flattened energy excess `ε k → 0`
   achieves `HasDyadicShellDecay` and full natural density `1` (`HasNatDensityOne P`), clearing
   Korec's exponent via `log_three_div_log_four_lt_four_fifths` (`log 3 / log 4 < 4 / 5`).
3. **Universal Base-2/3 Carry Asymmetry (`popcount2_succ_add_padicValNat`, `popcount2_add_le`,
   `carry_asymmetry_three_mul_add_vs_sub`, `odd_run_two_pow_sub_one_v2_eq_one`):**
   Proves `∀ n, popcount2 (n + 1) + padicValNat 2 (n + 1) = popcount2 n + 1`, subadditivity
   `popcount2 (a + b) ≤ popcount2 a + popcount2 b` (`0 ≤ carries2 a b`), parity complementarity
   `min (v₂(3n + 1)) (v₂(3n - 1)) = 1` for odd `n`, and exact odd-run exit `v₂(3*(2^r - 1) + 1) = 1`
   for all `r ≥ 2`.
-/

namespace PostTaoBridge.CondEntropyCarryFlattening

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity

/-! ## 1. Finite Shannon Entropy, `marginal3`, `condEntropy3`, & Collision Energy -/

/-- Shannon entropy `-∑ x, p x * log (p x)` over a finite type. -/
noncomputable def finEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  -∑ x : α, if p x = 0 then 0 else p x * Real.log (p x)

/-- Rényi collision energy `∑ x, (p x)^2`. -/
noncomputable def collisionEnergy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ x : α, (p x) ^ 2

/-- Marginal distribution of `p : ZMod (3^N) → ℝ` pushed forward to `ZMod (3^k)` (`k ≤ N`). -/
noncomputable def marginal3 (N k : ℕ) (hk : k ≤ N) (p : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ k)) : ℝ :=
  ∑ x : ZMod (3 ^ N), if ZMod.castHom (Nat.pow_dvd_pow 3 hk) (ZMod (3 ^ k)) x = y then p x else 0

/-- Conditional entropy `H(X_{<N} | X_{<k}) = finEntropy p - finEntropy (marginal3 N k hk p)`. -/
noncomputable def condEntropy3 (N k : ℕ) (hk : k ≤ N) (p : ZMod (3 ^ N) → ℝ) : ℝ :=
  finEntropy p - finEntropy (marginal3 N k hk p)

/-- Marginal pushforward preserves non-negativity and total mass `1`. -/
theorem marginal3_prob (N k : ℕ) (hk : k ≤ N) (p : ZMod (3 ^ N) → ℝ)
    (hnonneg : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    (∀ y, 0 ≤ marginal3 N k hk p y) ∧ (∑ y, marginal3 N k hk p y = 1) := by
  refine ⟨fun y => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hnonneg x; exact le_rfl], ?_⟩
  unfold marginal3
  rw [Finset.sum_comm]
  calc ∑ x : ZMod (3 ^ N), ∑ y : ZMod (3 ^ k),
        (if ZMod.castHom (Nat.pow_dvd_pow 3 hk) (ZMod (3 ^ k)) x = y then p x else 0)
      = ∑ x : ZMod (3 ^ N), p x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [eq_comm]
    _ = 1 := hsum

/-- Non-negativity of Shannon entropy for probability distributions. -/
theorem finEntropy_nonneg {α : Type*} [Fintype α] (p : α → ℝ)
    (hnonneg : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    0 ≤ finEntropy p := by
  unfold finEntropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun x _ => ?_
  split_ifs with h0
  · exact le_rfl
  · have hx_pos : 0 < p x := lt_of_le_of_ne (hnonneg x) (Ne.symm h0)
    have hx_le : p x ≤ 1 := by
      have := Finset.single_le_sum (fun y _ => hnonneg y) (Finset.mem_univ x)
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hx_pos.le (Real.log_nonpos hx_pos.le hx_le)

/-- Uniform upper bound `finEntropy p ≤ Real.log (Fintype.card α)`. -/
theorem finEntropy_le_log_card {α : Type*} [Fintype α] [Nonempty α] (p : α → ℝ)
    (hnonneg : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    finEntropy p ≤ Real.log (Fintype.card α : ℝ) := by
  set n : ℝ := (Fintype.card α : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hpoint : ∀ x : α,
      (if p x = 0 then (0 : ℝ) else p x * (Real.log (1 / n) - Real.log (p x))) ≤ 1 / n - p x := by
    intro x
    split_ifs with h0
    · rw [h0, sub_zero]; positivity
    · have hx_pos : 0 < p x := lt_of_le_of_ne (hnonneg x) (Ne.symm h0)
      have hlog : Real.log ((1 / n) / p x) ≤ (1 / n) / p x - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) hx_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
      calc p x * (Real.log (1 / n) - Real.log (p x))
          ≤ p x * ((1 / n) / p x - 1) := hmul
        _ = 1 / n - p x := by field_simp [hx_pos.ne']
  have hsum_ineq : ∑ x : α, (if p x = 0 then (0 : ℝ) else p x * (Real.log (1 / n) - Real.log (p x))) ≤
      ∑ x : α, (1 / n - p x) := Finset.sum_le_sum fun x _ => hpoint x
  have hrhs : ∑ x : α, (1 / n - p x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hsum, mul_one_div_cancel hn_pos.ne', sub_self]
  have hlhs : ∑ x : α, (if p x = 0 then (0 : ℝ) else p x * (Real.log (1 / n) - Real.log (p x))) =
      Real.log (1 / n) + finEntropy p := by
    unfold finEntropy
    have hsplit : ∀ x : α,
        (if p x = 0 then (0 : ℝ) else p x * (Real.log (1 / n) - Real.log (p x))) =
          p x * Real.log (1 / n) - (if p x = 0 then 0 else p x * Real.log (p x)) := by
      intro x
      split_ifs with h0
      · simp [h0]
      · ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    ring
  rw [hlhs, hrhs] at hsum_ineq
  rw [one_div, Real.log_inv] at hsum_ineq
  linarith

/-- **Elementary Rényi `H₂ ≤ H₁` Lower Bound (`neg_log_collisionEnergy_le_finEntropy`):**
For any probability distribution `p`, `-Real.log (collisionEnergy p) ≤ finEntropy p`. -/
theorem neg_log_collisionEnergy_le_finEntropy {α : Type*} [Fintype α] (p : α → ℝ)
    (hnonneg : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    -Real.log (collisionEnergy p) ≤ finEntropy p := by
  set E : ℝ := collisionEnergy p
  have hE_nonneg : 0 ≤ E := Finset.sum_nonneg fun x _ => sq_nonneg (p x)
  have hE_pos : 0 < E := by
    by_contra hle
    have hE0 : E = 0 := le_antisymm (le_of_not_gt hle) hE_nonneg
    have hall0 : ∀ x : α, p x = 0 := by
      intro x
      have hxsq : (p x) ^ 2 ≤ E :=
        Finset.single_le_sum (fun y _ => sq_nonneg (p y)) (Finset.mem_univ x)
      rw [hE0] at hxsq
      have : (p x) ^ 2 = 0 := le_antisymm hxsq (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    have hz : ∑ x : α, p x = 0 := Finset.sum_eq_zero fun x _ => hall0 x
    linarith
  have hpoint : ∀ x : α,
      (if p x = 0 then (0 : ℝ) else p x * Real.log (p x / E)) ≤ (p x) ^ 2 / E - p x := by
    intro x
    split_ifs with h0
    · rw [h0]; norm_num
    · have hx_pos : 0 < p x := lt_of_le_of_ne (hnonneg x) (Ne.symm h0)
      have hlog := Real.log_le_sub_one_of_pos (show 0 < p x / E by positivity)
      have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
      calc p x * Real.log (p x / E)
          ≤ p x * (p x / E - 1) := hmul
        _ = (p x) ^ 2 / E - p x := by ring
  have hsum_ineq : ∑ x : α, (if p x = 0 then (0 : ℝ) else p x * Real.log (p x / E)) ≤
      ∑ x : α, ((p x) ^ 2 / E - p x) := Finset.sum_le_sum fun x _ => hpoint x
  have hrhs : ∑ x : α, ((p x) ^ 2 / E - p x) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum]
    change E / E - 1 = 0
    rw [div_self hE_pos.ne', sub_self]
  have hlhs : ∑ x : α, (if p x = 0 then (0 : ℝ) else p x * Real.log (p x / E)) =
      -finEntropy p - Real.log E := by
    unfold finEntropy
    have hsplit : ∀ x : α,
        (if p x = 0 then (0 : ℝ) else p x * Real.log (p x / E)) =
          (if p x = 0 then 0 else p x * Real.log (p x)) - p x * Real.log E := by
      intro x
      split_ifs with h0
      · simp [h0]
      · have hx_pos : 0 < p x := lt_of_le_of_ne (hnonneg x) (Ne.symm h0)
        rw [Real.log_div hx_pos.ne' hE_pos.ne']
        ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    ring
  rw [hlhs, hrhs] at hsum_ineq
  linarith

/-- **`condEntropy3` Energy-Flattening Lower Bound (`condEntropy3_ge_of_collisionEnergy`):**
If `collisionEnergy p ≤ (1 + ε) / 3^N`, then `condEntropy3` cannot spike downward:
`((N - k : ℕ) : ℝ) * Real.log 3 - Real.log (1 + ε) ≤ condEntropy3 N k hk p`. -/
theorem condEntropy3_ge_of_collisionEnergy {N k : ℕ} (hk : k ≤ N)
    (p : ZMod (3 ^ N) → ℝ) (hnonneg : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hE : collisionEnergy p ≤ (1 + ε) / (3 : ℝ) ^ N) :
    ((N - k : ℕ) : ℝ) * Real.log 3 - Real.log (1 + ε) ≤ condEntropy3 N k hk p := by
  have hE_pos : 0 < collisionEnergy p := by
    by_contra hle
    have h0 : collisionEnergy p = 0 :=
      le_antisymm (le_of_not_gt hle) (Finset.sum_nonneg fun x _ => sq_nonneg _)
    have hall0 : ∀ x, p x = 0 := fun x => sq_eq_zero_iff.mp (le_antisymm
      (h0 ▸ Finset.single_le_sum (fun y _ => sq_nonneg (p y)) (Finset.mem_univ x))
      (sq_nonneg _))
    linarith [show ∑ x, p x = 0 from Finset.sum_eq_zero fun x _ => hall0 x]
  have hlow := neg_log_collisionEnergy_le_finEntropy p hnonneg hsum
  have hlog_E : Real.log (collisionEnergy p) ≤ Real.log (1 + ε) - (N : ℝ) * Real.log 3 := by
    have h1 := Real.log_le_log hE_pos hE
    rw [Real.log_div (by linarith) (by positivity), Real.log_pow] at h1
    exact h1
  have hmp := marginal3_prob N k hk p hnonneg hsum
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have : Nonempty (ZMod (3 ^ k)) := inferInstance
  have hm_up := finEntropy_le_log_card (marginal3 N k hk p) hmp.1 hmp.2
  rw [ZMod.card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hm_up
  unfold condEntropy3
  have hNk : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub hk]
  rw [hNk]
  linarith

/-! ## 2. Dyadic-Shell Energy Flattening Bridge to `HasNatDensityOne` & Korec Benchmark -/

/-- Full natural density `1` for predicate `P : ℕ → Prop`. -/
noncomputable def HasNatDensityOne (P : ℕ → Prop) : Prop :=
  HasNaturalDensityZero {n : ℕ | ¬ P n}

/-- **Universal Shell-Decay to `HasNatDensityOne` Theorem:**
If dyadic-shell exception density is dominated by flattening excess `ε k → 0`, then `P` holds
with full natural density `1` (`HasNatDensityOne P`), eliminating sparse logarithmic-density spikes. -/
theorem hasNatDensityOne_of_shell_energy_flattening (P : ℕ → Prop) (ε : ℕ → ℝ)
    (hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hshell : ∀ k : ℕ, dyadicShellDensity {n : ℕ | ¬ P n} k ≤ ε k) :
    HasDyadicShellDecay {n : ℕ | ¬ P n} ∧ HasNatDensityOne P := by
  have hdecay : HasDyadicShellDecay {n : ℕ | ¬ P n} := by
    unfold HasDyadicShellDecay
    refine squeeze_zero (fun k => div_nonneg (Nat.cast_nonneg _) (by positivity)) hshell hε_tendsto
  exact ⟨hdecay, dyadic_shell_decay_implies_natural_density_zero _ hdecay⟩

/-- Unconditional Korec exponent comparison: `log 3 / log 4 < 4 / 5` (`0.7925 < 0.80`). -/
theorem log_three_div_log_four_lt_four_fifths : Real.log 3 / Real.log 4 < 4 / 5 := by
  have hpow : (3 : ℝ) ^ 5 < (4 : ℝ) ^ 4 := by norm_num
  have hlog : Real.log ((3 : ℝ) ^ 5) < Real.log ((4 : ℝ) ^ 4) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ hlog4_pos (by norm_num)]
  push_cast at hlog
  linarith

/-! ## 3. Universal Base-2/3 Carry Asymmetry (`I2-a`, `I2-b`) -/

/-- Binary digit sum (Hamming weight `s₂(n)`) defined structurally via binary halving. -/
def popcount2 (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n % 2 + popcount2 (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

@[simp] lemma popcount2_zero : popcount2 0 = 0 := by rw [popcount2]; simp

lemma popcount2_two_mul (k : ℕ) : popcount2 (2 * k) = popcount2 k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [popcount2]; simp [hk]

lemma popcount2_two_mul_add_one (k : ℕ) : popcount2 (2 * k + 1) = popcount2 k + 1 := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [popcount2]
  simp only [show 2 * k + 1 ≠ 0 by omega, ↓reduceDIte, hmod, hdiv]
  ring

private lemma padicValNat_two_odd (k : ℕ) : padicValNat 2 (2 * k + 1) = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd (by omega)

private lemma padicValNat_two_mul {k : ℕ} (hk : k ≠ 0) :
    padicValNat 2 (2 * k) = padicValNat 2 k + 1 := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  have h2ne0 : (2 : ℕ) ≠ 0 := by decide
  have h2ne1 : (2 : ℕ) ≠ 1 := by decide
  have hmul_ne : 2 * k ≠ 0 := Nat.mul_ne_zero h2ne0 hk
  refine le_antisymm ?_ ?_
  · have hle : multiplicity 2 (2 * k) ≤ multiplicity 2 k + 1 := by
      by_contra hgt
      have hge : multiplicity 2 k + 2 ≤ multiplicity 2 (2 * k) := by omega
      have hd : 2 ^ (multiplicity 2 k + 2) ∣ 2 * k :=
        (Nat.pow_dvd_iff_le_multiplicity h2ne1 hmul_ne).mpr hge
      rw [show multiplicity 2 k + 2 = 1 + (multiplicity 2 k + 1) by ring, pow_add, pow_one] at hd
      have hd' : 2 ^ (multiplicity 2 k + 1) ∣ k := (Nat.mul_dvd_mul_iff_left (by decide)).mp hd
      have hm := (Nat.pow_dvd_iff_le_multiplicity h2ne1 hk).mp hd'
      omega
    exact hle
  · have hd : 2 ^ (multiplicity 2 k + 1) ∣ 2 * k := by
      rw [add_comm, pow_add, pow_one]
      exact Nat.mul_dvd_mul_left 2 ((Nat.pow_dvd_iff_le_multiplicity h2ne1 hk).mpr le_rfl)
    exact (Nat.pow_dvd_iff_le_multiplicity h2ne1 hmul_ne).mp hd

/-- **Universal Carry-Valuation Identity (`popcount2_succ_add_padicValNat`):**
For every `n : ℕ`, `popcount2 (n + 1) + padicValNat 2 (n + 1) = popcount2 n + 1`. -/
theorem popcount2_succ_add_padicValNat (n : ℕ) :
    popcount2 (n + 1) + padicValNat 2 (n + 1) = popcount2 n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [popcount2_two_mul, popcount2_two_mul_add_one, padicValNat_two_odd, add_zero]
    · rcases eq_or_ne k 0 with rfl | hk
      · have h0 : popcount2 (2 * 0 + 1 + 1) = popcount2 1 := by
          rw [show 2 * 0 + 1 + 1 = 2 * 1 by decide, popcount2_two_mul]
        have h1 : padicValNat 2 (2 * 0 + 1 + 1) = 1 := by
          rw [show 2 * 0 + 1 + 1 = 2 * 1 by decide, padicValNat_two_mul (by decide),
            show (1 : ℕ) = 2 * 0 + 1 by decide, padicValNat_two_odd]
        have h2 : popcount2 (2 * 0 + 1) = 1 := by
          rw [popcount2_two_mul_add_one, popcount2_zero]
        have h3 : popcount2 1 = 1 := by
          rw [show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]
        omega
      · have hlt : k < 2 * k + 1 := by omega
        have ihk := ih k hlt
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, popcount2_two_mul,
          padicValNat_two_mul (by omega), popcount2_two_mul_add_one]
        omega

/-- Subadditivity of binary weight: `∀ a b : ℕ, popcount2 (a + b) ≤ popcount2 a + popcount2 b`. -/
theorem popcount2_add_le (a b : ℕ) : popcount2 (a + b) ≤ popcount2 a + popcount2 b := by
  suffices h : ∀ s a b : ℕ, a + b ≤ s → popcount2 (a + b) ≤ popcount2 a + popcount2 b from
    h (a + b) a b le_rfl
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb]
  | succ s ih =>
    intro a b hab
    rcases Nat.even_or_odd' a with ⟨a', rfl | rfl⟩ <;> rcases Nat.even_or_odd' b with ⟨b', rfl | rfl⟩
    · rw [show 2 * a' + 2 * b' = 2 * (a' + b') by ring,
        popcount2_two_mul, popcount2_two_mul, popcount2_two_mul]
      exact ih a' b' (by omega)
    · rw [show 2 * a' + (2 * b' + 1) = 2 * (a' + b') + 1 by ring,
        popcount2_two_mul, popcount2_two_mul_add_one, popcount2_two_mul_add_one]
      have := ih a' b' (by omega)
      omega
    · rw [show (2 * a' + 1) + 2 * b' = 2 * (a' + b') + 1 by ring,
        popcount2_two_mul_add_one, popcount2_two_mul, popcount2_two_mul_add_one]
      have := ih a' b' (by omega)
      omega
    · rw [show (2 * a' + 1) + (2 * b' + 1) = 2 * (a' + b' + 1) by ring,
        popcount2_two_mul, popcount2_two_mul_add_one, popcount2_two_mul_add_one]
      have hsucc : popcount2 (a' + b' + 1) ≤ popcount2 (a' + b') + 1 := by
        have hv := popcount2_succ_add_padicValNat (a' + b')
        omega
      have := ih a' b' (by omega)
      omega

/-- Exact binary carry count `carries2 a b = s₂(a) + s₂(b) - s₂(a + b)` (`≥ 0` by `popcount2_add_le`). -/
def carries2 (a b : ℕ) : ℕ :=
  popcount2 a + popcount2 b - popcount2 (a + b)

/-- **`I2-a` Exact `3n + 1` Carry-Deficit Identity:**
`carries2 (2 * n) (n + 1) + popcount2 (3 * n + 1) = popcount2 n + popcount2 (n + 1)`. -/
theorem carries2_three_mul_add_one_eq (n : ℕ) :
    carries2 (2 * n) (n + 1) + popcount2 (3 * n + 1) = popcount2 n + popcount2 (n + 1) := by
  unfold carries2
  have h2n : popcount2 (2 * n) = popcount2 n := popcount2_two_mul n
  have hadd_eq : 2 * n + (n + 1) = 3 * n + 1 := by ring
  rw [hadd_eq, h2n]
  have hle := popcount2_add_le (2 * n) (n + 1)
  rw [hadd_eq, h2n] at hle
  omega

/-- **`I2-b` Parity-Carry Complementarity (`3n + 1` vs `3n - 1`):**
For every odd integer `n ≥ 1`, `min (padicValNat 2 (3 * n + 1)) (padicValNat 2 (3 * n - 1)) = 1`,
showing `2`-adic upward carries in `3x + 1` and downward borrows in `3x - 1` are strictly complementary. -/
theorem carry_asymmetry_three_mul_add_vs_sub (n : ℕ) (hodd : n % 2 = 1) :
    min (padicValNat 2 (3 * n + 1)) (padicValNat 2 (3 * n - 1)) = 1 := by
  have h2ne1 : (2 : ℕ) ≠ 1 := by decide
  have hpos1 : 3 * n + 1 ≠ 0 := by omega
  have hpos2 : 3 * n - 1 ≠ 0 := by omega
  have hdvd1 : 2 ^ 1 ∣ 3 * n + 1 := by omega
  have hdvd2 : 2 ^ 1 ∣ 3 * n - 1 := by omega
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  have hv1 : 1 ≤ multiplicity 2 (3 * n + 1) :=
    (Nat.pow_dvd_iff_le_multiplicity h2ne1 hpos1).mp hdvd1
  have hv2 : 1 ≤ multiplicity 2 (3 * n - 1) :=
    (Nat.pow_dvd_iff_le_multiplicity h2ne1 hpos2).mp hdvd2
  have hnot_both : ¬ (4 ∣ 3 * n + 1 ∧ 4 ∣ 3 * n - 1) := by
    rintro ⟨h41, h42⟩
    have hdiff : 4 ∣ (3 * n + 1) - (3 * n - 1) := Nat.dvd_sub h41 h42
    have h2 : (3 * n + 1) - (3 * n - 1) = 2 := by omega
    rw [h2] at hdiff
    exact absurd hdiff (by decide)
  by_cases h41 : 4 ∣ 3 * n + 1
  · have hn42 : ¬ (4 ∣ 3 * n - 1) := fun h => hnot_both ⟨h41, h⟩
    have hle1 : multiplicity 2 (3 * n - 1) ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ multiplicity 2 (3 * n - 1) := by omega
      exact hn42 (by simpa using (Nat.pow_dvd_iff_le_multiplicity h2ne1 hpos2).mpr hge2)
    omega
  · have hle1 : multiplicity 2 (3 * n + 1) ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ multiplicity 2 (3 * n + 1) := by omega
      exact h41 (by simpa using (Nat.pow_dvd_iff_le_multiplicity h2ne1 hpos1).mpr hge2)
    omega

/-- Exact odd-run exit valuation: for all `r ≥ 2`, `padicValNat 2 (3 * (2^r - 1) + 1) = 1`. -/
theorem odd_run_two_pow_sub_one_v2_eq_one (r : ℕ) (hr : 2 ≤ r) :
    padicValNat 2 (3 * (2 ^ r - 1) + 1) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
  have h2m1 : 2 ≤ 2 ^ (m + 1) := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ']
    omega
  have heq : 3 * (2 ^ (m + 2) - 1) + 1 = 2 * (3 * 2 ^ (m + 1) - 1) := by
    rw [hpow]
    omega
  have hodd : 3 * 2 ^ (m + 1) - 1 ≠ 0 := by omega
  have hodd_mod : (3 * 2 ^ (m + 1) - 1) % 2 = 1 := by
    rw [pow_succ']
    omega
  rw [heq, padicValNat_two_mul hodd, Nat.padicValNat_def,
    multiplicity_eq_zero_of_not_dvd (by omega), zero_add]

end PostTaoBridge.CondEntropyCarryFlattening
