/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase

/-!
# Translation-Variance Poisson-Floor Barrier (`#612` Base 2, `Side B`)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) the universal integer-count translation-variance lower bound:

1. **Theorem 2A (`avg_winCount_eq_mean`):** For any `L ≥ 1`, `W ≤ 2^L`, and finite set
   `S : Finset (ZMod (2^L))`, the average window count over all translates `a : ZMod (2^L)`
   equals `μ = W * |S| / 2^L`.
2. **Theorem 2B (`translation_variance_ge_poisson_floor`):**
   `μ * (1 - μ) ≤ winVar L W S`, with equality if and only if `∀ a, winCount L W S a ≤ 1`.
   Applied directly to `S = ballotZSet L` (`C_L` preimages), this explains rigorously why
   translation-averaged `L^2`, Mellin CS, and hyperuniformity norms cannot push below the
   Poisson floor in the extinction regime `μ < 1` (`L > 20 B`).
-/

namespace CollatzAnalytic.TranslationVarianceExtinctionBarrierBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase

/-- Number of points `z ∈ S` falling inside the cyclic interval `[a, a + W) ⊆ ZMod (2^L)`. -/
def winCount (L W : ℕ) (S : Finset (ZMod (2 ^ L))) (a : ZMod (2 ^ L)) : ℕ :=
  (S.filter (fun z => (z - a).val < W)).card

/-- Mean window count `μ = W * |S| / 2^L`. -/
def winMean (L W : ℕ) (S : Finset (ZMod (2 ^ L))) : ℝ :=
  (W : ℝ) * (S.card : ℝ) / (2 : ℝ) ^ L

/-- Exact translate variance `E_a[(winCount L W S a - μ)^2]` over `a : ZMod (2^L)`. -/
def winVar (L W : ℕ) (S : Finset (ZMod (2 ^ L))) : ℝ :=
  (∑ a : ZMod (2 ^ L), ((winCount L W S a : ℝ) - winMean L W S) ^ 2) / (2 : ℝ) ^ L

/-- Preimage finset `Z_L^{(+1)} ⊆ ZMod (2^L)` of the actual Collatz strict-ballot tree `C_L`. -/
def ballotZSet (L : ℕ) : Finset (ZMod (2 ^ L)) :=
  (ballotFinset 0 0 L).image (zPreimage L)

private lemma card_filter_sub_val_lt (L W : ℕ) (hW : W ≤ 2 ^ L) (z : ZMod (2 ^ L)) :
    ((Finset.univ : Finset (ZMod (2 ^ L))).filter (fun a => (z - a).val < W)).card = W := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hbij : ((Finset.univ : Finset (ZMod (2 ^ L))).filter (fun a => (z - a).val < W)).card =
      (Finset.range W).card := by
    refine Finset.card_bij (fun a _ => (z - a).val)
      (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
      (fun a₁ _ a₂ _ h => by
        have hz : z - a₁ = z - a₂ := ZMod.val_injective _ h
        exact sub_right_injective hz)
      (fun k hk => by
        have hk_lt : k < W := Finset.mem_range.mp hk
        refine ⟨z - (k : ZMod (2 ^ L)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [sub_sub_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hk_lt hW)]
          exact hk_lt
        · rw [sub_sub_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hk_lt hW)])
  simpa using hbij

/-- **Theorem 2A (`0` Axioms):** Exact average window count over all translates equals `winMean`. -/
theorem avg_winCount_eq_mean {L W : ℕ} (hW : W ≤ 2 ^ L) (S : Finset (ZMod (2 ^ L))) :
    (∑ a : ZMod (2 ^ L), (winCount L W S a : ℝ)) / (2 : ℝ) ^ L = winMean L W S := by
  have hsum_nat : ∑ a : ZMod (2 ^ L), winCount L W S a = W * S.card := by
    calc ∑ a : ZMod (2 ^ L), (S.filter (fun z => (z - a).val < W)).card
        = ∑ a : ZMod (2 ^ L), ∑ z ∈ S, if (z - a).val < W then 1 else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.card_filter]
      _ = ∑ z ∈ S, ∑ a : ZMod (2 ^ L), if (z - a).val < W then 1 else 0 := Finset.sum_comm
      _ = ∑ z ∈ S, W := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.card_filter]
          exact card_filter_sub_val_lt L W hW z
      _ = W * S.card := by simp [mul_comm]
  have hcast : ∑ a : ZMod (2 ^ L), (winCount L W S a : ℝ) = (W : ℝ) * (S.card : ℝ) := by
    exact_mod_cast hsum_nat
  rw [hcast]; rfl

private lemma nat_le_nat_sq_and_eq_iff (n : ℕ) :
    (n : ℝ) ≤ (n : ℝ) ^ 2 ∧ ((n : ℝ) = (n : ℝ) ^ 2 ↔ n ≤ 1) := by
  constructor
  · have : n ≤ n * n := by
      cases n with
      | zero => simp
      | succ k => nlinarith
    exact_mod_cast (by simpa [pow_two] using this)
  · constructor
    · intro h
      rw [pow_two] at h
      have hn : n = n * n := by exact_mod_cast h
      by_contra hgt; push Not at hgt; nlinarith
    · intro hle
      have hcases : n = 0 ∨ n = 1 := by omega
      rcases hcases with rfl | rfl <;> norm_num

/-- **Theorem 2B (`0` Axioms, `Side B` Universal Barrier):**
Every finite subset `S ⊆ ZMod (2^L)` obeys the Poisson variance floor
`μ * (1 - μ) ≤ winVar L W S`, with equality if and only if every window holds at most `1` point. -/
theorem translation_variance_ge_poisson_floor {L W : ℕ} (hW : W ≤ 2 ^ L)
    (S : Finset (ZMod (2 ^ L))) :
    let μ := winMean L W S
    μ * (1 - μ) ≤ winVar L W S ∧
    (winVar L W S = μ * (1 - μ) ↔ ∀ a : ZMod (2 ^ L), winCount L W S a ≤ 1) := by
  dsimp only
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  set μ : ℝ := winMean L W S
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have havg : ∑ a : ZMod (2 ^ L), (winCount L W S a : ℝ) = μ * (2 : ℝ) ^ L := by
    have h := avg_winCount_eq_mean hW S
    rwa [div_eq_iff h2L_pos.ne'] at h
  have hcard : (Finset.univ : Finset (ZMod (2 ^ L))).card = 2 ^ L := ZMod.card (2 ^ L)
  have hvar_eq : winVar L W S =
      (∑ a : ZMod (2 ^ L), (winCount L W S a : ℝ) ^ 2) / (2 : ℝ) ^ L - μ ^ 2 := by
    unfold winVar
    have hexp : ∑ a : ZMod (2 ^ L), ((winCount L W S a : ℝ) - μ) ^ 2 =
        (∑ a : ZMod (2 ^ L), (winCount L W S a : ℝ) ^ 2) -
        2 * μ * (∑ a : ZMod (2 ^ L), (winCount L W S a : ℝ)) +
        ((Finset.univ : Finset (ZMod (2 ^ L))).card : ℝ) * μ ^ 2 := by
      have hterm : ∀ a : ZMod (2 ^ L),
          ((winCount L W S a : ℝ) - μ) ^ 2 =
            (winCount L W S a : ℝ) ^ 2 - 2 * μ * (winCount L W S a : ℝ) + μ ^ 2 := fun _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    rw [hexp, havg, hcard]
    push_cast
    field_simp [h2L_pos.ne']
    ring
  have hdiff_eq : winVar L W S - μ * (1 - μ) =
      (∑ a : ZMod (2 ^ L), ((winCount L W S a : ℝ) ^ 2 - (winCount L W S a : ℝ))) / (2 : ℝ) ^ L := by
    rw [hvar_eq, Finset.sum_sub_distrib, sub_div, havg]
    field_simp [h2L_pos.ne']
    ring
  have hterm_nn : ∀ a ∈ (Finset.univ : Finset (ZMod (2 ^ L))),
      0 ≤ (winCount L W S a : ℝ) ^ 2 - (winCount L W S a : ℝ) := fun a _ =>
    sub_nonneg.mpr (nat_le_nat_sq_and_eq_iff (winCount L W S a)).1
  constructor
  · have hnn : 0 ≤ winVar L W S - μ * (1 - μ) := by
      rw [hdiff_eq]; exact div_nonneg (Finset.sum_nonneg hterm_nn) h2L_pos.le
    linarith
  · constructor
    · intro heq a
      have hsum0 : ∑ b : ZMod (2 ^ L), ((winCount L W S b : ℝ) ^ 2 - (winCount L W S b : ℝ)) = 0 := by
        have h0 : winVar L W S - μ * (1 - μ) = 0 := by linarith
        rw [hdiff_eq, div_eq_zero_iff] at h0
        exact h0.resolve_right h2L_pos.ne'
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 a (Finset.mem_univ a)
      exact (nat_le_nat_sq_and_eq_iff (winCount L W S a)).2.mp (by linarith)
    · intro hall
      have hsum0 : ∑ b : ZMod (2 ^ L), ((winCount L W S b : ℝ) ^ 2 - (winCount L W S b : ℝ)) = 0 :=
        Finset.sum_eq_zero fun b _ => by
          have hb := (nat_le_nat_sq_and_eq_iff (winCount L W S b)).2.mpr (hall b)
          linarith
      have h0 : winVar L W S - μ * (1 - μ) = 0 := by rw [hdiff_eq, hsum0, zero_div]
      linarith

/-- Direct specialisation to the actual Collatz strict-ballot preimage set `Z_L^{(+1)}`. -/
theorem ballotZSet_translation_variance_ge_poisson_floor {L W : ℕ} (hW : W ≤ 2 ^ L) :
    let μ := winMean L W (ballotZSet L)
    μ * (1 - μ) ≤ winVar L W (ballotZSet L) :=
  (translation_variance_ge_poisson_floor hW (ballotZSet L)).1

end

end CollatzAnalytic.TranslationVarianceExtinctionBarrierBase

/- APAF Bioinformatics | TranslationVarianceExtinctionBarrierBase.lean | Approved | 2026-12-20 -/
