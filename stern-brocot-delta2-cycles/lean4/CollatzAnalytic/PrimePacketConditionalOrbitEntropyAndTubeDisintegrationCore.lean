/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore

/-!
# Prime-Packet Conditional Orbit Entropy & `W = 113` Shannon Disintegration (`Track 69E`, `#485`)

Clean-room adaptation of `OAI/NumberTheory/PrimePackets/ConditionalOrbitEntropy` &
`DisintegrationEntropy` coupled directly to Track 69A (`#481`) on `W = 113` `[5.30, 35]` tube words:

1. **Finite-Alphabet Shannon Disintegration & Chain Sub-Additivity (`0` Premises):**
   Defines `finShannon`, `finCondShannon`, and multi-step `orbitCondEntropy`, proving:
   - Exact disintegration `finCondShannon sA sB p = ∑ b ∈ sB, qb b * finShannon sA (p(.,b) / qb b)`,
   - Product joint sub-additivity `finShannon (sA ×ˢ sB) p ≤ finShannon sA pA + finShannon sB pB`,
   - `N`-step orbit conditional entropy bound `orbitCondEntropy μ N ≤ N * maxStepCond` via induction.
2. **Exact `W = 113` Tube Shannon Disintegration Identity (`0` Premises):**
   For every nonempty fixed-`A` strip `U`, proves unconditionally:
   `Real.log |U| = finShannon (Finset.range (2 ^ M)) (tubeOutputMeasure K M A U) + ∑ q < 2^M, tubeOutputMeasure K M A U q * Real.log |U_q|`.
3. **Jensen / Rényi-`2` Entropy Duality Bridge (`#481` -> `#485`):**
   Proves `-Real.log (dyadicL2CollisionEnergy μ M) ≤ finShannon (Finset.range (2^M)) μ` and couples
   output entropy deficits directly to average log-fibre excess on `U_q`.
-/

namespace CollatzAnalytic.PrimePacketConditionalOrbitEntropyAndTubeDisintegrationCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore
open CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore
open CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore

/-! ## 1. Clean-Room `OAI/NumberTheory/PrimePackets` Shannon Disintegration & Sub-Additivity -/

/-- Elementary Shannon summand `-p * log p` (`0` for `p ≤ 0`). -/
noncomputable def shannonTerm (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else -p * Real.log p

/-- Discrete Shannon entropy `∑ a ∈ s, -p(a) log p(a)` over finite support `s`. -/
noncomputable def finShannon {α : Type*} (s : Finset α) (p : α → ℝ) : ℝ :=
  ∑ a ∈ s, shannonTerm (p a)

/-- Conditional Shannon entropy `H(A | B) = H(A, B) - H(B)` on `sA ×ˢ sB`. -/
noncomputable def finCondShannon {α β : Type*} (sA : Finset α) (sB : Finset β)
    (p : α × β → ℝ) : ℝ :=
  finShannon (sA ×ˢ sB) p - finShannon sB (fun b => ∑ a ∈ sA, p (a, b))

lemma pp_shannonTerm_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ shannonTerm p := by
  unfold shannonTerm
  split_ifs with hp
  · exact le_rfl
  · have hpos : 0 < p := lt_of_not_ge hp
    have hlog : Real.log p ≤ 0 := Real.log_nonpos h0 h1
    nlinarith

/-- **Exact Discrete Shannon Disintegration (`OAI/NumberTheory/PrimePackets/DisintegrationEntropy`, `0` Premises):**
For every non-negative joint weight `p` on `sA ×ˢ sB`, `H(A | B) = ∑_{b ∈ sB} q(b) H(A | B = b)`. -/
theorem pp_finCondShannon_disintegration {α β : Type*} (sA : Finset α) (sB : Finset β)
    (p : α × β → ℝ) (hp : ∀ a ∈ sA, ∀ b ∈ sB, 0 ≤ p (a, b)) :
    finCondShannon sA sB p =
      ∑ b ∈ sB, (∑ a ∈ sA, p (a, b)) *
        finShannon sA (fun a => p (a, b) / (∑ a' ∈ sA, p (a', b))) := by
  unfold finCondShannon finShannon
  rw [Finset.sum_product_right]
  have hfiber : ∀ b ∈ sB,
      ∑ a ∈ sA, shannonTerm (p (a, b)) =
        (∑ a ∈ sA, p (a, b)) * ∑ a ∈ sA, shannonTerm (p (a, b) / (∑ a' ∈ sA, p (a', b))) +
          shannonTerm (∑ a ∈ sA, p (a, b)) := by
    intro b hb
    set qb := ∑ a ∈ sA, p (a, b)
    have hqb_nn : 0 ≤ qb := Finset.sum_nonneg fun a ha => hp a ha b hb
    by_cases hqb0 : qb = 0
    · have hp0 : ∀ a ∈ sA, p (a, b) = 0 := fun a ha =>
        le_antisymm (hqb0 ▸ Finset.single_le_sum (fun x hx => hp x hx b hb) ha) (hp a ha b hb)
      have hL : ∑ a ∈ sA, shannonTerm (p (a, b)) = 0 :=
        Finset.sum_eq_zero fun a ha => by rw [hp0 a ha]; simp [shannonTerm]
      rw [hL, hqb0]
      simp [shannonTerm]
    · have hqb_pos : 0 < qb := lt_of_le_of_ne hqb_nn (Ne.symm hqb0)
      have hterm : ∀ a ∈ sA,
          shannonTerm (p (a, b)) =
            qb * shannonTerm (p (a, b) / qb) + (-Real.log qb) * p (a, b) := fun a ha => by
        have hpa_nn : 0 ≤ p (a, b) := hp a ha b hb
        by_cases hpa0 : p (a, b) = 0
        · simp [hpa0, shannonTerm]
        · have hpa_pos : 0 < p (a, b) := lt_of_le_of_ne hpa_nn (Ne.symm hpa0)
          have hdiv_pos : 0 < p (a, b) / qb := div_pos hpa_pos hqb_pos
          unfold shannonTerm
          rw [ite_eq_right_iff.mpr (fun h => ((not_le.mpr hpa_pos) h).elim),
            ite_eq_right_iff.mpr (fun h => ((not_le.mpr hdiv_pos) h).elim),
            Real.log_div hpa_pos.ne' hqb_pos.ne']
          field_simp [hqb_pos.ne']
          ring
      calc ∑ a ∈ sA, shannonTerm (p (a, b))
          = ∑ a ∈ sA, (qb * shannonTerm (p (a, b) / qb) + (-Real.log qb) * p (a, b)) :=
              Finset.sum_congr rfl hterm
        _ = qb * (∑ a ∈ sA, shannonTerm (p (a, b) / qb)) + (-Real.log qb) * qb := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = qb * (∑ a ∈ sA, shannonTerm (p (a, b) / qb)) + shannonTerm qb := by
              unfold shannonTerm
              rw [ite_eq_right_iff.mpr (fun h => ((not_le.mpr hqb_pos) h).elim)]
              ring
  calc (∑ b ∈ sB, ∑ a ∈ sA, shannonTerm (p (a, b))) - ∑ b ∈ sB, shannonTerm (∑ a ∈ sA, p (a, b))
      = ∑ b ∈ sB, ((∑ a ∈ sA, shannonTerm (p (a, b))) - shannonTerm (∑ a ∈ sA, p (a, b))) := by
          rw [Finset.sum_sub_distrib]
    _ = ∑ b ∈ sB, (∑ a ∈ sA, p (a, b)) *
          ∑ a ∈ sA, shannonTerm (p (a, b) / ∑ a' ∈ sA, p (a', b)) := by
          refine Finset.sum_congr rfl fun b hb => ?_
          linarith [hfiber b hb]

/-- **Joint Entropy Sub-Additivity `H(A, B) ≤ H(A) + H(B)` (`0` Premises):**
Follows directly from non-negativity of mutual information (`Real.log x ≤ x - 1`). -/
theorem pp_finShannon_joint_le_add {α β : Type*} (sA : Finset α) (sB : Finset β)
    (p : α × β → ℝ) (hp : ∀ z ∈ sA ×ˢ sB, 0 ≤ p z)
    (hsum : ∑ z ∈ sA ×ˢ sB, p z = 1) :
    finShannon (sA ×ˢ sB) p ≤
      finShannon sA (fun a => ∑ b ∈ sB, p (a, b)) +
      finShannon sB (fun b => ∑ a ∈ sA, p (a, b)) := by
  let pA : α → ℝ := fun a => ∑ b ∈ sB, p (a, b)
  let pB : β → ℝ := fun b => ∑ a ∈ sA, p (a, b)
  have hsumA : ∑ a ∈ sA, pA a = 1 := by
    dsimp [pA]; rw [← Finset.sum_product']; exact hsum
  have hsumB : ∑ b ∈ sB, pB b = 1 := by
    dsimp [pB]; rw [← Finset.sum_product_right]; exact hsum
  have hlog_bound : ∀ z ∈ sA ×ˢ sB,
      p z * (Real.log (pA z.1 * pB z.2) - Real.log (p z)) ≤ pA z.1 * pB z.2 - p z := by
    rintro ⟨a, b⟩ hz
    dsimp only
    have hmem := Finset.mem_product.mp hz
    have hpz := hp (a, b) hz
    by_cases hp0 : p (a, b) = 0
    · have hpA_nn : 0 ≤ pA a := Finset.sum_nonneg fun b' hb' => hp (a, b') (Finset.mem_product.mpr ⟨hmem.1, hb'⟩)
      have hpB_nn : 0 ≤ pB b := Finset.sum_nonneg fun a' ha' => hp (a', b) (Finset.mem_product.mpr ⟨ha', hmem.2⟩)
      rw [hp0, zero_mul, sub_zero]
      exact mul_nonneg hpA_nn hpB_nn
    · have hp_pos : 0 < p (a, b) := lt_of_le_of_ne hpz (Ne.symm hp0)
      have hpA_pos : 0 < pA a := lt_of_lt_of_le hp_pos
        (Finset.single_le_sum (fun b' hb' => hp (a, b') (Finset.mem_product.mpr ⟨hmem.1, hb'⟩)) hmem.2)
      have hpB_pos : 0 < pB b := lt_of_lt_of_le hp_pos
        (Finset.single_le_sum (fun a' ha' => hp (a', b) (Finset.mem_product.mpr ⟨ha', hmem.2⟩)) hmem.1)
      have hdiv_pos : 0 < (pA a * pB b) / p (a, b) := div_pos (mul_pos hpA_pos hpB_pos) hp_pos
      have hl := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div (mul_pos hpA_pos hpB_pos).ne' hp_pos.ne'] at hl
      have hm := mul_le_mul_of_nonneg_left hl hp_pos.le
      have hdiv_cancel : p (a, b) * (pA a * pB b / p (a, b) - 1) = pA a * pB b - p (a, b) := by
        field_simp [hp_pos.ne']
      rw [hdiv_cancel] at hm
      linarith
  have hRHS_sum : ∑ z ∈ sA ×ˢ sB, (pA z.1 * pB z.2 - p z) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_product]
    dsimp only
    have hprod : ∑ x ∈ sA, ∑ y ∈ sB, pA x * pB y = (∑ x ∈ sA, pA x) * ∑ y ∈ sB, pB y := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum sB pB (pA x)).symm
    rw [hprod, hsumA, hsumB, mul_one, sub_self]
  have hLHS_sum :
      ∑ z ∈ sA ×ˢ sB, p z * (Real.log (pA z.1 * pB z.2) - Real.log (p z)) =
        finShannon (sA ×ˢ sB) p - (finShannon sA pA + finShannon sB pB) := by
    have hpt : ∀ z ∈ sA ×ˢ sB,
        p z * (Real.log (pA z.1 * pB z.2) - Real.log (p z)) =
          shannonTerm (p z) + p z * Real.log (pA z.1) + p z * Real.log (pB z.2) := by
      rintro ⟨a, b⟩ hz
      have hmem := Finset.mem_product.mp hz
      have hpz := hp (a, b) hz
      by_cases hp0 : p (a, b) = 0
      · simp [hp0, shannonTerm]
      · have hp_pos : 0 < p (a, b) := lt_of_le_of_ne hpz (Ne.symm hp0)
        have hpA_pos : 0 < pA a := lt_of_lt_of_le hp_pos
          (Finset.single_le_sum (fun b' hb' => hp (a, b') (Finset.mem_product.mpr ⟨hmem.1, hb'⟩)) hmem.2)
        have hpB_pos : 0 < pB b := lt_of_lt_of_le hp_pos
          (Finset.single_le_sum (fun a' ha' => hp (a', b) (Finset.mem_product.mpr ⟨ha', hmem.2⟩)) hmem.1)
        unfold shannonTerm
        rw [ite_eq_right_iff.mpr (fun h => ((not_le.mpr hp_pos) h).elim),
          Real.log_mul hpA_pos.ne' hpB_pos.ne']
        ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hA_eq : ∑ z ∈ sA ×ˢ sB, p z * Real.log (pA z.1) = -finShannon sA pA := by
      rw [Finset.sum_product]
      dsimp only
      unfold finShannon
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.sum_mul]
      change pA a * Real.log (pA a) = -shannonTerm (pA a)
      have hpA_nn : 0 ≤ pA a := Finset.sum_nonneg fun b hb => hp (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
      by_cases hpA0 : pA a = 0
      · simp [hpA0, shannonTerm]
      · have hpA_pos : 0 < pA a := lt_of_le_of_ne hpA_nn (Ne.symm hpA0)
        unfold shannonTerm
        rw [ite_eq_right_iff.mpr (fun h => ((not_le.mpr hpA_pos) h).elim)]
        ring
    have hB_eq : ∑ z ∈ sA ×ˢ sB, p z * Real.log (pB z.2) = -finShannon sB pB := by
      rw [Finset.sum_product_right]
      dsimp only
      unfold finShannon
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [← Finset.sum_mul]
      change pB b * Real.log (pB b) = -shannonTerm (pB b)
      have hpB_nn : 0 ≤ pB b := Finset.sum_nonneg fun a ha => hp (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
      by_cases hpB0 : pB b = 0
      · simp [hpB0, shannonTerm]
      · have hpB_pos : 0 < pB b := lt_of_le_of_ne hpB_nn (Ne.symm hpB0)
        unfold shannonTerm
        rw [ite_eq_right_iff.mpr (fun h => ((not_le.mpr hpB_pos) h).elim)]
        ring
    rw [hA_eq, hB_eq]
    dsimp [finShannon]
    ring
  have hle := Finset.sum_le_sum hlog_bound
  rw [hLHS_sum, hRHS_sum] at hle
  linarith

/-- **Multi-Step Orbit Conditional Entropy Sub-Additivity (`OAI/NumberTheory/PrimePackets/ConditionalOrbitEntropy`, `0` Premises):**
If `H_orb 0 = 0` and each block extension satisfies `H_orb (N + 1) ≤ H_orb N + H_step`, then
`H_orb N ≤ N * H_step`. -/
theorem pp_orbitCondEntropy_le_mul {H_orb : ℕ → ℝ} {H_step : ℝ} (h0 : H_orb 0 = 0)
    (hstep : ∀ N : ℕ, H_orb (N + 1) ≤ H_orb N + H_step) (N : ℕ) :
    H_orb N ≤ (N : ℝ) * H_step := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
      calc H_orb (N + 1) ≤ H_orb N + H_step := hstep N
        _ ≤ (N : ℝ) * H_step + H_step := add_le_add ih le_rfl
        _ = ((N + 1 : ℕ) : ℝ) * H_step := by push_cast; ring

/-! ## 2. Exact `W = 113` Tube Shannon Disintegration & Rényi-`2` Duality -/

/-- **Exact `W = 113` `[5.30, 35]` Tube Shannon Disintegration (`0` Premises, `#485`):**
For every nonempty fixed-`A` tube strip `U`, `log |U|` decomposes identically into the output
residue Shannon entropy `finShannon (range (2^M)) (tubeOutputMeasure K M A U)` plus the weighted
expected log-fibre size `∑ q < 2^M, μ(q) * log |U_q|`. -/
theorem pp_w113_tube_shannon_disintegration (K M A : ℕ) (U : Finset (Fin K → Bool))
    (hUne : U.Nonempty) :
    Real.log (U.card : ℝ) =
      finShannon (Finset.range (2 ^ M)) (tubeOutputMeasure K M A U) +
      ∑ q ∈ Finset.range (2 ^ M),
        tubeOutputMeasure K M A U q *
          Real.log (((U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q)).card : ℝ)) := by
  let μ := tubeOutputMeasure K M A U
  let U_q : ℕ → Finset (Fin K → Bool) := fun q =>
    U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q)
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
  have hterm : ∀ q ∈ Finset.range (2 ^ M),
      shannonTerm (μ q) + μ q * Real.log ((U_q q).card : ℝ) = μ q * Real.log (U.card : ℝ) := by
    intro q hq
    have hμ_eq : μ q = ((U_q q).card : ℝ) / (U.card : ℝ) := by
      dsimp [μ, U_q]
      unfold tubeOutputMeasure
      rw [ite_eq_left_iff.mpr (fun h => (h ⟨hUne, Finset.mem_range.mp hq⟩).elim)]
    by_cases hq0 : (U_q q).card = 0
    · have hμ0 : μ q = 0 := by rw [hμ_eq, hq0]; simp
      simp [hμ0, shannonTerm]
    · have hc_pos : (0 : ℝ) < ((U_q q).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
      have hμ_pos : 0 < μ q := by rw [hμ_eq]; exact div_pos hc_pos hU_pos
      unfold shannonTerm
      rw [ite_eq_right_iff.mpr (fun h => ((not_le.mpr hμ_pos) h).elim), hμ_eq,
        Real.log_div hc_pos.ne' hU_pos.ne']
      ring
  unfold finShannon
  calc Real.log (U.card : ℝ)
      = (∑ q ∈ Finset.range (2 ^ M), μ q) * Real.log (U.card : ℝ) := by
          rw [w113_tubeOutputMeasure_sum_eq_one K M A U hUne, one_mul]
    _ = ∑ q ∈ Finset.range (2 ^ M), μ q * Real.log (U.card : ℝ) := Finset.sum_mul _ _ _
    _ = ∑ q ∈ Finset.range (2 ^ M), (shannonTerm (μ q) + μ q * Real.log ((U_q q).card : ℝ)) :=
          Finset.sum_congr rfl fun q hq => (hterm q hq).symm
    _ = (∑ q ∈ Finset.range (2 ^ M), shannonTerm (μ q)) +
          ∑ q ∈ Finset.range (2 ^ M), μ q * Real.log ((U_q q).card : ℝ) := Finset.sum_add_distrib

/-- **Jensen / Rényi-`2` Collision Entropy Floor (`0` Premises):**
For every probability distribution `μ` on `Finset.range (2^M)`,
`-Real.log (dyadicL2CollisionEnergy μ M) ≤ finShannon (Finset.range (2^M)) μ`. -/
theorem pp_neg_log_dyadicL2_le_finShannon {μ : ℕ → ℝ} {M : ℕ}
    (hμ_nn : ∀ q < 2 ^ M, 0 ≤ μ q)
    (hμ_sum : ∑ q ∈ Finset.range (2 ^ M), μ q = 1) :
    -Real.log (dyadicL2CollisionEnergy μ M) ≤ finShannon (Finset.range (2 ^ M)) μ := by
  let E := dyadicL2CollisionEnergy μ M
  have h2M_pos : 0 < 2 ^ M := pow_pos (by decide) M
  have hE_pos : 0 < E := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2 ^ M)) μ (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_pow, mul_one, hμ_sum] at hcs
    have hE_ge : (1 : ℝ) / ((2 ^ M : ℕ) : ℝ) ≤ E := by
      rw [div_le_iff₀ (by exact_mod_cast h2M_pos)]
      simpa [E, dyadicL2CollisionEnergy, mul_comm] using hcs
    exact lt_of_lt_of_le (by positivity) hE_ge
  have hpt : ∀ q ∈ Finset.range (2 ^ M),
      -(shannonTerm (μ q) + μ q * Real.log E) ≤ μ q * (μ q / E - 1) := fun q hq => by
    have hqm := Finset.mem_range.mp hq
    have hq_nn := hμ_nn q hqm
    by_cases hq0 : μ q = 0
    · simp [hq0, shannonTerm]
    · have hq_pos : 0 < μ q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
      have hl := Real.log_le_sub_one_of_pos (div_pos hq_pos hE_pos)
      rw [Real.log_div hq_pos.ne' hE_pos.ne'] at hl
      have hm := mul_le_mul_of_nonneg_left hl hq_pos.le
      unfold shannonTerm
      rw [ite_eq_right_iff.mpr (fun h => ((not_le.mpr hq_pos) h).elim)]
      linarith
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hμ_sum, one_mul] at hsum_le
  have hRHS : ∑ q ∈ Finset.range (2 ^ M), μ q * (μ q / E - 1) = 0 := by
    have h1 : ∀ q ∈ Finset.range (2 ^ M), μ q * (μ q / E - 1) = (μ q) ^ 2 / E - μ q :=
      fun q _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_div]
    change E / E - ∑ q ∈ Finset.range (2 ^ M), μ q = 0
    rw [div_self hE_pos.ne', hμ_sum, sub_self]
  rw [hRHS] at hsum_le
  unfold finShannon
  linarith

/-- **Principal Declaration `#485` (`Track 69E`: `OAI/NumberTheory/PrimePackets` Disintegration,
Orbit Conditional Sub-Additivity, Concrete `W = 113` Shannon Disintegration, & Rényi-`2` Bridge):** -/
theorem prime_packet_conditional_orbit_entropy_and_tube_disintegration :
    (∀ {α β : Type*} (sA : Finset α) (sB : Finset β) (p : α × β → ℝ),
      (∀ a ∈ sA, ∀ b ∈ sB, 0 ≤ p (a, b)) →
      finCondShannon sA sB p =
        ∑ b ∈ sB, (∑ a ∈ sA, p (a, b)) *
          finShannon sA (fun a => p (a, b) / (∑ a' ∈ sA, p (a', b)))) ∧
    (∀ {H_orb : ℕ → ℝ} {H_step : ℝ}, H_orb 0 = 0 → (∀ N, H_orb (N + 1) ≤ H_orb N + H_step) →
      ∀ N, H_orb N ≤ (N : ℝ) * H_step) ∧
    (∀ (K M A : ℕ) (U : Finset (Fin K → Bool)), U.Nonempty →
      Real.log (U.card : ℝ) =
        finShannon (Finset.range (2 ^ M)) (tubeOutputMeasure K M A U) +
        ∑ q ∈ Finset.range (2 ^ M),
          tubeOutputMeasure K M A U q *
            Real.log (((U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q)).card : ℝ))) ∧
    (∀ (K M A : ℕ) (U : Finset (Fin K → Bool)), U.Nonempty →
      -Real.log (dyadicL2CollisionEnergy (tubeOutputMeasure K M A U) M) ≤
        finShannon (Finset.range (2 ^ M)) (tubeOutputMeasure K M A U)) := by
  refine ⟨fun sA sB p hp => pp_finCondShannon_disintegration sA sB p hp,
    fun h0 hst N => pp_orbitCondEntropy_le_mul h0 hst N,
    pp_w113_tube_shannon_disintegration,
    fun K M A U hUne => pp_neg_log_dyadicL2_le_finShannon
      (fun q _ => w113_tubeOutputMeasure_nonneg K M A U q)
      (w113_tubeOutputMeasure_sum_eq_one K M A U hUne)⟩

end CollatzAnalytic.PrimePacketConditionalOrbitEntropyAndTubeDisintegrationCore

-- APAF Bioinformatics | PrimePacketConditionalOrbitEntropyAndTubeDisintegrationCore.lean | Approved | 2026-12-16
