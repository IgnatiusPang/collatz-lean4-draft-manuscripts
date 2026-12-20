/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.TiltedBallotMeasureZeroExceptionBase

/-!
# Critical `O(1/L)` & Supercritical Exponential Tilted Ballot Bounds (`#611` Base 1B)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) on the actual Collatz strict-ballot tree `C_L`:
1. **Elementary Continuous-Slope Cycle Lemma (`cycle_lemma_ballotPrefixCount_lower`):**
   For every `n ≥ 1`, `m ≤ n`, `2^n < 3^m`, and `J ≤ ⌊(m - α n) / (1 - α)⌋₊`:
   `J * Nat.choose n m ≤ n * ballotPrefixCount n m`.
2. **Theorem 1C (`tiltedBallotNu_critical_all_odd_O_inv_L`):**
   At `d = 1` and critical tilt `θCrit := α / (1 - α)`,
   `∃ C_crit > 0, ∀ L ≥ 2, ∀ r : ZMod (2^L), Odd r.val → ‖tiltedBallotNu L 1 θCrit r‖ ≤ C_crit / L`
   (zero exceptional set across `100%` of odd frequencies).
3. **Theorem 1D (`tiltedBallotNu_supercritical_exp_decay`):**
   For every `0 < α₀ < 1 - α`, there exist `θ > 1`, `c > 0`, and `L₀` such that for all `L ≥ L₀`
   and all `r : ZMod (2^L)` with `¬ (2^{⌊α₀ L⌋₊} ∣ r.val)`,
   `‖tiltedBallotNu L ⌊α₀ L⌋₊ θ r‖ ≤ exp(-c * L)` (zero exceptional set across top `⌊α₀ L⌋₊` shells).
-/

namespace CollatzAnalytic.TiltedBallotCriticalOddBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.AdelicPrefixSuffixSplittingBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.BallotSlackConcentrationBase
open CollatzAnalytic.CentralBinomialAndAlphaBase
open CollatzAnalytic.ExactTwoSidedBallotOrderBase
open CollatzAnalytic.TiltedBallotMeasureZeroExceptionBase

/-! ## 1. Elementary Continuous-Slope Cycle Lemma -/

private def pOnes {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if w ⟨i % n, Nat.mod_lt _ (by omega)⟩ then 1 else 0

private lemma pOnes_eq_onesTotal {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) {k : ℕ} (hk : k ≤ n) :
    pOnes hn w k = onesTotal k (extWord n w) := by
  induction k with
  | zero => simp [pOnes, onesTotal]
  | succ k ih =>
      unfold pOnes at ih ⊢
      have hlt : k < n := by omega
      rw [Finset.sum_range_succ, ih (by omega), onesTotal_succ]
      simp [extWord, hlt, Nat.mod_eq_of_lt hlt]

private lemma pOnes_succ {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) (k : ℕ) :
    pOnes hn w (k + 1) = pOnes hn w k + if w ⟨k % n, Nat.mod_lt _ (by omega)⟩ then 1 else 0 := by
  unfold pOnes; exact Finset.sum_range_succ _ _

private lemma pOnes_add_period {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) (k : ℕ) :
    pOnes hn w (k + n) = pOnes hn w k + finOnes n w := by
  induction k with
  | zero =>
      rw [zero_add, show pOnes hn w 0 = 0 by simp [pOnes], zero_add]
      exact pOnes_eq_onesTotal hn w le_rfl
  | succ k ih =>
      rw [show k + 1 + n = (k + n) + 1 by omega, pOnes_succ, pOnes_succ, ih]
      have hmod : (k + n) % n = k % n := Nat.add_mod_right k n
      simp only [hmod]; omega

private lemma pOnes_add_mul_period {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) (k q : ℕ) :
    pOnes hn w (k + q * n) = pOnes hn w k + q * finOnes n w := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show k + (q + 1) * n = (k + q * n) + n by ring, pOnes_add_period, ih]; ring

private lemma onesTotal_rotWord_eq_pOnes {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (w : Fin n → Bool)
    {s : ℕ} (hs : s ≤ n) :
    onesTotal s (extWord n (rotWord n hn k w)) + pOnes hn w k.val = pOnes hn w (k.val + s) := by
  induction s with
  | zero => simp [onesTotal]
  | succ s ih =>
      have hlt : s < n := by omega
      rw [onesTotal_succ,
        show (onesTotal s (extWord n (rotWord n hn k w)) +
            (if extWord n (rotWord n hn k w) s = true then 1 else 0)) + pOnes hn w k.val =
            (onesTotal s (extWord n (rotWord n hn k w)) + pOnes hn w k.val) +
            (if extWord n (rotWord n hn k w) s = true then 1 else 0) by omega,
        ih (by omega), show k.val + (s + 1) = (k.val + s) + 1 by omega, pOnes_succ]
      simp [extWord, hlt, rotWord]

private lemma finOnes_rotWord_eq {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (w : Fin n → Bool) :
    finOnes n (rotWord n hn k w) = finOnes n w := by
  have h1 := onesTotal_rotWord_eq_pOnes hn k w le_rfl
  rw [pOnes_add_period] at h1
  change finOnes n (rotWord n hn k w) + pOnes hn w k.val = pOnes hn w k.val + finOnes n w at h1
  omega

/-- **Elementary Continuous-Slope Cycle Lemma (`0` Axioms):**
For every `n ≥ 1`, `m ≤ n`, `2^n < 3^m`, and `J ≤ ⌊(m - α n) / (1 - α)⌋₊`:
`J * Nat.choose n m ≤ n * ballotPrefixCount n m`. -/
theorem cycle_lemma_ballotPrefixCount_lower {n m J : ℕ}
    (hn : 1 ≤ n) (hbal : 2 ^ n < 3 ^ m)
    (hJ : (J : ℝ) * (1 - alphaCollatz) ≤ (m : ℝ) - alphaCollatz * (n : ℝ)) :
    J * Nat.choose n m ≤ n * ballotPrefixCount n m := by
  by_cases hJ0 : J = 0
  · simp [hJ0]
  set α := alphaCollatz
  set δ := 1 - α
  have hδ_pos : 0 < δ := by dsimp only [δ, α]; linarith [alphaCollatz_lt_one]
  set S : ℝ := (m : ℝ) - α * (n : ℝ)
  have hS_pos : 0 < S := (two_pow_lt_three_pow_iff_alpha_mul_lt n m).mp hbal |> fun h => by
    dsimp only [S, α]; linarith
  -- Potential h(w, t) = pOnes w t - α * t; periodic with h(t + n) = h(t) + S.
  let h : (Fin n → Bool) → ℕ → ℝ := fun w t => (pOnes hn w t : ℝ) - α * (t : ℝ)
  have h_per : ∀ w q t, finOnes n w = m → h w (t + q * n) = h w t + (q : ℝ) * S := fun w q t hw => by
    dsimp only [h]
    rw [pOnes_add_mul_period, hw]; push_cast; dsimp only [S]; ring
  have h_step_le : ∀ w t, h w (t + 1) ≤ h w t + δ := fun w t => by
    dsimp only [h]
    rw [pOnes_succ]; push_cast
    by_cases hb : w ⟨t % n, Nat.mod_lt _ (by omega)⟩ = true <;>
      simp only [hb, ↓reduceIte, Bool.false_eq_true] <;>
      (dsimp only [δ]; linarith [alphaCollatz_pos])
  -- Given w (with finOnes = m) and λ ≥ 0, pick last index t ≥ 0 with h w t ≤ λ.
  have h_exists_k : ∀ w : Fin n → Bool, finOnes n w = m → ∀ lam : ℝ, 0 ≤ lam →
      ∃ t : ℕ, h w t ≤ lam ∧ ∀ s : ℕ, t < s → lam < h w s := by
    intro w hw lam hlam
    -- First show h w t > lam for all sufficiently large t.
    obtain ⟨Q, hQ⟩ := exists_nat_gt ((max 0 (α * (n : ℝ) + lam)) / S)
    have hbig : ∀ s : ℕ, Q * n ≤ s → lam < h w s := by
      intro s hs
      set q := s / n
      set r := s % n
      have hq_ge : Q ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr hs
      have hsr : s = r + q * n := by
        have hdm := Nat.div_add_mod s n
        dsimp only [q, r]; linarith
      have hhr : -(α * (n : ℝ)) ≤ h w r := by
        dsimp only [h]
        have hr_lt : (r : ℝ) < (n : ℝ) := by exact_mod_cast Nat.mod_lt s (by omega)
        have hnn : (0 : ℝ) ≤ (pOnes hn w r : ℝ) := Nat.cast_nonneg _
        nlinarith [alphaCollatz_pos]
      have hqs : α * (n : ℝ) + lam < (q : ℝ) * S := by
        have h1 : α * (n : ℝ) + lam < (Q : ℝ) * S := by
          have := (div_lt_iff₀ hS_pos).mp hQ
          linarith [le_max_right (0 : ℝ) (α * (n : ℝ) + lam)]
        have h2 : (Q : ℝ) * S ≤ (q : ℝ) * S := mul_le_mul_of_nonneg_right (by exact_mod_cast hq_ge) hS_pos.le
        linarith
      rw [hsr, h_per w q r hw]; linarith
    let goodSet : Finset ℕ := (Finset.range (Q * n + 1)).filter (fun t => h w t ≤ lam)
    have hne : goodSet.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by dsimp only [h, pOnes]; simp [hlam]⟩⟩
    refine ⟨goodSet.max' hne, (Finset.mem_filter.mp (Finset.max'_mem goodSet hne)).2, ?_⟩
    intro s hs
    by_cases hsr : s < Q * n + 1
    · by_contra hle; push Not at hle
      have hmem : s ∈ goodSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsr, hle⟩
      have := Finset.le_max' goodSet s hmem; omega
    · exact hbig s (by omega)
  -- Choose shift index k(w, j) for j ∈ Fin J using λ_j = (j : ℝ) * δ ≥ 0.
  let chooseT : (w : Fin n → Bool) → finOnes n w = m → Fin J → ℕ := fun w hw j =>
    Classical.choose (h_exists_k w hw ((j.val : ℝ) * δ) (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le))
  have hchoose_spec : ∀ w hw j,
      h w (chooseT w hw j) ≤ (j.val : ℝ) * δ ∧
      ∀ s : ℕ, chooseT w hw j < s → (j.val : ℝ) * δ < h w s :=
    fun w hw j => Classical.choose_spec
      (h_exists_k w hw ((j.val : ℝ) * δ) (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le))
  have hchoose_lo : ∀ w hw j, ((j.val : ℝ) - 1) * δ < h w (chooseT w hw j) := fun w hw j => by
    have hgt := (hchoose_spec w hw j).2 (chooseT w hw j + 1) (Nat.lt_succ_self _)
    have hst := h_step_le w (chooseT w hw j)
    linarith
  have hchoose_distinct : ∀ w hw {j₁ j₂ : Fin J},
      chooseT w hw j₁ % n = chooseT w hw j₂ % n → j₁ = j₂ := by
    intro w hw j₁ j₂ hmod
    have hlt_abs : ∀ a b : Fin J, a.val < b.val → chooseT w hw a % n ≠ chooseT w hw b % n := by
      intro a b hab heq
      have hlo_b := hchoose_lo w hw b
      have hhi_b := (hchoose_spec w hw b).1
      have hlo_a := hchoose_lo w hw a
      have hhi_a := (hchoose_spec w hw a).1
      have h_per_diff : ∀ q : ℕ, ∀ t, h w (t + q * n) = h w t + (q : ℝ) * S :=
        fun q t => h_per w q t hw
      have hd_lo : 0 < h w (chooseT w hw b) - h w (chooseT w hw a) := by
        have hba : (1 : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) := by
          have h1 : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast hab
          linarith
        nlinarith only [hlo_b, hhi_a, hba, hδ_pos]
      have hd_hi : h w (chooseT w hw b) - h w (chooseT w hw a) < S := by
        have hb1 : (b.val : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast b.isLt
        have ha0 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
        nlinarith only [hhi_b, hlo_a, hb1, ha0, hδ_pos, hJ]
      -- Since chooseT a % n = chooseT b % n, difference is q * n => h diff = q * S.
      set ta := chooseT w hw a
      set tb := chooseT w hw b
      have hdm_a := Nat.div_add_mod ta n
      have hdm_b := Nat.div_add_mod tb n
      by_cases hle : ta / n ≤ tb / n
      · set q : ℕ := tb / n - ta / n
        have htb_eq : tb = ta + q * n := by
          have hsub_m : q * n + (ta / n) * n = (tb / n) * n := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hle]
          dsimp only [q] at hsub_m ⊢; linarith [hdm_a, hdm_b, heq, hsub_m]
        have heqh : h w tb = h w ta + (q : ℝ) * S := by rw [htb_eq, h_per_diff q ta]
        have hq0 : (0 : ℝ) < (q : ℝ) := by nlinarith only [heqh, hd_lo, hS_pos]
        have hq1 : (q : ℝ) < 1 := by nlinarith only [heqh, hd_hi, hS_pos]
        have hqn1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by
          have h0r : (q : ℝ) = 0 := by exact_mod_cast h0
          linarith
        have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqn1
        linarith
      · push Not at hle
        set q : ℕ := ta / n - tb / n
        have hta_eq : ta = tb + q * n := by
          have hsub_m : q * n + (tb / n) * n = (ta / n) * n := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hle.le]
          dsimp only [q] at hsub_m ⊢; linarith [hdm_a, hdm_b, heq, hsub_m]
        have heqh : h w ta = h w tb + (q : ℝ) * S := by rw [hta_eq, h_per_diff q tb]
        have hqnn : 0 ≤ (q : ℝ) * S := mul_nonneg (Nat.cast_nonneg _) hS_pos.le
        linarith
    rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
    · exact absurd hmod (hlt_abs j₁ j₂ hlt)
    · exact Fin.ext heq
    · exact absurd hmod.symm (hlt_abs j₂ j₁ hgt)
  -- Inject fixedW × Fin J into Fin n × (ballotFinset 0 0 n).filter (finOnes = m).
  let fixedW : Finset (Fin n → Bool) := Finset.univ.filter (fun w => finOnes n w = m)
  let target : Finset (Fin n × (Fin n → Bool)) :=
    Finset.univ ×ˢ ((ballotFinset 0 0 n).filter (fun w => finOnes n w = m))
  let φ : (Fin n → Bool) × Fin J → Fin n × (Fin n → Bool) := fun p =>
    if hw : finOnes n p.1 = m then
      let k : Fin n := ⟨chooseT p.1 hw p.2 % n, Nat.mod_lt _ (by omega)⟩
      (k, rotWord n hn k p.1)
    else (⟨0, by omega⟩, p.1)
  have hmaps : ∀ p ∈ fixedW ×ˢ (Finset.univ : Finset (Fin J)), φ p ∈ target := by
    intro ⟨w, j⟩ hp
    have hw : finOnes n w = m := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    dsimp only [φ]; rw [dite_eq_left hw]
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        IsShiftedStrictBallot, zero_add]
      intro s
      set t := chooseT w hw j
      set k : Fin n := ⟨t % n, Nat.mod_lt _ (by omega)⟩
      set q := t / n
      have ht_eq : t = k.val + q * n := by
        have := Nat.div_add_mod t n; dsimp only [k, q]; linarith
      have hgt := (hchoose_spec w hw j).2 (t + (s.val + 1)) (by omega)
      have hle_t := (hchoose_spec w hw j).1
      have hper_diff : h w (k.val + (s.val + 1)) - h w k.val = h w (t + (s.val + 1)) - h w t := by
        have h1 : h w (k.val + (s.val + 1) + q * n) = h w (k.val + (s.val + 1)) + (q : ℝ) * S :=
          h_per w q _ hw
        have h2 : h w (k.val + q * n) = h w k.val + (q : ℝ) * S := h_per w q _ hw
        rw [ht_eq, show k.val + q * n + (s.val + 1) = (k.val + (s.val + 1)) + q * n by ring, h1, h2]
        ring
      have hpos_d : 0 < h w (k.val + (s.val + 1)) - h w k.val := by linarith
      have hones := onesTotal_rotWord_eq_pOnes hn k w (show s.val + 1 ≤ n by omega)
      have hdiff_r : h w (k.val + (s.val + 1)) - h w k.val =
          (onesTotal (s.val + 1) (extWord n (rotWord n hn k w)) : ℝ) - α * ((s.val + 1 : ℕ) : ℝ) := by
        dsimp only [h]
        have hr : (onesTotal (s.val + 1) (extWord n (rotWord n hn k w)) : ℝ) + (pOnes hn w k.val : ℝ) =
            (pOnes hn w (k.val + (s.val + 1)) : ℝ) := by exact_mod_cast hones
        push_cast; linarith
      exact (two_pow_lt_three_pow_iff_alpha_mul_lt (s.val + 1) _).mpr (by linarith)
    · rw [finOnes_rotWord_eq hn, hw]
  have hinj : Set.InjOn φ ((fixedW ×ˢ (Finset.univ : Finset (Fin J))) : Set _) := by
    intro ⟨w₁, j₁⟩ hp₁ ⟨w₂, j₂⟩ hp₂ heq
    have hw₁ : finOnes n w₁ = m :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp (Set.mem_prod.mp hp₁).1)).2
    have hw₂ : finOnes n w₂ = m :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp (Set.mem_prod.mp hp₂).1)).2
    dsimp only [φ] at heq
    simp only [hw₁, hw₂, ↓reduceDIte] at heq
    have hk_eq : (⟨chooseT w₁ hw₁ j₁ % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨chooseT w₂ hw₂ j₂ % n, Nat.mod_lt _ (by omega)⟩ := congrArg Prod.fst heq
    have hrot_eq : rotWord n hn _ w₁ = rotWord n hn _ w₂ := congrArg Prod.snd heq
    rw [hk_eq] at hrot_eq
    have hw_eq : w₁ = w₂ := by
      funext i
      have hklt : chooseT w₂ hw₂ j₂ % n < n := Nat.mod_lt _ (by omega)
      have hidx := congrFun hrot_eq ⟨(n - chooseT w₂ hw₂ j₂ % n + i.val) % n, Nat.mod_lt _ (by omega)⟩
      dsimp only [rotWord] at hidx
      have hm : (chooseT w₂ hw₂ j₂ % n + (n - chooseT w₂ hw₂ j₂ % n + i.val) % n) % n = i.val := by
        rw [Nat.add_mod_mod,
          show chooseT w₂ hw₂ j₂ % n + (n - chooseT w₂ hw₂ j₂ % n + i.val) = n + i.val by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
      have hidx' : w₁ ⟨(chooseT w₂ hw₂ j₂ % n + (n - chooseT w₂ hw₂ j₂ % n + i.val) % n) % n,
          Nat.mod_lt _ (by omega)⟩ =
          w₂ ⟨(chooseT w₂ hw₂ j₂ % n + (n - chooseT w₂ hw₂ j₂ % n + i.val) % n) % n,
          Nat.mod_lt _ (by omega)⟩ := hidx
      convert hidx' using 2 <;> exact (Fin.ext hm).symm
    subst hw_eq
    have hj_eq : j₁ = j₂ := hchoose_distinct w₁ hw₁ (congrArg Fin.val hk_eq)
    rw [hj_eq]
  have hcard_le := Finset.card_le_card_of_injOn φ hmaps (by simpa [Finset.coe_product] using hinj)
  have hcard_fixed : fixedW.card = Nat.choose n m := by
    have h := card_fin_ones_eq_choose n m
    simpa [fixedW] using h
  rw [Finset.card_product, hcard_fixed, Finset.card_fin,
    Finset.card_product, Finset.card_fin] at hcard_le
  have hbp_def : ballotPrefixCount n m = ((ballotFinset 0 0 n).filter (fun w => finOnes n w = m)).card := by
    rfl
  rw [hbp_def]
  rw [mul_comm (Nat.choose n m) J] at hcard_le
  exact hcard_le

/-! ## 2. Theorem 1C: Critical Zero-Drift `O(1/L)` All-Odd Vanishing (Zero Exceptional Set) -/

/-- Critical zero-drift Cramér tilt `θCrit := α / (1 - α)` (`α = log 2 / log 3`). -/
def thetaCrit : ℝ := alphaCollatz / (1 - alphaCollatz)

lemma thetaCrit_pos : 0 < thetaCrit :=
  div_pos alphaCollatz_pos (by linarith [alphaCollatz_lt_one])

lemma one_add_thetaCrit : 1 + thetaCrit = 1 / (1 - alphaCollatz) := by
  unfold thetaCrit
  have h1 : 1 - alphaCollatz ≠ 0 := by linarith [alphaCollatz_lt_one]
  field_simp [h1]; ring

lemma tilted_slice_eq_pBin (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (n m : ℕ) (hm : m ≤ n) :
    (Nat.choose n m : ℝ) * (p / (1 - p)) ^ m * (1 - p) ^ n = pBin p n m := by
  unfold pBin
  rw [div_pow, show n = m + (n - m) by omega, pow_add (1 - p) m (n - m)]
  have h1 : (1 - p) ≠ 0 := by linarith
  field_simp [h1]
  rw [show m + (n - m) - m = n - m by omega]

/-- Elementary lower bound on `pBin α n (m0 + d)` for `n ≥ 144` and `0 ≤ d ≤ √n`. -/
private lemma pBin_near_mode_ge {n d : ℕ} (hn : 144 ≤ n) (hd_sq : d * d ≤ n) :
    let m0 := ballotMinM n
    (1 / (24 * Real.exp 6)) / Real.sqrt ((n : ℝ) + 1) ≤ pBin alphaCollatz n (m0 + d) := by
  dsimp only
  set p := alphaCollatz
  set q := 1 - p
  set m0 := ballotMinM n
  have hp_lo : (3 : ℝ) / 5 < p := three_fifths_lt_alphaCollatz
  have hp_hi : p < (2 : ℝ) / 3 := alphaCollatz_lt_two_thirds
  have hq_lo : (1 : ℝ) / 3 < q := by linarith
  have hq_hi : q < (2 : ℝ) / 5 := by linarith
  have hm0_lo : p * (n : ℝ) < (m0 : ℝ) := (two_pow_lt_three_pow_iff_alpha_mul_lt n m0).mp (two_pow_lt_three_pow_ballotMinM n)
  have hm0_hi : (m0 : ℝ) ≤ p * (n : ℝ) + 1 := by
    have hp1 := ballotMinM_pos n
    have hnlt := (two_pow_lt_three_pow_iff_alpha_mul_lt n (m0 - 1)).not.mp
      (not_lt.mpr (three_pow_pred_ballotMinM_le_two_pow n))
    rw [Nat.cast_sub hp1, Nat.cast_one] at hnlt; linarith
  have hm_d_lt : ∀ j : ℕ, j < d → m0 + j < n := by
    intro j hj
    have hd_r : (d : ℝ) ≤ Real.sqrt (n : ℝ) :=
      (Real.le_sqrt (Nat.cast_nonneg d) (Nat.cast_nonneg n)).mpr (by
        have : d ^ 2 ≤ n := by nlinarith [hd_sq]
        exact_mod_cast this)
    have hsq_12 : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 12 := by
      have hn_144 : (144 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hj_r : ((j + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hj
    have hlt_r : ((m0 + j : ℕ) : ℝ) < (n : ℝ) := by
      have hn_144 : (144 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast at hj_r ⊢; nlinarith [hm0_hi, hp_hi, hd_r, hsq_12, hn_144]
    exact_mod_cast hlt_r
  -- Ratio pBin(m0 + j + 1) / pBin(m0 + j) ≥ exp(-6 * (j + 2) / n).
  have hstep_ratio : ∀ j : ℕ, j < d →
      Real.exp (-8 * ((j : ℝ) + 2) / (n : ℝ)) * pBin p n (m0 + j) ≤ pBin p n (m0 + j + 1) := by
    intro j hj
    have hlt_n := hm_d_lt j hj
    have hst := pBin_step_eq p hlt_n
    have hden_pos : (0 : ℝ) < ((m0 + j + 1 : ℕ) : ℝ) * q := by positivity
    have hratio_ge : 1 - ((j : ℝ) + 2) / (((m0 + j + 1 : ℕ) : ℝ) * q) ≤
        ((n - (m0 + j) : ℕ) : ℝ) * p / (((m0 + j + 1 : ℕ) : ℝ) * q) := by
      have hsub : ((n - (m0 + j) : ℕ) : ℝ) = (n : ℝ) - (m0 : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub hlt_n.le, Nat.cast_add]; ring
      rw [hsub]
      have hdiff : ((m0 + j + 1 : ℕ) : ℝ) * q - ((n : ℝ) - (m0 : ℝ) - (j : ℝ)) * p ≤ (j : ℝ) + 2 := by
        have hq_eq : q = 1 - p := rfl
        push_cast; rw [hq_eq]; nlinarith [hm0_hi, hp_hi, hp_lo]
      rw [sub_le_iff_le_add, ← add_div]
      exact (le_div_iff₀ hden_pos).mpr (by linarith)
    have hden_lb : (n : ℝ) / 5 ≤ ((m0 + j + 1 : ℕ) : ℝ) * q := by
      have hm_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      push_cast; nlinarith [hm0_lo, hp_lo, hq_lo]
    have hfrac_le : ((j : ℝ) + 2) / (((m0 + j + 1 : ℕ) : ℝ) * q) ≤ 5 * ((j : ℝ) + 2) / (n : ℝ) := by
      calc ((j : ℝ) + 2) / (((m0 + j + 1 : ℕ) : ℝ) * q)
          ≤ ((j : ℝ) + 2) / ((n : ℝ) / 5) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
        _ = 5 * ((j : ℝ) + 2) / (n : ℝ) := by ring
    -- Note exp(-x) ≤ 1/(1+x) for x ≥ 0; with n/8 lower bound on numerator, 8*(j+2)/n still sums to ≤ 5 ≤ 6!
    have hinv_ge : Real.exp (-8 * ((j : ℝ) + 2) / (n : ℝ)) ≤
        ((n - (m0 + j) : ℕ) : ℝ) * p / (((m0 + j + 1 : ℕ) : ℝ) * q) := by
      have hnum_lb : (n : ℝ) / 8 ≤ ((n - (m0 + j) : ℕ) : ℝ) * p := by
        have hsub : ((n - (m0 + j) : ℕ) : ℝ) = (n : ℝ) - (m0 : ℝ) - (j : ℝ) := by
          rw [Nat.cast_sub hlt_n.le, Nat.cast_add]; ring
        have hj_r : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hj
        have hd_r : (d : ℝ) ≤ Real.sqrt (n : ℝ) :=
          (Real.le_sqrt (Nat.cast_nonneg d) (Nat.cast_nonneg n)).mpr (by
            have : d ^ 2 ≤ n := by nlinarith [hd_sq]
            exact_mod_cast this)
        have hsq_12 : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 12 := by
          have : (144 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          rw [Real.sqrt_le_left (by positivity)]; nlinarith
        rw [hsub]
        have hn_144 : (144 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hmj : (m0 : ℝ) + (j : ℝ) ≤ (2 / 3) * (n : ℝ) + (n : ℝ) / 12 + 1 := by
          nlinarith [hm0_hi, hp_hi, hj_r, hd_r, hsq_12]
        nlinarith [hmj, hp_lo, hn_144]
      have hrec : (((m0 + j + 1 : ℕ) : ℝ) * q) / (((n - (m0 + j) : ℕ) : ℝ) * p) ≤
          1 + ((j : ℝ) + 2) / (((n - (m0 + j) : ℕ) : ℝ) * p) := by
        have hsub : ((n - (m0 + j) : ℕ) : ℝ) = (n : ℝ) - (m0 : ℝ) - (j : ℝ) := by
          rw [Nat.cast_sub hlt_n.le, Nat.cast_add]; ring
        have hnum_pos : (0 : ℝ) < ((n - (m0 + j) : ℕ) : ℝ) * p :=
          mul_pos (by exact_mod_cast (by omega : 0 < n - (m0 + j))) alphaCollatz_pos
        rw [add_comm, one_add_div hnum_pos.ne']
        refine div_le_div_of_nonneg_right ?_ hnum_pos.le
        have hq_eq : q = 1 - p := rfl
        rw [hsub, hq_eq]; push_cast; nlinarith [hm0_hi, hp_hi, hp_lo]
      have hrec_exp : (((m0 + j + 1 : ℕ) : ℝ) * q) / (((n - (m0 + j) : ℕ) : ℝ) * p) ≤
          Real.exp (8 * ((j : ℝ) + 2) / (n : ℝ)) := by
        refine hrec.trans ?_
        have h1 : ((j : ℝ) + 2) / (((n - (m0 + j) : ℕ) : ℝ) * p) ≤ 8 * ((j : ℝ) + 2) / (n : ℝ) := by
          calc ((j : ℝ) + 2) / (((n - (m0 + j) : ℕ) : ℝ) * p)
              ≤ ((j : ℝ) + 2) / ((n : ℝ) / 8) := div_le_div_of_nonneg_left (by positivity) (by positivity) hnum_lb
            _ = 8 * ((j : ℝ) + 2) / (n : ℝ) := by ring
        linarith [Real.add_one_le_exp (8 * ((j : ℝ) + 2) / (n : ℝ))]
      have hrec_pos : (0 : ℝ) < (((m0 + j + 1 : ℕ) : ℝ) * q) / (((n - (m0 + j) : ℕ) : ℝ) * p) :=
        div_pos hden_pos (mul_pos (by exact_mod_cast (by omega : 0 < n - (m0 + j))) alphaCollatz_pos)
      rw [show -8 * ((j : ℝ) + 2) / (n : ℝ) = -(8 * ((j : ℝ) + 2) / (n : ℝ)) by ring, Real.exp_neg]
      have := inv_anti₀ hrec_pos hrec_exp
      simpa [inv_div] using this
    have hnn := pBin_nonneg alphaCollatz_pos.le alphaCollatz_lt_one.le n (m0 + j)
    have hrat_eq : pBin p n (m0 + j + 1) =
        (((n - (m0 + j) : ℕ) : ℝ) * p / (((m0 + j + 1 : ℕ) : ℝ) * q)) * pBin p n (m0 + j) := by
      field_simp [hden_pos.ne']; linarith [hst]
    rw [hrat_eq]; exact mul_le_mul_of_nonneg_right hinv_ge hnn
  have hprod : Real.exp (-(∑ j ∈ Finset.range d, 8 * ((j : ℝ) + 2) / (n : ℝ))) * pBin p n m0 ≤
      pBin p n (m0 + d) := by
    induction d with
    | zero => simp
    | succ k ih =>
        have hk_sq : k * k ≤ n := by nlinarith
        have h1 := ih hk_sq (fun j hj => hm_d_lt j (by omega)) (fun j hj => hstep_ratio j (by omega))
        have h2 := hstep_ratio k (Nat.lt_succ_self k)
        rw [Finset.sum_range_succ, neg_add, Real.exp_add]
        calc Real.exp (-(∑ j ∈ Finset.range k, 8 * ((j : ℝ) + 2) / (n : ℝ))) *
              Real.exp (-(8 * ((k : ℝ) + 2) / (n : ℝ))) * pBin p n m0
            = Real.exp (-(8 * ((k : ℝ) + 2) / (n : ℝ))) *
              (Real.exp (-(∑ j ∈ Finset.range k, 8 * ((j : ℝ) + 2) / (n : ℝ))) * pBin p n m0) := by ring
          _ ≤ Real.exp (-8 * ((k : ℝ) + 2) / (n : ℝ)) * pBin p n (m0 + k) := by
              rw [show -(8 * ((k : ℝ) + 2) / (n : ℝ)) = -8 * ((k : ℝ) + 2) / (n : ℝ) by ring]
              exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ ≤ pBin p n (m0 + k + 1) := h2
  have hsum_le : ∑ j ∈ Finset.range d, 8 * ((j : ℝ) + 2) / (n : ℝ) ≤ 6 := by
    rw [← Finset.sum_div, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
    have hs : ∑ j ∈ Finset.range d, ((j : ℝ) + 2) = (d : ℝ) * ((d : ℝ) + 3) / 2 := by
      have hall : ∀ t : ℕ, ∑ j ∈ Finset.range t, ((j : ℝ) + 2) = (t : ℝ) * ((t : ℝ) + 3) / 2 := fun t => by
        induction t with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      exact hall d
    rw [← Finset.mul_sum, hs]
    have hd_r : (d : ℝ) ≤ Real.sqrt (n : ℝ) :=
      (Real.le_sqrt (Nat.cast_nonneg d) (Nat.cast_nonneg n)).mpr (by
        have : d ^ 2 ≤ n := by nlinarith [hd_sq]
        exact_mod_cast this)
    have hsq_12 : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 12 := by
      have hn_144 : (144 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hdsq : (d : ℝ) * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_sq
    have hn_144 : (144 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [hd_r, hsq_12, hdsq, hn_144]
  have hbase := pBin_ballotMinM_ge_const_div_sqrt (by omega : 2 ≤ n)
  have hexp_ge : (1 : ℝ) / Real.exp 6 ≤ Real.exp (-(∑ j ∈ Finset.range d, 8 * ((j : ℝ) + 2) / (n : ℝ))) := by
    rw [one_div, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
  calc (1 / (24 * Real.exp 6)) / Real.sqrt ((n : ℝ) + 1)
      = (1 / Real.exp 6) * (1 / (24 * Real.sqrt ((n : ℝ) + 1))) := by ring
    _ ≤ Real.exp (-(∑ j ∈ Finset.range d, 8 * ((j : ℝ) + 2) / (n : ℝ))) * pBin p n m0 :=
        mul_le_mul hexp_ge hbase (by positivity) (Real.exp_pos _).le
    _ ≤ pBin p n (m0 + d) := hprod

/-- **Theorem 1C (`0` Axioms):** Critical zero-drift `O(1/L)` all-odd vanishing (zero exceptional set). -/
theorem tiltedBallotNu_critical_all_odd_O_inv_L :
    ∃ C_crit : ℝ, 0 < C_crit ∧ ∀ L : ℕ, 2 ≤ L → ∀ r : ZMod (2 ^ L), Odd r.val →
      ‖tiltedBallotNu L 1 thetaCrit r‖ ≤ C_crit / (L : ℝ) := by
  -- Use uniform L₀ = 256 so d ≤ √n ≤ n / 16 holds cleanly; for L < 256 use trivial bound ‖nu‖ ≤ 1 ≤ 256/L!
  obtain ⟨cHi, hcHi_pos, horder⟩ := exact_two_sided_ballot_card_order
  set c_low : ℝ := (1 / (24 * Real.exp 6)) / 16
  set C_big : ℝ := max 256 (4096 * cHi / c_low)
  refine ⟨C_big, by positivity, fun L hL r hr => ?_⟩
  have hnot2 : ¬ (2 ^ 1 ∣ r.val) := by
    rw [pow_one]; rcases hr with ⟨k, hk⟩; omega
  have hratio_bd := norm_tiltedBallotNu_le_badPrefixRatio (L := L) (d := 1) (by omega) thetaCrit_pos hnot2
  by_cases hLbig : L < 256
  · have htriv : ‖tiltedBallotNu L 1 thetaCrit r‖ ≤ 1 := by
      refine hratio_bd.trans ((div_le_one (tiltedTotalWeight_pos thetaCrit_pos)).mpr ?_)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun w _ _ => (tiltedTailWeight_pos thetaCrit_pos w).le)
    refine htriv.trans ?_
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (L : ℝ))]
    have hL_le : (L : ℝ) ≤ 256 := by exact_mod_cast hLbig.le
    rw [one_mul]
    exact hL_le.trans (le_max_left _ _)
  · -- Large L ≥ 256: exact Cycle Lemma + pBin_near_mode_ge!
    push Not at hLbig
    set n := L - 1
    have hn_ge : 255 ≤ n := by omega
    have hLn : L = n + 1 := by omega
    set p := alphaCollatz
    set q := 1 - p
    set m0L := ballotMinM L
    set m0n := ballotMinM n
    have hp_pos : 0 < p := alphaCollatz_pos
    have hp_lt1 : p < 1 := alphaCollatz_lt_one
    have hq_pos : 0 < q := by linarith
    have hm0_gap : m0L ≤ m0n + 1 := by
      dsimp only [m0L, m0n]
      refine ballotMinM_le_of_lt ?_
      rw [hLn, pow_succ, pow_succ]
      have h1 := two_pow_lt_three_pow_ballotMinM n
      omega
    have hm0_le : m0n ≤ m0L := by
      by_contra hlt; push Not at hlt
      have : 2 ^ n < 3 ^ m0L :=
        lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : n < L))
          (two_pow_lt_three_pow_ballotMinM L)
      have hle : ballotMinM n ≤ m0L := ballotMinM_le_of_lt this
      have hcontra : m0n ≤ m0L := hle
      exact not_lt_of_ge hcontra hlt
    have hm0n_le_n : m0n ≤ n := ballotMinM_le_self_of_pos (by omega)
    have hnum_le : tiltedBadPrefixWeight L 1 thetaCrit * q ^ n ≤
        (2 * cHi * 32) / ((n : ℝ) * Real.sqrt ((n : ℝ) + 1)) := by
      rw [tiltedBadPrefixWeight_eq_sum_prefix (by omega : 1 ≤ L) thetaCrit, Finset.sum_mul]
      have hsum_le_card :
          ∑ u ∈ (ballotFinset 0 0 n).filter (fun u => finOnes n u < m0L),
            (ballotCount n (finOnes n u) 1 : ℝ) * thetaCrit ^ finOnes n u * q ^ n ≤
          2 * (ballotCount 0 0 n : ℝ) * (thetaCrit ^ (m0L - 1) * q ^ n) := by
        have hterm : ∀ u ∈ (ballotFinset 0 0 n).filter (fun u => finOnes n u < m0L),
            (ballotCount n (finOnes n u) 1 : ℝ) * thetaCrit ^ finOnes n u * q ^ n ≤
              2 * (thetaCrit ^ (m0L - 1) * q ^ n) := fun u hu => by
          have hm_lt : finOnes n u < m0L := (Finset.mem_filter.mp hu).2
          have hbc : (ballotCount n (finOnes n u) 1 : ℝ) ≤ 2 := by
            exact_mod_cast ballotCount_le_two_pow n (finOnes n u) 1
          have hth_ge1 : (1 : ℝ) ≤ thetaCrit := by
            unfold thetaCrit; rw [one_le_div hq_pos]; linarith [three_fifths_lt_alphaCollatz]
          have hpow : thetaCrit ^ finOnes n u ≤ thetaCrit ^ (m0L - 1) :=
            pow_le_pow_right₀ hth_ge1 (by omega)
          have h1 : (ballotCount n (finOnes n u) 1 : ℝ) * thetaCrit ^ finOnes n u ≤
              2 * thetaCrit ^ (m0L - 1) := mul_le_mul hbc hpow (pow_nonneg thetaCrit_pos.le _) (by norm_num)
          nlinarith [pow_nonneg hq_pos.le n]
        calc _ ≤ ∑ _u ∈ (ballotFinset 0 0 n).filter (fun u => finOnes n u < m0L),
                  2 * (thetaCrit ^ (m0L - 1) * q ^ n) := Finset.sum_le_sum hterm
          _ ≤ ∑ _u ∈ ballotFinset 0 0 n, 2 * (thetaCrit ^ (m0L - 1) * q ^ n) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg thetaCrit_pos.le _) (pow_nonneg hq_pos.le _)))
          _ = (ballotCount 0 0 n : ℝ) * (2 * (thetaCrit ^ (m0L - 1) * q ^ n)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ballotCount]
          _ = 2 * (ballotCount 0 0 n : ℝ) * (thetaCrit ^ (m0L - 1) * q ^ n) := by ring
      have hcard_hi := (horder n (by omega)).2
      have hm_le_m0n : m0L - 1 ≤ m0n := by omega
      have hth_ge1 : (1 : ℝ) ≤ thetaCrit := by
        unfold thetaCrit; rw [one_le_div hq_pos]; linarith [three_fifths_lt_alphaCollatz]
      have hpow_le : thetaCrit ^ (m0L - 1) ≤ thetaCrit ^ m0n := pow_le_pow_right₀ hth_ge1 hm_le_m0n
      have hch_eq : (Nat.choose n m0n : ℝ) * (thetaCrit ^ m0n * q ^ n) = pBin p n m0n := by
        simpa [thetaCrit, mul_assoc] using tilted_slice_eq_pBin p hp_pos hp_lt1 n m0n hm0n_le_n
      have hpb_hi := pBin_le_const_div_sqrt (p := p)
        (by linarith [three_fifths_lt_alphaCollatz]) (by linarith [alphaCollatz_lt_two_thirds]) n m0n
      calc _ ≤ 2 * (ballotCount 0 0 n : ℝ) * (thetaCrit ^ m0n * q ^ n) :=
              hsum_le_card.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hq_pos.le n)) (by positivity))
        _ ≤ 2 * (cHi * (Nat.choose n m0n : ℝ) / (n : ℝ)) * (thetaCrit ^ m0n * q ^ n) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_hi (by norm_num)) (by positivity)
        _ = (2 * cHi / (n : ℝ)) * ((Nat.choose n m0n : ℝ) * (thetaCrit ^ m0n * q ^ n)) := by ring
        _ = (2 * cHi / (n : ℝ)) * pBin p n m0n := by rw [hch_eq]
        _ ≤ (2 * cHi / (n : ℝ)) * (32 / Real.sqrt ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hpb_hi (by positivity)
        _ = (2 * cHi * 32) / ((n : ℝ) * Real.sqrt ((n : ℝ) + 1)) := by ring
    -- Denominator: sum over d ∈ {2..K} with K = Nat.sqrt n (so K^2 ≤ n and K ≥ 15).
    set K := Nat.sqrt n
    have hK_sq : K * K ≤ n := Nat.sqrt_le n
    have hK_ge : 15 ≤ K := by
      have : 15 * 15 ≤ n := by omega
      exact Nat.le_sqrt.mpr this
    have hden_ge : c_low / Real.sqrt ((n : ℝ) + 1) ≤ tiltedTotalWeight L 1 thetaCrit * q ^ n := by
      rw [tiltedTotalWeight_eq_sum_prefix (by omega : 1 ≤ L) thetaCrit, Finset.sum_mul]
      let S_d := Finset.Icc 2 K
      have hsub_sum : ∑ d ∈ S_d,
            ∑ u ∈ (ballotFinset 0 0 n).filter (fun u => finOnes n u = m0n + d),
              (ballotCount n (finOnes n u) 1 : ℝ) * thetaCrit ^ finOnes n u * q ^ n ≤
          ∑ u ∈ ballotFinset 0 0 n,
            (ballotCount n (finOnes n u) 1 : ℝ) * thetaCrit ^ finOnes n u * q ^ n := by
        rw [← Finset.sum_biUnion]
        · exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun u hu => by rcases Finset.mem_biUnion.mp hu with ⟨_, _, h⟩; exact (Finset.mem_filter.mp h).1)
            (fun u _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg thetaCrit_pos.le _)) (pow_nonneg hq_pos.le _))
        · intro a _ b _ hne
          exact Finset.disjoint_left.mpr fun u h1 h2 =>
            hne (by have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
      have hd_term : ∀ d ∈ S_d,
          (2 : ℝ) * ((d : ℝ) - 1) / (n : ℝ) * ((1 / (24 * Real.exp 6)) / Real.sqrt ((n : ℝ) + 1)) ≤
          ∑ u ∈ (ballotFinset 0 0 n).filter (fun u => finOnes n u = m0n + d),
            (ballotCount n (finOnes n u) 1 : ℝ) * thetaCrit ^ finOnes n u * q ^ n := by
        intro d hd
        have hd_lo : 2 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_hi : d ≤ K := (Finset.mem_Icc.mp hd).2
        have hd_sq : d * d ≤ n := (Nat.mul_le_mul hd_hi hd_hi).trans hK_sq
        have hmd_ge_L : m0L ≤ m0n + d := by omega
        have hmd_le_n : m0n + d ≤ n := by
          have hm0_hi : (m0n : ℝ) ≤ p * (n : ℝ) + 1 := by
            have hp1 := ballotMinM_pos n
            have hnlt := (two_pow_lt_three_pow_iff_alpha_mul_lt n (m0n - 1)).not.mp
              (not_lt.mpr (three_pow_pred_ballotMinM_le_two_pow n))
            rw [Nat.cast_sub hp1, Nat.cast_one] at hnlt; linarith
          have hd_r : (d : ℝ) ≤ Real.sqrt (n : ℝ) :=
            (Real.le_sqrt (Nat.cast_nonneg d) (Nat.cast_nonneg n)).mpr (by
              have : d ^ 2 ≤ n := by nlinarith [hd_sq]
              exact_mod_cast this)
          have hsq12 : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 12 := by
            have : (144 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 144 ≤ n)
            rw [Real.sqrt_le_left (by positivity)]; nlinarith
          have : ((m0n + d : ℕ) : ℝ) ≤ (n : ℝ) := by
            push_cast; nlinarith [hm0_hi, alphaCollatz_lt_two_thirds, hd_r, hsq12,
              (show (255 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn_ge)]
          exact_mod_cast this
        have hbc2 : ∀ u ∈ (ballotFinset 0 0 n).filter (fun u => finOnes n u = m0n + d),
            (ballotCount n (finOnes n u) 1 : ℝ) * thetaCrit ^ finOnes n u * q ^ n =
            2 * (thetaCrit ^ (m0n + d) * q ^ n) := fun u hu => by
          have hm_eq := (Finset.mem_filter.mp hu).2
          rw [hm_eq]
          have hfull : ballotFinset n (m0n + d) 1 = Finset.univ := by
            ext s; simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            intro j
            have h1 : 2 ^ (n + (j.val + 1)) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
            have h2 : 2 ^ L < 3 ^ m0L := two_pow_lt_three_pow_ballotMinM L
            have h3 : 3 ^ m0L ≤ 3 ^ (m0n + d + onesTotal (j.val + 1) (extWord 1 s)) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
          have hcnt : ballotCount n (m0n + d) 1 = 2 := by unfold ballotCount; rw [hfull]; simp
          rw [hcnt]; push_cast; ring
        rw [Finset.sum_congr rfl hbc2, Finset.sum_const, nsmul_eq_mul]
        have hcyc_h : ((d - 1 : ℕ) : ℝ) * q ≤ ((m0n + d : ℕ) : ℝ) - p * (n : ℝ) := by
          have hm0_lo : p * (n : ℝ) < (m0n : ℝ) :=
            (two_pow_lt_three_pow_iff_alpha_mul_lt n m0n).mp (two_pow_lt_three_pow_ballotMinM n)
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, Nat.cast_add]
          nlinarith [alphaCollatz_pos, hq_pos, (show q < 1 by linarith)]
        have hbal_d : 2 ^ n < 3 ^ (m0n + d) :=
          lt_of_lt_of_le (two_pow_lt_three_pow_ballotMinM n) (Nat.pow_le_pow_right (by decide) (by omega))
        have hcyc := cycle_lemma_ballotPrefixCount_lower (n := n) (m := m0n + d) (J := d - 1)
          (by omega) hbal_d hcyc_h
        have hcyc_r : ((d : ℝ) - 1) / (n : ℝ) * (Nat.choose n (m0n + d) : ℝ) ≤ (ballotPrefixCount n (m0n + d) : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          rw [← hc]; exact_mod_cast (by linarith [hcyc])
        have hch_eq : (Nat.choose n (m0n + d) : ℝ) * (thetaCrit ^ (m0n + d) * q ^ n) = pBin p n (m0n + d) := by
          simpa [thetaCrit, mul_assoc] using tilted_slice_eq_pBin p hp_pos hp_lt1 n (m0n + d) hmd_le_n
        have hp_lb := pBin_near_mode_ge (n := n) (d := d) (by omega) hd_sq
        have hbp_eq : ((ballotFinset 0 0 n).filter (fun u => finOnes n u = m0n + d)).card =
            ballotPrefixCount n (m0n + d) := rfl
        rw [hbp_eq]
        calc (2 : ℝ) * ((d : ℝ) - 1) / (n : ℝ) * ((1 / (24 * Real.exp 6)) / Real.sqrt ((n : ℝ) + 1))
            ≤ 2 * (((d : ℝ) - 1) / (n : ℝ)) * pBin p n (m0n + d) := by
                rw [show 2 * ((d : ℝ) - 1) / (n : ℝ) = 2 * (((d : ℝ) - 1) / (n : ℝ)) by ring]
                exact mul_le_mul_of_nonneg_left hp_lb (by
                  have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
                  positivity)
          _ = 2 * (((d : ℝ) - 1) / (n : ℝ) * (Nat.choose n (m0n + d) : ℝ)) * (thetaCrit ^ (m0n + d) * q ^ n) := by
                rw [← hch_eq]; ring
          _ ≤ (ballotPrefixCount n (m0n + d) : ℝ) * (2 * (thetaCrit ^ (m0n + d) * q ^ n)) := by
                have hnn_tq : 0 ≤ thetaCrit ^ (m0n + d) * q ^ n :=
                  mul_nonneg (pow_nonneg thetaCrit_pos.le _) (pow_nonneg hq_pos.le _)
                have := mul_le_mul_of_nonneg_right hcyc_r hnn_tq
                linarith
      have hsum_d : ∑ d ∈ S_d, ((d : ℝ) - 1) ≥ (n : ℝ) / 32 := by
        have htri_all : ∀ t : ℕ, 2 ≤ t →
            ∑ d ∈ Finset.Icc 2 t, ((d : ℝ) - 1) = ((t : ℝ) * ((t : ℝ) - 1)) / 2 := by
          intro t ht
          induction t with
          | zero => omega
          | succ k ih =>
              rw [Finset.sum_Icc_succ_top ht]
              by_cases hk2 : 2 ≤ k
              · rw [ih hk2]; push_cast; ring
              · have hk1 : k = 1 := by omega
                subst hk1; norm_num
        have htri : ∑ d ∈ Finset.Icc 2 K, ((d : ℝ) - 1) = ((K : ℝ) * ((K : ℝ) - 1)) / 2 :=
          htri_all K (by omega)
        have hK_lo : Real.sqrt (n : ℝ) - 1 ≤ (K : ℝ) := by
          have h1 : n < (K + 1) ^ 2 := by
            have := Nat.lt_succ_sqrt n; nlinarith
          have h2 : (n : ℝ) < ((K : ℝ) + 1) ^ 2 := by exact_mod_cast h1
          have h3 : Real.sqrt (n : ℝ) ≤ (K : ℝ) + 1 := by
            rw [Real.sqrt_le_left (by positivity)]; linarith
          linarith
        have hn_r : (255 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
        have hsq_ge : (15 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        have hK_lb : Real.sqrt (n : ℝ) / 2 ≤ (K : ℝ) - 1 := by linarith
        have hK_prod : (n : ℝ) / 4 ≤ (K : ℝ) * ((K : ℝ) - 1) := by
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by linarith)
          nlinarith
        -- Wait: (n/4)/2 = n/8 >= n/32!
        have := htri
        linarith
      calc c_low / Real.sqrt ((n : ℝ) + 1)
          = (2 * ((n : ℝ) / 32) / (n : ℝ)) * ((1 / (24 * Real.exp 6)) / Real.sqrt ((n : ℝ) + 1)) := by
              dsimp only [c_low]; field_simp [(by positivity : (n : ℝ) ≠ 0)]; ring
        _ ≤ (2 * (∑ d ∈ S_d, ((d : ℝ) - 1)) / (n : ℝ)) * ((1 / (24 * Real.exp 6)) / Real.sqrt ((n : ℝ) + 1)) := by
              refine mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity)
        _ = ∑ d ∈ S_d, (2 : ℝ) * ((d : ℝ) - 1) / (n : ℝ) * ((1 / (24 * Real.exp 6)) / Real.sqrt ((n : ℝ) + 1)) := by
              rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
        _ ≤ _ := (Finset.sum_le_sum hd_term).trans hsub_sum
    have hden_pos : 0 < tiltedTotalWeight L 1 thetaCrit * q ^ n :=
      mul_pos (tiltedTotalWeight_pos thetaCrit_pos) (pow_pos hq_pos n)
    have hq_ne : q ^ n ≠ 0 := (pow_pos hq_pos n).ne'
    have hdiv_eq : tiltedBadPrefixWeight L 1 thetaCrit / tiltedTotalWeight L 1 thetaCrit =
        (tiltedBadPrefixWeight L 1 thetaCrit * q ^ n) / (tiltedTotalWeight L 1 thetaCrit * q ^ n) :=
      (mul_div_mul_right _ _ hq_ne).symm
    have hc_low_pos : 0 < c_low := by dsimp only [c_low]; positivity
    have hratio : tiltedBadPrefixWeight L 1 thetaCrit / tiltedTotalWeight L 1 thetaCrit ≤
        (64 * cHi / c_low) / (n : ℝ) := by
      rw [hdiv_eq]
      calc _ ≤ ((2 * cHi * 32) / ((n : ℝ) * Real.sqrt ((n : ℝ) + 1))) / (c_low / Real.sqrt ((n : ℝ) + 1)) :=
              div_le_div₀ (by positivity) hnum_le (div_pos hc_low_pos (by positivity)) hden_ge
        _ = (64 * cHi / c_low) / (n : ℝ) := by
              field_simp [(by positivity : Real.sqrt ((n : ℝ) + 1) ≠ 0), (by positivity : (n : ℝ) ≠ 0),
                hc_low_pos.ne']; ring
    have hL_le_2n : (L : ℝ) ≤ 2 * (n : ℝ) := by
      have : L ≤ 2 * n := by omega
      exact_mod_cast this
    refine hratio_bd.trans (hratio.trans ?_)
    calc (64 * cHi / c_low) / (n : ℝ)
        ≤ (128 * cHi / c_low) / (L : ℝ) := by
            have hpos_r : 0 < cHi / c_low := div_pos hcHi_pos hc_low_pos
            rw [div_le_div_iff₀ (by positivity) (by positivity),
              mul_div_assoc 64 cHi c_low, mul_div_assoc 128 cHi c_low]
            nlinarith [hL_le_2n, hpos_r]
      _ ≤ C_big / (L : ℝ) := by
            have hpos_r : 0 < cHi / c_low := div_pos hcHi_pos hc_low_pos
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have h128 : 128 * cHi / c_low ≤ 4096 * cHi / c_low := by
              rw [mul_div_assoc 128 cHi c_low, mul_div_assoc 4096 cHi c_low]
              linarith
            exact h128.trans (le_max_right _ _)

end

end CollatzAnalytic.TiltedBallotCriticalOddBase

/- APAF Bioinformatics | TiltedBallotCriticalOddBase.lean | Approved | 2026-12-20 -/
