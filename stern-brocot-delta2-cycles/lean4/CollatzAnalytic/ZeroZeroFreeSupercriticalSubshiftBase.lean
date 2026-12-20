/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Fib.Basic
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase
import CollatzAnalytic.BallotShellParsevalBase

/-!
# `00`-Free Supercritical Strict-Ballot Subshift & `mod 12` Lock (`#615` Base 4)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) the exact supercritical regime of the pure `r_i = 1` (`00`-free)
strict-ballot subshift `no00BallotFinset L ⊆ ballotFinset 0 0 L`:

1. **`double_r1_syracuse_mod12_lock` (`Side A`):**
   Every consecutive positive `3x + 1` run-pair step with `r₀ = r₁ = 1` forces
   `(Odd u₁ → q₁ % 12 = 1) ∧ (Even u₁ → q₁ % 12 = 11) ∧ ¬ (3 ∣ q₁)`.
2. **`no00_slice_card_le_choose` (`Side A`):**
   Exact inductive binomial bound `|{w ∈ no00Finset L : finOnes L w = m}| ≤ Nat.choose (m + 1) (L - m)`.
3. **`no00_band_card_exp_upper_bound` (`Side A`):**
   Elementary geometric-sum binomial bound at `x = 7 / 5` covering the entire linear band
   `100 * M ≤ 65 * L + 100`.
4. **`no00BallotFinset_fibonacci_lower_bound` and
   `no00_boundary_density_exponential_vanishing` (`Side A`, in
   `ZeroZeroFreeBoundarySpikeDecayBase`):**
   Supercritical Fibonacci lower bound (`1618 / 1000`) and exponential vanishing of
   boundary-slice density (`≤ C * (39 / 40) ^ L`).

Honest scope: applies strictly to the `00`-free (`r_i = 1`) subshift; does **not** cover
`000`-free (`r_i ≤ 2`, which remains subcritical with `DE-0267` spikes) or general `C_L^{aper}`.
-/

namespace CollatzAnalytic.ZeroZeroFreeSupercriticalSubshiftBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase

/-! ## 1. Definitions & Exact Double-`r=1` `mod 12` Syracuse Lock -/

/-- Pure `r_i = 1` (`00`-free) predicate on length-`L` parity words. -/
def IsZeroZeroFree (L : ℕ) (w : Fin L → Bool) : Prop :=
  ∀ i : Fin L, ∀ hi : i.val + 1 < L, w i = false → w ⟨i.val + 1, hi⟩ = true

/-- All `00`-free length-`L` words. -/
def no00Finset (L : ℕ) : Finset (Fin L → Bool) :=
  Finset.univ.filter (fun w => IsZeroZeroFree L w)

/-- Strict-ballot `00`-free words (`r_i = 1`). -/
def no00BallotFinset (L : ℕ) : Finset (Fin L → Bool) :=
  (ballotFinset 0 0 L).filter (fun w => IsZeroZeroFree L w)

/-- Minimal-`m` boundary slice of `no00BallotFinset L`. -/
def no00BoundaryFinset (L : ℕ) : Finset (Fin L → Bool) :=
  (no00BallotFinset L).filter (fun w => finOnes L w = ballotMinM L)

/-- **Theorem 4A (`0` Axioms, `Side A`):** Exact double-`r=1` `mod 12` Syracuse lock. -/
theorem double_r1_syracuse_mod12_lock {u₀ u₁ q₀ q₁ : ℕ}
    (hq₁ : Odd q₁)
    (hstep0 : 2 ^ (1 + u₁) * q₁ = 3 ^ u₀ * q₀ + 1)
    (hu₀ : 1 ≤ u₀) (_hu₁ : 1 ≤ u₁)
    (hr₁_exact : ¬ (4 ∣ (3 ^ u₁ * q₁ - 1))) :
    (Odd u₁ → q₁ % 12 = 1) ∧ (Even u₁ → q₁ % 12 = 11) ∧ ¬ (3 ∣ q₁) := by
  have h3_dvd : 3 ∣ (3 ^ u₀ * q₀) := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) q₀
  have hmod3 : q₁ % 3 = if Odd u₁ then 1 else 2 := by
    have h2pow : ∀ k : ℕ, 2 ^ k % 3 = if Even k then 1 else 2 := fun k => by
      induction k with
      | zero => norm_num
      | succ j ih =>
          rw [pow_succ]
          by_cases he : Even j
          · have hne : ¬ Even (j + 1) := by rcases he with ⟨t, ht⟩; rintro ⟨s, hs⟩; omega
            simp only [he, ↓reduceIte] at ih; simp only [hne, ↓reduceIte]; omega
          · have he' : Even (j + 1) := by
              rw [Nat.not_even_iff_odd] at he; rcases he with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
            simp only [he, ↓reduceIte] at ih; simp only [he', ↓reduceIte]; omega
    have h1 := Nat.mul_mod (2 ^ (1 + u₁)) q₁ 3
    have h2 : (3 ^ u₀ * q₀ + 1) % 3 = 1 := by rcases h3_dvd with ⟨t, ht⟩; omega
    rw [hstep0] at h1
    have hp := h2pow (1 + u₁)
    have hqm : q₁ % 3 < 3 := Nat.mod_lt q₁ (by decide)
    by_cases ho : Odd u₁
    · have he1 : Even (1 + u₁) := by rcases ho with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
      simp only [he1, ↓reduceIte] at hp; rw [hp, h2] at h1
      simp only [ho, ↓reduceIte]; omega
    · have hne1 : ¬ Even (1 + u₁) := by
        rw [Nat.not_odd_iff_even] at ho; rcases ho with ⟨t, ht⟩; rintro ⟨s, hs⟩; omega
      simp only [hne1, ↓reduceIte] at hp; rw [hp, h2] at h1
      simp only [ho, ↓reduceIte]
      interval_cases hq3 : q₁ % 3
      · norm_num at h1
      · norm_num at h1
      · rfl
  have hmod4 : q₁ % 4 = if Odd u₁ then 1 else 3 := by
    have h3m : ∀ k : ℕ, 3 ^ k % 4 = if Even k then 1 else 3 := fun k => by
      induction k with
      | zero => norm_num
      | succ j ih =>
          rw [pow_succ]
          by_cases he : Even j
          · have hne : ¬ Even (j + 1) := by rcases he with ⟨t, ht⟩; rintro ⟨s, hs⟩; omega
            simp only [he, ↓reduceIte] at ih; simp only [hne, ↓reduceIte]; omega
          · have he' : Even (j + 1) := by
              rw [Nat.not_even_iff_odd] at he; rcases he with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
            simp only [he, ↓reduceIte] at ih; simp only [he', ↓reduceIte]; omega
    have hq_mod4 : q₁ % 4 = 1 ∨ q₁ % 4 = 3 := by rcases hq₁ with ⟨t, ht⟩; omega
    have h3u := h3m u₁
    have hpos : 1 ≤ 3 ^ u₁ * q₁ := by
      have : 1 ≤ q₁ := by rcases hq₁ with ⟨t, ht⟩; omega
      nlinarith [Nat.one_le_pow u₁ 3 (by decide)]
    have hnot4 : (3 ^ u₁ * q₁) % 4 ≠ 1 := by
      intro hm1; apply hr₁_exact; omega
    have hm := Nat.mul_mod (3 ^ u₁) q₁ 4
    have h3m_lt : (3 ^ u₁ * q₁) % 4 < 4 := Nat.mod_lt _ (by decide)
    by_cases ho : Odd u₁
    · have hne : ¬ Even u₁ := Nat.not_even_iff_odd.mpr ho
      simp only [hne, ↓reduceIte] at h3u; rw [h3u] at hm
      simp only [ho, ↓reduceIte]
      rcases hq_mod4 with hq1 | hq3
      · exact hq1
      · rw [hq3] at hm; norm_num at hm; exact absurd hm hnot4
    · have he : Even u₁ := Nat.not_odd_iff_even.mp ho
      simp only [he, ↓reduceIte] at h3u; rw [h3u] at hm
      simp only [ho, ↓reduceIte]
      rcases hq_mod4 with hq1 | hq3
      · rw [hq1] at hm; norm_num at hm; exact absurd hm hnot4
      · exact hq3
  refine ⟨fun ho => ?_, fun he => ?_, ?_⟩
  · simp only [ho, ↓reduceIte] at hmod3 hmod4; omega
  · have hno : ¬ Odd u₁ := Nat.not_odd_iff_even.mpr he
    simp only [hno, ↓reduceIte] at hmod3 hmod4; omega
  · by_cases ho : Odd u₁ <;> simp only [ho, ↓reduceIte] at hmod3 <;> omega

/-! ## 2. Exact Fibonacci Count & Gap-Encoding Binomial Bound -/

/-- Exact recursive identity: `|no00Finset L| = Nat.fib (L + 2)`. -/
lemma no00Finset_card_eq_fib : ∀ L : ℕ, (no00Finset L).card = Nat.fib (L + 2) := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
      match L with
      | 0 =>
          have : (no00Finset 0).card = 1 := by
            have : no00Finset 0 = Finset.univ := by ext w; simp [no00Finset, IsZeroZeroFree]
            rw [this]; simp
          rw [this]; rfl
      | 1 =>
          have : no00Finset 1 = Finset.univ := by
            ext w; simp only [no00Finset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            intro i hi; omega
          rw [this]; rw [Finset.card_univ, Fintype.card_fun]; simp [Nat.fib]
      | n + 2 =>
          let s1 := (no00Finset (n + 2)).filter (fun w => w 0 = true)
          let s0 := (no00Finset (n + 2)).filter (fun w => w 0 = false)
          have hcard : (no00Finset (n + 2)).card = s1.card + s0.card := by
            have h := Finset.card_filter_add_card_filter_not (s := no00Finset (n + 2)) (p := fun w => w 0 = true)
            have h0 : (no00Finset (n + 2)).filter (fun w => ¬ (w 0 = true)) = s0 := by ext w; simp [s0]
            rw [h0] at h; exact h.symm
          have hs1 : s1.card = (no00Finset (n + 1)).card := by
            refine Finset.card_bij (fun w _ i => w i.succ) ?_ ?_ ?_
            · intro w hw; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi hz => ?_⟩
              have := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 i.succ (by dsimp; omega) hz
              exact this
            · intro w₁ h₁ w₂ h₂ heq
              funext i; cases i using Fin.cases with
              | zero => rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
              | succ j => exact congrFun heq j
            · intro u hu
              refine ⟨consWord true u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩,
                by funext i; rfl⟩
              intro i hi hz
              cases i using Fin.cases with
              | zero => simp [consWord] at hz
              | succ j =>
                  have := (Finset.mem_filter.mp hu).2 j (by dsimp at hi ⊢; omega) (by simpa [consWord] using hz)
                  exact this
          have hs0 : s0.card = (no00Finset n).card := by
            refine Finset.card_bij (fun w _ i => w i.succ.succ) ?_ ?_ ?_
            · intro w hw; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi hz => ?_⟩
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 i.succ.succ (by dsimp; omega) hz
            · intro w₁ h₁ w₂ h₂ heq
              funext i; cases i using Fin.cases with
              | zero => rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
              | succ j =>
                  cases j using Fin.cases with
                  | zero =>
                      have h1_t := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2 0 (by dsimp; omega) (Finset.mem_filter.mp h₁).2
                      have h2_t := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2 0 (by dsimp; omega) (Finset.mem_filter.mp h₂).2
                      exact h1_t.trans h2_t.symm
                  | succ r => exact congrFun heq r
            · intro u hu
              refine ⟨consWord false (consWord true u),
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩,
                by funext i; rfl⟩
              intro i hi hz
              cases i using Fin.cases with
              | zero => rfl
              | succ j =>
                  cases j using Fin.cases with
                  | zero =>
                      have hcons0 : consWord false (consWord true u) (Fin.succ 0) = true := rfl
                      rw [hcons0] at hz; cases hz
                  | succ r =>
                      have hfin := (Finset.mem_filter.mp hu).2 r (by dsimp at hi ⊢; omega) (by simpa [consWord] using hz)
                      simpa [consWord] using hfin
          rw [hcard, hs1, hs0, ih (n + 1) (by omega), ih n (by omega)]
          conv_rhs => rw [show n + 2 + 2 = (n + 2) + 2 by omega, Nat.fib_add_two]
          rw [add_comm]

/-- **Theorem 4B (`0` Axioms, `Side A`):** Exact combinatorial bound on every `m`-slice of
`no00Finset L`: `|{w ∈ no00Finset L : finOnes L w = m}| ≤ Nat.choose (m + 1) (L - m)`. -/
theorem no00_slice_card_le_choose :
    ∀ L m : ℕ, ((no00Finset L).filter (fun w => finOnes L w = m)).card ≤ Nat.choose (m + 1) (L - m) := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
      intro m
      match L with
      | 0 =>
          by_cases hm : m = 0
          · subst hm
            exact (Finset.card_filter_le _ _).trans (by
              have : no00Finset 0 = Finset.univ := by ext w; simp [no00Finset, IsZeroZeroFree]
              rw [this]; simp)
          · have hem : (no00Finset 0).filter (fun w => finOnes 0 w = m) = ∅ := by
              ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨_, h⟩; change 0 = m at h; exact hm h.symm
            rw [hem]; simp
      | 1 =>
          by_cases hm : m ≤ 1
          · interval_cases m
            · have : ((no00Finset 1).filter (fun w => finOnes 1 w = 0)).card ≤ (Finset.univ.filter (fun w : Fin 1 → Bool => w 0 = false)).card :=
                Finset.card_le_card fun w hw => by
                  have h0 := (Finset.mem_filter.mp hw).2
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  cases hb : w 0
                  · rfl
                  · exfalso; unfold finOnes at h0
                    rw [onesTotal_succ, show onesTotal 0 (extWord 1 w) = 0 from rfl,
                      show extWord 1 w 0 = true by simp [extWord, hb]] at h0; simp at h0
              have hc1 : (Finset.univ.filter (fun w : Fin 1 → Bool => w 0 = false)).card = 1 := by
                have heq : Finset.univ.filter (fun w : Fin 1 → Bool => w 0 = false) = {fun _ => false} := by
                  ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                  constructor
                  · intro h; funext i; fin_cases i; exact h
                  · intro h; rw [h]
                rw [heq]; simp
              rw [hc1] at this; simpa using this
            · have heq : (no00Finset 1).filter (fun w => finOnes 1 w = 1) ⊆ {fun _ => true} := by
                intro w hw; simp only [Finset.mem_singleton]; funext i; fin_cases i
                have h0 := (Finset.mem_filter.mp hw).2
                cases hb : w 0
                · exfalso; unfold finOnes at h0
                  rw [onesTotal_succ, show onesTotal 0 (extWord 1 w) = 0 from rfl] at h0
                  have he0 : extWord 1 w 0 = false := by simp [extWord, hb]
                  rw [he0] at h0; simp at h0
                · exact hb
              exact (Finset.card_le_card heq).trans (by simp)
          · have hem : (no00Finset 1).filter (fun w => finOnes 1 w = m) = ∅ := by
              ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨_, h⟩; unfold finOnes at h
              rw [onesTotal_succ, show onesTotal 0 (extWord 1 w) = 0 from rfl] at h
              cases hb : extWord 1 w 0 <;> rw [hb] at h <;> simp at h <;> omega
            rw [hem]; simp
      | n + 2 =>
          let s1 := ((no00Finset (n + 2)).filter (fun w => finOnes (n + 2) w = m)).filter (fun w => w 0 = true)
          let s0 := ((no00Finset (n + 2)).filter (fun w => finOnes (n + 2) w = m)).filter (fun w => w 0 = false)
          have hcard : ((no00Finset (n + 2)).filter (fun w => finOnes (n + 2) w = m)).card = s1.card + s0.card := by
            have h := Finset.card_filter_add_card_filter_not
              (s := (no00Finset (n + 2)).filter (fun w => finOnes (n + 2) w = m)) (p := fun w => w 0 = true)
            have h0 : ((no00Finset (n + 2)).filter (fun w => finOnes (n + 2) w = m)).filter (fun w => ¬ (w 0 = true)) = s0 := by
              ext w; simp [s0]
            rw [h0] at h; exact h.symm
          by_cases hm0 : m = 0
          · subst hm0
            have h1 : s1 = ∅ := by
              ext w; simp only [s1, Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨⟨_, hm⟩, hb⟩
              have hge : 1 ≤ finOnes (n + 2) w := by
                have hs : w = consWord (w 0) (fun i => w i.succ) := by funext i; cases i using Fin.cases <;> rfl
                rw [hs, finOnes, onesTotal_extWord_cons_succ, hb]; simp
              omega
            have h0 : s0 = ∅ := by
              ext w; simp only [s0, Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨⟨hno, hm⟩, hb⟩
              have hw1 : w 1 = true := (Finset.mem_filter.mp hno).2 0 (by dsimp; omega) hb
              have hge : 1 ≤ finOnes (n + 2) w := by
                have hs : w = consWord (w 0) (consWord (w 1) (fun i => w i.succ.succ)) := by
                  funext i; cases i using Fin.cases with
                  | zero => rfl
                  | succ j => cases j using Fin.cases <;> rfl
                rw [hs, finOnes, onesTotal_extWord_cons_succ, onesTotal_extWord_cons_succ, hw1]
                cases w 0 <;> simp
              omega
            rw [hcard, h1, h0]; simp
          · have hm_pos : 1 ≤ m := by omega
            have hs1_le : s1.card ≤ ((no00Finset (n + 1)).filter (fun u => finOnes (n + 1) u = m - 1)).card := by
              refine Finset.card_le_card_of_injOn (fun w i => w i.succ) ?_ ?_
              · intro w hw
                rcases Finset.mem_filter.mp hw with ⟨hwm, hb⟩
                rcases Finset.mem_filter.mp hwm with ⟨hno, hm_eq⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi hz =>
                  (Finset.mem_filter.mp hno).2 i.succ (by dsimp; omega) hz⟩, ?_⟩
                have hs : w = consWord (w 0) (fun i => w i.succ) := by funext i; cases i using Fin.cases <;> rfl
                have htot : finOnes (n + 2) w = 1 + finOnes (n + 1) (fun i => w i.succ) := by
                  conv_lhs => rw [hs]
                  unfold finOnes; rw [onesTotal_extWord_cons_succ, hb]; simp
                exact Nat.eq_sub_of_add_eq' (show 1 + finOnes (n + 1) (fun i => w i.succ) = m by
                  rw [← htot, hm_eq])
              · intro w₁ h₁ w₂ h₂ heq
                funext i; cases i using Fin.cases with
                | zero => rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
                | succ j => exact congrFun heq j
            have hs0_le : s0.card ≤ ((no00Finset n).filter (fun u => finOnes n u = m - 1)).card := by
              refine Finset.card_le_card_of_injOn (fun w i => w i.succ.succ) ?_ ?_
              · intro w hw
                rcases Finset.mem_filter.mp hw with ⟨hwm, hb⟩
                rcases Finset.mem_filter.mp hwm with ⟨hno, hm_eq⟩
                have hw1 : w 1 = true := (Finset.mem_filter.mp hno).2 0 (by dsimp; omega) hb
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi hz =>
                  (Finset.mem_filter.mp hno).2 i.succ.succ (by dsimp; omega) hz⟩, ?_⟩
                have hs : w = consWord (w 0) (consWord (w 1) (fun i => w i.succ.succ)) := by
                  funext i; cases i using Fin.cases with
                  | zero => rfl
                  | succ j => cases j using Fin.cases <;> rfl
                have htot : finOnes (n + 2) w = 1 + finOnes n (fun i => w i.succ.succ) := by
                  conv_lhs => rw [hs]
                  unfold finOnes; rw [onesTotal_extWord_cons_succ, onesTotal_extWord_cons_succ, hb, hw1]; simp
                exact Nat.eq_sub_of_add_eq' (show 1 + finOnes n (fun i => w i.succ.succ) = m by
                  rw [← htot, hm_eq])
              · intro w₁ h₁ w₂ h₂ heq
                funext i; cases i using Fin.cases with
                | zero => rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
                | succ j =>
                    cases j using Fin.cases with
                    | zero =>
                        have h1_t := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2 0 (by dsimp; omega) (Finset.mem_filter.mp h₁).2
                        have h2_t := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2 0 (by dsimp; omega) (Finset.mem_filter.mp h₂).2
                        exact h1_t.trans h2_t.symm
                    | succ r => exact congrFun heq r
            have hih1 := ih (n + 1) (by omega) (m - 1)
            have hih0 := ih n (by omega) (m - 1)
            by_cases hle : m ≤ n + 1
            · have hpas : Nat.choose m (n + 2 - m) + Nat.choose m (n + 1 - m) = Nat.choose (m + 1) (n + 2 - m) := by
                rw [show n + 2 - m = (n + 1 - m) + 1 by omega, add_comm, ← Nat.choose_succ_succ]
              have heq1 : n + 1 - (m - 1) = n + 2 - m := by omega
              have heq0 : n - (m - 1) = n + 1 - m := by omega
              have hm_eq : m - 1 + 1 = m := by omega
              rw [hm_eq, heq1] at hih1
              rw [hm_eq, heq0] at hih0
              omega
            · have hm_gt : n + 1 < m := by omega
              have hs0_empty : s0 = ∅ := by
                ext w; simp only [s0, Finset.mem_filter, Finset.notMem_empty, iff_false]
                rintro ⟨⟨_, hm_eq⟩, hb⟩
                have hle_n1 : finOnes (n + 2) w ≤ n + 1 := by
                  have hs : w = consWord (w 0) (fun i => w i.succ) := by funext i; cases i using Fin.cases <;> rfl
                  have htot : finOnes (n + 2) w = finOnes (n + 1) (fun i => w i.succ) := by
                    conv_lhs => rw [hs]
                    unfold finOnes; rw [onesTotal_extWord_cons_succ, hb]; simp
                  have hbd : ∀ k (f : ℕ → Bool), onesTotal k f ≤ k := fun k f => by
                    induction k with
                    | zero => rfl
                    | succ j ih =>
                        rw [onesTotal_succ]; cases f j <;> simp <;> omega
                  rw [htot]; exact hbd (n + 1) _
                omega
              have heq1 : n + 1 - (m - 1) = n + 2 - m := by omega
              have hm_eq : m - 1 + 1 = m := by omega
              rw [hm_eq, heq1] at hih1
              have hch_le : Nat.choose m (n + 2 - m) ≤ Nat.choose (m + 1) (n + 2 - m) :=
                Nat.choose_le_choose _ (Nat.le_succ m)
              rw [hcard, hs0_empty, Finset.card_empty, add_zero]; omega

/-! ## 3. Geometric-Sum Binomial Band Bound & Fibonacci Lower Bound -/

/-- Exact Fibonacci lower bound: `(1618 / 1000 : ℝ) ^ n ≤ 2 * (Nat.fib (n + 2) : ℝ)`. -/
lemma fib_lower_bound_161 : ∀ n : ℕ, (1618 / 1000 : ℝ) ^ n ≤ 2 * (Nat.fib (n + 2) : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      match n with
      | 0 => norm_num [Nat.fib]
      | 1 => norm_num [Nat.fib]
      | k + 2 =>
          have h1 := ih (k + 1) (by omega)
          have h0 := ih k (by omega)
          have hfib : (Nat.fib (k + 4) : ℝ) = (Nat.fib (k + 3) : ℝ) + (Nat.fib (k + 2) : ℝ) := by
            exact_mod_cast (by rw [show k + 4 = (k + 2) + 2 by omega, Nat.fib_add_two]; ring)
          have hpow : (1618 / 1000 : ℝ) ^ (k + 2) ≤ (1618 / 1000 : ℝ) ^ (k + 1) + (1618 / 1000 : ℝ) ^ k := by
            rw [pow_succ, pow_succ]
            have hnn : 0 ≤ (1618 / 1000 : ℝ) ^ k := by positivity
            nlinarith
          linarith

/-- Elementary slope bound `19 * ballotMinM t ≤ 12 * t + 19` (`2 ^ 19 < 3 ^ 12`). -/
lemma ballotMinM_le_twelve_nineteenths (t : ℕ) : 19 * ballotMinM t ≤ 12 * t + 19 := by
  by_contra h; push Not at h
  have h1 : 3 ^ (19 * (ballotMinM t - 1)) ≤ 2 ^ (19 * t) := by
    rw [mul_comm 19 (ballotMinM t - 1), mul_comm 19 t, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (three_pow_pred_ballotMinM_le_two_pow t) 19
  have h2 : 2 ^ (19 * t) < 3 ^ (12 * t) := by
    by_cases ht0 : t = 0
    · subst ht0
      have hm1 : ballotMinM 0 = 1 :=
        le_antisymm (ballotMinM_le_of_lt (by norm_num)) (ballotMinM_pos 0)
      omega
    · rw [pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left (by decide : 2 ^ 19 < 3 ^ 12) ht0
  have hlt : 19 * (ballotMinM t - 1) < 12 * t :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (lt_of_le_of_lt h1 h2)
  have hp := ballotMinM_pos t
  omega

/-- Geometric-sum bound for `∑_{m ≤ M} |{w ∈ no00Finset L : finOnes L w = m}|` at `t = 4 / 3`. -/
lemma no00_band_card_le_geom (L M : ℕ) :
    (((no00Finset L).filter (fun w => finOnes L w ≤ M)).card : ℝ) ≤
      4 * (28 / 9 : ℝ) ^ M * (3 / 4 : ℝ) ^ L := by
  have hpart : ((no00Finset L).filter (fun w => finOnes L w ≤ M)).card =
      ∑ m ∈ Finset.range (M + 1), ((no00Finset L).filter (fun w => finOnes L w = m)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]; constructor
      · rintro ⟨hw, hle⟩; exact ⟨finOnes L w, by omega, hw, rfl⟩
      · rintro ⟨m, hm, hw, rfl⟩; exact ⟨hw, by omega⟩
    · intro a _ b _ hab; show Disjoint _ _; rw [Finset.disjoint_left]; intro w ha hb
      have h1 : finOnes L w = a := (Finset.mem_filter.mp ha).2
      have h2 : finOnes L w = b := (Finset.mem_filter.mp hb).2
      exact hab (h1.symm.trans h2)
  rw [hpart]; push_cast
  have heach : ∀ m : ℕ, (Nat.choose (m + 1) (L - m) : ℝ) ≤
      (7 / 3 : ℝ) * (28 / 9 : ℝ) ^ m * (3 / 4 : ℝ) ^ L := fun m => by
    by_cases hmL : m ≤ L
    · have hbin : (4 / 3 : ℝ) ^ (L - m) * (Nat.choose (m + 1) (L - m) : ℝ) ≤ (7 / 3 : ℝ) ^ (m + 1) := by
        by_cases hle : L - m ≤ m + 1
        · have hexp : ((4 / 3 : ℝ) + 1) ^ (m + 1) =
              ∑ k ∈ Finset.range (m + 2), (4 / 3 : ℝ) ^ k * 1 ^ (m + 1 - k) * (Nat.choose (m + 1) k : ℝ) :=
            add_pow (4 / 3 : ℝ) 1 (m + 1)
          have hterm := Finset.single_le_sum
            (f := fun k => (4 / 3 : ℝ) ^ k * 1 ^ (m + 1 - k) * (Nat.choose (m + 1) k : ℝ))
            (fun k _ => by positivity) (Finset.mem_range.mpr (by omega : L - m < m + 2))
          rw [show (4 / 3 : ℝ) + 1 = 7 / 3 by norm_num] at hexp
          simpa [one_pow, mul_one] using hterm.trans_eq hexp.symm
        · rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < L - m)]; simp; positivity
      have hdiv := (le_div_iff₀' (by positivity : (0 : ℝ) < (4 / 3 : ℝ) ^ (L - m))).mpr hbin
      rw [pow_succ'] at hdiv
      have hrat : (7 / 3 : ℝ) ^ m / (4 / 3 : ℝ) ^ (L - m) = (28 / 9 : ℝ) ^ m * (3 / 4 : ℝ) ^ L := by
        have h43sub : (4 / 3 : ℝ) ^ (L - m) ≠ 0 := by positivity
        field_simp [h43sub]
        have hprod : (3 / 4 : ℝ) ^ L * (4 / 3 : ℝ) ^ (L - m) = (3 / 4 : ℝ) ^ m := by
          have h34L : (3 / 4 : ℝ) ^ L = (3 / 4 : ℝ) ^ (L - m) * (3 / 4 : ℝ) ^ m := by
            rw [← pow_add, Nat.sub_add_cancel hmL]
          rw [h34L, show (3 / 4 : ℝ) ^ (L - m) * (3 / 4 : ℝ) ^ m * (4 / 3 : ℝ) ^ (L - m) =
              ((3 / 4 : ℝ) ^ (L - m) * (4 / 3 : ℝ) ^ (L - m)) * (3 / 4 : ℝ) ^ m by ring,
            ← mul_pow]; norm_num
        symm
        calc (4 / 3 : ℝ) ^ (L - m) * (28 / 9 : ℝ) ^ m * (3 / 4 : ℝ) ^ L
            = (28 / 9 : ℝ) ^ m * ((3 / 4 : ℝ) ^ L * (4 / 3 : ℝ) ^ (L - m)) := by ring
          _ = (28 / 9 : ℝ) ^ m * (3 / 4 : ℝ) ^ m := by rw [hprod]
          _ = ((28 / 9 : ℝ) * (3 / 4 : ℝ)) ^ m := (mul_pow _ _ _).symm
          _ = (7 / 3 : ℝ) ^ m := by norm_num
      calc (Nat.choose (m + 1) (L - m) : ℝ)
          ≤ (7 / 3 : ℝ) * ((7 / 3 : ℝ) ^ m / (4 / 3 : ℝ) ^ (L - m)) := by
              rw [← mul_div_assoc]; exact hdiv
        _ = (7 / 3 : ℝ) * (28 / 9 : ℝ) ^ m * (3 / 4 : ℝ) ^ L := by rw [hrat]; ring
    · rw [show L - m = 0 by omega, Nat.choose_zero_right, Nat.cast_one]
      have hge1 : (1 : ℝ) ≤ (28 / 9 : ℝ) ^ m * (3 / 4 : ℝ) ^ L := by
        calc (1 : ℝ)
            ≤ ((28 / 9 : ℝ) * (3 / 4 : ℝ)) ^ L := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ (28 / 9 : ℝ) * (3 / 4 : ℝ))
          _ = (28 / 9 : ℝ) ^ L * (3 / 4 : ℝ) ^ L := mul_pow _ _ _
          _ ≤ (28 / 9 : ℝ) ^ m * (3 / 4 : ℝ) ^ L :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      have : (0 : ℝ) ≤ (28 / 9 : ℝ) ^ m * (3 / 4 : ℝ) ^ L := by positivity
      linarith
  have hsum_le : ∑ m ∈ Finset.range (M + 1), (((no00Finset L).filter (fun w => finOnes L w = m)).card : ℝ) ≤
      (7 / 3 : ℝ) * (3 / 4 : ℝ) ^ L * ∑ m ∈ Finset.range (M + 1), (28 / 9 : ℝ) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have hch : (((no00Finset L).filter (fun w => finOnes L w = m)).card : ℝ) ≤
        (Nat.choose (m + 1) (L - m) : ℝ) := by exact_mod_cast no00_slice_card_le_choose L m
    linarith [heach m]
  have hgeom : ∑ m ∈ Finset.range (M + 1), (28 / 9 : ℝ) ^ m ≤ (28 / 19 : ℝ) * (28 / 9 : ℝ) ^ M := by
    have hg : (∑ m ∈ Finset.range (M + 1), (28 / 9 : ℝ) ^ m) * ((28 / 9 : ℝ) - 1) =
        (28 / 9 : ℝ) ^ (M + 1) - 1 := geom_sum_mul (28 / 9 : ℝ) (M + 1)
    rw [show (28 / 9 : ℝ) - 1 = 19 / 9 by norm_num, pow_succ'] at hg
    linarith
  calc ∑ m ∈ Finset.range (M + 1), (((no00Finset L).filter (fun w => finOnes L w = m)).card : ℝ)
      ≤ (7 / 3 : ℝ) * (3 / 4 : ℝ) ^ L * ((28 / 19 : ℝ) * (28 / 9 : ℝ) ^ M) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ = (196 / 57 : ℝ) * (28 / 9 : ℝ) ^ M * (3 / 4 : ℝ) ^ L := by ring
    _ ≤ 4 * (28 / 9 : ℝ) ^ M * (3 / 4 : ℝ) ^ L := by
        have : (0 : ℝ) ≤ (28 / 9 : ℝ) ^ M * (3 / 4 : ℝ) ^ L := by positivity
        linarith

/-- **Theorem 4C (`0` Axioms, `Side A`):** Linear-band exponential upper bound on `no00Finset L`
for `100 * M ≤ 65 * L + 100`. -/
theorem no00_band_card_exp_upper_bound {L M : ℕ} (h : 100 * M ≤ 65 * L + 100) :
    (((no00Finset L).filter (fun w => finOnes L w ≤ M)).card : ℝ) ≤ 13 * (157 / 100 : ℝ) ^ L := by
  have hpow100 : ((28 / 9 : ℝ) ^ M * (3 / 4 : ℝ) ^ L) ^ 100 ≤
      ((28 / 9 : ℝ) * (157 / 100 : ℝ) ^ L) ^ 100 := by
    have hm_le : (28 / 9 : ℝ) ^ (100 * M) ≤ (28 / 9 : ℝ) ^ (65 * L + 100) :=
      pow_le_pow_right₀ (by norm_num) h
    have hbase : (28 / 9 : ℝ) ^ 65 * (3 / 4 : ℝ) ^ 100 ≤ (157 / 100 : ℝ) ^ 100 := by norm_num
    calc ((28 / 9 : ℝ) ^ M * (3 / 4 : ℝ) ^ L) ^ 100
        = (28 / 9 : ℝ) ^ (100 * M) * (3 / 4 : ℝ) ^ (100 * L) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm M 100, mul_comm L 100]
      _ ≤ (28 / 9 : ℝ) ^ (65 * L + 100) * (3 / 4 : ℝ) ^ (100 * L) :=
            mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = (28 / 9 : ℝ) ^ 100 * ((28 / 9 : ℝ) ^ 65 * (3 / 4 : ℝ) ^ 100) ^ L := by
            rw [pow_add, mul_pow, ← pow_mul, ← pow_mul]; ring
      _ ≤ (28 / 9 : ℝ) ^ 100 * ((157 / 100 : ℝ) ^ 100) ^ L :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase L) (by positivity)
      _ = ((28 / 9 : ℝ) * (157 / 100 : ℝ) ^ L) ^ 100 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring
  have hroot : (28 / 9 : ℝ) ^ M * (3 / 4 : ℝ) ^ L ≤ (28 / 9 : ℝ) * (157 / 100 : ℝ) ^ L := by
    by_contra hgt; push Not at hgt
    linarith [pow_lt_pow_left₀ hgt (by positivity) (by decide : 100 ≠ 0)]
  calc (((no00Finset L).filter (fun w => finOnes L w ≤ M)).card : ℝ)
      ≤ 4 * ((28 / 9 : ℝ) ^ M * (3 / 4 : ℝ) ^ L) := by
          linarith [no00_band_card_le_geom L M]
    _ ≤ 4 * ((28 / 9 : ℝ) * (157 / 100 : ℝ) ^ L) :=
          mul_le_mul_of_nonneg_left hroot (by norm_num)
    _ ≤ 13 * (157 / 100 : ℝ) ^ L := by
          have : (0 : ℝ) ≤ (157 / 100 : ℝ) ^ L := by positivity
          linarith

/-- Elementary Fibonacci submultiplicativity: `fib (a + 1) * fib (b + 2) ≤ fib (a + b + 2)`. -/
lemma fib_mul_le_fib_add (a b : ℕ) :
    Nat.fib (a + 1) * Nat.fib (b + 2) ≤ Nat.fib (a + b + 2) := by
  have h := Nat.fib_add a (b + 1)
  rw [show a + (b + 1) + 1 = a + b + 2 by omega] at h
  rw [h]; exact Nat.le_add_left _ _


end

end CollatzAnalytic.ZeroZeroFreeSupercriticalSubshiftBase

/- APAF Bioinformatics | ZeroZeroFreeSupercriticalSubshiftBase.lean | Approved | 2026-12-20 -/
