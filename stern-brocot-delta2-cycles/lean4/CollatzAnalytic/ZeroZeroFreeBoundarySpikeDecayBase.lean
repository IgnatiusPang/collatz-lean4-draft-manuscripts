/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ZeroZeroFreeSupercriticalSubshiftBase
import CollatzAnalytic.BallotShellParsevalBase
import CollatzAnalytic.PrunedBoundaryParityWaveBase

/-!
# `00`-Free Supercritical Lower Bound, Band Escape, & Boundary-Spike Decay (`#615` Base 5)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) on the pure `r_i = 1` (`00`-free) strict-ballot subshift:

1. **`no00BallotFinset_fibonacci_lower_bound` (`Side A`):**
   Prefix `1^(19*R)` union bound via `Nat.fib_add` giving
   `∃ c₀ > 0, ∀ L ≥ 2, c₀ * (1618 / 1000 : ℝ) ^ L ≤ (no00BallotFinset L).card`.
2. **`no00_boundary_density_exponential_vanishing` (`Side A`):**
   `∃ C > 0, ∀ L ≥ 2, ((no00BoundaryFinset L).card : ℝ) / (no00BallotFinset L).card ≤ C * (39 / 40 : ℝ) ^ L`
   (using `(157 / 100) / (1618 / 1000) = 785 / 809 ≤ 39 / 40`).
3. **`no00_linear_boundary_band_exponential_vanishing` (`Side A`):**
   Extends exponential vanishing to the full linear boundary band
   `finOnes L w ≤ ballotMinM L + L / 100`.
4. **`no00_boundary_slice_fourier_uniform_exponential_vanishing` (`Side A`):**
   For **every** frequency `r : ZMod (2 ^ L)` (including `DE-0267`'s permanent boundary spikes
   `r = 3^{m_0 - 4}`!), the normalised boundary-slice Fourier contribution on `no00BallotFinset L`
   vanishes uniformly and exponentially (`≤ C * (39 / 40) ^ L`), resolving `DE-0267` on the
   `00`-free subshift.

Honest scope: applies strictly to `00`-free (`r_i = 1`); does **not** cover `000`-free
(`r_i ≤ 2`, which remains subcritical with `DE-0267` spikes) or general `C_L^{aper}`.
-/

namespace CollatzAnalytic.ZeroZeroFreeBoundarySpikeDecayBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.ZeroZeroFreeSupercriticalSubshiftBase

/-- **Theorem 4D (`0` Axioms, `Side A`):** Supercritical Fibonacci lower bound on
`no00BallotFinset L` with base `1618 / 1000` (`(157 / 100) / (1618 / 1000) = 785 / 809 ≤ 39 / 40`). -/
theorem no00BallotFinset_fibonacci_lower_bound :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ L : ℕ, 2 ≤ L →
      c₀ * (1618 / 1000 : ℝ) ^ L ≤ ((no00BallotFinset L).card : ℝ) := by
  obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4000)
    (by norm_num : (9 / 10 : ℝ) < 1)
  set K : ℕ := 19 * R
  have hbig : ∀ L : ℕ, K ≤ L → (1 / 4 : ℝ) * (1618 / 1000 : ℝ)⁻¹ ^ K * (1618 / 1000 : ℝ) ^ L ≤
      ((no00BallotFinset L).card : ℝ) := fun L hKL => by
    let pref1K : Finset (Fin L → Bool) := (no00Finset L).filter (fun w => ∀ i : Fin L, i.val < K → w i = true)
    have hpref_card : pref1K.card = Nat.fib (L - K + 2) := by
      rw [← no00Finset_card_eq_fib (L - K)]
      refine Finset.card_bij (fun w _ i => w ⟨K + i.val, by omega⟩) ?_ ?_ ?_
      · intro w hw; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi hz =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 ⟨K + i.val, by omega⟩ (by dsimp; omega) hz⟩
      · intro w₁ h₁ w₂ h₂ heq
        funext i; by_cases hi : i.val < K
        · rw [(Finset.mem_filter.mp h₁).2 i hi, (Finset.mem_filter.mp h₂).2 i hi]
        · simpa [show K + (i.val - K) = i.val by omega] using congrFun heq ⟨i.val - K, by omega⟩
      · intro u hu
        let w : Fin L → Bool := fun i => if h : i.val < K then true else u ⟨i.val - K, by omega⟩
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          fun i hi => by simp [w, hi]⟩, funext fun i => by simp [w, show ¬ (K + i.val < K) by omega]⟩
        intro i hi hz; dsimp only [w] at hz ⊢
        by_cases h1 : i.val < K
        · simp [h1] at hz
        · have h2 : ¬ (i.val + 1 < K) := by omega
          simp only [h1, ↓reduceDIte] at hz; simp only [h2, ↓reduceDIte]
          have hfin := (Finset.mem_filter.mp hu).2 ⟨i.val - K, by omega⟩ (by dsimp; omega) hz
          have hidx : (⟨i.val - K + 1, by omega⟩ : Fin (L - K)) = ⟨i.val + 1 - K, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hidx] at hfin
    let badAt : ℕ → Finset (Fin L → Bool) := fun s =>
      if K + s ≤ L then pref1K.filter (fun w => 3 ^ onesTotal (K + s) (extWord L w) ≤ 2 ^ (K + s)) else ∅
    have hsub : pref1K \ (Finset.Icc 1 (L - K)).biUnion badAt ⊆ no00BallotFinset L := by
      intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hwp, hnotbad⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun idx => ?_⟩,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hwp).1).2⟩
      simp only [zero_add]
      by_cases hsK : idx.val + 1 ≤ K
      · have hones : onesTotal (idx.val + 1) (extWord L w) = idx.val + 1 := by
          have : ∀ r ≤ K, onesTotal r (extWord L w) = r := fun r hr => by
            induction r with
            | zero => rfl
            | succ j ih =>
                rw [onesTotal_succ, ih (by omega),
                  show extWord L w j = true by
                    simp [extWord, show j < L by omega, (Finset.mem_filter.mp hwp).2 ⟨j, by omega⟩ (by dsimp; omega)]]
                simp
          exact this (idx.val + 1) hsK
        rw [hones]; exact Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
      · by_contra hle; push Not at hle
        refine hnotbad (Finset.mem_biUnion.mpr ⟨idx.val + 1 - K, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩)
        dsimp only [badAt]; rw [ite_eq_left (by omega : K + (idx.val + 1 - K) ≤ L)]
        rw [show K + (idx.val + 1 - K) = idx.val + 1 by omega]
        exact Finset.mem_filter.mpr ⟨hwp, hle⟩
    have hbad_s : ∀ s ∈ Finset.Icc 1 (L - K),
        ((badAt s).card : ℝ) ≤ 42 * (9 / 10 : ℝ) ^ R * (1570 / 1618 : ℝ) ^ s * (Nat.fib (L - K + 2) : ℝ) := by
      intro s hs
      rcases Finset.mem_Icc.mp hs with ⟨hs1, hsLK⟩
      have hKsL : K + s ≤ L := by omega
      dsimp only [badAt]; rw [ite_eq_left hKsL]
      have hM_nat : 19 * (ballotMinM (K + s) - 1) ≤ 12 * (K + s) := by
        have := ballotMinM_le_twelve_nineteenths (K + s); omega
      by_cases hM_lt_K : ballotMinM (K + s) - 1 < K
      · have hempty : pref1K.filter (fun w => 3 ^ onesTotal (K + s) (extWord L w) ≤ 2 ^ (K + s)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w hwp hfail
          have hgeK : K ≤ onesTotal (K + s) (extWord L w) := by
            have hK1 : onesTotal K (extWord L w) = K := by
              have : ∀ r ≤ K, onesTotal r (extWord L w) = r := fun r hr => by
                induction r with
                | zero => rfl
                | succ j ih =>
                    rw [onesTotal_succ, ih (by omega),
                      show extWord L w j = true by
                        simp [extWord, show j < L by omega, (Finset.mem_filter.mp hwp).2 ⟨j, by omega⟩ (by dsimp; omega)]]
                    simp
              exact this K le_rfl
            have hmono : ∀ r, onesTotal K (extWord L w) ≤ onesTotal (K + r) (extWord L w) := fun r => by
              induction r with
              | zero => simp
              | succ j ih =>
                  rw [show K + (j + 1) = (K + j) + 1 by omega, onesTotal_succ]
                  cases extWord L w (K + j)
                  · simp; exact ih
                  · simp; omega
            have h1 := hmono s; omega
          have hlt : 2 ^ (K + s) < 3 ^ onesTotal (K + s) (extWord L w) :=
            lt_of_lt_of_le (two_pow_lt_three_pow_ballotMinM (K + s))
              (Nat.pow_le_pow_right (by decide) (by omega : ballotMinM (K + s) ≤ onesTotal (K + s) (extWord L w)))
          omega
        rw [hempty]; simp; positivity
      · set M' : ℕ := ballotMinM (K + s) - 1 - K
        have hM'_bound : 19 * M' + 7 * K ≤ 12 * s := by omega
        have hsplit : (pref1K.filter (fun w => 3 ^ onesTotal (K + s) (extWord L w) ≤ 2 ^ (K + s))).card ≤
            ((no00Finset s).filter (fun u => finOnes s u ≤ M')).card * (no00Finset (L - K - s)).card := by
          have := Finset.card_le_card_of_injOn
            (f := fun w => ((fun i : Fin s => w ⟨K + i.val, by omega⟩), (fun j : Fin (L - K - s) => w ⟨K + s + j.val, by omega⟩)))
            (s := pref1K.filter (fun w => 3 ^ onesTotal (K + s) (extWord L w) ≤ 2 ^ (K + s)))
            (t := ((no00Finset s).filter (fun u => finOnes s u ≤ M')) ×ˢ no00Finset (L - K - s))
            (fun w hw => by
              rcases Finset.mem_filter.mp hw with ⟨hwp, hfail⟩
              have hno := (Finset.mem_filter.mp (Finset.mem_filter.mp hwp).1).2
              refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun i hi hz => hno ⟨K + i.val, by omega⟩ (by dsimp; omega) hz⟩, ?_⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun j hj hz => hno ⟨K + s + j.val, by omega⟩ (by dsimp; omega) hz⟩⟩
              have htot : onesTotal (K + s) (extWord L w) = K + finOnes s (fun i : Fin s => w ⟨K + i.val, by omega⟩) := by
                have hstep : ∀ r ≤ s, onesTotal (K + r) (extWord L w) = K + onesTotal r (extWord s (fun i : Fin s => w ⟨K + i.val, by omega⟩)) := by
                  intro r hr; induction r with
                  | zero =>
                      have h0_eq : onesTotal 0 (extWord s (fun i : Fin s => w ⟨K + i.val, by omega⟩)) = 0 := rfl
                      rw [add_zero, h0_eq, add_zero]
                      have : ∀ a ≤ K, onesTotal a (extWord L w) = a := fun a ha => by
                        induction a with
                        | zero => rfl
                        | succ j ih =>
                            rw [onesTotal_succ, ih (by omega),
                              show extWord L w j = true by
                                simp [extWord, show j < L by omega, (Finset.mem_filter.mp hwp).2 ⟨j, by omega⟩ (by dsimp; omega)]]
                            simp
                      exact this K le_rfl
                  | succ r ihr =>
                      rw [show K + (r + 1) = (K + r) + 1 by omega, onesTotal_succ, onesTotal_succ, ihr (by omega)]
                      have he1 : extWord L w (K + r) = w ⟨K + r, by omega⟩ := by
                        dsimp only [extWord]; rw [dite_eq_left (by omega : K + r < L)]
                      have he2 : extWord s (fun i : Fin s => w ⟨K + i.val, by omega⟩) r = w ⟨K + r, by omega⟩ := by
                        dsimp only [extWord]; rw [dite_eq_left (by omega : r < s)]
                      rw [he1, he2]; omega
                exact hstep s le_rfl
              have hlt : onesTotal (K + s) (extWord L w) < ballotMinM (K + s) := by
                by_contra hge; push Not at hge
                have := lt_of_lt_of_le (two_pow_lt_three_pow_ballotMinM (K + s)) (Nat.pow_le_pow_right (by decide) hge)
                omega
              dsimp only; rw [htot] at hlt; omega)
            (fun w₁ h₁ w₂ h₂ heq => by
              rcases Prod.mk.inj heq with ⟨hu, hv⟩
              funext i
              by_cases h1 : i.val < K
              · rw [(Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2 i h1,
                  (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2 i h1]
              · by_cases h2 : i.val < K + s
                · simpa [show K + (i.val - K) = i.val by omega] using congrFun hu ⟨i.val - K, by omega⟩
                · simpa [show K + s + (i.val - (K + s)) = i.val by omega] using congrFun hv ⟨i.val - (K + s), by omega⟩)
          simpa [Finset.card_product] using this
        rw [no00Finset_card_eq_fib (L - K - s)] at hsplit
        have hgeom := no00_band_card_le_geom s M'
        have hpow19 : ((28 / 9 : ℝ) ^ M' * (3 / 4 : ℝ) ^ s) ^ 19 ≤
            ((9 / 10 : ℝ) ^ R * (157 / 100 : ℝ) ^ s) ^ 19 := by
          have hm19 : (28 / 9 : ℝ) ^ (19 * M') * (28 / 9 : ℝ) ^ (7 * K) ≤ (28 / 9 : ℝ) ^ (12 * s) := by
            rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hM'_bound
          have hdiv_K : (28 / 9 : ℝ) ^ (19 * M') ≤ (9 / 28 : ℝ) ^ (7 * K) * (28 / 9 : ℝ) ^ (12 * s) := by
            have hinv : (9 / 28 : ℝ) ^ (7 * K) * (28 / 9 : ℝ) ^ (7 * K) = 1 := by rw [← mul_pow]; norm_num
            have := mul_le_mul_of_nonneg_left hm19 (by positivity : (0 : ℝ) ≤ (9 / 28 : ℝ) ^ (7 * K))
            have hL : (9 / 28 : ℝ) ^ (7 * K) * ((28 / 9 : ℝ) ^ (19 * M') * (28 / 9 : ℝ) ^ (7 * K)) =
                (28 / 9 : ℝ) ^ (19 * M') := by
              rw [show (9 / 28 : ℝ) ^ (7 * K) * ((28 / 9 : ℝ) ^ (19 * M') * (28 / 9 : ℝ) ^ (7 * K)) =
                  (28 / 9 : ℝ) ^ (19 * M') * ((9 / 28 : ℝ) ^ (7 * K) * (28 / 9 : ℝ) ^ (7 * K)) by ring,
                hinv, mul_one]
            linarith
          have hbase_s : (28 / 9 : ℝ) ^ 12 * (3 / 4 : ℝ) ^ 19 ≤ (157 / 100 : ℝ) ^ 19 := by norm_num
          have hbase_R : (9 / 28 : ℝ) ^ 7 ≤ (9 / 10 : ℝ) := by norm_num
          have hKR19 : (9 / 28 : ℝ) ^ (7 * K) ≤ ((9 / 10 : ℝ) ^ R) ^ 19 := by
            have heq : (9 / 28 : ℝ) ^ (7 * K) = (((9 / 28 : ℝ) ^ 7) ^ R) ^ 19 := by
              rw [← pow_mul, ← pow_mul]; congr 1; dsimp only [K]; ring
            rw [heq]
            exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase_R R) 19
          calc ((28 / 9 : ℝ) ^ M' * (3 / 4 : ℝ) ^ s) ^ 19
              = (28 / 9 : ℝ) ^ (19 * M') * (3 / 4 : ℝ) ^ (19 * s) := by
                  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm M' 19, mul_comm s 19]
            _ ≤ ((9 / 28 : ℝ) ^ (7 * K) * (28 / 9 : ℝ) ^ (12 * s)) * (3 / 4 : ℝ) ^ (19 * s) :=
                  mul_le_mul_of_nonneg_right hdiv_K (by positivity)
            _ = (9 / 28 : ℝ) ^ (7 * K) * ((28 / 9 : ℝ) ^ 12 * (3 / 4 : ℝ) ^ 19) ^ s := by
                  rw [mul_pow, ← pow_mul, ← pow_mul]; ring
            _ ≤ ((9 / 10 : ℝ) ^ R) ^ 19 * ((157 / 100 : ℝ) ^ 19) ^ s :=
                  mul_le_mul hKR19 (pow_le_pow_left₀ (by positivity) hbase_s s)
                    (by positivity) (by positivity)
            _ = ((9 / 10 : ℝ) ^ R * (157 / 100 : ℝ) ^ s) ^ 19 := by
                  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 19 s]
        have hroot : (28 / 9 : ℝ) ^ M' * (3 / 4 : ℝ) ^ s ≤ (9 / 10 : ℝ) ^ R * (157 / 100 : ℝ) ^ s := by
          by_contra hgt; push Not at hgt
          linarith [pow_lt_pow_left₀ hgt (by positivity) (by decide : 19 ≠ 0)]
        have hfib_split : (Nat.fib (L - K - s + 2) : ℝ) * ((1618 / 1000 : ℝ) ^ (s - 1) / 2) ≤
            (Nat.fib (L - K + 2) : ℝ) := by
          have hf1 := fib_lower_bound_161 (s - 1)
          rw [show s - 1 + 2 = s + 1 by omega] at hf1
          have hfm : (Nat.fib (s + 1) : ℝ) * (Nat.fib (L - K - s + 2) : ℝ) ≤ (Nat.fib (L - K + 2) : ℝ) := by
            have h := fib_mul_le_fib_add s (L - K - s)
            rw [show s + (L - K - s) + 2 = L - K + 2 by omega] at h
            exact_mod_cast h
          nlinarith [show (0 : ℝ) ≤ (Nat.fib (L - K - s + 2) : ℝ) by positivity]
        have hfib_s : (Nat.fib (L - K - s + 2) : ℝ) * (1618 / 1000 : ℝ) ^ s ≤ 4 * (Nat.fib (L - K + 2) : ℝ) := by
          have hps : (1618 / 1000 : ℝ) ^ s = (1618 / 1000 : ℝ) * (1618 / 1000 : ℝ) ^ (s - 1) := by
            conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
          rw [hps]; nlinarith [hfib_split, show (0 : ℝ) ≤ (Nat.fib (L - K - s + 2) : ℝ) * (1618 / 1000 : ℝ) ^ (s - 1) by positivity]
        have hsp_r : ((pref1K.filter (fun w => 3 ^ onesTotal (K + s) (extWord L w) ≤ 2 ^ (K + s))).card : ℝ) ≤
            6 * (9 / 10 : ℝ) ^ R * (157 / 100 : ℝ) ^ s * (Nat.fib (L - K - s + 2) : ℝ) := by
          have hs_r : ((pref1K.filter (fun w => 3 ^ onesTotal (K + s) (extWord L w) ≤ 2 ^ (K + s))).card : ℝ) ≤
              (((no00Finset s).filter (fun u => finOnes s u ≤ M')).card : ℝ) * (Nat.fib (L - K - s + 2) : ℝ) := by
            exact_mod_cast hsplit
          exact hs_r.trans (mul_le_mul_of_nonneg_right
            (hgeom.trans (by linarith [mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ) ≤ 6)]))
            (by positivity))
        have hratio : (157 / 100 : ℝ) ^ s = (1570 / 1618 : ℝ) ^ s * (1618 / 1000 : ℝ) ^ s := by
          rw [← mul_pow]; norm_num
        rw [hratio] at hsp_r
        have : 6 * (9 / 10 : ℝ) ^ R * ((1570 / 1618 : ℝ) ^ s * (1618 / 1000 : ℝ) ^ s) * (Nat.fib (L - K - s + 2) : ℝ) ≤
            24 * (9 / 10 : ℝ) ^ R * (1570 / 1618 : ℝ) ^ s * (Nat.fib (L - K + 2) : ℝ) := by
          nlinarith [hfib_s, show (0 : ℝ) ≤ (9 / 10 : ℝ) ^ R * (1570 / 1618 : ℝ) ^ s by positivity]
        exact hsp_r.trans (this.trans (by
          have : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ R * (1570 / 1618 : ℝ) ^ s * (Nat.fib (L - K + 2) : ℝ) := by positivity
          linarith))
    have hsum_bad : (((Finset.Icc 1 (L - K)).biUnion badAt).card : ℝ) ≤
        (1 / 2 : ℝ) * (Nat.fib (L - K + 2) : ℝ) := by
      have hbu : (((Finset.Icc 1 (L - K)).biUnion badAt).card : ℝ) ≤
          ∑ s ∈ Finset.Icc 1 (L - K), ((badAt s).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hgeom_s : ∑ s ∈ Finset.Icc 1 (L - K), (1570 / 1618 : ℝ) ^ s ≤ 41 := by
        have hsub_r : Finset.Icc 1 (L - K) ⊆ Finset.range (L - K + 1) := fun x hx =>
          Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hx).2; omega)
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_r
          (f := fun s => (1570 / 1618 : ℝ) ^ s) (fun _ _ _ => by positivity)
        have hg := geom_sum_mul (1570 / 1618 : ℝ) (L - K + 1)
        have hnn : 0 ≤ (1570 / 1618 : ℝ) ^ (L - K + 1) := by positivity
        linarith
      calc (((Finset.Icc 1 (L - K)).biUnion badAt).card : ℝ)
          ≤ ∑ s ∈ Finset.Icc 1 (L - K),
              42 * (9 / 10 : ℝ) ^ R * (1570 / 1618 : ℝ) ^ s * (Nat.fib (L - K + 2) : ℝ) :=
              hbu.trans (Finset.sum_le_sum hbad_s)
        _ = 42 * (9 / 10 : ℝ) ^ R * (Nat.fib (L - K + 2) : ℝ) *
              ∑ s ∈ Finset.Icc 1 (L - K), (1570 / 1618 : ℝ) ^ s := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 42 * (9 / 10 : ℝ) ^ R * (Nat.fib (L - K + 2) : ℝ) * 41 :=
              mul_le_mul_of_nonneg_left hgeom_s (by positivity)
        _ ≤ (1 / 2 : ℝ) * (Nat.fib (L - K + 2) : ℝ) := by
              have : 42 * 41 * (9 / 10 : ℝ) ^ R ≤ 1 / 2 := by linarith
              nlinarith [show (0 : ℝ) ≤ (Nat.fib (L - K + 2) : ℝ) by positivity]
    have hcard_ge : ((pref1K.card : ℝ) - (((Finset.Icc 1 (L - K)).biUnion badAt).card : ℝ)) ≤
        ((no00BallotFinset L).card : ℝ) := by
      have h1 : (pref1K \ (Finset.Icc 1 (L - K)).biUnion badAt).card ≤ (no00BallotFinset L).card :=
        Finset.card_le_card hsub
      have h2 := Finset.le_card_sdiff ((Finset.Icc 1 (L - K)).biUnion badAt) pref1K
      have h3 : (pref1K.card : ℝ) - (((Finset.Icc 1 (L - K)).biUnion badAt).card : ℝ) ≤
          ((pref1K \ (Finset.Icc 1 (L - K)).biUnion badAt).card : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr h2
        by_cases hle : ((Finset.Icc 1 (L - K)).biUnion badAt).card ≤ pref1K.card
        · rwa [Nat.cast_sub hle] at this
        · push Not at hle
          have hsub_lt : (pref1K.card : ℝ) < (((Finset.Icc 1 (L - K)).biUnion badAt).card : ℝ) := by
            exact_mod_cast hle
          have hnn : (0 : ℝ) ≤ ((pref1K \ (Finset.Icc 1 (L - K)).biUnion badAt).card : ℝ) := by positivity
          linarith
      exact h3.trans (by exact_mod_cast h1)
    rw [hpref_card] at hcard_ge
    have hfib_lo := fib_lower_bound_161 (L - K)
    have hpow_split : (1618 / 1000 : ℝ) ^ (L - K) = (1618 / 1000 : ℝ)⁻¹ ^ K * (1618 / 1000 : ℝ) ^ L := by
      have h1 : (1618 / 1000 : ℝ) ^ K * (1618 / 1000 : ℝ) ^ (L - K) = (1618 / 1000 : ℝ) ^ L := by
        rw [← pow_add, Nat.add_sub_of_le hKL]
      have hne : (1618 / 1000 : ℝ) ^ K ≠ 0 := by positivity
      rw [inv_pow]; field_simp [hne]; rw [mul_comm]; exact h1
    nlinarith
  refine ⟨min ((1 / 4 : ℝ) * (1618 / 1000 : ℝ)⁻¹ ^ K) ((1618 / 1000 : ℝ)⁻¹ ^ K),
    lt_min (by positivity) (by positivity), fun L hL => ?_⟩
  by_cases hKL : K ≤ L
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hbig L hKL)
  · have hne : (no00BallotFinset L).Nonempty :=
      ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => by
        simp only [zero_add]
        have : ∀ r ≤ L, onesTotal r (extWord L (fun _ => true)) = r := fun r hr => by
          induction r with
          | zero => rfl
          | succ j ih =>
              rw [onesTotal_succ, ih (by omega), show extWord L (fun _ => true) j = true by simp [extWord, show j < L by omega]]; simp
        rw [this (s.val + 1) (by omega)]
        exact Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)⟩, fun _ _ h => by cases h⟩⟩
    have hge1 : (1 : ℝ) ≤ ((no00BallotFinset L).card : ℝ) := by exact_mod_cast hne.card_pos
    have hsm : (1618 / 1000 : ℝ)⁻¹ ^ K * (1618 / 1000 : ℝ) ^ L ≤ 1 := by
      have h1 : (1618 / 1000 : ℝ) ^ L ≤ (1618 / 1000 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [inv_pow]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (hsm.trans hge1)

/-- **Theorem 4E (`0` Axioms, `Side A`):** Supercritical exponential vanishing of boundary-slice
density on `no00BallotFinset L`, contrasting with `DE-0267` on full `C_L`. -/
theorem no00_boundary_density_exponential_vanishing :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
      ((no00BoundaryFinset L).card : ℝ) / ((no00BallotFinset L).card : ℝ) ≤ C * (39 / 40 : ℝ) ^ L := by
  obtain ⟨c₀, hc₀, hlo⟩ := no00BallotFinset_fibonacci_lower_bound
  refine ⟨13 / c₀, by positivity, fun L hL => ?_⟩
  have hm_slope : 100 * ballotMinM L ≤ 65 * L + 100 := by
    have := ballotMinM_le_twelve_nineteenths L; omega
  have hsub : no00BoundaryFinset L ⊆ (no00Finset L).filter (fun w => finOnes L w ≤ ballotMinM L) := by
    intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwb, hm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hwb).2⟩, by rw [hm]⟩
  have hup : ((no00BoundaryFinset L).card : ℝ) ≤ 13 * (157 / 100 : ℝ) ^ L :=
    (by exact_mod_cast Finset.card_le_card hsub : ((no00BoundaryFinset L).card : ℝ) ≤ _).trans
      (no00_band_card_exp_upper_bound hm_slope)
  have hden_pos : 0 < c₀ * (1618 / 1000 : ℝ) ^ L := by positivity
  have hratio : (157 / 100 : ℝ) ^ L / (1618 / 1000 : ℝ) ^ L ≤ (39 / 40 : ℝ) ^ L := by
    rw [← div_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) L
  calc ((no00BoundaryFinset L).card : ℝ) / ((no00BallotFinset L).card : ℝ)
      ≤ (13 * (157 / 100 : ℝ) ^ L) / (c₀ * (1618 / 1000 : ℝ) ^ L) :=
        div_le_div₀ (by positivity) hup hden_pos (hlo L hL)
    _ = (13 / c₀) * ((157 / 100 : ℝ) ^ L / (1618 / 1000 : ℝ) ^ L) := by ring
    _ ≤ (13 / c₀) * (39 / 40 : ℝ) ^ L := mul_le_mul_of_nonneg_left hratio (by positivity)

/-- **Theorem 5A (`0` Axioms, `Side A`):** Linear boundary-band exponential vanishing
on `no00BallotFinset L` (`m ≤ ballotMinM L + L / 100`). -/
theorem no00_linear_boundary_band_exponential_vanishing :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
      (((no00BallotFinset L).filter (fun w => finOnes L w ≤ ballotMinM L + L / 100)).card : ℝ) /
        ((no00BallotFinset L).card : ℝ) ≤ C * (39 / 40 : ℝ) ^ L := by
  obtain ⟨c₀, hc₀, hlo⟩ := no00BallotFinset_fibonacci_lower_bound
  refine ⟨13 / c₀, by positivity, fun L hL => ?_⟩
  have hm_slope : 100 * (ballotMinM L + L / 100) ≤ 65 * L + 100 := by
    have := ballotMinM_le_twelve_nineteenths L; omega
  have hsub : (no00BallotFinset L).filter (fun w => finOnes L w ≤ ballotMinM L + L / 100) ⊆
      (no00Finset L).filter (fun w => finOnes L w ≤ ballotMinM L + L / 100) := by
    intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwb, hle⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hwb).2⟩, hle⟩
  have hup : (((no00BallotFinset L).filter (fun w => finOnes L w ≤ ballotMinM L + L / 100)).card : ℝ) ≤
      13 * (157 / 100 : ℝ) ^ L :=
    (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans (no00_band_card_exp_upper_bound hm_slope)
  have hratio : (157 / 100 : ℝ) ^ L / (1618 / 1000 : ℝ) ^ L ≤ (39 / 40 : ℝ) ^ L := by
    rw [← div_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) L
  calc (((no00BallotFinset L).filter (fun w => finOnes L w ≤ ballotMinM L + L / 100)).card : ℝ) /
        ((no00BallotFinset L).card : ℝ)
      ≤ (13 * (157 / 100 : ℝ) ^ L) / (c₀ * (1618 / 1000 : ℝ) ^ L) :=
        div_le_div₀ (by positivity) hup (by positivity) (hlo L hL)
    _ = (13 / c₀) * ((157 / 100 : ℝ) ^ L / (1618 / 1000 : ℝ) ^ L) := by ring
    _ ≤ (13 / c₀) * (39 / 40 : ℝ) ^ L := mul_le_mul_of_nonneg_left hratio (by positivity)

/-- **Theorem 5B (`0` Axioms, `Side A`):** Uniform exponential vanishing of the entire
boundary-slice Fourier contribution on `no00BallotFinset L` across ALL frequencies `r`
(including `DE-0267`'s permanent spikes `r = 3^{m_0 - 4}`). -/
theorem no00_boundary_slice_fourier_uniform_exponential_vanishing :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L → ∀ r : ZMod (2 ^ L),
      ‖(∑ w ∈ no00BoundaryFinset L, addCharB L (r * zPreimage L w)) /
        ((no00BallotFinset L).card : ℂ)‖ ≤ C * (39 / 40 : ℝ) ^ L := by
  obtain ⟨C, hC, hbd⟩ := no00_boundary_density_exponential_vanishing
  refine ⟨C, hC, fun L hL r => ?_⟩
  have htri : ‖∑ w ∈ no00BoundaryFinset L, addCharB L (r * zPreimage L w)‖ ≤
      ((no00BoundaryFinset L).card : ℝ) := by
    calc ‖∑ w ∈ no00BoundaryFinset L, addCharB L (r * zPreimage L w)‖
        ≤ ∑ w ∈ no00BoundaryFinset L, ‖addCharB L (r * zPreimage L w)‖ := norm_sum_le _ _
      _ = ∑ _w ∈ no00BoundaryFinset L, (1 : ℝ) :=
          Finset.sum_congr rfl fun w _ => by rw [norm_addCharB]
      _ = ((no00BoundaryFinset L).card : ℝ) := by simp
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right htri (by positivity)).trans (hbd L hL)

end

end CollatzAnalytic.ZeroZeroFreeBoundarySpikeDecayBase

/- APAF Bioinformatics | ZeroZeroFreeBoundarySpikeDecayBase.lean | Approved | 2026-12-20 -/
