/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AffineCycleSharpnessCert

namespace CollatzAnalytic.AffineCycleSharpness

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.DiophantineCycleBounds
open CollatzAnalytic.AffineSternBrocotCocycle
open CollatzAnalytic.LowSelfShiftSwapExclusion

/-- **Complete If-and-Only-If Balanced (`Δ = 1`) Cycle Classification for All Odd `(2, b, 1)` Maps:**
For every odd integer `b ≥ 3` and coprime `1 ≤ A < S`, the generalized `(2, b, 1)` map admits a
positive `S`-periodic trajectory along `isMechOne A S 0` **if and only if** `A = 1` and
`b = 2^S - 1` (the Mersenne slope family, realized by `{1, 2^(S-1), 2^(S-2), ..., 2}`). -/
theorem balanced_two_b_cycle_classification
    (b A S : ℕ) (hb_odd : Odd b) (hb3 : 3 ≤ b)
    (hA : 1 ≤ A) (hAS : A < S) (h_cop : Nat.Coprime A S) :
    (∃ x : ℕ → ℕ, (∀ k, 1 ≤ x k) ∧ (∀ k, x (k + S) = x k) ∧
      (∀ k, IsGenAffineStep 2 b 1 (decide (isMechOne A S 0 (k % S))) (x k : ℤ) (x (k + 1) : ℤ)))
    ↔ (A = 1 ∧ b = 2 ^ S - 1) := by
  constructor
  · rintro ⟨x, hx_pos, h_per, h_step⟩
    have hS1 : 1 ≤ S := by omega
    have h_eq0 := gen_block_eq_genChristoffelC hA hAS.le (by omega : 0 < S) x
      (fun k hk => by simpa [Nat.mod_eq_of_lt hk] using h_step k)
    rw [show x S = x 0 by simpa using h_per 0] at h_eq0
    have hC0_pos : 1 ≤ genChristoffelC b A S 0 := by
      unfold genChristoffelC
      have h0_pos : 1 ≤ b ^ (A - 1 - 0) * 2 ^ mechPos A S 0 0 := by
        have hb1 : 1 ≤ b := by omega
        exact Nat.mul_pos (pow_pos hb1 _) (pow_pos (by decide) _)
      exact le_trans h0_pos
        (Finset.single_le_sum (f := fun j => b ^ (A - 1 - j) * 2 ^ mechPos A S 0 j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hA))
    have h_pow_lt : b ^ A < 2 ^ S := by
      have hx0 := hx_pos 0
      exact (Nat.mul_lt_mul_right (by omega : 0 < x 0)).mp (by omega)
    obtain ⟨r, _, h_shift_iff⟩ := exists_cyclic_shift_one_zero hA hAS h_cop
    let y : ℕ → ℕ := fun k => x (k + r)
    have hy_step : ∀ k < S,
        IsGenAffineStep 2 b 1 (decide (isMechOne A S 1 k)) (y k : ℤ) (y (k + 1) : ℤ) := by
      intro k hk
      rw [decide_eq_decide.mpr (h_shift_iff k hk)]
      simpa [y, Nat.add_right_comm k 1 r] using h_step (k + r)
    have h_eq1 := gen_block_eq_genChristoffelC hA hAS.le (by omega : 1 < S) y hy_step
    have hy_per : y S = y 0 := by
      simpa [y, Nat.add_comm S r] using h_per r
    rw [hy_per] at h_eq1
    obtain ⟨jStar, _, hC_diff⟩ := genChristoffelC_zero_add_monomial_eq_one (b := b) hA h_cop
    set D : ℕ := 2 ^ S - b ^ A
    have hD_pos : 1 ≤ D := by omega
    have h0_mul : D * x 0 = genChristoffelC b A S 0 := by
      dsimp [D]
      rw [Nat.sub_mul]
      omega
    have h1_mul : D * y 0 = genChristoffelC b A S 1 := by
      dsimp [D]
      rw [Nat.sub_mul]
      omega
    have hmono_pos : 1 ≤ b ^ (A - 1 - jStar) * 2 ^ mechPos A S 0 jStar :=
      Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by decide) _)
    have h_yx : D * x 0 < D * y 0 := by omega
    have hx_lt_y : x 0 < y 0 := (Nat.mul_lt_mul_left hD_pos).mp h_yx
    have hdvd_mono : D ∣ b ^ (A - 1 - jStar) * 2 ^ mechPos A S 0 jStar := by
      refine ⟨y 0 - x 0, ?_⟩
      rw [Nat.mul_sub_left_distrib, h1_mul, h0_mul, ← hC_diff]
      omega
    have hcop_D : Nat.Coprime D (b ^ (A - 1 - jStar) * 2 ^ mechPos A S 0 jStar) :=
      coprime_two_pow_sub_odd_pow_smooth hb_odd hS1 hA h_pow_lt
    have hD_eq1 : D = 1 := by
      have hg1 : Nat.gcd D (b ^ (A - 1 - jStar) * 2 ^ mechPos A S 0 jStar) = D :=
        Nat.gcd_eq_left hdvd_mono
      have hg2 : Nat.gcd D (b ^ (A - 1 - jStar) * 2 ^ mechPos A S 0 jStar) = 1 :=
        hcop_D.gcd_eq_one
      omega
    have hEq2S : 2 ^ S = b ^ A + 1 := by
      dsimp [D] at hD_eq1
      omega
    exact (two_pow_sub_odd_pow_eq_one_iff hb_odd hb3 hA).mp hEq2S
  · rintro ⟨rfl, rfl⟩
    have h4 : 4 ≤ 2 ^ S := by omega
    have hS2 : 2 ≤ S := by
      by_contra hlt
      have hS1 : S ≤ 1 := by omega
      have h2S : 2 ^ S ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hS1
      omega
    let x : ℕ → ℕ := fun k => if k % S = 0 then 1 else 2 ^ (S - k % S)
    refine ⟨x, ?_, ?_, ?_⟩
    · intro k
      dsimp [x]
      split_ifs
      · exact le_rfl
      · exact Nat.one_le_pow _ 2 (by decide)
    · intro k
      simp only [x, Nat.add_mod_right]
    · intro k
      have hkS : k % S < S := Nat.mod_lt k (by omega)
      have hmech_iff : ∀ m : ℕ, isMechOne 1 S 0 m ↔ m = 0 := by
        intro m
        unfold isMechOne mechPos
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hj0 : j = 0 := by omega
          subst hj0; simp
        · rintro rfl
          exact ⟨0, by decide, by simp⟩
      by_cases hk0 : k % S = 0
      · have htrue : isMechOne 1 S 0 (k % S) := (hmech_iff (k % S)).mpr hk0
        simp only [IsGenAffineStep, decide_eq_true htrue, ↓reduceIte]
        have hk1_mod : (k + 1) % S = 1 := by
          have hadd : (k + 1) % S = (k % S + 1 % S) % S := Nat.add_mod k 1 S
          rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < S),
            Nat.mod_eq_of_lt (by omega : 1 < S)] at hadd
          exact hadd
        have hxk : x k = 1 := by simp [x, hk0]
        have hxk1 : x (k + 1) = 2 ^ (S - 1) := by
          simp only [x, hk1_mod, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        rw [hxk, hxk1]
        have h2pow : 2 * 2 ^ (S - 1) = 2 ^ S := by
          calc 2 * 2 ^ (S - 1) = 2 ^ (S - 1) * 2 := by ring
            _ = 2 ^ ((S - 1) + 1) := (pow_succ 2 (S - 1)).symm
            _ = 2 ^ S := by rw [Nat.sub_add_cancel (by omega)]
        have hsubZ : ((2 ^ S - 1 : ℕ) : ℤ) = (2 ^ S : ℤ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_pow S 2 (by decide))]
          push_cast; rfl
        rw [← Nat.cast_mul, h2pow, hsubZ]
        push_cast
        ring
      · have hfalse : ¬ isMechOne 1 S 0 (k % S) := by
          rw [hmech_iff]; exact hk0
        simp only [IsGenAffineStep, decide_eq_false hfalse, Bool.false_eq_true, ↓reduceIte]
        have hxk : x k = 2 ^ (S - k % S) := by simp [x, hk0]
        by_cases hk_last : k % S + 1 = S
        · have hk1_mod : (k + 1) % S = 0 := by
            have hadd : (k + 1) % S = (k % S + 1 % S) % S := Nat.add_mod k 1 S
            rw [Nat.mod_eq_of_lt (by omega : 1 < S), hk_last, Nat.mod_self] at hadd
            exact hadd
          have hxk1 : x (k + 1) = 1 := by simp [x, hk1_mod]
          have hSk : S - k % S = 1 := by omega
          rw [hxk, hxk1, hSk, pow_one]
          norm_num
        · have hk1_lt : k % S + 1 < S := by omega
          have hk1_mod : (k + 1) % S = k % S + 1 := by
            have hadd : (k + 1) % S = (k % S + 1 % S) % S := Nat.add_mod k 1 S
            rw [Nat.mod_eq_of_lt (by omega : 1 < S), Nat.mod_eq_of_lt hk1_lt] at hadd
            exact hadd
          have hxk1 : x (k + 1) = 2 ^ (S - (k % S + 1)) := by
            simp only [x, hk1_mod, show k % S + 1 ≠ 0 by omega, ↓reduceIte]
          rw [hxk, hxk1]
          have h2pow : 2 * 2 ^ (S - (k % S + 1)) = 2 ^ (S - k % S) := by
            calc 2 * 2 ^ (S - (k % S + 1)) = 2 ^ (S - (k % S + 1)) * 2 := by ring
              _ = 2 ^ ((S - (k % S + 1)) + 1) := (pow_succ 2 _).symm
              _ = 2 ^ (S - k % S) := by rw [show (S - (k % S + 1)) + 1 = S - k % S by omega]
          exact_mod_cast h2pow

/-- **Non-Mersenne Balanced Cycle Exclusion:**
Every non-Mersenne odd multiplier `b ≥ 3` (`∀ S, b ≠ 2^S - 1`, such as `b = 5, 9, 11, 13, ...`)
admits zero primitive balanced (`Δ = 1`) positive integer cycles. In particular, `5x + 1`
admits zero balanced cycles, contrasting with its genuine `Δ = 2` cycle at `17` (`1100100`). -/
theorem no_balanced_cycle_of_non_mersenne_odd
    (b : ℕ) (hb_odd : Odd b) (hb3 : 3 ≤ b) (h_non_mersenne : ∀ S : ℕ, b ≠ 2 ^ S - 1)
    (A S : ℕ) (hA : 1 ≤ A) (hAS : A < S) (h_cop : Nat.Coprime A S)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k) (h_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsGenAffineStep 2 b 1 (decide (isMechOne A S 0 (k % S))) (x k : ℤ) (x (k + 1) : ℤ)) :
    False := by
  have hiff := balanced_two_b_cycle_classification b A S hb_odd hb3 hA hAS h_cop
  obtain ⟨_, hb_eq⟩ := hiff.mp ⟨x, hx_pos, h_per, h_step⟩
  exact h_non_mersenne S hb_eq

private theorem genHornerDrift_rotateWordLeft1_false (b : ℕ) (xs : List Bool) :
    genHornerDrift (2 : ℤ) (b : ℤ) (false :: xs) =
      2 * genHornerDrift (2 : ℤ) (b : ℤ) (rotateWordLeft1 (false :: xs)) := by
  simp only [rotateWordLeft1, genHornerDrift_append, genHornerDrift, shortcutOnes,
    Bool.false_eq_true, ↓reduceIte]
  ring

private theorem genHornerDrift_rotateWordLeft1_true (b : ℕ) (xs : List Bool) :
    2 * genHornerDrift (2 : ℤ) (b : ℤ) (rotateWordLeft1 (true :: xs)) -
      (b : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) (true :: xs) =
      (2 : ℤ) ^ (true :: xs).length - (b : ℤ) ^ shortcutOnes (true :: xs) := by
  simp only [rotateWordLeft1, genHornerDrift_append, genHornerDrift, shortcutOnes,
    List.length_cons, ↓reduceIte, Nat.add_comm 1 (shortcutOnes xs)]
  rw [pow_succ (2 : ℤ) xs.length, pow_succ (b : ℤ) (shortcutOnes xs)]
  ring

private theorem isCoprime_two_b_of_dvd_den {b S A : ℕ} (hb_odd : Odd b) (hS : 1 ≤ S) (hA : 1 ≤ A)
    {d : ℤ} (hd : d ∣ ((2 : ℤ) ^ S - (b : ℤ) ^ A)) :
    IsCoprime (2 : ℤ) d ∧ IsCoprime (b : ℤ) d := by
  have hcop2b_N : Nat.Coprime 2 b := Nat.coprime_two_left.mpr hb_odd
  have hcop2b : IsCoprime (2 : ℤ) (b : ℤ) := by simpa using hcop2b_N.isCoprime
  have h2_D : IsCoprime (2 : ℤ) ((2 : ℤ) ^ S - (b : ℤ) ^ A) := by
    have hpow : IsCoprime (2 : ℤ) ((b : ℤ) ^ A) := hcop2b.pow_right
    rcases hpow with ⟨u, v, huv⟩
    obtain ⟨S', hS'⟩ := Nat.exists_eq_add_of_le hS
    have h2S : (2 : ℤ) ^ S = 2 * (2 : ℤ) ^ S' := by rw [hS', add_comm, pow_succ']
    refine ⟨u + v * (2 : ℤ) ^ S', -v, ?_⟩
    calc (u + v * (2 : ℤ) ^ S') * 2 + (-v) * ((2 : ℤ) ^ S - (b : ℤ) ^ A)
        = u * 2 + v * (b : ℤ) ^ A + v * ((2 : ℤ) ^ S' * 2 - (2 : ℤ) ^ S) := by ring
      _ = 1 + v * ((2 : ℤ) ^ S' * 2 - (2 * (2 : ℤ) ^ S')) := by rw [huv, h2S]
      _ = 1 := by ring
  have hb_D : IsCoprime (b : ℤ) ((2 : ℤ) ^ S - (b : ℤ) ^ A) := by
    have hpow : IsCoprime (b : ℤ) ((2 : ℤ) ^ S) := hcop2b.symm.pow_right
    rcases hpow with ⟨u, v, huv⟩
    obtain ⟨A', hA'⟩ := Nat.exists_eq_add_of_le hA
    have hbA : (b : ℤ) ^ A = (b : ℤ) * (b : ℤ) ^ A' := by rw [hA', add_comm, pow_succ']
    refine ⟨u + v * (b : ℤ) ^ A', v, ?_⟩
    calc (u + v * (b : ℤ) ^ A') * b + v * ((2 : ℤ) ^ S - (b : ℤ) ^ A)
        = u * b + v * (2 : ℤ) ^ S + v * ((b : ℤ) ^ A' * b - (b : ℤ) ^ A) := by ring
      _ = 1 + v * ((b : ℤ) ^ A' * b - ((b : ℤ) * (b : ℤ) ^ A')) := by rw [huv, hbA]
      _ = 1 := by ring
  rcases hd with ⟨q, hq⟩
  rw [hq] at h2_D hb_D
  constructor
  · rcases h2_D with ⟨u, v, huv⟩
    exact ⟨u, v * q, by linarith⟩
  · rcases hb_D with ⟨u, v, huv⟩
    exact ⟨u, v * q, by linarith⟩

private theorem dvd_genHornerDrift_rotateWordLeft_iff {b : ℕ} (hb_odd : Odd b) (r : ℕ)
    (w : List Bool) (hw_len : 1 ≤ w.length) (hw_ones : 1 ≤ shortcutOnes w)
    {d : ℤ} (hd : d ∣ ((2 : ℤ) ^ w.length - (b : ℤ) ^ shortcutOnes w)) :
    d ∣ genHornerDrift (2 : ℤ) (b : ℤ) (rotateWordLeft r w) ↔
      d ∣ genHornerDrift (2 : ℤ) (b : ℤ) w := by
  have h1 : ∀ u : List Bool, 1 ≤ u.length → 1 ≤ shortcutOnes u →
      d ∣ ((2 : ℤ) ^ u.length - (b : ℤ) ^ shortcutOnes u) →
      (d ∣ genHornerDrift (2 : ℤ) (b : ℤ) (rotateWordLeft1 u) ↔
        d ∣ genHornerDrift (2 : ℤ) (b : ℤ) u) := by
    intro u hu_len hu_ones hd_u
    obtain ⟨hcop2, hcopb⟩ := isCoprime_two_b_of_dvd_den hb_odd hu_len hu_ones hd_u
    cases u with
    | nil => simp at hu_len
    | cons bit xs =>
      cases bit
      · rw [genHornerDrift_rotateWordLeft1_false]
        constructor
        · intro hd_rot
          exact dvd_mul_of_dvd_right hd_rot 2
        · intro hd_mul
          exact hcop2.symm.dvd_of_dvd_mul_left hd_mul
      · have hrel := genHornerDrift_rotateWordLeft1_true b xs
        constructor
        · intro hd_rot
          have hmul : d ∣ (b : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) (true :: xs) := by
            have hd2 := dvd_mul_of_dvd_right hd_rot (2 : ℤ)
            have hsub := dvd_sub hd2 hd_u
            rwa [show 2 * genHornerDrift (2 : ℤ) (b : ℤ) (rotateWordLeft1 (true :: xs)) -
              ((2 : ℤ) ^ (true :: xs).length - (b : ℤ) ^ shortcutOnes (true :: xs)) =
              (b : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) (true :: xs) by linarith] at hsub
          exact hcopb.symm.dvd_of_dvd_mul_left hmul
        · intro hd_orig
          have hmul : d ∣ (2 : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) (rotateWordLeft1 (true :: xs)) := by
            have hdb := dvd_mul_of_dvd_right hd_orig (b : ℤ)
            have hadd := dvd_add hdb hd_u
            rwa [show (b : ℤ) * genHornerDrift (2 : ℤ) (b : ℤ) (true :: xs) +
              ((2 : ℤ) ^ (true :: xs).length - (b : ℤ) ^ shortcutOnes (true :: xs)) =
              2 * genHornerDrift (2 : ℤ) (b : ℤ) (rotateWordLeft1 (true :: xs)) by linarith] at hadd
          exact hcop2.symm.dvd_of_dvd_mul_left hmul
  induction r generalizing w with
  | zero => simp [rotateWordLeft]
  | succ r ih =>
    simp only [rotateWordLeft]
    have hlen1 : (rotateWordLeft1 w).length = w.length := rotateWordLeft1_length w
    have hones1 : shortcutOnes (rotateWordLeft1 w) = shortcutOnes w := shortcutOnes_rotateWordLeft1 w
    have ih1 := ih (rotateWordLeft1 w) (by rw [hlen1]; exact hw_len)
      (by rw [hones1]; exact hw_ones) (by rw [hlen1, hones1]; exact hd)
    exact ih1.trans (h1 w hw_len hw_ones hd)

private def mechWordList (A S c : ℕ) : List Bool :=
  (List.range S).map fun k => decide (isMechOne A S c k)

private theorem mechList_eq_mechWordList {A S : ℕ} (hA : 1 ≤ A) (hAS : A < S) :
    mechList S A = mechWordList A S (S - 1) := by
  apply List.ext_getElem
  · simp [mechList, mechWordList]
  · intro k hk1 hk2
    have hk : k < S := by simpa [mechList] using hk1
    simp only [mechList, mechWordList, List.getElem_map, List.getElem_range]
    rw [decide_eq_decide]
    rw [isMechOne_iff_mod hA hAS.le (by omega) hk]
    simp only [Nat.sub_self, add_zero]
    have hdm : ((k * A) / S) * S + (k * A) % S = k * A := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod (k * A) S
    have hrem : (k * A) % S < S := Nat.mod_lt (k * A) (by omega)
    constructor
    · intro hne
      by_contra hlt
      have h_le : (k * A) % S + A < S := by omega
      have hdiv : ((k + 1) * A) / S = (k * A) / S := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.add_mul, Nat.one_mul]; omega
        · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]; omega
      exact hne hdiv
    · intro hge
      have hdiv : ((k + 1) * A) / S = (k * A) / S + 1 := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]; omega
        · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      omega

private theorem wordAt_eq_getElem {w : List Bool} {k : ℕ} (hk : k < w.length) :
    wordAt w k = w[k] := by
  induction w generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons] at hk
      simp only [wordAt, List.getElem_cons_succ]
      exact ih (by omega)

private theorem rotateWordLeft_mechWordList_mod {A S c r : ℕ} (hS : 1 ≤ S)
    (w' : List Bool) (hw'_len : w'.length = S)
    (h_iff : ∀ k (hk : k < S), w'[k]'(by rw [hw'_len]; exact hk) = decide (isMechOne A S c ((k + r) % S))) :
    rotateWordLeft r (mechWordList A S c) = w' := by
  have hlen_m : (mechWordList A S c).length = S := by simp [mechWordList]
  apply List.ext_getElem
  · rw [rotateWordLeft_length, hlen_m, hw'_len]
  · intro k hk1 hk2
    have hk : k < S := by rw [hw'_len] at hk2; exact hk2
    have hk_rot : k < (mechWordList A S c).length := by rw [hlen_m]; exact hk
    rw [← wordAt_eq_getElem hk1, wordAt_rotateWordLeft r hk_rot, hlen_m]
    have hmod_lt : (k + r) % S < (mechWordList A S c).length := by
      rw [hlen_m]; exact Nat.mod_lt _ (by omega)
    rw [wordAt_eq_getElem hmod_lt]
    simp only [mechWordList, List.getElem_map, List.getElem_range]
    exact (h_iff k hk).symm

private theorem exists_rotations_mechList_to_zero_one {A S : ℕ}
    (hA : 1 ≤ A) (hAS : A < S) (h_cop : Nat.Coprime A S) :
    (∃ r₀ : ℕ, rotateWordLeft r₀ (mechList S A) = mechWordList A S 0) ∧
    (∃ r₁ : ℕ, rotateWordLeft r₁ (mechWordList A S 0) = mechWordList A S 1) := by
  have hS1 : 1 ≤ S := by omega
  constructor
  · obtain ⟨r₀, _, hr₀_mod, _⟩ := exists_unique_carry_index hS1 h_cop.symm
    refine ⟨r₀, ?_⟩
    rw [mechList_eq_mechWordList hA hAS]
    apply rotateWordLeft_mechWordList_mod hS1 (mechWordList A S 0) (by simp [mechWordList])
    intro k hk
    simp only [mechWordList, List.getElem_map, List.getElem_range]
    rw [decide_eq_decide]
    rw [isMechOne_iff_mod hA hAS.le (by omega) hk,
      isMechOne_iff_mod hA hAS.le (by omega) (Nat.mod_lt _ (by omega))]
    simp only [Nat.sub_zero, Nat.sub_self, add_zero]
    have h_cong : (((k + r₀) % S) * A) % S = (k * A + (S - 1)) % S := by
      have h1 : ((k + r₀) % S * A) ≡ (k + r₀) * A [MOD S] :=
        (Nat.mod_modEq (k + r₀) S).mul_right A
      have h2 : (k + r₀) * A = k * A + r₀ * A := by ring
      have h3 : k * A + r₀ * A ≡ k * A + (r₀ * A) % S [MOD S] :=
        Nat.ModEq.add_left (k * A) (Nat.mod_modEq (r₀ * A) S).symm
      rw [h1, h2, h3, hr₀_mod]
    rw [h_cong]
  · obtain ⟨r₁, _, hr₁⟩ := exists_cyclic_shift_one_zero hA hAS h_cop
    refine ⟨r₁, ?_⟩
    apply rotateWordLeft_mechWordList_mod hS1 (mechWordList A S 1) (by simp [mechWordList])
    intro k hk
    simp only [mechWordList, List.getElem_map, List.getElem_range]
    rw [decide_eq_decide]
    exact hr₁ k hk

private theorem mechWordList_zero_one_adjacent_swap {A S : ℕ}
    (hA : 1 ≤ A) (hAS : A < S) (h_cop : Nat.Coprime A S) :
    ∃ u v : List Bool,
      mechWordList A S 0 = u ++ [true, false] ++ v ∧
      mechWordList A S 1 = u ++ [false, true] ++ v := by
  obtain ⟨jStar, hjStar_mem, hjStar_mod, hjStar_uniq⟩ := exists_unique_carry_index hA h_cop
  have hjStar_lt : jStar < A := Finset.mem_range.mp hjStar_mem
  let p := mechPos A S 0 jStar
  have hp1_eq : p + 1 = mechPos A S 1 jStar := by
    dsimp [p]
    unfold mechPos
    simp only [succ_div_eq_ite hA, hjStar_mod, ↓reduceIte, add_zero]
  have hp1_lt : p + 1 < S := by
    rw [hp1_eq]
    exact mechPos_lt_S hA (by omega : 1 < S) hjStar_lt
  have hp_lt : p < S := by omega
  have h_mono0 := mechPos_strictMono hA hAS.le 0
  have h_mono1 := mechPos_strictMono hA hAS.le 1
  have h0_p : isMechOne A S 0 p := ⟨jStar, hjStar_lt, rfl⟩
  have h1_p1 : isMechOne A S 1 (p + 1) := ⟨jStar, hjStar_lt, hp1_eq.symm⟩
  have h0_p1_false : ¬ isMechOne A S 0 (p + 1) := by
    rintro ⟨j', hj'_lt, hj'_eq⟩
    have hj'_ne : j' ≠ jStar := by
      intro heq; subst heq; change p = p + 1 at hj'_eq; omega
    have hlt_or_gt : j' < jStar ∨ jStar + 1 ≤ j' := by omega
    rcases hlt_or_gt with hj_lt | hj_ge
    · have := h_mono0 hj_lt; change mechPos A S 0 j' < p at this; omega
    · have hge1 : mechPos A S 0 (jStar + 1) ≤ mechPos A S 0 j' := h_mono0.monotone hj_ge
      have hp2 : p + 2 ≤ mechPos A S 0 (jStar + 1) := by
        dsimp [p]; unfold mechPos
        have hp_dm : p * A + (A - 1) = jStar * S := by
          have := Nat.div_add_mod (jStar * S) A
          rw [Nat.mul_comm A _] at this
          change p * A + (jStar * S) % A = jStar * S at this
          rw [hjStar_mod] at this
          exact this
        have hnum : (p + 2) * A ≤ (jStar + 1) * S := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          omega
        have hdiv := Nat.div_le_div_right (c := A) hnum
        rwa [Nat.mul_div_left (p + 2) (by omega)] at hdiv
      omega
  have h1_p_false : ¬ isMechOne A S 1 p := by
    rintro ⟨j', hj'_lt, hj'_eq⟩
    have hj'_ne : j' ≠ jStar := by
      intro heq; subst heq; omega
    have hj'_not_max : (j' * S) % A ≠ A - 1 := fun h =>
      hj'_ne (hjStar_uniq j' (Finset.mem_range.mpr hj'_lt) h)
    have hpos_eq : mechPos A S 1 j' = mechPos A S 0 j' := by
      unfold mechPos
      simp only [succ_div_eq_ite hA, hj'_not_max, ↓reduceIte, add_zero]
    rw [hpos_eq] at hj'_eq
    have hinj := h_mono0.injective (hj'_eq.trans rfl)
    exact hj'_ne hinj
  have h_other : ∀ k : ℕ, k ≠ p → k ≠ p + 1 → (isMechOne A S 1 k ↔ isMechOne A S 0 k) := by
    intro k hkp hkp1
    constructor
    · rintro ⟨j, hj_lt, rfl⟩
      have hj_ne : j ≠ jStar := by
        intro heq; subst heq; exact hkp1 hp1_eq.symm
      have hj_not_max : (j * S) % A ≠ A - 1 := fun h =>
        hj_ne (hjStar_uniq j (Finset.mem_range.mpr hj_lt) h)
      have hpos_eq : mechPos A S 1 j = mechPos A S 0 j := by
        unfold mechPos
        simp only [succ_div_eq_ite hA, hj_not_max, ↓reduceIte, add_zero]
      exact ⟨j, hj_lt, hpos_eq.symm⟩
    · rintro ⟨j, hj_lt, rfl⟩
      have hj_ne : j ≠ jStar := by
        intro heq; subst heq; exact hkp rfl
      have hj_not_max : (j * S) % A ≠ A - 1 := fun h =>
        hj_ne (hjStar_uniq j (Finset.mem_range.mpr hj_lt) h)
      have hpos_eq : mechPos A S 1 j = mechPos A S 0 j := by
        unfold mechPos
        simp only [succ_div_eq_ite hA, hj_not_max, ↓reduceIte, add_zero]
      exact ⟨j, hj_lt, hpos_eq⟩
  let u := (mechWordList A S 0).take p
  let v := (mechWordList A S 0).drop (p + 2)
  have hu_len : u.length = p := by
    dsimp [u]; rw [List.length_take, show (mechWordList A S 0).length = S by simp [mechWordList]]
    omega
  have hv_len : v.length = S - (p + 2) := by
    dsimp [v]; rw [List.length_drop, show (mechWordList A S 0).length = S by simp [mechWordList]]
  refine ⟨u, v, ?_, ?_⟩
  · apply List.ext_getElem
    · simp only [mechWordList, List.length_map, List.length_range, List.length_append,
        List.length_cons, List.length_nil, hu_len, hv_len]
      omega
    · intro k hk1 hk2
      have hk : k < S := by simpa [mechWordList] using hk1
      simp only [List.append_assoc]
      by_cases hk_lt : k < p
      · have hk_u : k < u.length := by rw [hu_len]; exact hk_lt
        rw [List.getElem_append_left hk_u]
        simp [u]
      · have hge_u : u.length ≤ k := by rw [hu_len]; omega
        rw [List.getElem_append_right hge_u]
        by_cases hkp : k = p
        · subst hkp
          have h0_sub : p - u.length = 0 := by rw [hu_len]; omega
          simp [h0_sub, mechWordList, h0_p]
        · by_cases hkp1 : k = p + 1
          · subst hkp1
            have hksub : p + 1 - u.length = 1 := by rw [hu_len]; omega
            simp [hksub, mechWordList, h0_p1_false]
          · symm
            have hlt_rhs : k - u.length < ([true, false] ++ v).length := by
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega
            change ([true, false] ++ v)[k - u.length]'hlt_rhs = (mechWordList A S 0)[k]'hk1
            rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
            simp only [List.length_cons, List.length_nil]
            dsimp [v]
            rw [List.getElem_drop]
            congr 1
            omega
  · apply List.ext_getElem
    · simp only [mechWordList, List.length_map, List.length_range, List.length_append,
        List.length_cons, List.length_nil, hu_len, hv_len]
      omega
    · intro k hk1 hk2
      have hk : k < S := by simpa [mechWordList] using hk1
      simp only [List.append_assoc]
      by_cases hk_lt : k < p
      · have hk_u : k < u.length := by rw [hu_len]; exact hk_lt
        rw [List.getElem_append_left hk_u]
        dsimp [u]
        rw [List.getElem_take]
        simp only [mechWordList, List.getElem_map, List.getElem_range]
        rw [decide_eq_decide]
        exact h_other k (by omega) (by omega)
      · have hge_u : u.length ≤ k := by rw [hu_len]; omega
        rw [List.getElem_append_right hge_u]
        have hkp_sub : k - u.length = k - p := by rw [hu_len]
        by_cases hkp : k = p
        · subst hkp
          have h0_sub : p - u.length = 0 := by rw [hu_len]; omega
          simp [h0_sub, mechWordList, h1_p_false]
        · by_cases hkp1 : k = p + 1
          · subst hkp1
            have hksub : p + 1 - u.length = 1 := by rw [hu_len]; omega
            simp [hksub, mechWordList, h1_p1]
          · symm
            have hlt_rhs : k - u.length < ([false, true] ++ v).length := by
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega
            change ([false, true] ++ v)[k - u.length]'hlt_rhs = (mechWordList A S 1)[k]'hk1
            rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
            simp only [List.length_cons, List.length_nil]
            dsimp [v]
            rw [List.getElem_drop]
            have hidx : p + 2 + (k - u.length - 2) = k := by omega
            simp only [mechWordList, List.getElem_map, List.getElem_range, hidx]
            rw [decide_eq_decide]
            exact (h_other k hkp hkp1).symm

private theorem shortcutOnes_mechWordList {A S c : ℕ} (hA : 1 ≤ A) (hAS : A ≤ S) (hc : c < S) :
    shortcutOnes (mechWordList A S c) = A := by
  have hcount : ∀ l : List Bool, shortcutOnes l = l.count true := by
    intro l
    induction l with
    | nil => simp [shortcutOnes]
    | cons x xs ih =>
      cases x
      · simp [shortcutOnes, ih]
      · simp [shortcutOnes, ih]; omega
  have hcount_map : ∀ l : List ℕ,
      (l.map fun k => decide (isMechOne A S c k)).count true =
        (l.filter fun k => decide (isMechOne A S c k)).length := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ih =>
      by_cases hy : isMechOne A S c y
      · simp [hy, ih]
      · simp [hy, ih]
  rw [hcount, mechWordList, hcount_map]
  have h_mono := mechPos_strictMono hA hAS c
  have hcard : ((List.range S).filter (fun k => decide (isMechOne A S c k))).length = A := by
    have hnodup : ((List.range S).filter (fun k => decide (isMechOne A S c k))).Nodup :=
      List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnodup]
    have hset : ((List.range S).filter (fun k => decide (isMechOne A S c k))).toFinset =
        (Finset.range A).image (mechPos A S c) := by
      ext k
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Finset.mem_image, Finset.mem_range]
      unfold isMechOne
      constructor
      · rintro ⟨_, j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨mechPos_lt_S hA hc hj, j, hj, rfl⟩
    rw [hset, Finset.card_image_of_injective _ h_mono.injective, Finset.card_range]
  exact hcard

/-- **Universal Balanced `(2, b, 1)` Coprimality (`gcd(2^S - b^A, C_{2,b}(w)) = 1`):**
For **every** odd multiplier `b`, **every** primitive mechanical word `w_mech(A, S)`
(`1 ≤ A < S`, `Nat.Coprime A S`), and **every** cyclic rotation `w = rotateWordLeft r (mechList S A)`,
the denominator `2^S - b^A` and generalized Horner drift `C_{2,b}(w)` are coprime in `ℤ`
(showing that the unique rational periodic point `C_{2,b}(w) / (2^S - b^A)` is always in
lowest terms, connecting directly to Lagarias's reduced rational cycle formulation). -/
theorem balanced_two_b_drift_coprime
    (b A S : ℕ) (hb_odd : Odd b)
    (hA : 1 ≤ A) (hAS : A < S) (h_cop : Nat.Coprime A S) (r : ℕ) :
    let w := rotateWordLeft r (mechList S A)
    Int.gcd ((2 : ℤ) ^ S - (b : ℤ) ^ A) (genHornerDrift (2 : ℤ) (b : ℤ) w) = 1 ∧
    IsCoprime ((2 : ℤ) ^ S - (b : ℤ) ^ A) (genHornerDrift (2 : ℤ) (b : ℤ) w) := by
  intro w
  set D : ℤ := (2 : ℤ) ^ S - (b : ℤ) ^ A
  set g : ℕ := Int.gcd D (genHornerDrift (2 : ℤ) (b : ℤ) w)
  have hg_D : (g : ℤ) ∣ D := Int.gcd_dvd_left _ _
  have hg_w : (g : ℤ) ∣ genHornerDrift (2 : ℤ) (b : ℤ) w := Int.gcd_dvd_right _ _
  have hm_len : (mechList S A).length = S := by simp [mechList]
  have hm_ones : shortcutOnes (mechList S A) = A := by
    rw [mechList_eq_mechWordList hA hAS]
    exact shortcutOnes_mechWordList hA hAS.le (by omega)
  have hD_m : (g : ℤ) ∣ ((2 : ℤ) ^ (mechList S A).length - (b : ℤ) ^ shortcutOnes (mechList S A)) := by
    rw [hm_len, hm_ones]
    exact hg_D
  have hg_m : (g : ℤ) ∣ genHornerDrift (2 : ℤ) (b : ℤ) (mechList S A) := by
    exact (dvd_genHornerDrift_rotateWordLeft_iff hb_odd r (mechList S A)
      (by rw [hm_len]; omega) (by rw [hm_ones]; exact hA) hD_m).mp hg_w
  obtain ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩ := exists_rotations_mechList_to_zero_one hA hAS h_cop
  have hg_0 : (g : ℤ) ∣ genHornerDrift (2 : ℤ) (b : ℤ) (mechWordList A S 0) := by
    rw [← hr₀]
    exact (dvd_genHornerDrift_rotateWordLeft_iff hb_odd r₀ (mechList S A)
      (by rw [hm_len]; omega) (by rw [hm_ones]; exact hA) hD_m).mpr hg_m
  have hm0_len : (mechWordList A S 0).length = S := by simp [mechWordList]
  have hm0_ones : shortcutOnes (mechWordList A S 0) = A :=
    shortcutOnes_mechWordList hA hAS.le (by omega)
  have hD_m0 : (g : ℤ) ∣ ((2 : ℤ) ^ (mechWordList A S 0).length -
      (b : ℤ) ^ shortcutOnes (mechWordList A S 0)) := by
    rw [hm0_len, hm0_ones]
    exact hg_D
  have hg_1 : (g : ℤ) ∣ genHornerDrift (2 : ℤ) (b : ℤ) (mechWordList A S 1) := by
    rw [← hr₁]
    exact (dvd_genHornerDrift_rotateWordLeft_iff hb_odd r₁ (mechWordList A S 0)
      (by rw [hm0_len]; omega) (by rw [hm0_ones]; exact hA) hD_m0).mpr hg_0
  obtain ⟨u, v, hu0, hu1⟩ := mechWordList_zero_one_adjacent_swap hA hAS h_cop
  have hdiff : genHornerDrift (2 : ℤ) (b : ℤ) (mechWordList A S 1) -
      genHornerDrift (2 : ℤ) (b : ℤ) (mechWordList A S 0) =
      (2 : ℤ) ^ u.length * (b : ℤ) ^ shortcutOnes v := by
    rw [hu0, hu1]
    simpa using genHornerDrift_adjacent_swap (2 : ℤ) (b : ℤ) u v
  have hg_pow : (g : ℤ) ∣ (2 : ℤ) ^ u.length * (b : ℤ) ^ shortcutOnes v := by
    rw [← hdiff]
    exact dvd_sub hg_1 hg_0
  obtain ⟨hcop2, hcopb⟩ := isCoprime_two_b_of_dvd_den hb_odd (by omega : 1 ≤ S) hA hg_D
  have hcop_pow : IsCoprime ((2 : ℤ) ^ u.length * (b : ℤ) ^ shortcutOnes v) (g : ℤ) :=
    (hcop2.pow_left).mul_left (hcopb.pow_left)
  obtain ⟨q, hq⟩ := hg_pow
  rcases hcop_pow.symm with ⟨u', v', huv'⟩
  have h1 : (g : ℤ) * (u' + v' * q) = 1 := by
    rw [hq] at huv'
    linarith
  have hg_eq1 : g = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  refine ⟨hg_eq1, ?_⟩
  refine ⟨Int.gcdA D (genHornerDrift (2 : ℤ) (b : ℤ) w),
    Int.gcdB D (genHornerDrift (2 : ℤ) (b : ℤ) w), ?_⟩
  have hbez := Int.gcd_eq_gcd_ab D (genHornerDrift (2 : ℤ) (b : ℤ) w)
  change (g : ℤ) = _ at hbez
  calc Int.gcdA D (genHornerDrift (2 : ℤ) (b : ℤ) w) * D +
        Int.gcdB D (genHornerDrift (2 : ℤ) (b : ℤ) w) * genHornerDrift (2 : ℤ) (b : ℤ) w
      = D * Int.gcdA D (genHornerDrift (2 : ℤ) (b : ℤ) w) +
          genHornerDrift (2 : ℤ) (b : ℤ) w * Int.gcdB D (genHornerDrift (2 : ℤ) (b : ℤ) w) := by ring
    _ = (g : ℤ) := hbez.symm
    _ = 1 := by rw [hg_eq1]; norm_num

end CollatzAnalytic.AffineCycleSharpness
