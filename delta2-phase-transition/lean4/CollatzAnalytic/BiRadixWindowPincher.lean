/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.BooleanStepanovCycleClamp
import CollatzAnalytic.CyclotomicWordCDivisibility
import CollatzAnalytic.KappaScalingMetaBarrier
import CollatzLean.Steiner

/-!
# Phase 79 Counter-Strategy Module: All-Shift `(B+2)` Window Elimination & Bi-Radix Pincher

Formalizes two ghost-killing mechanisms defeating `B-51` single-vertex `2`-adic Hensel camouflage
and `B-40` balanced near-critical rational ghosts (`(65, 41)`):

1. **Counter-Strategy #1 — All-Shift Local `(B + 2)`-Window Overflow Elimination
   (`localWindowVal`, `localWindow_iterShortcut_parity`, `all_shift_local_window_iff_integer_cycle`):**
   On any `S`-periodic parity word `w` and bit-budget `B`, there exists a `< 2^B`-bounded
   `S`-periodic Collatz trajectory realizing `w` **if and only if** the uniquely lifted local
   `(B + 2)`-bit window `(-wordC(B+2, shift_r w) * 3^{-a}) mod 2^{B+2}` lies strictly below `2^B`
   at **every** cyclic shift `r`. Immediately kills `B-40`'s `(65, 41)` balanced ghost at `r = 0`
   (`7163 ≥ 4096 = 2^12`).

2. **Counter-Strategy #2 — Bi-Radix Head-`mod 2^L` vs. Tail-`mod 3^M` Exact Integer Pincher
   (`tailWindowVal3`, `biradix_head_tail_pincher_eq`, `b40_balanced_ghost_65_41_refuted`):**
   On any `S`-periodic Collatz cycle with `x 0 < min (2^L) (3^M)` and suffix length `T ≤ S`
   carrying at least `M` ones, the `2`-adic head reconstruction `localWindowVal L w` (using only
   `w[0..L-1]`) equals the `3`-adic tail reconstruction `tailWindowVal3 M T (shift_{S-T} w)`
   (using only `w[S-T..S-1]`) identically to `x 0`. Immediately refutes `B-40`'s `(65, 41)` ghost
   (`3067 ≠ 2548` at `L = 12, M = 8, T = 13`) without needing a `2^S`-sized modulus.
-/

namespace CollatzAnalytic.BiRadixWindowPincher

open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclotomicWordCDivisibility
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.HigherOrderHornerSyzygyBarrier

private theorem int_eq_zero_of_abs_lt_dvd {M x : ℤ} (_hM : 0 < M)
    (hlo : -M < x) (hhi : x < M) (hdvd : M ∣ x) : x = 0 := by
  obtain ⟨k, rfl⟩ := hdvd
  rcases Int.lt_trichotomy k 0 with hk | rfl | hk
  · have : M * k ≤ -M := by nlinarith
    linarith
  · simp
  · have : M ≤ M * k := by nlinarith
    linarith

/-! ## 1. Computable `2`-Adic & `3`-Adic Hensel Solvers -/

/-- Unique `u < 2^K` solving `(m * u + c) % 2^K = 0` for odd `m`. -/
def henselAddZeroTwoPow : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | K + 1, m, c =>
    let u := henselAddZeroTwoPow K m c
    if (m * u + c) % 2 ^ (K + 1) = 0 then u else u + 2 ^ K

/-- Unique `u < 2^L` solving `(m * u) % 2^L = c % 2^L` for odd `m`. -/
def henselMulEqTwoPow : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | L + 1, m, c =>
    let u := henselMulEqTwoPow L m c
    if (m * u) % 2 ^ (L + 1) = c % 2 ^ (L + 1) then u else u + 2 ^ L

/-- Unique `u < 3^M` solving `(m * u) % 3^M = c % 3^M` for `3 ∤ m`. -/
def henselMulEqThreePow : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | M + 1, m, c =>
    let u := henselMulEqThreePow M m c
    let p := 3 ^ M
    let mod := 3 ^ (M + 1)
    if (m * u) % mod = c % mod then u
    else if (m * (u + p)) % mod = c % mod then u + p
    else u + 2 * p

theorem henselAddZeroTwoPow_spec (K m c : ℕ) (hm : m % 2 = 1) :
    henselAddZeroTwoPow K m c < 2 ^ K ∧ (m * henselAddZeroTwoPow K m c + c) % 2 ^ K = 0 := by
  induction K with
  | zero => simp [henselAddZeroTwoPow, Nat.mod_one]
  | succ K ih =>
    rcases ih with ⟨hu_lt, hu_mod⟩
    dsimp only [henselAddZeroTwoPow]
    set u := henselAddZeroTwoPow K m c
    have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ']
    split_ifs with h0
    · refine ⟨?_, h0⟩
      rw [hpow]; omega
    · refine ⟨by rw [hpow]; omega, ?_⟩
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hu_mod
      have hq_odd : q % 2 = 1 := by
        by_contra hne
        have hq0 : q % 2 = 0 := by omega
        have hmul : m * u + c = (2 * 2 ^ K) * (q / 2) := by
          rw [hq]
          have hq_eq : q = 2 * (q / 2) := by omega
          conv_lhs => rw [hq_eq]
          ring
        have hzero : (m * u + c) % 2 ^ (K + 1) = 0 := by
          rw [hpow, hmul, Nat.mul_mod_right]
        exact h0 hzero
      have hid : m * (u + 2 ^ K) + c = (2 * 2 ^ K) * (m / 2 + q / 2 + 1) := by
        have hm_eq : m = 2 * (m / 2) + 1 := by omega
        have hq_eq : q = 2 * (q / 2) + 1 := by omega
        calc m * (u + 2 ^ K) + c
            = (m * u + c) + m * 2 ^ K := by ring
          _ = 2 ^ K * q + m * 2 ^ K := by rw [hq]
          _ = 2 ^ K * (2 * (q / 2) + 1) + (2 * (m / 2) + 1) * 2 ^ K := by
              conv_lhs => rw [hm_eq, hq_eq]
          _ = (2 * 2 ^ K) * (m / 2 + q / 2 + 1) := by ring
      rw [hpow, hid, Nat.mul_mod_right]

theorem henselMulEqTwoPow_spec (L m c : ℕ) (hm : m % 2 = 1) :
    henselMulEqTwoPow L m c < 2 ^ L ∧ (m * henselMulEqTwoPow L m c) % 2 ^ L = c % 2 ^ L := by
  induction L with
  | zero => simp [henselMulEqTwoPow, Nat.mod_one]
  | succ L ih =>
    rcases ih with ⟨hu_lt, hu_mod⟩
    dsimp only [henselMulEqTwoPow]
    set u := henselMulEqTwoPow L m c
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ']
    split_ifs with h0
    · exact ⟨by rw [hpow]; omega, h0⟩
    · refine ⟨by rw [hpow]; omega, ?_⟩
      set p := 2 ^ L
      have hp_pos : 0 < p := Nat.two_pow_pos L
      have hdm_mu := Nat.div_add_mod (m * u) p
      have hdm_c := Nat.div_add_mod c p
      set q1 := (m * u) / p
      set q2 := c / p
      set r := c % p
      have hr_lt : r < p := Nat.mod_lt c hp_pos
      have hmu_eq : m * u = p * q1 + r := by rw [← hu_mod]; exact hdm_mu.symm
      have hc_eq : c = p * q2 + r := hdm_c.symm
      have mod_two_eq : ∀ q : ℕ, (p * q + r) % (2 * p) = p * (q % 2) + r := fun q => by
        have hdq := Nat.div_add_mod q 2
        have hs : p * q + r = (2 * p) * (q / 2) + (p * (q % 2) + r) := by
          conv_lhs => rw [← hdq]
          ring
        rw [hs, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by have := Nat.mod_lt q (by decide : 0 < 2); nlinarith)
      have hq1_ne : q1 % 2 ≠ q2 % 2 := by
        intro heq
        apply h0
        rw [hpow, hmu_eq, hc_eq, mod_two_eq, mod_two_eq, heq]
      have hq1m_eq : (q1 + m) % 2 = q2 % 2 := by omega
      have hmu_p : m * (u + p) = p * (q1 + m) + r := by
        calc m * (u + p) = m * u + p * m := by ring
          _ = p * (q1 + m) + r := by rw [hmu_eq]; ring
      rw [hpow, hmu_p, hc_eq, mod_two_eq, mod_two_eq, hq1m_eq]

theorem henselMulEqThreePow_spec (M m c : ℕ) (hm : m % 3 ≠ 0) :
    henselMulEqThreePow M m c < 3 ^ M ∧ (m * henselMulEqThreePow M m c) % 3 ^ M = c % 3 ^ M := by
  induction M with
  | zero => simp [henselMulEqThreePow, Nat.mod_one]
  | succ M ih =>
    rcases ih with ⟨hu_lt, hu_mod⟩
    dsimp only [henselMulEqThreePow]
    set u := henselMulEqThreePow M m c
    set p := 3 ^ M
    have hpow : 3 ^ (M + 1) = 3 * p := by simp [p, pow_succ']
    have hp_pos : 0 < p := by positivity
    split_ifs with h0 h1
    · exact ⟨by rw [hpow]; omega, h0⟩
    · exact ⟨by rw [hpow]; omega, h1⟩
    · refine ⟨by rw [hpow]; omega, ?_⟩
      have hdm_mu := Nat.div_add_mod (m * u) p
      have hdm_c := Nat.div_add_mod c p
      set q1 := (m * u) / p
      set q2 := c / p
      set r := c % p
      have hr_lt : r < p := Nat.mod_lt c hp_pos
      have hmu_eq : m * u = p * q1 + r := by rw [← hu_mod]; exact hdm_mu.symm
      have hc_eq : c = p * q2 + r := hdm_c.symm
      have mod_three_eq : ∀ q : ℕ, (p * q + r) % (3 * p) = p * (q % 3) + r := fun q => by
        have hdq := Nat.div_add_mod q 3
        have hs : p * q + r = (3 * p) * (q / 3) + (p * (q % 3) + r) := by
          conv_lhs => rw [← hdq]
          ring
        rw [hs, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by have := Nat.mod_lt q (by decide : 0 < 3); nlinarith)
      have hq0 : q1 % 3 ≠ q2 % 3 := by
        intro heq
        apply h0
        rw [hpow, hmu_eq, hc_eq, mod_three_eq, mod_three_eq, heq]
      have hq1 : (q1 + m) % 3 ≠ q2 % 3 := by
        intro heq
        apply h1
        have hmu1 : m * (u + p) = p * (q1 + m) + r := by
          calc m * (u + p) = m * u + p * m := by ring
            _ = p * (q1 + m) + r := by rw [hmu_eq]; ring
        rw [hpow, hmu1, hc_eq, mod_three_eq, mod_three_eq, heq]
      have hq1' : (q1 % 3 + m % 3) % 3 ≠ q2 % 3 := by
        rwa [← Nat.add_mod]
      have hq2' : (q1 + 2 * m) % 3 = (q1 % 3 + 2 * (m % 3)) % 3 := by omega
      have hq2 : (q1 + 2 * m) % 3 = q2 % 3 := by
        rw [hq2']
        rcases (by omega : m % 3 = 1 ∨ m % 3 = 2) with hm1 | hm2
        · rw [hm1] at hq1' ⊢; omega
        · rw [hm2] at hq1' ⊢; omega
      have hmu2 : m * (u + 2 * p) = p * (q1 + 2 * m) + r := by
        calc m * (u + 2 * p) = m * u + 2 * (p * m) := by ring
          _ = p * (q1 + 2 * m) + r := by rw [hmu_eq]; ring
      rw [hpow, hmu2, hc_eq, mod_three_eq, mod_three_eq, hq2]

theorem henselAddZeroTwoPow_unique (K m c u : ℕ) (hm : m % 2 = 1)
    (hu_lt : u < 2 ^ K) (hu_mod : (m * u + c) % 2 ^ K = 0) :
    henselAddZeroTwoPow K m c = u := by
  have hspec := henselAddZeroTwoPow_spec K m c hm
  set v := henselAddZeroTwoPow K m c
  have hcop_base : IsCoprime (m : ℤ) 2 := ⟨1, -((m : ℤ) / 2), by omega⟩
  have hcop : IsCoprime (m : ℤ) ((2 : ℤ) ^ K) := hcop_base.pow_right
  have hdvd_v : ((2 : ℤ) ^ K) ∣ ((m : ℤ) * v + c) := by
    exact_mod_cast Nat.dvd_of_mod_eq_zero hspec.2
  have hdvd_u : ((2 : ℤ) ^ K) ∣ ((m : ℤ) * u + c) := by
    exact_mod_cast Nat.dvd_of_mod_eq_zero hu_mod
  have hdvd_diff : ((2 : ℤ) ^ K) ∣ (m : ℤ) * ((v : ℤ) - u) := by
    have hsub := dvd_sub hdvd_v hdvd_u
    have hid : ((m : ℤ) * v + c) - ((m : ℤ) * u + c) = (m : ℤ) * ((v : ℤ) - u) := by ring
    rwa [hid] at hsub
  have hdvd_vu := hcop.symm.dvd_of_dvd_mul_left hdvd_diff
  have hv_lt : (v : ℤ) < 2 ^ K := by exact_mod_cast hspec.1
  have hu_lt_z : (u : ℤ) < 2 ^ K := by exact_mod_cast hu_lt
  have h0 := int_eq_zero_of_abs_lt_dvd (by positivity) (by linarith) (by linarith) hdvd_vu
  omega

theorem henselMulEqThreePow_unique (M m c u : ℕ) (hm : m % 3 ≠ 0)
    (hu_lt : u < 3 ^ M) (hu_mod : (m * u) % 3 ^ M = c % 3 ^ M) :
    henselMulEqThreePow M m c = u := by
  have hspec := henselMulEqThreePow_spec M m c hm
  set v := henselMulEqThreePow M m c
  have hcop_base : IsCoprime (m : ℤ) 3 := by
    rcases (by omega : m % 3 = 1 ∨ m % 3 = 2) with h1 | h2
    · exact ⟨1, -((m : ℤ) / 3), by omega⟩
    · exact ⟨2, -((2 * (m : ℤ)) / 3), by omega⟩
  have hcop : IsCoprime (m : ℤ) ((3 : ℤ) ^ M) := hcop_base.pow_right
  have hdvd_diff : ((3 : ℤ) ^ M) ∣ (m : ℤ) * ((v : ℤ) - u) := by
    have hmod_n : (m * v) % 3 ^ M = (m * u) % 3 ^ M := hspec.2.trans hu_mod.symm
    have hcongr : Nat.ModEq (3 ^ M) (m * v) (m * u) := hmod_n
    rw [← Int.natCast_modEq_iff] at hcongr
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcongr
    refine ⟨-k, ?_⟩
    push_cast at hk
    linarith
  have hdvd_vu := hcop.symm.dvd_of_dvd_mul_left hdvd_diff
  have hv_lt : (v : ℤ) < 3 ^ M := by exact_mod_cast hspec.1
  have hu_lt_z : (u : ℤ) < 3 ^ M := by exact_mod_cast hu_lt
  have h0 := int_eq_zero_of_abs_lt_dvd (by positivity) (by linarith) (by linarith) hdvd_vu
  omega

/-! ## 2. Local `(B + 2)`-Window Reconstruction & Trajectory Congruence -/

/-- Canonical local `2`-adic head reconstruction `u ∈ [0, 2^K)` solving
`3^(onesTotal K w) * u + wordC K w ≡ 0 [MOD 2^K]`. -/
def localWindowVal (K : ℕ) (w : ℕ → Bool) : ℕ :=
  henselAddZeroTwoPow K (3 ^ onesTotal K w) (wordC K w)

theorem three_pow_mod_two_eq_one (a : ℕ) : (3 ^ a) % 2 = 1 := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    rw [pow_succ']
    omega

theorem two_pow_mod_three_ne_zero (t : ℕ) : (2 ^ t) % 3 ≠ 0 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [pow_succ']
    omega

theorem localWindowVal_spec (K : ℕ) (w : ℕ → Bool) :
    localWindowVal K w < 2 ^ K ∧
      (3 ^ onesTotal K w * localWindowVal K w + wordC K w) % 2 ^ K = 0 :=
  henselAddZeroTwoPow_spec K (3 ^ onesTotal K w) (wordC K w) (three_pow_mod_two_eq_one _)

theorem localWindowVal_unique (K : ℕ) (w : ℕ → Bool) (u : ℕ)
    (hu_lt : u < 2 ^ K) (hu_mod : (3 ^ onesTotal K w * u + wordC K w) % 2 ^ K = 0) :
    localWindowVal K w = u :=
  henselAddZeroTwoPow_unique K (3 ^ onesTotal K w) (wordC K w) u
    (three_pow_mod_two_eq_one _) hu_lt hu_mod

/-- Any residue `u` annihilating `3^(onesTotal K w) * u + wordC K w` mod `2^K` reproduces
all `K` leading shortcut parities `w 0, …, w (K - 1)`. -/
theorem localWindow_iterShortcut_parity (K : ℕ) (w : ℕ → Bool) (u : ℕ)
    (hmod : (3 ^ onesTotal K w * u + wordC K w) % 2 ^ K = 0) :
    ∀ k < K, (CollatzLean.iterShortcut k u) % 2 = if w k then 1 else 0 := by
  induction K generalizing w u with
  | zero => intro k hk; omega
  | succ t ih =>
    have ha1_base : onesTotal 1 w = if w 0 then 1 else 0 := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, onesTotal_succ]
      simp [onesTotal]
    have hc1_base : wordC 1 w = if w 0 then 1 else 0 := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, wordC_succ]
      simp [wordC]
    have ha1 : onesTotal (1 + t) w = (if w 0 then 1 else 0) + onesTotal t (fun j => w (j + 1)) := by
      rw [onesTotal_append 1 t w, ha1_base]
    have hc1 : wordC (1 + t) w =
        3 ^ onesTotal t (fun j => w (j + 1)) * (if w 0 then 1 else 0) +
          2 * wordC t (fun j => w (j + 1)) := by
      rw [wordC_append 1 t w, pow_one, hc1_base]
    rw [show t + 1 = 1 + t by omega, ha1, hc1] at hmod
    set a' := onesTotal t (fun j => w (j + 1))
    set c' := wordC t (fun j => w (j + 1))
    have hpow2 : 2 ^ (1 + t) = 2 * 2 ^ t := by rw [pow_add, pow_one]
    have h3odd := three_pow_mod_two_eq_one a'
    have hu0 : u % 2 = if w 0 then 1 else 0 := by
      have hdvd_full := Nat.dvd_of_mod_eq_zero hmod
      rw [hpow2] at hdvd_full
      have hdvd2 : 2 ∣ 3 ^ ((if w 0 then 1 else 0) + a') * u +
          (3 ^ a' * (if w 0 then 1 else 0) + 2 * c') :=
        dvd_trans (dvd_mul_right 2 (2 ^ t)) hdvd_full
      cases hw0 : w 0
      · simp only [hw0, Bool.false_eq_true, ↓reduceIte, zero_add, mul_zero] at hdvd2 ⊢
        have hmod2 : (3 ^ a' * u + 2 * c') % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd2
        rw [Nat.add_mod, Nat.mul_mod, h3odd] at hmod2
        omega
      · simp only [hw0, ↓reduceIte] at hdvd2 ⊢
        have hid : 3 ^ (1 + a') * u + (3 ^ a' * 1 + 2 * c') =
            3 ^ a' * (3 * u + 1) + 2 * c' := by
          rw [pow_add, pow_one]; ring
        rw [hid] at hdvd2
        have hmod2 : (3 ^ a' * (3 * u + 1) + 2 * c') % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd2
        rw [Nat.add_mod, Nat.mul_mod, h3odd] at hmod2
        omega
    have hnext : (3 ^ a' * CollatzLean.shortcutStep u + c') % 2 ^ t = 0 := by
      have hdvd : 2 * 2 ^ t ∣ 2 * (3 ^ a' * CollatzLean.shortcutStep u + c') := by
        rw [← hpow2]
        have hd0 := Nat.dvd_of_mod_eq_zero hmod
        cases hw0 : w 0
        · have heven : u % 2 = 0 := by simpa [hw0] using hu0
          have hs : CollatzLean.shortcutStep u = u / 2 := by
            unfold CollatzLean.shortcutStep; simp [heven]
          have h2u : 2 * CollatzLean.shortcutStep u = u := by rw [hs]; omega
          simp only [hw0, Bool.false_eq_true, ↓reduceIte, zero_add, mul_zero] at hd0
          convert hd0 using 1
          calc 2 * (3 ^ a' * CollatzLean.shortcutStep u + c')
              = 3 ^ a' * (2 * CollatzLean.shortcutStep u) + 2 * c' := by ring
            _ = 3 ^ a' * u + 2 * c' := by rw [h2u]
        · have hodd : u % 2 = 1 := by simpa [hw0] using hu0
          have hs : CollatzLean.shortcutStep u = (3 * u + 1) / 2 := by
            unfold CollatzLean.shortcutStep; simp [hodd]
          have h2u : 2 * CollatzLean.shortcutStep u = 3 * u + 1 := by rw [hs]; omega
          simp only [hw0, ↓reduceIte] at hd0
          convert hd0 using 1
          calc 2 * (3 ^ a' * CollatzLean.shortcutStep u + c')
              = 3 ^ a' * (2 * CollatzLean.shortcutStep u) + 2 * c' := by ring
            _ = 3 ^ a' * (3 * u + 1) + 2 * c' := by rw [h2u]
            _ = 3 ^ (1 + a') * u + (3 ^ a' * 1 + 2 * c') := by rw [pow_add, pow_one]; ring
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (by decide) hdvd)
    intro k hk
    cases k with
    | zero => simpa [CollatzLean.iterShortcut] using hu0
    | succ j =>
      change (CollatzLean.iterShortcut j (CollatzLean.shortcutStep u)) % 2 =
        if w (j + 1) then 1 else 0
      exact ih (fun i => w (i + 1)) (CollatzLean.shortcutStep u) hnext j (by omega)

/-- Exact step congruence between adjacent `(B + 2)`-windows `u₀ = localWindowVal (B + 2) w`
and `u₁ = localWindowVal (B + 2) (fun k => w (k + 1))`. -/
theorem localWindowVal_step_congr (B : ℕ) (w : ℕ → Bool) :
    ((2 : ℤ) ^ (B + 2)) ∣
      ((2 : ℤ) * localWindowVal (B + 2) (fun k => w (k + 1)) -
        if w 0 then 3 * (localWindowVal (B + 2) w : ℤ) + 1 else (localWindowVal (B + 2) w : ℤ)) := by
  set u₀ := localWindowVal (B + 2) w
  set u₁ := localWindowVal (B + 2) (fun k => w (k + 1))
  have hsp0 := localWindowVal_spec (B + 2) w
  have hsp1 := localWindowVal_spec (B + 2) (fun k => w (k + 1))
  set w1 : ℕ → Bool := fun k => w (k + 1)
  have ha0_base : onesTotal 1 w = if w 0 then 1 else 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, onesTotal_succ]
    simp [onesTotal]
  have hc0_base : wordC 1 w = if w 0 then 1 else 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, wordC_succ]
    simp [wordC]
  have ha0 : onesTotal (B + 2) w = (if w 0 then 1 else 0) + onesTotal (B + 1) w1 := by
    rw [show B + 2 = 1 + (B + 1) by omega, onesTotal_append 1 (B + 1) w, ha0_base]
  have hc0 : wordC (B + 2) w =
      3 ^ onesTotal (B + 1) w1 * (if w 0 then 1 else 0) + 2 * wordC (B + 1) w1 := by
    rw [show B + 2 = 1 + (B + 1) by omega, wordC_append 1 (B + 1) w, pow_one, hc0_base]
  have ha1 : onesTotal (B + 2) w1 = onesTotal (B + 1) w1 + (if w1 (B + 1) then 1 else 0) :=
    onesTotal_succ (B + 1) w1
  have hc1 : wordC (B + 2) w1 =
      if w1 (B + 1) then 3 * wordC (B + 1) w1 + 2 ^ (B + 1) else wordC (B + 1) w1 :=
    wordC_succ (B + 1) w1
  set a₁ := onesTotal (B + 1) w1
  set c₁ := wordC (B + 1) w1
  have hdvd0 : ((2 : ℤ) ^ (B + 2)) ∣
      ((3 : ℤ) ^ a₁ * (if w 0 then 3 * (u₀ : ℤ) + 1 else (u₀ : ℤ)) + 2 * (c₁ : ℤ)) := by
    have hnat : 2 ^ (B + 2) ∣ 3 ^ onesTotal (B + 2) w * u₀ + wordC (B + 2) w :=
      Nat.dvd_of_mod_eq_zero hsp0.2
    have hnat' : 2 ^ (B + 2) ∣
        3 ^ a₁ * (if w 0 then 3 * u₀ + 1 else u₀) + 2 * c₁ := by
      rw [ha0, hc0] at hnat
      cases hw0 : w 0
      · simp only [hw0, Bool.false_eq_true, ↓reduceIte, zero_add, mul_zero] at hnat ⊢
        exact hnat
      · convert hnat using 1
        simp only [hw0, ↓reduceIte, pow_add, pow_one]
        ring
    have hcast : ((2 : ℤ) ^ (B + 2)) ∣
        ((3 ^ a₁ * (if w 0 then 3 * u₀ + 1 else u₀) + 2 * c₁ : ℕ) : ℤ) := by
      exact_mod_cast hnat'
    convert hcast using 1
    cases hw0 : w 0 <;> simp
  have hdvd1_low : 2 ^ (B + 1) ∣ 3 ^ a₁ * u₁ + c₁ := by
    have hnat := Nat.dvd_of_mod_eq_zero hsp1.2
    have hdiv : 2 ^ (B + 1) ∣ 3 ^ onesTotal (B + 2) w1 * u₁ + wordC (B + 2) w1 :=
      dvd_trans ⟨2, by rw [pow_succ]⟩ hnat
    rw [ha1, hc1] at hdiv
    cases hwb : w1 (B + 1)
    · simp only [hwb, Bool.false_eq_true, ↓reduceIte, add_zero] at hdiv
      exact hdiv
    · simp only [hwb, ↓reduceIte] at hdiv
      have hid : 3 ^ (a₁ + 1) * u₁ + (3 * c₁ + 2 ^ (B + 1)) =
          3 * (3 ^ a₁ * u₁ + c₁) + 2 ^ (B + 1) := by
        rw [pow_succ']
        ring
      rw [hid] at hdiv
      have h3m : 2 ^ (B + 1) ∣ 3 * (3 ^ a₁ * u₁ + c₁) := (Nat.dvd_add_left (dvd_refl _)).mp hdiv
      have hcop : Nat.Coprime (2 ^ (B + 1)) 3 :=
        Nat.Coprime.pow_left _ (by decide)
      exact hcop.dvd_of_dvd_mul_left h3m
  have hdvd1 : ((2 : ℤ) ^ (B + 2)) ∣ ((3 : ℤ) ^ a₁ * (2 * (u₁ : ℤ)) + 2 * (c₁ : ℤ)) := by
    have h2 : 2 ^ (B + 2) ∣ 2 * (3 ^ a₁ * u₁ + c₁) := by
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left 2 hdvd1_low
    have h2' : 2 ^ (B + 2) ∣ 3 ^ a₁ * (2 * u₁) + 2 * c₁ := by
      convert h2 using 1
      ring
    exact_mod_cast h2'
  have hdvd_diff : ((2 : ℤ) ^ (B + 2)) ∣ (3 : ℤ) ^ a₁ *
      ((2 : ℤ) * u₁ - if w 0 then 3 * (u₀ : ℤ) + 1 else (u₀ : ℤ)) := by
    have hsub := dvd_sub hdvd1 hdvd0
    have hid : ((3 : ℤ) ^ a₁ * (2 * u₁) + 2 * c₁) -
        ((3 : ℤ) ^ a₁ * (if w 0 then 3 * (u₀ : ℤ) + 1 else (u₀ : ℤ)) + 2 * c₁) =
        (3 : ℤ) ^ a₁ * ((2 : ℤ) * u₁ - if w 0 then 3 * (u₀ : ℤ) + 1 else (u₀ : ℤ)) := by
      ring
    rwa [hid] at hsub
  have h3odd := three_pow_mod_two_eq_one a₁
  have hcop_base : IsCoprime ((3 : ℤ) ^ a₁) 2 := by
    refine ⟨1, -(((3 : ℤ) ^ a₁) / 2), ?_⟩
    have : ((3 : ℤ) ^ a₁) % 2 = 1 := by exact_mod_cast h3odd
    omega
  have hcop : IsCoprime ((3 : ℤ) ^ a₁) ((2 : ℤ) ^ (B + 2)) := hcop_base.pow_right
  exact hcop.symm.dvd_of_dvd_mul_left hdvd_diff

/-- **Counter-Strategy #1 Master Theorem (`all_shift_local_window_iff_integer_cycle`):**
for any period `S`, `S`-periodic parity word `w`, and bit-budget `B`, there exists a `< 2^B`-bounded
`S`-periodic Collatz trajectory realizing `w` **if and only if** the local `(B + 2)`-bit window
reconstruction at **every** cyclic shift `r` lies strictly below `2^B`. -/
theorem all_shift_local_window_iff_integer_cycle (S : ℕ) (w : ℕ → Bool)
    (hw_per : ∀ k, w (k + S) = w k) (B : ℕ) :
    (∃ x : ℕ → ℕ, (∀ k, x (k + S) = x k) ∧
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) ∧ (∀ k, x k < 2 ^ B)) ↔
    (∀ r, localWindowVal (B + 2) (fun k => w (r + k)) < 2 ^ B) := by
  constructor
  · rintro ⟨x, _, hstep, hx_lt⟩ r
    have hblk := collatz_block_eq_wordC (B + 2) (fun k => w (r + k)) (fun k => x (r + k))
      (fun k _ => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hstep (r + k))
    have hmod : (3 ^ onesTotal (B + 2) (fun k => w (r + k)) * x r +
        wordC (B + 2) (fun k => w (r + k))) % 2 ^ (B + 2) = 0 := by
      have hdiv : 2 ^ (B + 2) ∣ 2 ^ (B + 2) * x (r + (B + 2)) := dvd_mul_right _ _
      rw [hblk] at hdiv
      exact Nat.mod_eq_zero_of_dvd hdiv
    have hxr_lt2 : x r < 2 ^ (B + 2) := lt_of_lt_of_le (hx_lt r)
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [localWindowVal_unique (B + 2) (fun k => w (r + k)) (x r) hxr_lt2 hmod]
    exact hx_lt r
  · intro hwin
    refine ⟨fun r => localWindowVal (B + 2) (fun k => w (r + k)), ?_, ?_, hwin⟩
    · intro k
      have hw_eq : (fun j => w (k + S + j)) = fun j => w (k + j) := by
        funext j
        rw [show k + S + j = (k + j) + S by ring, hw_per]
      simp [hw_eq]
    · intro r
      set u₀ := localWindowVal (B + 2) (fun k => w (r + k))
      set u₁ := localWindowVal (B + 2) (fun k => w (r + 1 + k))
      have hu₀_lt : u₀ < 2 ^ B := hwin r
      have hu₁_lt : u₁ < 2 ^ B := hwin (r + 1)
      have hcong := localWindowVal_step_congr B (fun k => w (r + k))
      have hshift_eq : (fun k => w (r + (k + 1))) = fun k => w (r + 1 + k) := by
        funext k; ring_nf
      rw [hshift_eq] at hcong
      change ((2 : ℤ) ^ (B + 2)) ∣
        ((2 : ℤ) * u₁ - if w (r + 0) then 3 * (u₀ : ℤ) + 1 else (u₀ : ℤ)) at hcong
      simp only [Nat.add_zero] at hcong
      have hpow_exp : (2 : ℤ) ^ (B + 2) = 4 * (2 : ℤ) ^ B := by rw [pow_add]; ring
      have hspec0 := localWindowVal_spec (B + 2) (fun k => w (r + k))
      have hpar := localWindow_iterShortcut_parity (B + 2) (fun k => w (r + k)) u₀ hspec0.2 0 (by omega)
      simp only [CollatzLean.iterShortcut, Nat.add_zero] at hpar
      have hu₀_z : (u₀ : ℤ) < 2 ^ B := by exact_mod_cast hu₀_lt
      have hu₁_z : (u₁ : ℤ) < 2 ^ B := by exact_mod_cast hu₁_lt
      cases hwr : w r
      · simp only [hwr, Bool.false_eq_true, ↓reduceIte] at hcong hpar
        have hdiff0 := int_eq_zero_of_abs_lt_dvd (by positivity)
          (by rw [hpow_exp]; linarith) (by rw [hpow_exp]; linarith) hcong
        have heq_step : 2 * u₁ = u₀ := by exact_mod_cast sub_eq_zero.mp hdiff0
        exact ⟨Nat.even_iff.mpr hpar, heq_step⟩
      · simp only [hwr, ↓reduceIte] at hcong hpar
        have hdiff0 := int_eq_zero_of_abs_lt_dvd (by positivity)
          (by rw [hpow_exp]; linarith) (by rw [hpow_exp]; linarith) hcong
        have heq_step : 2 * u₁ = 3 * u₀ + 1 := by exact_mod_cast sub_eq_zero.mp hdiff0
        exact ⟨Nat.odd_iff.mpr hpar, heq_step⟩

/-! ## 3. Counter-Strategy #2: Bi-Radix Head-`mod 2^L` vs. Tail-`mod 3^M` Pincher -/

/-- Canonical `3`-adic tail reconstruction `u ∈ [0, 3^M)` solving
`2^T * u ≡ wordC T suf [MOD 3^M]` using only the `T`-bit suffix `suf`. -/
def tailWindowVal3 (M T : ℕ) (suf : ℕ → Bool) : ℕ :=
  henselMulEqThreePow M (2 ^ T) (wordC T suf)

theorem tailWindowVal3_spec (M T : ℕ) (suf : ℕ → Bool) :
    tailWindowVal3 M T suf < 3 ^ M ∧
      (2 ^ T * tailWindowVal3 M T suf) % 3 ^ M = wordC T suf % 3 ^ M :=
  henselMulEqThreePow_spec M (2 ^ T) (wordC T suf) (two_pow_mod_three_ne_zero T)

theorem tailWindowVal3_unique (M T : ℕ) (suf : ℕ → Bool) (u : ℕ)
    (hu_lt : u < 3 ^ M) (hu_mod : (2 ^ T * u) % 3 ^ M = wordC T suf % 3 ^ M) :
    tailWindowVal3 M T suf = u :=
  henselMulEqThreePow_unique M (2 ^ T) (wordC T suf) u (two_pow_mod_three_ne_zero T) hu_lt hu_mod

/-- **Counter-Strategy #2 Master Theorem (`biradix_head_tail_pincher_eq`):**
on ANY `S`-periodic Collatz cycle with `x 0 < min (2 ^ L) (3 ^ M)` and suffix length `T ≤ S`
carrying at least `M` odd steps (`M ≤ onesTotal T (shift_{S-T} w)`), the `2`-adic head
reconstruction (`w[0..L-1]`) equals the `3`-adic tail reconstruction (`w[S-T..S-1]`) equals `x 0`. -/
theorem biradix_head_tail_pincher_eq (S L M T : ℕ) (hTS : T ≤ S)
    (w : ℕ → Bool) (x : ℕ → ℕ) (hx_per : ∀ k, x (k + S) = x k)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hsuf_ones : M ≤ onesTotal T (fun k => w (S - T + k)))
    (hx_lt2 : x 0 < 2 ^ L) (hx_lt3 : x 0 < 3 ^ M) :
    localWindowVal L w = x 0 ∧
      tailWindowVal3 M T (fun k => w (S - T + k)) = x 0 ∧
      localWindowVal L w = tailWindowVal3 M T (fun k => w (S - T + k)) := by
  have hblk2 := collatz_block_eq_wordC L w x (fun k _ => hstep k)
  have hmod2 : (3 ^ onesTotal L w * x 0 + wordC L w) % 2 ^ L = 0 := by
    have hdiv : 2 ^ L ∣ 2 ^ L * x L := dvd_mul_right _ _
    rw [hblk2] at hdiv
    exact Nat.mod_eq_zero_of_dvd hdiv
  have hhead : localWindowVal L w = x 0 :=
    localWindowVal_unique L w (x 0) hx_lt2 hmod2
  have hblk3 := collatz_block_eq_wordC T (fun k => w (S - T + k)) (fun k => x (S - T + k))
    (fun k _ => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hstep (S - T + k))
  have hxS : x (S - T + T) = x 0 := by
    rw [Nat.sub_add_cancel hTS]
    simpa using hx_per 0
  rw [hxS] at hblk3
  have hdvd3 : 3 ^ M ∣ 3 ^ onesTotal T (fun k => w (S - T + k)) :=
    Nat.pow_dvd_pow 3 hsuf_ones
  have hmod3 : (2 ^ T * x 0) % 3 ^ M = wordC T (fun k => w (S - T + k)) % 3 ^ M := by
    rw [hblk3]
    obtain ⟨q, hq⟩ := hdvd3
    rw [hq, Nat.mul_assoc, Nat.mul_add_mod]
  have htail : tailWindowVal3 M T (fun k => w (S - T + k)) = x 0 :=
    tailWindowVal3_unique M T (fun k => w (S - T + k)) (x 0) hx_lt3 hmod3
  exact ⟨hhead, htail, hhead.trans htail.symm⟩

/-! ## 4. Non-Vacuity: Refuting `B-40` `(65, 41)` Balanced Ghost, `ghostWord28`, & 5 Foils -/

/-- **Explicit kill of `B-40`'s `(65, 41)` balanced ghost by BOTH counter-strategies:**
1. Strategy #1 (`localWindowVal 14 = 7163 ≥ 2^12` at shift `0`), refuting any `< 2^12`-bounded
   periodic Collatz cycle;
2. Strategy #2 (`localWindowVal 12 = 3067 ≠ 2548 = tailWindowVal3 8 13` with `ones = 8`), refuting
   any periodic Collatz cycle with `x 0 < min (2^12) (3^8) = 4096`. -/
theorem b40_balanced_ghost_65_41_refuted :
    let w65 : ℕ → Bool := fun k => decide (isMechOne 41 65 0 (k % 65))
    localWindowVal 14 w65 = 7163 ∧ 2 ^ 12 ≤ localWindowVal 14 w65 ∧
    onesTotal 13 (fun k => w65 (52 + k)) = 8 ∧
    localWindowVal 12 w65 = 3067 ∧
    tailWindowVal3 8 13 (fun k => w65 (52 + k)) = 2548 ∧
    localWindowVal 12 w65 ≠ tailWindowVal3 8 13 (fun k => w65 (52 + k)) := by
  decide

/-- Non-vacuity (`> 2^27`): `ghostWord28` (`D = 2^28 - 9 > 2^27`, `wordC = 5`) is refuted at both
local shift `r = 0` (`localWindowVal 3 ghostWord28 = 3 ≥ 2^1`) and rotated bi-radix pincher
(`0 ≠ 8` at `L = 3, M = 2, T = 2` on `fun k => ghostWord28 (k + 2)`), plus 5-foil sanity (`3n - 1`,
`5n + 1`, `3n + 13`). -/
example :
    ((2 : ℤ) ^ 27 < D_of 28 ghostWord28) ∧
    localWindowVal 3 ghostWord28 = 3 ∧
    2 ^ 1 ≤ localWindowVal 3 ghostWord28 ∧
    localWindowVal 3 (fun k => ghostWord28 (k + 2)) = 0 ∧
    tailWindowVal3 2 2 (fun k => ghostWord28 (k + 2 + 26)) = 8 ∧
    localWindowVal 3 (fun k => decide (k % 3 < 2)) = 3 ∧
    ((2 : ℤ) ^ 10 - 5 ^ 3 = 899 ∧ (2 : ℤ) ^ 10 - 3 ^ 3 = 997) ∧
    (13 * (wordC 28 ghostWord28 : ℤ) = 65) := by
  have hA28 : onesTotal 28 ghostWord28 = 2 := by decide
  have hD28 : (2 : ℤ) ^ 27 < D_of 28 ghostWord28 := by
    unfold D_of; rw [hA28]; norm_num
  have hdec : localWindowVal 3 ghostWord28 = 3 ∧
      2 ^ 1 ≤ localWindowVal 3 ghostWord28 ∧
      localWindowVal 3 (fun k => ghostWord28 (k + 2)) = 0 ∧
      tailWindowVal3 2 2 (fun k => ghostWord28 (k + 2 + 26)) = 8 ∧
      localWindowVal 3 (fun k => decide (k % 3 < 2)) = 3 ∧
      ((2 : ℤ) ^ 10 - 5 ^ 3 = 899 ∧ (2 : ℤ) ^ 10 - 3 ^ 3 = 997) ∧
      (13 * (wordC 28 ghostWord28 : ℤ) = 65) := by
    decide
  exact ⟨hD28, hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2.1, hdec.2.2.2.2.1, hdec.2.2.2.2.2.1,
    hdec.2.2.2.2.2.2⟩

end CollatzAnalytic.BiRadixWindowPincher

#print axioms CollatzAnalytic.BiRadixWindowPincher.henselAddZeroTwoPow_spec
#print axioms CollatzAnalytic.BiRadixWindowPincher.henselMulEqTwoPow_spec
#print axioms CollatzAnalytic.BiRadixWindowPincher.henselMulEqThreePow_spec
#print axioms CollatzAnalytic.BiRadixWindowPincher.localWindow_iterShortcut_parity
#print axioms CollatzAnalytic.BiRadixWindowPincher.all_shift_local_window_iff_integer_cycle
#print axioms CollatzAnalytic.BiRadixWindowPincher.biradix_head_tail_pincher_eq
#print axioms CollatzAnalytic.BiRadixWindowPincher.b40_balanced_ghost_65_41_refuted
