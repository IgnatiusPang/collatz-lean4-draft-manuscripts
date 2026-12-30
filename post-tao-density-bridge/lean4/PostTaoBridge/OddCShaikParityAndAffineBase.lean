/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCFixedFloorCheckpointCore

/-!
# Odd-`c` Shaik Parity-Vector Bijection & Exact Affine Iteration (`PT-325` Stage 1A, File 1/6)

Standalone, `MeasureTheory`-free, `PT #298`-free generalisation of the parity-coding and exact
affine-iterate foundation of Idris Ali Shaik's `FirstPassageLinearTransport` (`Basic.lean` and
`Parity.lean`, with Boolean word adapters from `Barrier.lean`) from `c = 1` to every odd integer
`c ≥ 1`, reusing `PostTaoBridge.OddCFixedFloorCheckpointCore.collatzShortcutC`.

## External Attribution
- Idris Ali Shaik (`FirstPassageLinearTransport`, commit `7239f88`): shortcut parity bijection,
  Boolean parity-word adapters, and affine iteration.
- Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `collatz-fixed-barrier-power-saving`, tag `r8`):
  two-piece fixed-barrier bridge context.

## Scope & Closure Posture
This module is Stage 1A (File 1 of 6) for `PT-325` (odd-`c` small-`X` linear-in-`M`
re-certification bound). Unused `PowerDense`, `NaturalDensityOne`, `orbitMinimum`, and raw
`3n + c` dynamics definitions are omitted. Closure posture: `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCShaikParityAndAffineBase

open scoped BigOperators
open PostTaoBridge.OddCFixedFloorCheckpointCore

/-! ## 1. Odd-`c` Shortcut Orbit, Parity Bits, and Dyadic Shells -/

/-- The `k`-fold iterate of `collatzShortcutC c`. -/
def orbitC (c k n : ℕ) : ℕ :=
  (collatzShortcutC c)^[k] n

/-- The parity bit of the odd-`c` shortcut orbit at step `i`, in `Fin 2`. -/
def parityBitC (c n i : ℕ) : Fin 2 :=
  ⟨orbitC c i n % 2, Nat.mod_lt _ (by omega)⟩

/-- Number of odd states visited among times `0, ..., k - 1`. -/
def oddCountC (c n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (parityBitC c n i : ℕ)

/-- Complete dyadic shell `[2 ^ M, 2 ^ (M + 1))`. -/
def dyadicShell (M : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ M) (2 ^ (M + 1))

@[simp] theorem collatzShortcutC_zero_input (c : ℕ) :
    collatzShortcutC c 0 = 0 := by
  simp [collatzShortcutC]

theorem collatzShortcutC_of_even {c n : ℕ} (hn : n % 2 = 0) :
    collatzShortcutC c n = n / 2 := by
  simp [collatzShortcutC, hn]

theorem collatzShortcutC_of_odd {c n : ℕ} (hn : n % 2 = 1) :
    collatzShortcutC c n = (3 * n + c) / 2 := by
  have hne : n % 2 ≠ 0 := by omega
  simp [collatzShortcutC, hne]

@[simp] theorem orbitC_zero (c n : ℕ) : orbitC c 0 n = n := by
  simp [orbitC]

theorem orbitC_succ (c k n : ℕ) :
    orbitC c (k + 1) n = collatzShortcutC c (orbitC c k n) := by
  simp [orbitC, Function.iterate_succ_apply']

theorem orbitC_add (c j k n : ℕ) :
    orbitC c (j + k) n = orbitC c j (orbitC c k n) := by
  simp [orbitC, Function.iterate_add_apply]

theorem orbitC_shortcutC (c i n : ℕ) :
    orbitC c i (collatzShortcutC c n) = orbitC c (i + 1) n := by
  simp [orbitC, Function.iterate_succ_apply]

theorem orbitC_pos (c k : ℕ) {n : ℕ} (hn : 0 < n) : 0 < orbitC c k n := by
  exact collatzShortcutC_iterate_pos c k hn

@[simp] theorem parityBitC_zero (c n : ℕ) :
    (parityBitC c n 0 : ℕ) = n % 2 := by
  simp [parityBitC]

theorem parityBitC_lt_two (c n i : ℕ) : (parityBitC c n i : ℕ) < 2 :=
  (parityBitC c n i).isLt

theorem parityBitC_le_one (c n i : ℕ) : (parityBitC c n i : ℕ) ≤ 1 := by
  have h := parityBitC_lt_two c n i
  omega

@[simp] theorem oddCountC_zero (c n : ℕ) : oddCountC c n 0 = 0 := by
  simp [oddCountC]

theorem oddCountC_succ (c n k : ℕ) :
    oddCountC c n (k + 1) = oddCountC c n k + (parityBitC c n k : ℕ) := by
  simp [oddCountC, Finset.sum_range_succ]

theorem oddCountC_mono {c n a b : ℕ} (hab : a ≤ b) :
    oddCountC c n a ≤ oddCountC c n b := by
  unfold oddCountC
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
  intro _ _ _
  omega

theorem oddCountC_add (c n j k : ℕ) :
    oddCountC c n (j + k) = oddCountC c n j + oddCountC c (orbitC c j n) k := by
  unfold oddCountC
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [parityBitC]
  rw [← orbitC_add, add_comm j i, orbitC_add]

theorem oddCountC_succ_shift (c H n : ℕ) :
    oddCountC c n (H + 1) =
      (parityBitC c n 0 : ℕ) + oddCountC c (collatzShortcutC c n) H := by
  have h := oddCountC_add c n 1 H
  simpa [add_comm, orbitC, oddCountC_succ, oddCountC_zero] using h

@[simp] theorem mem_dyadicShell {M n : ℕ} :
    n ∈ dyadicShell M ↔ 2 ^ M ≤ n ∧ n < 2 ^ (M + 1) := by
  simp [dyadicShell]

theorem card_dyadicShell (M : ℕ) : (dyadicShell M).card = 2 ^ M := by
  simp [dyadicShell, pow_succ]
  omega

theorem log_two_eq_of_mem_dyadicShell {M n : ℕ} (hn : n ∈ dyadicShell M) :
    Nat.log 2 n = M := by
  have hb := mem_dyadicShell.mp hn
  exact Nat.log_eq_of_pow_le_of_lt_pow hb.1 hb.2

/-! ## 2. Division-Free Shortcut Step and Odd-`c` Parity-Vector Bijection -/

theorem two_mul_collatzShortcutC_of_even {c n : ℕ} (hn : n % 2 = 0) :
    2 * collatzShortcutC c n = n := by
  rw [collatzShortcutC_of_even hn]
  exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hn)

theorem two_mul_collatzShortcutC_of_odd {c n : ℕ}
    (hc : c % 2 = 1) (hn : n % 2 = 1) :
    2 * collatzShortcutC c n = 3 * n + c := by
  rw [collatzShortcutC_of_odd hn]
  apply Nat.mul_div_cancel'
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

/-- Division-free form of one odd-`c` shortcut step. -/
theorem two_mul_collatzShortcutC {c : ℕ} (hc : c % 2 = 1) (n : ℕ) :
    2 * collatzShortcutC c n = 3 ^ (n % 2) * n + c * (n % 2) := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · simp [hn, two_mul_collatzShortcutC_of_even hn]
  · simp [hn, two_mul_collatzShortcutC_of_odd hc hn]

/-- Halving a congruence modulo `2 ^ (H + 1)` consumes one bit. -/
theorem modEq_of_two_mul {H a b : ℕ}
    (h : 2 * a ≡ 2 * b [MOD 2 ^ (H + 1)]) :
    a ≡ b [MOD 2 ^ H] := by
  rw [Nat.modEq_iff_dvd] at h ⊢
  push_cast at h ⊢
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hp : (2 : ℤ) ^ (H + 1) = 2 * 2 ^ H := by ring
  rw [hp] at hk
  linarith

/-- One odd-`c` shortcut step consumes exactly one bit of modular information. -/
theorem collatzShortcutC_modEq {c H n n' : ℕ} (hc : c % 2 = 1)
    (h : n ≡ n' [MOD 2 ^ (H + 1)]) :
    collatzShortcutC c n ≡ collatzShortcutC c n' [MOD 2 ^ H] := by
  have hdvd : (2 : ℕ) ∣ 2 ^ (H + 1) :=
    dvd_pow_self 2 (Nat.succ_ne_zero H)
  have h2 : n % 2 = n' % 2 := h.of_dvd hdvd
  apply modEq_of_two_mul
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have hn' : n' % 2 = 0 := by omega
    rw [two_mul_collatzShortcutC_of_even hn, two_mul_collatzShortcutC_of_even hn']
    exact h
  · have hn' : n' % 2 = 1 := by omega
    rw [two_mul_collatzShortcutC_of_odd hc hn, two_mul_collatzShortcutC_of_odd hc hn']
    exact Nat.ModEq.add_right c (Nat.ModEq.mul_left 3 h)

/-- After `i` odd-`c` shortcut steps, `i` bits of modular information are consumed. -/
theorem orbitC_modEq {c : ℕ} (hc : c % 2 = 1) :
    ∀ i j n n' : ℕ, n ≡ n' [MOD 2 ^ (i + j)] →
      orbitC c i n ≡ orbitC c i n' [MOD 2 ^ j] := by
  intro i
  induction i with
  | zero =>
    intro j n n' h
    simpa using h
  | succ i ih =>
    intro j n n' h
    rw [orbitC_succ, orbitC_succ]
    apply collatzShortcutC_modEq hc
    apply ih
    rwa [show i + (j + 1) = i + 1 + j by omega]

/-- The first `M` odd-`c` parity bits depend only on the residue modulo `2 ^ M`. -/
theorem parityPrefixC_congr {c M n n' : ℕ} (hc : c % 2 = 1)
    (h : n ≡ n' [MOD 2 ^ M]) :
    (fun i : Fin M => parityBitC c n i) =
      (fun i : Fin M => parityBitC c n' i) := by
  funext i
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt i.isLt
  have hstep : orbitC c i n ≡ orbitC c i n' [MOD 2 ^ (j + 1)] := by
    apply orbitC_modEq hc
    rwa [show (i : ℕ) + (j + 1) = M by omega]
  have hdvd : (2 : ℕ) ∣ 2 ^ (j + 1) :=
    dvd_pow_self 2 (Nat.succ_ne_zero j)
  apply Fin.ext
  exact hstep.of_dvd hdvd

/-- Equal odd-`c` parity prefixes force congruence modulo `2 ^ M`. -/
theorem modEq_of_same_parity_prefix_c {c : ℕ} (hc : c % 2 = 1) :
    ∀ M n n' : ℕ,
      (∀ i : ℕ, i < M → orbitC c i n % 2 = orbitC c i n' % 2) →
        n ≡ n' [MOD 2 ^ M] := by
  intro M
  induction M with
  | zero =>
    intro _ _ _
    simpa using Nat.modEq_one
  | succ M ih =>
    intro n n' h
    have hzero : n % 2 = n' % 2 := by
      simpa using h 0 (by omega)
    have htail :
        ∀ i : ℕ, i < M →
          orbitC c i (collatzShortcutC c n) % 2 =
            orbitC c i (collatzShortcutC c n') % 2 := by
      intro i hi
      simpa [orbitC_shortcutC] using h (i + 1) (by omega)
    have hstep : collatzShortcutC c n ≡ collatzShortcutC c n' [MOD 2 ^ M] :=
      ih (collatzShortcutC c n) (collatzShortcutC c n') htail
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have hn' : n' % 2 = 0 := by omega
      have hscaled := hstep.mul_left' 2
      rw [two_mul_collatzShortcutC_of_even hn,
        two_mul_collatzShortcutC_of_even hn'] at hscaled
      simpa [pow_succ, Nat.mul_comm] using hscaled
    · have hn' : n' % 2 = 1 := by omega
      have hscaled := hstep.mul_left' 2
      rw [two_mul_collatzShortcutC_of_odd hc hn,
        two_mul_collatzShortcutC_of_odd hc hn'] at hscaled
      have hthree : 3 * n ≡ 3 * n' [MOD 2 ^ (M + 1)] := by
        apply Nat.ModEq.add_right_cancel' c
        simpa [pow_succ, Nat.mul_comm] using hscaled
      have hcoprime : Nat.Coprime (2 ^ (M + 1)) 3 :=
        (by norm_num : Nat.Coprime 2 3).pow_left (M + 1)
      exact hthree.cancel_left_of_coprime hcoprime

/-- First `M` odd-`c` orbit parity bits of a residue modulo `2 ^ M`. -/
def parityCodeC (c M : ℕ) (n : Fin (2 ^ M)) : Fin M → Fin 2 :=
  fun i => parityBitC c n i

theorem parityCodeC_injective {c : ℕ} (hc : c % 2 = 1) (M : ℕ) :
    Function.Injective (parityCodeC c M) := by
  intro n n' hcode
  apply Fin.ext
  have hprefix :
      ∀ i : ℕ, i < M → orbitC c i n % 2 = orbitC c i n' % 2 := by
    intro i hi
    have hbit := congrFun hcode ⟨i, hi⟩
    exact congrArg Fin.val hbit
  exact (modEq_of_same_parity_prefix_c hc M n n' hprefix).eq_of_lt_of_lt n.isLt n'.isLt

/-- Exact odd-`c` parity-vector bijection on every complete dyadic residue block. -/
theorem parityCodeC_bijective {c : ℕ} (hc : c % 2 = 1) (M : ℕ) :
    Function.Bijective (parityCodeC c M) := by
  apply (Fintype.bijective_iff_injective_and_card (parityCodeC c M)).2
  constructor
  · exact parityCodeC_injective hc M
  · simp

/-- Packaged odd-`c` parity-vector equivalence for downstream counting. -/
noncomputable def parityEquivC (c : ℕ) (hc : c % 2 = 1) (M : ℕ) :
    Fin (2 ^ M) ≃ (Fin M → Fin 2) :=
  Equiv.ofBijective (parityCodeC c M) (parityCodeC_bijective hc M)

/-! ## 3. Boolean Parity-Word Adapters -/

/-- Boolean parity word of a residue modulo `2 ^ M` under `collatzShortcutC c`. -/
def boolParityCodeC (c M : ℕ) (n : Fin (2 ^ M)) : Fin M → Bool :=
  fun i => finTwoEquiv (parityCodeC c M n i)

/-- Boolean form of the exact odd-`c` parity-vector bijection. -/
noncomputable def boolParityEquivC (c : ℕ) (hc : c % 2 = 1) (M : ℕ) :
    Fin (2 ^ M) ≃ (Fin M → Bool) :=
  (parityEquivC c hc M).trans (Equiv.piCongrRight fun _ => finTwoEquiv)

@[simp] theorem boolParityEquivC_apply (c : ℕ) (hc : c % 2 = 1)
    (M : ℕ) (n : Fin (2 ^ M)) :
    boolParityEquivC c hc M n = boolParityCodeC c M n := by
  funext i
  simp [boolParityEquivC, parityEquivC, boolParityCodeC]

/-- Boolean parity word of an arbitrary natural starting value under `collatzShortcutC c`. -/
def boolParityWordC (c M n : ℕ) : Fin M → Bool :=
  fun i => finTwoEquiv (parityBitC c n i)

theorem boolParityWordC_congr {c M n n' : ℕ} (hc : c % 2 = 1)
    (h : n ≡ n' [MOD 2 ^ M]) :
    boolParityWordC c M n = boolParityWordC c M n' := by
  exact congrArg (fun f : Fin M → Fin 2 => fun i => finTwoEquiv (f i))
    (parityPrefixC_congr hc h)

theorem boolParityWordC_mod {c : ℕ} (hc : c % 2 = 1) (M n : ℕ) :
    boolParityWordC c M (n % (2 ^ M)) = boolParityWordC c M n := by
  apply boolParityWordC_congr hc
  show n % 2 ^ M % 2 ^ M = n % 2 ^ M
  exact Nat.mod_mod _ _

@[simp] theorem boolParityCodeC_eq_word (c M : ℕ) (n : Fin (2 ^ M)) :
    boolParityCodeC c M n = boolParityWordC c M n := by
  funext i
  simp [boolParityCodeC, parityCodeC, boolParityWordC]

theorem boolParityWordC_tail (c r n : ℕ) :
    (fun i : Fin r => boolParityWordC c (r + 1) n i.succ) =
      boolParityWordC c r (collatzShortcutC c n) := by
  funext i
  unfold boolParityWordC parityBitC
  simp [orbitC_shortcutC]

/-! ## 4. Exact Odd-`c` Affine Iteration (Scaled, Rational, and Real Forms) -/

/-- Unscaled integer affine correction sum before multiplying by `c`. -/
def affineCorrectionBaseC (c n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k,
    (parityBitC c n i : ℕ) * 2 ^ i *
      3 ^ (oddCountC c n k - oddCountC c n (i + 1))

/-- Integer affine correction term after multiplying the odd-`c` iterate by `2 ^ k`. -/
def affineCorrectionC (c n k : ℕ) : ℕ :=
  c * affineCorrectionBaseC c n k

theorem affineCorrectionC_succ (c n k : ℕ) :
    affineCorrectionC c n (k + 1) =
      3 ^ (parityBitC c n k : ℕ) * affineCorrectionC c n k +
        c * (parityBitC c n k : ℕ) * 2 ^ k := by
  unfold affineCorrectionC affineCorrectionBaseC
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one]
  rw [mul_add]
  congr 1
  · calc
      c * ∑ i ∈ Finset.range k,
            (parityBitC c n i : ℕ) * 2 ^ i *
              3 ^ (oddCountC c n (k + 1) - oddCountC c n (i + 1)) =
          c * ∑ i ∈ Finset.range k,
            3 ^ (parityBitC c n k : ℕ) *
              ((parityBitC c n i : ℕ) * 2 ^ i *
                3 ^ (oddCountC c n k - oddCountC c n (i + 1))) := by
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            have hik : i + 1 ≤ k := by simpa using Finset.mem_range.mp hi
            have hmono : oddCountC c n (i + 1) ≤ oddCountC c n k := oddCountC_mono hik
            have hexp :
                oddCountC c n (k + 1) - oddCountC c n (i + 1) =
                  (oddCountC c n k - oddCountC c n (i + 1)) + (parityBitC c n k : ℕ) := by
              rw [oddCountC_succ]
              omega
            rw [hexp, pow_add]
            ring
      _ = 3 ^ (parityBitC c n k : ℕ) *
            (c * ∑ i ∈ Finset.range k,
              (parityBitC c n i : ℕ) * 2 ^ i *
                3 ^ (oddCountC c n k - oddCountC c n (i + 1))) := by
            rw [← Finset.mul_sum]
            ring
  · ring

/-- Exact odd-`c` affine iteration in division-free form. -/
theorem exact_affine_iterate_scaled_c {c : ℕ} (hc : c % 2 = 1) (n k : ℕ) :
    2 ^ k * orbitC c k n =
      3 ^ (oddCountC c n k) * n + affineCorrectionC c n k := by
  induction k with
  | zero => simp [affineCorrectionC, affineCorrectionBaseC]
  | succ k ih =>
    have hstep :
        2 * orbitC c (k + 1) n =
          3 ^ (parityBitC c n k : ℕ) * orbitC c k n +
            c * (parityBitC c n k : ℕ) := by
      rw [orbitC_succ, two_mul_collatzShortcutC hc]
      rfl
    calc
      2 ^ (k + 1) * orbitC c (k + 1) n =
          2 ^ k * (2 * orbitC c (k + 1) n) := by rw [pow_succ]; ring
      _ = 2 ^ k * (3 ^ (parityBitC c n k : ℕ) * orbitC c k n +
            c * (parityBitC c n k : ℕ)) := by rw [hstep]
      _ = 3 ^ (parityBitC c n k : ℕ) * (2 ^ k * orbitC c k n) +
            c * (parityBitC c n k : ℕ) * 2 ^ k := by ring
      _ = 3 ^ (parityBitC c n k : ℕ) *
            (3 ^ (oddCountC c n k) * n + affineCorrectionC c n k) +
            c * (parityBitC c n k : ℕ) * 2 ^ k := by rw [ih]
      _ = 3 ^ (oddCountC c n (k + 1)) * n + affineCorrectionC c n (k + 1) := by
            rw [oddCountC_succ, affineCorrectionC_succ, pow_add]
            ring

/-- Rational-normalised odd-`c` affine correction term. -/
def affineCorrectionQC (c n k : ℕ) : ℚ :=
  (c : ℚ) * ∑ i ∈ Finset.range k,
    ((parityBitC c n i : ℕ) : ℚ) *
      (3 : ℚ) ^ (oddCountC c n k - oddCountC c n (i + 1)) /
        (2 : ℚ) ^ (k - i)

theorem affineCorrectionC_cast_div (c n k : ℕ) :
    (affineCorrectionC c n k : ℚ) / (2 : ℚ) ^ k = affineCorrectionQC c n k := by
  unfold affineCorrectionC affineCorrectionBaseC affineCorrectionQC
  push_cast
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := Nat.le_of_lt (Finset.mem_range.mp hi)
  have hk : k = i + (k - i) := by omega
  rw [hk, pow_add]
  field_simp
  rw [Nat.add_sub_cancel_left]

/-- Exact odd-`c` affine iteration in rational form. -/
theorem exact_affine_iterate_c {c : ℕ} (hc : c % 2 = 1) (n k : ℕ) :
    (orbitC c k n : ℚ) =
      (3 : ℚ) ^ (oddCountC c n k) / (2 : ℚ) ^ k * (n : ℚ) +
        affineCorrectionQC c n k := by
  rw [← affineCorrectionC_cast_div, div_mul_eq_mul_div, ← add_div]
  have hpow : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  apply (eq_div_iff hpow).2
  have hscaled :
      (2 : ℚ) ^ k * (orbitC c k n : ℚ) =
        (3 : ℚ) ^ (oddCountC c n k) * (n : ℚ) + (affineCorrectionC c n k : ℚ) := by
    exact_mod_cast exact_affine_iterate_scaled_c hc n k
  simpa [mul_comm] using hscaled

/-- Exact odd-`c` affine iteration in real form with explicit linear factor `c`. -/
theorem exact_affine_iterate_real_c {c : ℕ} (hc : c % 2 = 1) (n k : ℕ) :
    (orbitC c k n : ℝ) =
      (3 : ℝ) ^ (oddCountC c n k) / (2 : ℝ) ^ k * (n : ℝ) +
        (c : ℝ) * ∑ i ∈ Finset.range k,
          ((parityBitC c n i : ℕ) : ℝ) *
            (3 : ℝ) ^ (oddCountC c n k - oddCountC c n (i + 1)) /
              (2 : ℝ) ^ (k - i) := by
  have hcorr :
      (affineCorrectionC c n k : ℝ) / (2 : ℝ) ^ k =
        (c : ℝ) * ∑ i ∈ Finset.range k,
          ((parityBitC c n i : ℕ) : ℝ) *
            (3 : ℝ) ^ (oddCountC c n k - oddCountC c n (i + 1)) /
              (2 : ℝ) ^ (k - i) := by
    unfold affineCorrectionC affineCorrectionBaseC
    push_cast
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k := Nat.le_of_lt (Finset.mem_range.mp hi)
    have hk : k = i + (k - i) := by omega
    rw [hk, pow_add]
    field_simp
    rw [Nat.add_sub_cancel_left]
  rw [← hcorr, div_mul_eq_mul_div, ← add_div]
  have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  apply (eq_div_iff hpow).2
  have hscaled :
      (2 : ℝ) ^ k * (orbitC c k n : ℝ) =
        (3 : ℝ) ^ (oddCountC c n k) * (n : ℝ) + (affineCorrectionC c n k : ℝ) := by
    exact_mod_cast exact_affine_iterate_scaled_c hc n k
  simpa [mul_comm] using hscaled

/-! ## 5. Non-Vacuity Witnesses (`3x + 5` and `3x + 1`) -/

/-- Non-vacuity witness confirming the odd-`c` bijection and concrete shortcut orbits for
`3x + 5` (including cycles `19` and `23` of period `5`) and `3x + 1` (cycle `1` of period `2`). -/
theorem shaik_parity_nonvacuity_witness :
    Function.Bijective (parityCodeC 5 4) ∧
    Function.Bijective (parityCodeC 1 4) ∧
    orbitC 5 5 19 = 19 ∧
    orbitC 5 5 23 = 23 ∧
    orbitC 1 2 1 = 1 := by
  refine ⟨parityCodeC_bijective (by norm_num) 4,
    parityCodeC_bijective (by norm_num) 4, ?_, ?_, ?_⟩ <;> decide

end PostTaoBridge.OddCShaikParityAndAffineBase
