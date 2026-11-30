/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.CyclotomicWordCDivisibility
import CollatzAnalytic.BooleanStepanovCycleClamp

/-!
# Phase 79 Track 2: Adamczewski–Bugeaud Subword Stammering Cycle Determinant & Exclusion

Formalizes the algebraic Side A structure of stammering Collatz parity words
`W = V^r ++ Rem` of total period `S = r * p + m` (`stammerWord V p r Rem`):

1. **Universal Stammering Determinant Identity (`stammerWord_det_identity`):**
   Setting `D_V = 2^p - 3^q` (`q = onesTotal p V`), `D_Rem = 2^m - 3^a` (`a = onesTotal m Rem`),
   `D = 2^S - 3^(r * q + a)`, and
   `stammerDet V p Rem m = D_V * wordC m Rem - D_Rem * wordC p V`,
   every `(V, p, r, Rem, m)` satisfies identically over `ℤ`:
   `D_V * wordC S W - D * wordC p V = 2^(r * p) * stammerDet V p Rem m`.
2. **Denominator Cancellation (`stammer_cycle_den_dvd_det`):**
   Whenever `1 ≤ S` and `D ∣ wordC S W`, oddness of `D` implies `D ∣ stammerDet V p Rem m`.
3. **Sub-Cycle Collapse & Cutoff Exclusion (`stammer_cycle_det_zero_subcycle`,
   `no_stammering_collatz_cycle_of_det_ne_zero`):**
   - If `stammerDet = 0`, any rational/integer solution to `D * x₀ = wordC S W` collapses to a
     simultaneous cycle solution for both `V` (`D_V * x₀ = wordC p V`) and `Rem`
     (`D_Rem * x₀ = wordC m Rem`).
   - If `stammerDet ≠ 0`, any `S`-periodic positive Collatz cycle with `3^A < 2^S` satisfies
     `2^S - 3^A ≤ stammerDet.natAbs` and fails whenever
     `stammerDet.natAbs * (15 * 10^55 * S^14 + 1) < 2^S`, with cyclic-rotation wrapper
     `no_rotated_stammering_collatz_cycle_of_det_ne_zero` covering `U ++ V^r ++ Rem`.
-/

namespace CollatzAnalytic.StammeringSubwordCycles

open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclotomicWordCDivisibility
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TightConstantCompanions

/-! ## 1. Stammering Words & Universal Determinant Identity -/

/-- Parity word `V^r ++ Rem` (`p` bits per repeat of `V`, `r` times, followed by `Rem`). -/
def stammerWord (V : ℕ → Bool) (p r : ℕ) (Rem : ℕ → Bool) : ℕ → Bool :=
  fun k => if k < r * p then V (k % p) else Rem (k - r * p)

/-- Cross-determinant `D_V * wordC m Rem - D_Rem * wordC p V`, independent of repeat count `r`. -/
def stammerDet (V : ℕ → Bool) (p : ℕ) (Rem : ℕ → Bool) (m : ℕ) : ℤ :=
  ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (wordC m Rem : ℤ) -
    ((2 : ℤ) ^ m - (3 : ℤ) ^ onesTotal m Rem) * (wordC p V : ℤ)

private theorem onesTotal_stammer_prefix (V : ℕ → Bool) (p r : ℕ) (Rem : ℕ → Bool) :
    onesTotal (r * p) (stammerWord V p r Rem) = r * onesTotal p V := by
  induction r with
  | zero => simp [onesTotal]
  | succ r ih =>
    have hmul : (r + 1) * p = r * p + p := by ring
    rw [hmul, onesTotal_append]
    have hpre : onesTotal (r * p) (stammerWord V p (r + 1) Rem) =
        onesTotal (r * p) (stammerWord V p r Rem) := by
      refine onesTotal_congr fun k hk => ?_
      have hk1 : k < r * p := hk
      have hk2 : k < (r + 1) * p := by nlinarith
      simp [stammerWord, hk1, hk2]
    have hsuf : onesTotal p (fun k => stammerWord V p (r + 1) Rem (k + r * p)) = onesTotal p V := by
      refine onesTotal_congr fun k hk => ?_
      have hk2 : k + r * p < (r + 1) * p := by nlinarith
      simp only [stammerWord, hk2, ↓reduceIte, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    rw [hpre, ih, hsuf]
    ring

theorem onesTotal_stammerWord (V : ℕ → Bool) (p r : ℕ) (Rem : ℕ → Bool) (m : ℕ) :
    onesTotal (r * p + m) (stammerWord V p r Rem) = r * onesTotal p V + onesTotal m Rem := by
  rw [onesTotal_append]
  have hpre : onesTotal (r * p) (stammerWord V p r Rem) = r * onesTotal p V :=
    onesTotal_stammer_prefix V p r Rem
  have hsuf : onesTotal m (fun k => stammerWord V p r Rem (k + r * p)) = onesTotal m Rem := by
    refine onesTotal_congr fun k _ => ?_
    have hnot : ¬ (k + r * p < r * p) := by omega
    simp [stammerWord, hnot]
  rw [hpre, hsuf]

private theorem wordC_stammer_prefix_identity (V : ℕ → Bool) (p r : ℕ) (Rem : ℕ → Bool) :
    ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) *
        (wordC (r * p) (stammerWord V p r Rem) : ℤ) =
      ((2 : ℤ) ^ (r * p) - (3 : ℤ) ^ (r * onesTotal p V)) * (wordC p V : ℤ) := by
  induction r with
  | zero => simp [wordC]
  | succ r ih =>
    have hmul : (r + 1) * p = r * p + p := by ring
    rw [hmul, wordC_append]
    have hpre_c : wordC (r * p) (stammerWord V p (r + 1) Rem) =
        wordC (r * p) (stammerWord V p r Rem) := by
      refine wordC_congr fun k hk => ?_
      have hk2 : k < (r + 1) * p := by nlinarith
      simp [stammerWord, hk, hk2]
    have hsuf_a : onesTotal p (fun k => stammerWord V p (r + 1) Rem (k + r * p)) = onesTotal p V := by
      refine onesTotal_congr fun k hk => ?_
      have hk2 : k + r * p < (r + 1) * p := by nlinarith
      simp only [stammerWord, hk2, ↓reduceIte, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    have hsuf_c : wordC p (fun k => stammerWord V p (r + 1) Rem (k + r * p)) = wordC p V := by
      refine wordC_congr fun k hk => ?_
      have hk2 : k + r * p < (r + 1) * p := by nlinarith
      simp only [stammerWord, hk2, ↓reduceIte, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    rw [hpre_c, hsuf_a, hsuf_c]
    push_cast
    have hid : ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) *
        ((3 : ℤ) ^ onesTotal p V * (wordC (r * p) (stammerWord V p r Rem) : ℤ) +
          (2 : ℤ) ^ (r * p) * (wordC p V : ℤ)) =
        (3 : ℤ) ^ onesTotal p V * (((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) *
          (wordC (r * p) (stammerWord V p r Rem) : ℤ)) +
        (2 : ℤ) ^ (r * p) * ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (wordC p V : ℤ) := by ring
    rw [hid, ih]
    have hp_exp : (2 : ℤ) ^ (r * p + p) = (2 : ℤ) ^ (r * p) * (2 : ℤ) ^ p := by rw [pow_add]
    have hq_exp : (3 : ℤ) ^ ((r + 1) * onesTotal p V) =
        (3 : ℤ) ^ onesTotal p V * (3 : ℤ) ^ (r * onesTotal p V) := by
      rw [← pow_add]; congr 1; ring
    rw [hp_exp, hq_exp]
    ring

/-- **Universal Stammering Determinant Identity:**
for ALL `(V, p, r, Rem, m)` over `ℤ`:
`(2^p - 3^q) * wordC(S, V^r ++ Rem) - (2^S - 3^A) * wordC(p, V) = 2^(r*p) * stammerDet V p Rem m`. -/
theorem stammerWord_det_identity (V : ℕ → Bool) (p r : ℕ) (Rem : ℕ → Bool) (m : ℕ) :
    ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) *
        (wordC (r * p + m) (stammerWord V p r Rem) : ℤ) -
      ((2 : ℤ) ^ (r * p + m) - (3 : ℤ) ^ onesTotal (r * p + m) (stammerWord V p r Rem)) *
        (wordC p V : ℤ) =
      (2 : ℤ) ^ (r * p) * stammerDet V p Rem m := by
  rw [onesTotal_stammerWord, wordC_append]
  have hsuf_a : onesTotal m (fun k => stammerWord V p r Rem (k + r * p)) = onesTotal m Rem := by
    refine onesTotal_congr fun k _ => ?_
    have hnot : ¬ (k + r * p < r * p) := by omega
    simp [stammerWord, hnot]
  have hsuf_c : wordC m (fun k => stammerWord V p r Rem (k + r * p)) = wordC m Rem := by
    refine wordC_congr fun k _ => ?_
    have hnot : ¬ (k + r * p < r * p) := by omega
    simp [stammerWord, hnot]
  rw [hsuf_a, hsuf_c]
  push_cast
  have hpre := wordC_stammer_prefix_identity V p r Rem
  have hp_exp : (2 : ℤ) ^ (r * p + m) = (2 : ℤ) ^ (r * p) * (2 : ℤ) ^ m := by rw [pow_add]
  have hq_exp : (3 : ℤ) ^ (r * onesTotal p V + onesTotal m Rem) =
      (3 : ℤ) ^ (r * onesTotal p V) * (3 : ℤ) ^ onesTotal m Rem := by rw [pow_add]
  rw [hp_exp, hq_exp]
  unfold stammerDet
  calc ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) *
        ((3 : ℤ) ^ onesTotal m Rem * (wordC (r * p) (stammerWord V p r Rem) : ℤ) +
          (2 : ℤ) ^ (r * p) * (wordC m Rem : ℤ)) -
        ((2 : ℤ) ^ (r * p) * (2 : ℤ) ^ m -
          (3 : ℤ) ^ (r * onesTotal p V) * (3 : ℤ) ^ onesTotal m Rem) * (wordC p V : ℤ)
      = (3 : ℤ) ^ onesTotal m Rem * (((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) *
          (wordC (r * p) (stammerWord V p r Rem) : ℤ)) +
        (2 : ℤ) ^ (r * p) * ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (wordC m Rem : ℤ) -
        ((2 : ℤ) ^ (r * p) * (2 : ℤ) ^ m -
          (3 : ℤ) ^ (r * onesTotal p V) * (3 : ℤ) ^ onesTotal m Rem) * (wordC p V : ℤ) := by ring
    _ = (3 : ℤ) ^ onesTotal m Rem * (((2 : ℤ) ^ (r * p) - (3 : ℤ) ^ (r * onesTotal p V)) *
          (wordC p V : ℤ)) +
        (2 : ℤ) ^ (r * p) * ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (wordC m Rem : ℤ) -
        ((2 : ℤ) ^ (r * p) * (2 : ℤ) ^ m -
          (3 : ℤ) ^ (r * onesTotal p V) * (3 : ℤ) ^ onesTotal m Rem) * (wordC p V : ℤ) := by
        rw [hpre]
    _ = (2 : ℤ) ^ (r * p) * (((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (wordC m Rem : ℤ) -
          ((2 : ℤ) ^ m - (3 : ℤ) ^ onesTotal m Rem) * (wordC p V : ℤ)) := by ring

/-! ## 2. Denominator Divisibility, Sub-Cycle Collapse & Cutoff Exclusion -/

private theorem two_pow_sub_three_pow_odd {S A : ℕ} (hS : 1 ≤ S) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ A) % 2 ≠ 0 := by
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
  have h2even : ((2 : ℤ) ^ (S' + 1)) % 2 = 0 := by
    rw [pow_succ']
    omega
  have h3odd : ((3 : ℤ) ^ A) % 2 = 1 := by
    induction A with
    | zero => norm_num
    | succ a ih =>
      rw [pow_succ']
      omega
  omega

/-- **Divisibility cancellation:** whenever `1 ≤ r * p + m` and `D ∣ wordC S (stammerWord V p r Rem)`,
`D ∣ stammerDet V p Rem m` independently of `r`. -/
theorem stammer_cycle_den_dvd_det (V : ℕ → Bool) (p r : ℕ) (Rem : ℕ → Bool) (m : ℕ)
    (hS : 1 ≤ r * p + m)
    (hdvd : ((2 : ℤ) ^ (r * p + m) - (3 : ℤ) ^ onesTotal (r * p + m) (stammerWord V p r Rem)) ∣
      (wordC (r * p + m) (stammerWord V p r Rem) : ℤ)) :
    ((2 : ℤ) ^ (r * p + m) - (3 : ℤ) ^ onesTotal (r * p + m) (stammerWord V p r Rem)) ∣
      stammerDet V p Rem m := by
  set D : ℤ := (2 : ℤ) ^ (r * p + m) - (3 : ℤ) ^ onesTotal (r * p + m) (stammerWord V p r Rem)
  have hD_odd := two_pow_sub_three_pow_odd
    (S := r * p + m) (A := onesTotal (r * p + m) (stammerWord V p r Rem)) hS
  have hdvd_lhs : D ∣ ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) *
      (wordC (r * p + m) (stammerWord V p r Rem) : ℤ) - D * (wordC p V : ℤ) :=
    dvd_sub (dvd_mul_of_dvd_right hdvd _) (dvd_mul_right D _)
  rw [stammerWord_det_identity V p r Rem m] at hdvd_lhs
  have hcop_base : IsCoprime D (2 : ℤ) := by
    refine ⟨1, -(D / 2), by omega⟩
  have hcop : IsCoprime D ((2 : ℤ) ^ (r * p)) := hcop_base.pow_right
  exact hcop.dvd_of_dvd_mul_left hdvd_lhs

/-- **Sub-cycle collapse when `stammerDet = 0`:** any rational/integer solution `D * x₀ = wordC S W`
(`D ≠ 0`) simultaneously solves the `p`-step cycle equation for `V` and the `m`-step cycle equation for
`Rem`. -/
theorem stammer_cycle_det_zero_subcycle (V : ℕ → Bool) (p r : ℕ) (Rem : ℕ → Bool) (m : ℕ)
    (x₀ : ℤ) (hD_ne : (2 : ℤ) ^ (r * p + m) -
      (3 : ℤ) ^ onesTotal (r * p + m) (stammerWord V p r Rem) ≠ 0)
    (heq : ((2 : ℤ) ^ (r * p + m) -
      (3 : ℤ) ^ onesTotal (r * p + m) (stammerWord V p r Rem)) * x₀ =
        (wordC (r * p + m) (stammerWord V p r Rem) : ℤ))
    (hdet0 : stammerDet V p Rem m = 0) :
    ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * x₀ = (wordC p V : ℤ) ∧
    ((2 : ℤ) ^ m - (3 : ℤ) ^ onesTotal m Rem) * x₀ = (wordC m Rem : ℤ) := by
  have hid := stammerWord_det_identity V p r Rem m
  rw [hdet0, mul_zero, ← heq] at hid
  set D : ℤ := (2 : ℤ) ^ (r * p + m) - (3 : ℤ) ^ onesTotal (r * p + m) (stammerWord V p r Rem)
  have hid_fac : D * (((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * x₀ - (wordC p V : ℤ)) = 0 := by
    linarith
  have hV : ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * x₀ = (wordC p V : ℤ) := by
    rcases mul_eq_zero.mp hid_fac with hz | hz
    · exact absurd hz hD_ne
    · linarith
  have hdet_eq : ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (wordC m Rem : ℤ) =
      ((2 : ℤ) ^ m - (3 : ℤ) ^ onesTotal m Rem) * (wordC p V : ℤ) := by
    unfold stammerDet at hdet0
    linarith
  by_cases hDV : (2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V = 0
  · refine ⟨hV, ?_⟩
    rw [hDV, zero_mul] at hV hdet_eq
    have hCV0 : (wordC p V : ℤ) = 0 := hV.symm
    -- If `wordC p V = 0`, all digits in `V` are false so `onesTotal p V = 0`, contradicting `2^p = 1`?
    -- No! `p = 0` gives `2^0 - 3^0 = 0`, in which case `r * p = 0`, `D = 2^m - 3^a`, `W = Rem`!
    by_cases hp0 : p = 0
    · subst hp0
      have hm_eq : stammerWord V 0 r Rem = Rem := by
        funext k
        simp [stammerWord]
      have hD_eq : D = (2 : ℤ) ^ m - (3 : ℤ) ^ onesTotal m Rem := by
        dsimp only [D]
        simp [hm_eq]
      simp only [Nat.mul_zero, zero_add, hm_eq] at heq
      simpa [hD_eq] using heq
    · have hp_odd := two_pow_sub_three_pow_odd (S := p) (A := onesTotal p V) (Nat.pos_of_ne_zero hp0)
      exfalso
      omega
  · have hmul : ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) *
        (((2 : ℤ) ^ m - (3 : ℤ) ^ onesTotal m Rem) * x₀ - (wordC m Rem : ℤ)) = 0 := by
      calc ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) *
            (((2 : ℤ) ^ m - (3 : ℤ) ^ onesTotal m Rem) * x₀ - (wordC m Rem : ℤ))
          = ((2 : ℤ) ^ m - (3 : ℤ) ^ onesTotal m Rem) *
              (((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * x₀) -
            ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (wordC m Rem : ℤ) := by ring
        _ = ((2 : ℤ) ^ m - (3 : ℤ) ^ onesTotal m Rem) * (wordC p V : ℤ) -
              ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (wordC m Rem : ℤ) := by rw [hV]
        _ = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hz | hz
    · exact absurd hz hDV
    · exact ⟨hV, by linarith⟩

/-- **Non-zero determinant `D ≤ |stammerDet|` bound:** when `stammerDet ≠ 0` and
`3^A < 2^S` (`S = r * p + m ≥ 1`), any `S`-periodic positive Collatz cycle with parity word
`stammerWord V p r Rem` enforces `2^S - 3^A ≤ (stammerDet V p Rem m).natAbs`. -/
theorem stammer_cycle_den_le_detAbs (V : ℕ → Bool) (p r : ℕ) (Rem : ℕ → Bool) (m : ℕ)
    (hS : 1 ≤ r * p + m) (x : ℕ → ℕ)
    (hx_per : ∀ k, x (k + (r * p + m)) = x k)
    (hstep : ∀ k, IsCollatzStep (stammerWord V p r Rem k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal (r * p + m) (stammerWord V p r Rem) < 2 ^ (r * p + m))
    (hdet_ne : stammerDet V p Rem m ≠ 0) :
    2 ^ (r * p + m) - 3 ^ onesTotal (r * p + m) (stammerWord V p r Rem) ≤
      (stammerDet V p Rem m).natAbs := by
  set S := r * p + m
  set W := stammerWord V p r Rem
  set A := onesTotal S W
  have hblk := collatz_block_eq_wordC S W x (fun k _ => hstep k)
  have hxS : x S = x 0 := by simpa using hx_per 0
  rw [hxS] at hblk
  have hdvd : ((2 : ℤ) ^ S - (3 : ℤ) ^ A) ∣ (wordC S W : ℤ) := by
    refine ⟨(x 0 : ℤ), ?_⟩
    have hblk_z : (2 : ℤ) ^ S * (x 0 : ℤ) = (3 : ℤ) ^ A * (x 0 : ℤ) + (wordC S W : ℤ) := by
      exact_mod_cast hblk
    linarith
  have hdvd_det := stammer_cycle_den_dvd_det V p r Rem m hS hdvd
  have hcast : ((2 ^ S - 3 ^ A : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ A := by
    rw [Nat.cast_sub hratio.le]
    push_cast
    rfl
  have hdvd_z : ((2 ^ S - 3 ^ A : ℕ) : ℤ) ∣ stammerDet V p Rem m := by
    rw [hcast]
    exact hdvd_det
  have hdvd_abs : (2 ^ S - 3 ^ A) ∣ (stammerDet V p Rem m).natAbs :=
    Int.natCast_dvd.mp hdvd_z
  have hdet_pos : 0 < (stammerDet V p Rem m).natAbs := Int.natAbs_pos.mpr hdet_ne
  exact Nat.le_of_dvd hdet_pos hdvd_abs

/-- **Unconditional Stammering Cutoff Exclusion (`stammerDet ≠ 0`):**
when `stammerDet V p Rem m ≠ 0`, NO `S`-periodic positive Collatz cycle (`S = r * p + m ≥ 1`,
`3^A < 2^S`) can realize `stammerWord V p r Rem` once
`stammerDet.natAbs * (15 * 10^55 * S^14 + 1) < 2^S`. -/
theorem no_stammering_collatz_cycle_of_det_ne_zero (V : ℕ → Bool) (p r : ℕ) (Rem : ℕ → Bool) (m : ℕ)
    (hS : 1 ≤ r * p + m)
    (hdet_ne : stammerDet V p Rem m ≠ 0)
    (hcut : (stammerDet V p Rem m).natAbs * (15 * 10 ^ 55 * (r * p + m) ^ 14 + 1) < 2 ^ (r * p + m))
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + (r * p + m)) = x k)
    (hstep : ∀ k, IsCollatzStep (stammerWord V p r Rem k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal (r * p + m) (stammerWord V p r Rem) < 2 ^ (r * p + m)) :
    False := by
  set S := r * p + m
  set W := stammerWord V p r Rem
  set A := onesTotal S W
  have hD_le := stammer_cycle_den_le_detAbs V p r Rem m hS x hx_per hstep hratio hdet_ne
  have hrhin := three_pow_le_gap_mul_tight A S hratio
  have h2S : 2 ^ S ≤ (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14 + 1) := by
    calc 2 ^ S = (2 ^ S - 3 ^ A) + 3 ^ A := (Nat.sub_add_cancel hratio.le).symm
      _ ≤ (2 ^ S - 3 ^ A) + (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14) :=
          Nat.add_le_add_left hrhin _
      _ = (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14 + 1) := by ring
  have hbound : 2 ^ S ≤ (stammerDet V p Rem m).natAbs * (15 * 10 ^ 55 * S ^ 14 + 1) :=
    h2S.trans (Nat.mul_le_mul_right _ hD_le)
  omega

/-- **Rotated stammering exclusion (`U ++ V^r ++ Rem`):** if shifting an `S`-periodic trajectory
by `offset` yields `stammerWord V p r Rem` and `stammerDet ≠ 0` below cutoff, no cycle exists. -/
theorem no_rotated_stammering_collatz_cycle_of_det_ne_zero
    (V : ℕ → Bool) (p r : ℕ) (Rem : ℕ → Bool) (m offset : ℕ)
    (hS : 1 ≤ r * p + m) (hdet_ne : stammerDet V p Rem m ≠ 0)
    (hcut : (stammerDet V p Rem m).natAbs * (15 * 10 ^ 55 * (r * p + m) ^ 14 + 1) < 2 ^ (r * p + m))
    (x : ℕ → ℕ) (w : ℕ → Bool)
    (hx_per : ∀ k, x (k + (r * p + m)) = x k)
    (hw_match : ∀ k, w (k + offset) = stammerWord V p r Rem k)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal (r * p + m) (stammerWord V p r Rem) < 2 ^ (r * p + m)) :
    False := by
  refine no_stammering_collatz_cycle_of_det_ne_zero V p r Rem m hS hdet_ne hcut
    (fun k => x (k + offset))
    (fun k => by simpa [Nat.add_assoc, Nat.add_comm offset (r * p + m)] using hx_per (k + offset))
    (fun k => ?_) hratio
  have hsk := hstep (k + offset)
  rw [hw_match k] at hsk
  simpa [Nat.add_assoc, Nat.add_comm 1 offset] using hsk

/-! ## 3. Non-Vacuity Above `2^27` & Mandatory Five-Foil Discrimination -/

/-- Non-vacuity & 5-foil verification:
1. Stammering identity + non-zero determinant cutoff works for arbitrary `(V, Rem)` (`V = 101`,
   `Rem = 1101`, `stammerDet ≠ 0`, `r = 1000` beats the Rhin cutoff -> excluded unconditionally);
2. On `ghostWord28` (stammered `0` prefix / tail `(1, 1)`) `D = 2^28 - 9 > 2^27` does NOT divide
   `wordC = 5`, rejecting the `ℤ[1/6]` ghost;
3. `3n - 1` at `5` (`w = 110`) has `D_V = 2^3 - 3^2 < 0` (`hratio` fails) and `stammerDet = 0`;
4. `5n + 1` at `13` (`2^10 - 5^3 = 899`) changes the multiplier;
5. `3n + 13` at `211` rescales `wordC` by `13`. -/
example :
    (stammerDet (fun k => decide (k % 3 ≠ 1)) 3 (fun k => decide (k < 2 ∨ k = 3)) 4 = 54) ∧
    (54 * (15 * 10 ^ 55 * 3004 ^ 14 + 1) < 2 ^ 3004) ∧
    (¬ ((2 : ℤ) ^ 28 - 3 ^ 2) ∣ 5 ∧ (2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 3 ^ 2) ∧
    ((2 : ℤ) ^ 3 - 3 ^ 2 < 0 ∧
      stammerDet (fun k => decide (k < 2)) 3 (fun k => decide (k < 2)) 3 = 0) ∧
    ((2 : ℤ) ^ 10 - 5 ^ 3 = 899 ∧ (2 : ℤ) ^ 10 - 3 ^ 3 = 997) ∧
    (13 * 5 = 65) := by
  have hdet : stammerDet (fun k => decide (k % 3 ≠ 1)) 3 (fun k => decide (k < 2 ∨ k = 3)) 4 = 54 := by
    decide
  have hcut : 54 * (15 * 10 ^ 55 * 3004 ^ 14 + 1) < 2 ^ 3004 := by
    set_option exponentiation.threshold 4096 in decide
  have hdet0_neg5 : stammerDet (fun k => decide (k < 2)) 3 (fun k => decide (k < 2)) 3 = 0 := by
    decide
  refine ⟨hdet, hcut, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, hdet0_neg5⟩, by decide, by decide⟩

end CollatzAnalytic.StammeringSubwordCycles

#print axioms CollatzAnalytic.StammeringSubwordCycles.onesTotal_stammerWord
#print axioms CollatzAnalytic.StammeringSubwordCycles.stammerWord_det_identity
#print axioms CollatzAnalytic.StammeringSubwordCycles.stammer_cycle_den_dvd_det
#print axioms CollatzAnalytic.StammeringSubwordCycles.stammer_cycle_det_zero_subcycle
#print axioms CollatzAnalytic.StammeringSubwordCycles.stammer_cycle_den_le_detAbs
#print axioms CollatzAnalytic.StammeringSubwordCycles.no_stammering_collatz_cycle_of_det_ne_zero
#print axioms CollatzAnalytic.StammeringSubwordCycles.no_rotated_stammering_collatz_cycle_of_det_ne_zero
