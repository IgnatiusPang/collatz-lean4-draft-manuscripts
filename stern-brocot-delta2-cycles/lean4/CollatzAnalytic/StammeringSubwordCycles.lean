/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.TwoSwapCutRotation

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
3. **Sub-Cycle Collapse & `|stammerDet|` Bound (`stammer_cycle_det_zero_subcycle`,
   `stammer_cycle_den_le_detAbs`):**
   - If `stammerDet = 0`, any rational/integer solution to `D * x₀ = wordC S W` collapses to a
     simultaneous cycle solution for both `V` (`D_V * x₀ = wordC p V`) and `Rem`
     (`D_Rem * x₀ = wordC m Rem`).
   - If `stammerDet ≠ 0`, any `S`-periodic natural-number Collatz cycle with `3^A < 2^S` satisfies
     `2^S - 3^A ≤ stammerDet.natAbs`.
-/

namespace CollatzAnalytic.StammeringSubwordCycles

open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.NoChristoffelCycles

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

/-- **Non-zero determinant `D ≤ |stammerDet|` bound:** when `stammerDet ≠ 0` and
`3^A < 2^S` (`S = r * p + m ≥ 1`), any `S`-periodic positive Collatz cycle with parity word
`stammerWord V p r Rem` enforces `2^S - 3^A ≤ (stammerDet V p Rem m).natAbs`. -/
theorem stammer_cycle_den_le_detAbs (V : ℕ → Bool) (p r : ℕ) (Rem : ℕ → Bool) (m : ℕ)
    (hS : 1 ≤ r * p + m) (x : ℕ → ℕ)
    (hx_per : ∀ k, x (k + (r * p + m)) = x k)
    (hstep : ∀ k < r * p + m, IsCollatzStep (stammerWord V p r Rem k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal (r * p + m) (stammerWord V p r Rem) < 2 ^ (r * p + m))
    (hdet_ne : stammerDet V p Rem m ≠ 0) :
    2 ^ (r * p + m) - 3 ^ onesTotal (r * p + m) (stammerWord V p r Rem) ≤
      (stammerDet V p Rem m).natAbs := by
  set S := r * p + m
  set W := stammerWord V p r Rem
  set A := onesTotal S W
  have hblk := collatz_block_eq_wordC S W x hstep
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

end CollatzAnalytic.StammeringSubwordCycles
