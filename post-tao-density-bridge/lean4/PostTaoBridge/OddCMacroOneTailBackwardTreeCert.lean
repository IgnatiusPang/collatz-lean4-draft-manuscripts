/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Odd-`c` Macro-Step `(a, 1^k)` Backward-Tree Exact Certificate (`PT #309` Cert)

Pure certificate data and kernel-verified exact integer inequalities (`α = 5/9`, `K = 3`,
`K_tail = 2`, `A_max = 18`, `SCALE = 10^4`) breaking both `PT #308`'s `a ≥ 2` Perron-Frobenius
ceiling (`0.492658`) and the critical midpoint `1/2`:

1. `18`-state mod-`27` eigenfunction `certMacroLam` (`100 ≤ certMacroLam s ≤ 391`).
2. `49`-entry exact integer floor weight table `certMacroWNum d s` (`d ∈ {1, 2, 3}`,
   `w^9 * 2^(5s) ≤ 3^(5d) * 10^36`) with real-power soundness lemma `certMacroWNum_rpow_le`.
3. `486 / 486` mod-`729` lift verification (`cert_macro_lift_ineq`,
   `min_ratio = 1148664 / 1110000 = 47861 / 46250 ≥ 1` at `u729 = 215`).
4. Exact boundary, base-case (`557^9 * 3^5 ≥ 2^90`), root-escape (`a₀ ∈ {4, 5, 6, 7}`,
   `43^5 ≤ 9^9`), and `K_pos` (`2200` for `b > 4c`, `20000` for all `b ≥ c`) bounds.

Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCMacroOneTailBackwardTreeCert

open Real

/-! ## 1. Certificate Parameters, Weights, & Eigenfunction -/

/-- Exact scaling denominator `SCALE = 10^4` (`SCALE^9 = 10^36`). -/
def certMacroScale : ℕ := 10000

/-- Precomputed powers of `2` up to `2^20` for fast kernel reduction. -/
def certPow2 : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64
  | 7 => 128 | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096
  | 13 => 8192 | 14 => 16384 | 15 => 32768 | 16 => 65536 | 17 => 131072
  | 18 => 262144 | 19 => 524288 | 20 => 1048576
  | n => 2 ^ n

lemma certPow2_eq (n : ℕ) : certPow2 n = 2 ^ n := by
  by_cases h : n ≤ 20
  · interval_cases n <;> rfl
  · match n, h with
    | n + 21, _ => rfl

/-- Exact `18`-state mod-`27` eigenfunction on `(ℤ/27ℤ)×` (`min = 100`, `max = 391`). -/
def certMacroLam : ℕ → ℕ
  | 1 => 391
  | 2 => 188
  | 4 => 276
  | 5 => 216
  | 7 => 181
  | 8 => 100
  | 10 => 318
  | 11 => 323
  | 13 => 157
  | 14 => 266
  | 16 => 147
  | 17 => 123
  | 19 => 353
  | 20 => 265
  | 22 => 237
  | 23 => 240
  | 25 => 163
  | 26 => 111
  | _ => 0

/-- Exact `49`-entry `10^4`-scaled integer floor lower bounds for `(3^d / 2^s)^(5/9)`. -/
def certMacroWNum : ℕ → ℕ → ℕ
  | 1, 2 => 8522 | 1, 3 => 5798 | 1, 4 => 3945 | 1, 5 => 2684 | 1, 6 => 1826
  | 1, 7 => 1242 | 1, 8 => 845 | 1, 9 => 575 | 1, 10 => 391 | 1, 11 => 266
  | 1, 12 => 181 | 1, 13 => 123 | 1, 14 => 83 | 1, 15 => 57 | 1, 16 => 38
  | 1, 17 => 26 | 1, 18 => 17
  | 2, 4 => 7264 | 2, 5 => 4942 | 2, 6 => 3362 | 2, 7 => 2288 | 2, 8 => 1556
  | 2, 9 => 1059 | 2, 10 => 720 | 2, 11 => 490 | 2, 12 => 333 | 2, 13 => 227
  | 2, 14 => 154 | 2, 15 => 105 | 2, 16 => 71 | 2, 17 => 48 | 2, 18 => 33
  | 2, 19 => 22
  | 3, 5 => 9099 | 3, 6 => 6191 | 3, 7 => 4212 | 3, 8 => 2866 | 3, 9 => 1950
  | 3, 10 => 1326 | 3, 11 => 902 | 3, 12 => 614 | 3, 13 => 417 | 3, 14 => 284
  | 3, 15 => 193 | 3, 16 => 131 | 3, 17 => 89 | 3, 18 => 60 | 3, 19 => 41
  | 3, 20 => 28
  | _, _ => 0

/-- Valid `a` exponent range `[2, ..., 18]` (`A_max = 18`). -/
def certMacroAList : List ℕ :=
  [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]

/-- Valid `k` tail length range `[0, 1, 2]` (`K_tail = 2`). -/
def certMacroKList : List ℕ := [0, 1, 2]

/-- Normalised macro-step sequence `q_0 = (2^a u729 - 1)/3`, `q_{j+1} = (2 q_j - 1)/3`. -/
def macroNodeNorm (u729 a : ℕ) : ℕ → ℕ
  | 0 => (certPow2 a * u729 - 1) / 3
  | j + 1 => (2 * macroNodeNorm u729 a j - 1) / 3

/-- Boolean check that `(a, k)` is a valid macro-step from lift `u729 mod 729`. -/
def certMacroValid (u729 a k : ℕ) : Bool :=
  let n0 := certPow2 a * u729 - 1
  let q0 := n0 / 3
  let ok0 := n0 % 3 == 0 && q0 % 3 != 0
  match k with
  | 0 => ok0 && (certPow2 a > 3)
  | 1 =>
    let n1 := 2 * q0 - 1
    let q1 := n1 / 3
    ok0 && (n1 % 3 == 0 && q1 % 3 != 0) && (certPow2 (a + 1) > 9)
  | 2 =>
    let n1 := 2 * q0 - 1
    let q1 := n1 / 3
    let n2 := 2 * q1 - 1
    let q2 := n2 / 3
    ok0 && (n1 % 3 == 0 && q1 % 3 != 0) && (n2 % 3 == 0 && q2 % 3 != 0) &&
      (certPow2 (a + 2) > 27)
  | _ => false

/-- Weight contribution of macro-step `(a, k)` from lift `u729`. -/
def certMacroTerm (u729 a k : ℕ) : ℕ :=
  if certMacroValid u729 a k then
    certMacroWNum (k + 1) (a + k) * certMacroLam (macroNodeNorm u729 a k % 27)
  else 0

/-- Exact child-weight sum over all `a ∈ [2, 18]` and `k ∈ {0, 1, 2}` for lift `u729`. -/
def certMacroChildSum (u729 : ℕ) : ℕ :=
  let sumA (a : ℕ) : ℕ :=
    let n0 := certPow2 a * u729 - 1
    if n0 % 3 != 0 then 0
    else
      let q0 := n0 / 3
      if q0 % 3 == 0 then 0
      else
        let t0 := if certPow2 a > 3 then certMacroWNum 1 a * certMacroLam (q0 % 27) else 0
        let n1 := 2 * q0 - 1
        if n1 % 3 != 0 then t0
        else
          let q1 := n1 / 3
          if q1 % 3 == 0 then t0
          else
            let t1 := if certPow2 (a + 1) > 9 then
              certMacroWNum 2 (a + 1) * certMacroLam (q1 % 27) else 0
            let n2 := 2 * q1 - 1
            if n2 % 3 != 0 then t0 + t1
            else
              let q2 := n2 / 3
              if q2 % 3 == 0 then t0 + t1
              else
                let t2 := if certPow2 (a + 2) > 27 then
                  certMacroWNum 3 (a + 2) * certMacroLam (q2 % 27) else 0
                t0 + t1 + t2
  certMacroAList.foldl (fun acc a => acc + sumA a) 0

/-- Equational bridge between the fast `certMacroChildSum` and the per-pair `certMacroTerm` sum. -/
lemma certMacroChildSum_eq_pair_sum (u729 : ℕ) :
    certMacroChildSum u729 =
      (certMacroAList.map (fun a =>
        certMacroTerm u729 a 0 + certMacroTerm u729 a 1 + certMacroTerm u729 a 2)).sum := by
  have hfold : ∀ (L : List ℕ) (f : ℕ → ℕ) (init : ℕ),
      L.foldl (fun acc a => acc + f a) init = init + (L.map f).sum := by
    intro L f init
    induction L generalizing init with
    | nil => simp
    | cons a t ih => simp [List.foldl, ih, add_assoc]
  unfold certMacroChildSum
  rw [hfold, zero_add]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [certMacroTerm, certMacroValid, macroNodeNorm]
  by_cases h0 : (certPow2 a * u729 - 1) % 3 = 0
  · by_cases hq0 : (certPow2 a * u729 - 1) / 3 % 3 = 0
    · simp [h0, hq0]
    · by_cases h1 : (2 * ((certPow2 a * u729 - 1) / 3) - 1) % 3 = 0
      · by_cases hq1 : (2 * ((certPow2 a * u729 - 1) / 3) - 1) / 3 % 3 = 0
        · simp [h0, hq0, h1, hq1]
        · by_cases h2 : (2 * ((2 * ((certPow2 a * u729 - 1) / 3) - 1) / 3) - 1) % 3 = 0
          · by_cases hq2 : (2 * ((2 * ((certPow2 a * u729 - 1) / 3) - 1) / 3) - 1) / 3 % 3 = 0
            · simp [h0, hq0, h1, hq1, h2, hq2]
            · simp [h0, hq0, h1, hq1, h2, hq2]
          · simp [h0, hq0, h1, hq1, h2]
      · simp [h0, hq0, h1]
  · simp [h0]

/-! ## 2. Exact Integer Bounds on Eigenfunction, Weights, & Base / Root Constants -/

private def checkLamRange : ℕ → ℕ → Bool
  | _, 0 => true
  | s, n + 1 =>
    (s % 3 == 0 || (100 ≤ certMacroLam s && certMacroLam s ≤ 391)) && checkLamRange (s + 1) n

private lemma checkLamRange_sound (s n : ℕ) (h : checkLamRange s n = true) :
    ∀ t, s ≤ t → t < s + n → t % 3 ≠ 0 → 100 ≤ certMacroLam t ∧ certMacroLam t ≤ 391 := by
  induction n generalizing s with
  | zero => intro t h1 h2; omega
  | succ n ih =>
    simp only [checkLamRange, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    intro t h1 h2 h3
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · rcases h.1 with hz | hb
      · exact (h3 hz).elim
      · exact hb
    · exact ih (s + 1) h.2 t hlt (by omega) h3

lemma certMacroLam_bounds {s : ℕ} (hs : s % 3 ≠ 0) (hlt : s < 27) :
    100 ≤ certMacroLam s ∧ certMacroLam s ≤ 391 :=
  checkLamRange_sound 0 27 (by decide) s (Nat.zero_le _) hlt hs

/-- Exact boolean check verifying `w^9 * 2^(5s) ≤ 3^(5d) * 10^36` for a `(d, s)` entry. -/
def certMacroWEntryOk (d s : ℕ) : Bool :=
  decide (certMacroWNum d s ^ 9 * 2 ^ (5 * s) ≤ 3 ^ (5 * d) * 10 ^ 36)

lemma certMacroWNum_pow9_le {d s : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hs_lo : 2 ≤ s - (d - 1)) (hs_hi : s - (d - 1) ≤ 18) (hgt : 3 ^ d < 2 ^ s) :
    certMacroWNum d s ^ 9 * 2 ^ (5 * s) ≤ 3 ^ (5 * d) * 10 ^ 36 := by
  interval_cases d
  · have hs1 : 2 ≤ s := by omega
    have hs2 : s ≤ 18 := by omega
    interval_cases s <;> decide
  · have hs1 : 4 ≤ s := by
      have : 3 ≤ s := by omega
      have : s ≠ 3 := by intro h; subst h; norm_num at hgt
      omega
    have hs2 : s ≤ 19 := by omega
    interval_cases s <;> decide
  · have hs1 : 5 ≤ s := by
      have : 4 ≤ s := by omega
      have : s ≠ 4 := by intro h; subst h; norm_num at hgt
      omega
    have hs2 : s ≤ 20 := by omega
    interval_cases s <;> decide

/-- Soundness over `ℝ`: `certMacroWNum d s / 10^4 ≤ (3^d / 2^s)^(5/9)`. -/
theorem certMacroWNum_rpow_le {d s : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hs_lo : 2 ≤ s - (d - 1)) (hs_hi : s - (d - 1) ≤ 18) (hgt : 3 ^ d < 2 ^ s) :
    (certMacroWNum d s : ℝ) / 10000 ≤ ((3 : ℝ) ^ d / (2 : ℝ) ^ s) ^ ((5 : ℝ) / 9) := by
  have hint := certMacroWNum_pow9_le hd1 hd3 hs_lo hs_hi hgt
  have hreal : ((certMacroWNum d s : ℝ) / 10000) ^ (9 : ℕ) ≤
      ((3 : ℝ) ^ d / (2 : ℝ) ^ s) ^ (5 : ℕ) := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10000 ^ 9)
      (by positivity : (0 : ℝ) < ((2 : ℝ) ^ s) ^ 5)]
    have hcast : (certMacroWNum d s : ℝ) ^ 9 * (2 : ℝ) ^ (5 * s) ≤
        (3 : ℝ) ^ (5 * d) * (10 : ℝ) ^ 36 := by exact_mod_cast hint
    have hpow2 : ((2 : ℝ) ^ s) ^ 5 = (2 : ℝ) ^ (5 * s) := by rw [← pow_mul, mul_comm]
    have hpow3 : ((3 : ℝ) ^ d) ^ 5 = (3 : ℝ) ^ (5 * d) := by rw [← pow_mul, mul_comm]
    rw [hpow2, hpow3]
    linarith [show (10000 : ℝ) ^ 9 = (10 : ℝ) ^ 36 by norm_num]
  have hroot := Real.rpow_le_rpow (by positivity) hreal (by norm_num : (0 : ℝ) ≤ 1 / 9)
  have hl : (((certMacroWNum d s : ℝ) / 10000) ^ (9 : ℕ)) ^ ((1 : ℝ) / 9) =
      (certMacroWNum d s : ℝ) / 10000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hr : (((3 : ℝ) ^ d / (2 : ℝ) ^ s) ^ (5 : ℕ)) ^ ((1 : ℝ) / 9) =
      ((3 : ℝ) ^ d / (2 : ℝ) ^ s) ^ ((5 : ℝ) / 9) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rwa [hl, hr] at hroot

/-! ## 3. Kernel Verification of All `486 / 486` Lifts Mod `729` -/

/-- Single-lift certificate check (`certMacroLam (u % 27) * 10000 ≤ certMacroChildSum u`). -/
def certMacroLiftOk (u : ℕ) : Bool :=
  u % 3 == 0 || decide (certMacroLam (u % 27) * certMacroScale ≤ certMacroChildSum u)

private def checkLiftsPow2 : ℕ → ℕ → Bool
  | 0, u => certMacroLiftOk u
  | k + 1, u => checkLiftsPow2 k u && checkLiftsPow2 k (u + 2 ^ k)

private lemma checkLiftsPow2_sound (k start : ℕ) (h : checkLiftsPow2 k start = true) :
    ∀ u, start ≤ u → u < start + 2 ^ k → u % 3 ≠ 0 →
      certMacroLam (u % 27) * certMacroScale ≤ certMacroChildSum u := by
  induction k generalizing start with
  | zero =>
    intro u h1 h2 h3
    have hu : u = start := by omega
    subst hu
    simp only [checkLiftsPow2, certMacroLiftOk, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    exact h.resolve_left h3
  | succ k ih =>
    simp only [checkLiftsPow2, Bool.and_eq_true] at h
    intro u h1 h2 h3
    by_cases hmid : u < start + 2 ^ k
    · exact ih start h.1 u h1 hmid h3
    · exact ih (start + 2 ^ k) h.2 u (by omega) (by rw [pow_succ] at h2; omega) h3

private lemma checkLifts_0_256 : checkLiftsPow2 8 0 = true := by decide
private lemma checkLifts_256_512 : checkLiftsPow2 8 256 = true := by decide
private lemma checkLifts_473_729 : checkLiftsPow2 8 473 = true := by decide

/-- **Exact `486 / 486` mod-`729` lift verification (`min_ratio = 47861 / 46250 ≥ 1`).** -/
theorem cert_macro_lift_ineq (u729 : ℕ) (h729 : u729 < 729) (h3 : u729 % 3 ≠ 0) :
    certMacroLam (u729 % 27) * certMacroScale ≤ certMacroChildSum u729 := by
  by_cases h1 : u729 < 256
  · exact checkLiftsPow2_sound 8 0 checkLifts_0_256 u729 (Nat.zero_le _) h1 h3
  · by_cases h2 : u729 < 512
    · exact checkLiftsPow2_sound 8 256 checkLifts_256_512 u729 (by omega) h2 h3
    · exact checkLiftsPow2_sound 8 473 checkLifts_473_729 u729 (by omega) h729 h3

/-- Sharpest lift witness (`u729 = 215`, `s27 = 26`, ratio `1148664 / 1110000 = 47861 / 46250`). -/
lemma cert_macro_min_lift_witness :
    certMacroChildSum 215 = 1148664 ∧ certMacroLam (215 % 27) * certMacroScale = 1110000 := by
  decide

/-- Highest lift witness (`u729 = 47`, `s27 = 20`, ratio `6305193 / 2650000 ≈ 2.3793`). -/
lemma cert_macro_max_lift_witness :
    certMacroChildSum 47 = 6305193 ∧ certMacroLam (47 % 27) * certMacroScale = 2650000 := by
  decide

/-! ## 4. Exact Boundary, Base-Case, Root-Escape, & Constant Bounds -/

/-- For every `k ∈ {0, 1, 2}` and `a ≥ 2` with `2^(a+k) > 3^(k+1)`,
    `4 * (2^(a+k) - 3^(k+1)) ≥ 3^(k+1) - 2^(k+1)`, guaranteeing `w_k > u` for all `u > 4c`. -/
lemma macro_wk_gt_u_coeff {a k : ℕ} (ha2 : 2 ≤ a) (ha18 : a ≤ 18) (hk2 : k ≤ 2)
    (hgt : 3 ^ (k + 1) < 2 ^ (a + k)) :
    3 ^ (k + 1) - 2 ^ (k + 1) ≤ 4 * (2 ^ (a + k) - 3 ^ (k + 1)) := by
  interval_cases k <;> interval_cases a <;> omega

lemma base_bound_557_int : 2 ^ 90 ≤ 557 ^ 9 * 3 ^ 5 := by decide

/-- Real base-case bound: `(2^18 / 3)^(5/9) ≤ 557`. -/
lemma two_pow_18_div_3_rpow_le_557 :
    ((2 : ℝ) ^ (18 : ℕ) / 3) ^ ((5 : ℝ) / 9) ≤ 557 := by
  have hsq : ((2 : ℝ) ^ (18 : ℕ) / 3) ^ (5 : ℕ) ≤ (557 : ℝ) ^ (9 : ℕ) := by
    rw [div_pow, div_le_iff₀ (by norm_num : (0 : ℝ) < 3 ^ 5)]
    have hcast : (2 : ℝ) ^ 90 ≤ (557 : ℝ) ^ 9 * (3 : ℝ) ^ 5 := by exact_mod_cast base_bound_557_int
    linarith [show ((2 : ℝ) ^ (18 : ℕ)) ^ (5 : ℕ) = (2 : ℝ) ^ 90 by norm_num]
  have hroot := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 9)
  have hl : (((2 : ℝ) ^ (18 : ℕ) / 3) ^ (5 : ℕ)) ^ ((1 : ℝ) / 9) =
      ((2 : ℝ) ^ (18 : ℕ) / 3) ^ ((5 : ℝ) / 9) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hr : ((557 : ℝ) ^ (9 : ℕ)) ^ ((1 : ℝ) / 9) = 557 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 557)]; norm_num
  rwa [hl, hr] at hroot

lemma root_bound_43_int : 43 ^ 5 ≤ 9 ^ 9 := by decide

/-- Real root-escape bound: `43^(5/9) ≤ 9`. -/
lemma forty_three_rpow_five_ninths_le_9 : (43 : ℝ) ^ ((5 : ℝ) / 9) ≤ 9 := by
  have hsq : (43 : ℝ) ^ (5 : ℕ) ≤ (9 : ℝ) ^ (9 : ℕ) := by exact_mod_cast root_bound_43_int
  have hroot := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 9)
  have hl : ((43 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 9) = (43 : ℝ) ^ ((5 : ℝ) / 9) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 43)]; norm_num
  have hr : ((9 : ℝ) ^ (9 : ℕ)) ^ ((1 : ℝ) / 9) = 9 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9)]; norm_num
  rwa [hl, hr] at hroot

/-- For every `b27 ∈ (ℤ/27ℤ)×`, some `a₀ ∈ {4, 5, 6, 7}` yields a `3`-coprime root step. -/
lemma root_escape_exists_a0 (b27 : ℕ) (h27 : b27 < 27) (h3 : b27 % 3 ≠ 0) :
    ∃ a0 : ℕ, 4 ≤ a0 ∧ a0 ≤ 7 ∧ (2 ^ a0 * b27 - 1) % 3 = 0 ∧
      ((2 ^ a0 * b27 - 1) / 3) % 3 ≠ 0 := by
  have hchk : ∀ r : ℕ, r < 27 → r % 3 ≠ 0 →
      (certPow2 4 * r - 1) % 3 = 0 ∧ ((certPow2 4 * r - 1) / 3) % 3 ≠ 0 ∨
      (certPow2 5 * r - 1) % 3 = 0 ∧ ((certPow2 5 * r - 1) / 3) % 3 ≠ 0 ∨
      (certPow2 6 * r - 1) % 3 = 0 ∧ ((certPow2 6 * r - 1) / 3) % 3 ≠ 0 ∨
      (certPow2 7 * r - 1) % 3 = 0 ∧ ((certPow2 7 * r - 1) / 3) % 3 ≠ 0 := by
    decide
  rcases hchk b27 h27 h3 with h4 | h5 | h6 | h7
  · exact ⟨4, by decide, by decide, by simpa [certPow2_eq] using h4⟩
  · exact ⟨5, by decide, by decide, by simpa [certPow2_eq] using h5⟩
  · exact ⟨6, by decide, by decide, by simpa [certPow2_eq] using h6⟩
  · exact ⟨7, by decide, by decide, by simpa [certPow2_eq] using h7⟩

/-- Clean constant arithmetic checks (`K_pos = 2200` for `b > 4c`, `20000` for all `b ≥ c`). -/
lemma cert_macro_k_pos_checks :
    391 * 557 ≤ 100 * 2200 ∧ 391 * 557 * 9 ≤ 100 * 20000 ∧ 9 * 2200 ≤ 20000 := by
  decide

end PostTaoBridge.OddCMacroOneTailBackwardTreeCert

/- APAF Bioinformatics | OddCMacroOneTailBackwardTreeCert.lean | Approved | 2026-12-28 -/
