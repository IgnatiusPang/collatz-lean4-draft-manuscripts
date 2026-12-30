/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.B2AffineAutomatonAndSB749Core

/-!
# `{10, 110}*` Macro-Phase Coupled `(2, 3)`-Adic Automaton & MiM Floor (`SB #750` File 1)

Standalone pure-Mathlib, zero-axiom formalisation of `W97-C1a` (zero legacy
`#613`/`#614`/`#689` hub imports, zero direct `MeasureTheory`, zero direct `Padic`,
zero `maxHeartbeats` or `maxRecDepth` overrides, zero `sorryAx`, zero `Lean.ofReduceBool`;
strictly excludes `W97-C1b` per Pattern #9; `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`). Reconciles `W97-CAVEAT-1..4`.
-/

namespace CollatzAnalytic.B2MacroPhaseAutomatonAndMiMFloorBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.B2AffineAutomatonAndSB749Core
open CollatzAnalytic.CyclicReturnBoundedDropBase
open CollatzAnalytic.MultiRotMomentsAndCappedPadicBase

/-! ## 1. Universal Block-Exit Mod-3 Invariance (`W97-C1a`(i)) -/

/-- Single `10` and `110` block-exit mod-3 invariance and cyclic `{10, 110}*` propagation. -/
theorem b2_block_exit_mod3_invariance :
    (∀ x' z c : ℤ, 4 * x' = 3 * z + c → x' ≡ c [ZMOD 3]) ∧
    (∀ y' z c : ℤ, 8 * y' = 9 * z + 5 * c → y' ≡ c [ZMOD 3]) ∧
    (∀ (R : ℕ) (rs ss : ℕ → ℕ) (xs ys : ℕ → ℤ) (c : ℤ),
      1 ≤ R → (∀ i < R, 1 ≤ rs i) → (∀ i < R, 1 ≤ ss i) → xs R = xs 0 →
      (∀ i < R, (8 : ℤ) ^ rs i * (ys i + 5 * c) = (9 : ℤ) ^ rs i * (xs i + 5 * c)) →
      (∀ i < R, (4 : ℤ) ^ ss i * (xs (i + 1) - c) = (3 : ℤ) ^ ss i * (ys i - c)) →
      ∀ i < R, xs i ≡ c [ZMOD 3] ∧ ys i ≡ c [ZMOD 3]) := by
  refine ⟨fun x' z c h => Int.modEq_iff_dvd.mpr ⟨x' - z, by linarith⟩,
    fun y' z c h => Int.modEq_iff_dvd.mpr ⟨3 * (z - y') + 2 * c, by linarith⟩,
    fun R rs ss xs ys c hR hr hs hcyc hy_eq hx_eq => ?_⟩
  have hmod_y : ∀ i < R, ys i ≡ c [ZMOD 3] := fun i hi => by
    have h9 : (3 : ℤ) ∣ (9 : ℤ) ^ rs i := dvd_trans (by decide) (dvd_pow_self 9 (by have := hr i hi; omega))
    obtain ⟨t, ht⟩ := (((Int.isCoprime_iff_nat_coprime (a := (3 : ℤ)) (b := (8 : ℤ))).mpr (by decide)).pow_right).dvd_of_dvd_mul_left
      (hy_eq i hi ▸ dvd_mul_of_dvd_left h9 _)
    exact Int.modEq_iff_dvd.mpr ⟨2 * c - t, by linarith⟩
  have hmod_x : ∀ i < R, xs (i + 1) ≡ c [ZMOD 3] := fun i hi => by
    obtain ⟨t, ht⟩ := (((Int.isCoprime_iff_nat_coprime (a := (3 : ℤ)) (b := (4 : ℤ))).mpr (by decide)).pow_right).dvd_of_dvd_mul_left
      (hx_eq i hi ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 (by have := hs i hi; omega)) _)
    exact Int.modEq_iff_dvd.mpr ⟨-t, by linarith⟩
  intro i hi; refine ⟨?_, hmod_y i hi⟩
  cases i with
  | zero => rw [← hcyc]; exact (show R - 1 + 1 = R by omega) ▸ hmod_x (R - 1) (by omega)
  | succ j => exact hmod_x j (by omega)

/-! ## 2. Coupled `(2, 3)`-Adic Integer Automaton (`W97-C1a`(ii), `W97-CAVEAT-4`) -/

private lemma mp_cop (a b : ℕ) (h : Nat.Coprime a b) (m n : ℕ) : IsCoprime ((a : ℤ) ^ m) ((b : ℤ) ^ n) :=
  (((Int.isCoprime_iff_nat_coprime (a := (a : ℤ)) (b := (b : ℤ))).mpr h).pow_left).pow_right
private lemma mp_cop3_two_pow (a : ℕ) (h : ¬ 3 ∣ a) (r : ℕ) : IsCoprime (3 : ℤ) (2 * (a : ℤ) ^ r) :=
  (Int.isCoprime_iff_nat_coprime (a := (3 : ℤ)) (b := 2 * (a : ℤ) ^ r)).mpr (by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using (show Nat.Coprime 3 2 by decide).mul_right (((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h).pow_right r))
private lemma mp_gcd6 {z : ℤ} (h2 : ¬ (2 : ℤ) ∣ z) (h3 : ¬ (3 : ℤ) ∣ z) : Nat.gcd z.natAbs 6 = 1 :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => h2 (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))).symm.mul_right
  (((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr fun h => h3 (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))).symm)
private lemma mp_six_pow_dvd {a b : ℤ} {r : ℕ} (hc : IsCoprime (3 : ℤ) (2 * a ^ r)) (h3 : (3 : ℤ) ∣ b) (h2 : 2 * a ^ r ∣ b) : 6 * a ^ r ∣ b := by
  have h := hc.mul_dvd h3 h2; rwa [show (3 : ℤ) * (2 * a ^ r) = 6 * a ^ r by ring] at h

/-- Exact coupled `(2, 3)`-adic integer automaton (`¬ (3 : ℤ) ∣ c`, `W97-CAVEAT-4`). -/
theorem b2_coupled_23adic_automaton
    {R : ℕ} (rs ss : ℕ → ℕ) (xs ys : ℕ → ℤ) {c : ℤ}
    (hR : 1 ≤ R) (hc_odd : c % 2 = 1) (hc_nd3 : ¬ (3 : ℤ) ∣ c)
    (hr : ∀ i < R, 1 ≤ rs i) (hs : ∀ i < R, 1 ≤ ss i) (hcyc : xs R = xs 0)
    (hy_eq : ∀ i < R, (8 : ℤ) ^ rs i * (ys i + 5 * c) = (9 : ℤ) ^ rs i * (xs i + 5 * c))
    (hx_eq : ∀ i < R, (4 : ℤ) ^ ss i * (xs (i + 1) - c) = (3 : ℤ) ^ ss i * (ys i - c)) :
    ∃ ms ns : ℕ → ℤ, ms R = ms 0 ∧
      (∀ i < R,
        xs i + 5 * c = 6 * (8 : ℤ) ^ rs i * ms i ∧ ys i + 5 * c = 6 * (9 : ℤ) ^ rs i * ms i ∧
        ys i - c = 6 * (4 : ℤ) ^ ss i * ns i ∧ xs (i + 1) - c = 6 * (3 : ℤ) ^ ss i * ns i ∧
        Nat.gcd (ms i).natAbs 6 = 1 ∧ Nat.gcd (ns i).natAbs 6 = 1 ∧
        (9 : ℤ) ^ rs i * ms i - (4 : ℤ) ^ ss i * ns i = c ∧
        (8 : ℤ) ^ rs ((i + 1) % R) * ms ((i + 1) % R) - (3 : ℤ) ^ ss i * ns i = c) := by
  have hmod := b2_block_exit_mod3_invariance.2.2 R rs ss xs ys c hR hr hs hcyc hy_eq hx_eq
  have hm_ex : ∀ i, ∃ m : ℤ, i < R →
      xs i + 5 * c = 6 * (8 : ℤ) ^ rs i * m ∧ ys i + 5 * c = 6 * (9 : ℤ) ^ rs i * m := fun i => by
    by_cases hi : i < R
    · obtain ⟨q, hq⟩ := (mp_cop 8 9 (by decide) (rs i) (rs i)).dvd_of_dvd_mul_left ⟨ys i + 5 * c, (hy_eq i hi).symm⟩
      obtain ⟨u, hu⟩ := dvd_trans (dvd_trans (by decide : (2 : ℤ) ∣ 4) (dvd_pow_self 4 (by have := hs i hi; omega)))
        ((mp_cop 4 3 (by decide) (ss i) (ss i)).dvd_of_dvd_mul_left ⟨xs (i + 1) - c, (hx_eq i hi).symm⟩)
      have h2rq : (2 : ℤ) ∣ (9 : ℤ) ^ rs i * q := (mul_dvd_mul_iff_left (by positivity : (8 : ℤ) ^ rs i ≠ 0)).mp ⟨u + 3 * c, by
        calc (8 : ℤ) ^ rs i * ((9 : ℤ) ^ rs i * q) = (9 : ℤ) ^ rs i * ((8 : ℤ) ^ rs i * q) := by ring
          _ = (9 : ℤ) ^ rs i * (xs i + 5 * c) := by rw [hq]; norm_cast
          _ = (8 : ℤ) ^ rs i * (ys i + 5 * c) := (hy_eq i hi).symm
          _ = (8 : ℤ) ^ rs i * 2 * (u + 3 * c) := by rw [show ys i + 5 * c = 2 * (u + 3 * c) by linarith]; ring⟩
      obtain ⟨k, hk⟩ := (by simpa using mp_cop 2 9 (by decide) 1 (rs i) : IsCoprime (2 : ℤ) ((9 : ℤ) ^ rs i)).dvd_of_dvd_mul_left h2rq
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (hmod i hi).1.symm
      obtain ⟨m, hm⟩ := mp_six_pow_dvd (mp_cop3_two_pow 8 (by decide) (rs i))
        (⟨t + 2 * c, by linarith⟩ : (3 : ℤ) ∣ xs i + 5 * c)
        (⟨k, by rw [hq, hk]; ring⟩ : 2 * ((8 : ℕ) : ℤ) ^ rs i ∣ xs i + 5 * c)
      exact ⟨m, fun _ => ⟨hm, mul_left_cancel₀ (by positivity : (8 : ℤ) ^ rs i ≠ 0) (by rw [hy_eq i hi, hm]; ring)⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  have hn_ex : ∀ i, ∃ n : ℤ, i < R →
      ys i - c = 6 * (4 : ℤ) ^ ss i * n ∧ xs (i + 1) - c = 6 * (3 : ℤ) ^ ss i * n := fun i => by
    by_cases hi : i < R
    · obtain ⟨q, hq⟩ := (mp_cop 4 3 (by decide) (ss i) (ss i)).dvd_of_dvd_mul_left ⟨xs (i + 1) - c, (hx_eq i hi).symm⟩
      set j := (i + 1) % R; have hj : j < R := Nat.mod_lt _ hR
      have hxj : xs (i + 1) = xs j := by by_cases hlt : i + 1 < R <;> [simp [j, Nat.mod_eq_of_lt hlt]; simp [j, show i + 1 = R by omega, hcyc]]
      obtain ⟨u, hu⟩ := dvd_trans (dvd_trans (by decide : (2 : ℤ) ∣ 8) (dvd_pow_self 8 (by have := hr j hj; omega)))
        ((mp_cop 8 9 (by decide) (rs j) (rs j)).dvd_of_dvd_mul_left ⟨ys j + 5 * c, (hy_eq j hj).symm⟩)
      have h2rq : (2 : ℤ) ∣ (3 : ℤ) ^ ss i * q := (mul_dvd_mul_iff_left (by positivity : (4 : ℤ) ^ ss i ≠ 0)).mp ⟨u - 3 * c, by
        calc (4 : ℤ) ^ ss i * ((3 : ℤ) ^ ss i * q) = (3 : ℤ) ^ ss i * ((4 : ℤ) ^ ss i * q) := by ring
          _ = (3 : ℤ) ^ ss i * (ys i - c) := by rw [hq]; norm_cast
          _ = (4 : ℤ) ^ ss i * (xs j - c) := (hxj ▸ hx_eq i hi).symm
          _ = (4 : ℤ) ^ ss i * 2 * (u - 3 * c) := by rw [show xs j - c = 2 * (u - 3 * c) by linarith]; ring⟩
      obtain ⟨k, hk⟩ := (by simpa using mp_cop 2 3 (by decide) 1 (ss i) : IsCoprime (2 : ℤ) ((3 : ℤ) ^ ss i)).dvd_of_dvd_mul_left h2rq
      obtain ⟨n, hn⟩ := mp_six_pow_dvd (mp_cop3_two_pow 4 (by decide) (ss i)) (Int.modEq_iff_dvd.mp (hmod i hi).2.symm) ⟨k, by rw [hq, hk]; ring⟩
      exact ⟨n, fun _ => ⟨hn, mul_left_cancel₀ (by positivity : (4 : ℤ) ^ ss i ≠ 0) (by rw [hx_eq i hi, hn]; ring)⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose m0 hm0 using hm_ex; choose n0 hn0 using hn_ex
  let ms : ℕ → ℤ := fun i => if i = R then m0 0 else m0 i
  refine ⟨ms, n0, by dsimp [ms]; rw [ite_eq_left rfl, ite_eq_right (by omega : (0 : ℕ) ≠ R)], fun i hi => ?_⟩
  have hmi : ms i = m0 i := ite_eq_right (by omega); have hme := hm0 i hi; have hne := hn0 i hi
  have hlin1 : (9 : ℤ) ^ rs i * ms i - (4 : ℤ) ^ ss i * n0 i = c := mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) (by rw [hmi]; linarith [hme.2, hne.1])
  set j := (i + 1) % R; have hj : j < R := Nat.mod_lt _ hR; have hmj : ms j = m0 j := ite_eq_right (by omega)
  have hxj : xs (i + 1) = xs j := by by_cases hlt : i + 1 < R <;> [simp [j, Nat.mod_eq_of_lt hlt]; simp [j, show i + 1 = R by omega, hcyc]]
  have hlin2 : (8 : ℤ) ^ rs j * ms j - (3 : ℤ) ^ ss i * n0 i = c := mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) (by rw [hmj]; linarith [(hm0 j hj).1, hne.2, hxj])
  have h2m : ¬ (2 : ℤ) ∣ ms i := fun ⟨t, ht⟩ => by
    obtain ⟨u, hu⟩ := dvd_trans (by decide : (2 : ℤ) ∣ 4) (dvd_pow_self 4 (Nat.ne_of_gt (hs i hi)))
    have := Int.emod_eq_zero_of_dvd (⟨(9 : ℤ) ^ rs i * t - u * n0 i, by rw [← hlin1, ht, hu]; ring⟩ : (2 : ℤ) ∣ c); omega
  have h3n : ¬ (3 : ℤ) ∣ n0 i := fun ⟨t, ht⟩ => by
    obtain ⟨u, hu⟩ := dvd_trans (by decide : (3 : ℤ) ∣ 9) (dvd_pow_self 9 (Nat.ne_of_gt (hr i hi)))
    exact hc_nd3 ⟨u * ms i - (4 : ℤ) ^ ss i * t, by rw [← hlin1, ht, hu]; ring⟩
  have h2n : ¬ (2 : ℤ) ∣ n0 i := fun ⟨t, ht⟩ => by
    obtain ⟨u, hu⟩ := dvd_trans (by decide : (2 : ℤ) ∣ 8) (dvd_pow_self 8 (Nat.ne_of_gt (hr j hj)))
    have := Int.emod_eq_zero_of_dvd (⟨u * ms j - (3 : ℤ) ^ ss i * t, by rw [← hlin2, ht, hu]; ring⟩ : (2 : ℤ) ∣ c); omega
  have h3m : ¬ (3 : ℤ) ∣ ms i := fun ⟨t, ht⟩ => by
    set p := if i = 0 then R - 1 else i - 1
    have hp : p < R := by by_cases h0 : i = 0 <;> simp only [p, h0, ↓reduceIte] <;> omega
    have hxp : xs (p + 1) = xs i := by
      by_cases h0 : i = 0
      · simp [p, h0, Nat.sub_add_cancel hR, hcyc]
      · simp [p, h0, Nat.sub_add_cancel (by omega : 1 ≤ i)]
    have hlin2p : (8 : ℤ) ^ rs i * ms i - (3 : ℤ) ^ ss p * n0 p = c := mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) (by rw [hmi]; linarith [hme.1, (hn0 p hp).2, hxp])
    obtain ⟨u, hu⟩ := dvd_pow_self (3 : ℤ) (Nat.ne_of_gt (hs p hp))
    exact hc_nd3 ⟨(8 : ℤ) ^ rs i * t - u * n0 p, by rw [← hlin2p, ht, hu]; ring⟩
  exact ⟨hmi ▸ hme.1, hmi ▸ hme.2, hne.1, hne.2, mp_gcd6 h2m h3m, mp_gcd6 h2n h3n, hlin1, hlin2⟩

/-! ## 3. `R_alt = 1` & `2` Cramer Laws & Complete `R_alt = 1` Exclusion (`W97-C1a`(iii)) -/

/-- Pure-integer `{10, 110}*` positive-slope bounds (`3^7 > 2^11`). -/
lemma b2_positive_slope_bounds {k1 k2 : ℕ} (hk1 : 1 ≤ k1) (hcyc : 3 ^ (k1 + 2 * k2) < 2 ^ (2 * k1 + 3 * k2)) :
    k2 < 3 * k1 ∧ k1 + 2 * k2 < 7 * k1 ∧ 2 * k1 + 3 * k2 < 11 * k1 := by
  have hk2 : k2 < 3 * k1 := by
    by_contra hge; push Not at hge
    rw [show k2 = 3 * k1 + (k2 - 3 * k1) by omega,
      show 2 * k1 + 3 * (3 * k1 + (k2 - 3 * k1)) = 11 * k1 + 3 * (k2 - 3 * k1) by omega,
      show k1 + 2 * (3 * k1 + (k2 - 3 * k1)) = 7 * k1 + 2 * (k2 - 3 * k1) by omega, pow_add, pow_add] at hcyc
    have h1 : 2 ^ (11 * k1) < 3 ^ (7 * k1) := by rw [pow_mul, pow_mul]; exact Nat.pow_lt_pow_left (by norm_num) (by omega)
    have h2 : 2 ^ (3 * (k2 - 3 * k1)) ≤ 3 ^ (2 * (k2 - 3 * k1)) := by rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
    exact absurd hcyc (not_lt.mpr (Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)).le)
  exact ⟨hk2, by omega, by omega⟩

/-- Closed-form Cramer formulas for `R_alt = 1` (`det = D`) and `R_alt = 2` (`det = -D`). -/
theorem b2_ralt_1_2_cramer_formulas :
    (∀ (r1 s1 : ℕ) (m1 n1 c : ℤ),
      (9 : ℤ) ^ r1 * m1 - (4 : ℤ) ^ s1 * n1 = c → (8 : ℤ) ^ r1 * m1 - (3 : ℤ) ^ s1 * n1 = c →
      ((2 : ℤ) ^ (2 * s1 + 3 * r1) - (3 : ℤ) ^ (s1 + 2 * r1)) * m1 = c * ((4 : ℤ) ^ s1 - (3 : ℤ) ^ s1) ∧
      ((2 : ℤ) ^ (2 * s1 + 3 * r1) - (3 : ℤ) ^ (s1 + 2 * r1)) * n1 = c * ((9 : ℤ) ^ r1 - (8 : ℤ) ^ r1)) ∧
    (∀ (r1 s1 r2 s2 : ℕ) (m1 n1 m2 n2 c : ℤ),
      (9 : ℤ) ^ r1 * m1 - (4 : ℤ) ^ s1 * n1 = c → (8 : ℤ) ^ r2 * m2 - (3 : ℤ) ^ s1 * n1 = c →
      (9 : ℤ) ^ r2 * m2 - (4 : ℤ) ^ s2 * n2 = c → (8 : ℤ) ^ r1 * m1 - (3 : ℤ) ^ s2 * n2 = c →
      ((2 : ℤ) ^ (2 * (s1 + s2) + 3 * (r1 + r2)) - (3 : ℤ) ^ ((s1 + s2) + 2 * (r1 + r2))) * m1 =
        c * ((4 : ℤ) ^ s1 * (8 : ℤ) ^ r2 * ((4 : ℤ) ^ s2 - (3 : ℤ) ^ s2) + (3 : ℤ) ^ s2 * (9 : ℤ) ^ r2 * ((4 : ℤ) ^ s1 - (3 : ℤ) ^ s1)) ∧
      ((2 : ℤ) ^ (2 * (s1 + s2) + 3 * (r1 + r2)) - (3 : ℤ) ^ ((s1 + s2) + 2 * (r1 + r2))) * n1 =
        c * ((8 : ℤ) ^ r2 * (4 : ℤ) ^ s2 * ((9 : ℤ) ^ r1 - (8 : ℤ) ^ r1) + (9 : ℤ) ^ r1 * (3 : ℤ) ^ s2 * ((9 : ℤ) ^ r2 - (8 : ℤ) ^ r2))) := by
  refine ⟨fun r1 s1 m1 n1 c h1 h2 => ?_, fun r1 s1 r2 s2 m1 n1 m2 n2 c h1 h2 h3 h4 => ?_⟩
  · rw [show (2 : ℤ) ^ (2 * s1 + 3 * r1) - (3 : ℤ) ^ (s1 + 2 * r1) =
        (4 : ℤ) ^ s1 * (8 : ℤ) ^ r1 - (3 : ℤ) ^ s1 * (9 : ℤ) ^ r1 by rw [pow_add, pow_add, pow_mul, pow_mul, pow_mul]; norm_num]
    exact ⟨by linear_combination (4 : ℤ) ^ s1 * h2 - (3 : ℤ) ^ s1 * h1,
      by linear_combination (9 : ℤ) ^ r1 * h2 - (8 : ℤ) ^ r1 * h1⟩
  · rw [show (2 : ℤ) ^ (2 * (s1 + s2) + 3 * (r1 + r2)) - (3 : ℤ) ^ ((s1 + s2) + 2 * (r1 + r2)) =
        (4 : ℤ) ^ s1 * (4 : ℤ) ^ s2 * (8 : ℤ) ^ r1 * (8 : ℤ) ^ r2 - (3 : ℤ) ^ s1 * (3 : ℤ) ^ s2 * (9 : ℤ) ^ r1 * (9 : ℤ) ^ r2 by
      rw [show 2 * (s1 + s2) + 3 * (r1 + r2) = 2 * s1 + 2 * s2 + 3 * r1 + 3 * r2 by omega,
        show (s1 + s2) + 2 * (r1 + r2) = s1 + s2 + 2 * r1 + 2 * r2 by omega]; simp only [pow_add, pow_mul]; norm_num]
    exact ⟨by linear_combination (4 : ℤ) ^ s1 * (4 : ℤ) ^ s2 * (8 : ℤ) ^ r2 * h4 - (4 : ℤ) ^ s1 * (3 : ℤ) ^ s2 * (8 : ℤ) ^ r2 * h3 +
        (4 : ℤ) ^ s1 * (3 : ℤ) ^ s2 * (9 : ℤ) ^ r2 * h2 - (3 : ℤ) ^ s1 * (3 : ℤ) ^ s2 * (9 : ℤ) ^ r2 * h1,
      by linear_combination (9 : ℤ) ^ r1 * (8 : ℤ) ^ r2 * (4 : ℤ) ^ s2 * h4 - (9 : ℤ) ^ r1 * (8 : ℤ) ^ r2 * (3 : ℤ) ^ s2 * h3 +
        (9 : ℤ) ^ r1 * (9 : ℤ) ^ r2 * (3 : ℤ) ^ s2 * h2 - (8 : ℤ) ^ r1 * (8 : ℤ) ^ r2 * (4 : ℤ) ^ s2 * h1⟩

private def ralt1RMaxTable : List ℕ :=
  [7,9,12,14,17,19,21,24,26,29,31,34,36,39,41,43,46,48,51,53,56,58,61,63,65,68,70,73,75,78,80,83,85,87,90,92,95,97,100,102,105,107,109,112,114,117,119,122,124,127]

private lemma ralt1_table_ok :
    (List.range 50).all (fun i =>
      let s1 := i + 3; let r0 := ralt1RMaxTable.getD i 0
      decide (8 ^ (r0 + 1) * 4 ^ s1 ≤ 9 ^ (r0 + 1) * 3 ^ s1) && decide (9 ^ r0 * (3 ^ s1 + 1) < 8 ^ r0 * 4 ^ s1)) = true := by decide

private lemma ralt1_three_pow_gt_11s_pow9 : ∀ s : ℕ, 53 ≤ s → (11 * s) ^ 9 < 3 ^ s := by
  intro s hs; induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
      have hp9 : (s + 1) ^ 9 * 53 ^ 9 ≤ 54 ^ 9 * s ^ 9 := by simpa [mul_pow] using Nat.pow_le_pow_left (show (s + 1) * 53 ≤ 54 * s by omega) 9
      have hstep : (s + 1) ^ 9 ≤ 3 * s ^ 9 := Nat.le_of_mul_le_mul_right
        (calc (s + 1) ^ 9 * 53 ^ 9 ≤ 54 ^ 9 * s ^ 9 := hp9
          _ ≤ (3 * 53 ^ 9) * s ^ 9 := Nat.mul_le_mul_right _ (by norm_num)
          _ = (3 * s ^ 9) * 53 ^ 9 := by ring) (by positivity)
      calc (11 * (s + 1)) ^ 9 = 11 ^ 9 * (s + 1) ^ 9 := mul_pow _ _ _
        _ ≤ 11 ^ 9 * (3 * s ^ 9) := Nat.mul_le_mul_left _ hstep
        _ = 3 * (11 * s) ^ 9 := by rw [mul_pow]; ring
        _ < 3 * 3 ^ s := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 3 ^ (s + 1) := by rw [pow_succ']

private lemma mp_pow_gap_lb (S U : ℕ) (hcyc : 3 ^ U < 2 ^ S) :
    (3 : ℝ) ^ U * ((S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3) ≤ ((2 ^ S - 3 ^ U : ℕ) : ℝ) := by
  have hrat : (2 : ℝ) ^ S / (3 : ℝ) ^ U = Real.exp ((S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3) := by
    rw [Real.exp_sub, show (S : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ S) by rw [Real.log_pow],
      show (U : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ U) by rw [Real.log_pow], Real.exp_log (by positivity), Real.exp_log (by positivity)]
  have hexp := Real.add_one_le_exp ((S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3); rw [← hrat] at hexp
  have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ U)
  have hc : (3 : ℝ) ^ U * ((2 : ℝ) ^ S / (3 : ℝ) ^ U) = (2 : ℝ) ^ S := by field_simp [show (3 : ℝ) ^ U ≠ 0 by positivity]
  rw [Nat.cast_sub hcyc.le]; push_cast; rw [mul_add, hc, mul_one] at hmul; linarith

private lemma mp_pow_mono_r {a b c d : ℕ} (ha : 8 ^ a * b ≤ 9 ^ a * c) (had : a ≤ d) : 8 ^ d * b ≤ 9 ^ d * c := by
  rw [show d = a + (d - a) by omega, pow_add, pow_add]
  calc 8 ^ a * 8 ^ (d - a) * b = (8 ^ a * b) * 8 ^ (d - a) := by ring
    _ ≤ (9 ^ a * c) * 9 ^ (d - a) := Nat.mul_le_mul ha (Nat.pow_le_pow_left (by decide) _)
    _ = 9 ^ a * 9 ^ (d - a) * c := by ring

private lemma mp_4pow_mod3 (k : ℕ) : 4 ^ k % 3 = 1 := by
  induction k with | zero => norm_num | succ _ ih => rw [pow_succ]; omega

/-- Elementary `c = 1` `min(r₁, s₁) = 1` exclusion, general `HasTwoLogMeasure 9 C₉`
finiteness, and **complete `HasTwoLogMeasure 9 1` exclusion** (`W97-CAVEAT-1`). -/
theorem b2_ralt_1_exclusion_and_general_finiteness :
    (∀ r1 s1 m1 n1 : ℕ, 1 ≤ r1 → 1 ≤ s1 → 1 ≤ m1 → 1 ≤ n1 → min r1 s1 = 1 →
      3 ^ (s1 + 2 * r1) < 2 ^ (2 * s1 + 3 * r1) →
      let D := 2 ^ (2 * s1 + 3 * r1) - 3 ^ (s1 + 2 * r1)
      ¬ (D * m1 = 4 ^ s1 - 3 ^ s1 ∧ D * n1 = 9 ^ r1 - 8 ^ r1)) ∧
    (∀ {C₉ : ℝ} {c r1 s1 m1 n1 : ℕ},
      HasTwoLogMeasure 9 C₉ → 1 ≤ c → 1 ≤ r1 → 1 ≤ s1 → 1 ≤ m1 → 1 ≤ n1 →
      3 ^ (s1 + 2 * r1) < 2 ^ (2 * s1 + 3 * r1) →
      (2 ^ (2 * s1 + 3 * r1) - 3 ^ (s1 + 2 * r1)) * n1 = c * (9 ^ r1 - 8 ^ r1) →
      (3 : ℝ) ^ s1 < (c : ℝ) * C₉ * ((2 * s1 + 3 * r1 : ℕ) : ℝ) ^ 9 ∧
      (3 : ℝ) ^ s1 < (c : ℝ) * C₉ * ((11 * s1 : ℕ) : ℝ) ^ 9) ∧
    (HasTwoLogMeasure 9 1 →
      ∀ r1 s1 m1 n1 : ℕ, 1 ≤ r1 → 1 ≤ s1 → 1 ≤ m1 → 1 ≤ n1 →
      3 ^ (s1 + 2 * r1) < 2 ^ (2 * s1 + 3 * r1) →
      let D := 2 ^ (2 * s1 + 3 * r1) - 3 ^ (s1 + 2 * r1)
      ¬ (D * m1 = 4 ^ s1 - 3 ^ s1 ∧ D * n1 = 9 ^ r1 - 8 ^ r1)) := by
  have hgen : ∀ {C₉ : ℝ} {c r1 s1 m1 n1 : ℕ},
      HasTwoLogMeasure 9 C₉ → 1 ≤ c → 1 ≤ r1 → 1 ≤ s1 → 1 ≤ m1 → 1 ≤ n1 →
      3 ^ (s1 + 2 * r1) < 2 ^ (2 * s1 + 3 * r1) →
      (2 ^ (2 * s1 + 3 * r1) - 3 ^ (s1 + 2 * r1)) * n1 = c * (9 ^ r1 - 8 ^ r1) →
      (3 : ℝ) ^ s1 < (c : ℝ) * C₉ * ((2 * s1 + 3 * r1 : ℕ) : ℝ) ^ 9 ∧
      (3 : ℝ) ^ s1 < (c : ℝ) * C₉ * ((11 * s1 : ℕ) : ℝ) ^ 9 := by
    intro C₉ c r1 s1 m1 n1 hmeas hc _hr1 hs1 _hm1 hn1 hcyc hDn
    set S := 2 * s1 + 3 * r1; set U := s1 + 2 * r1
    have hD_lt : 2 ^ S - 3 ^ U < 9 ^ r1 * c :=
      calc 2 ^ S - 3 ^ U ≤ c * (9 ^ r1 - 8 ^ r1) := (Nat.le_mul_of_pos_right _ hn1).trans_eq hDn
        _ < c * 9 ^ r1 := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by positivity) (by positivity)) hc
        _ = 9 ^ r1 * c := mul_comm _ _
    have hlp : 0 < (S : ℝ) * Real.log 2 - (U : ℝ) * Real.log 3 := by
      have h := Real.log_lt_log (by positivity) (by exact_mod_cast hcyc : (3 : ℝ) ^ U < (2 : ℝ) ^ S)
      rw [Real.log_pow, Real.log_pow] at h; linarith
    have hm_ineq := hmeas.2.2 S U (by omega) (by omega)
    rw [abs_of_pos hlp, show (S : ℝ) ^ (9 : ℝ) = (S : ℝ) ^ (9 : ℕ) from Real.rpow_natCast _ 9] at hm_ineq
    have hCS : 0 < C₉ * (S : ℝ) ^ 9 := mul_pos hmeas.2.1 (by positivity)
    have h3U : (3 : ℝ) ^ U < (c : ℝ) * (9 : ℝ) ^ r1 * (C₉ * (S : ℝ) ^ 9) := by
      have h1 := mul_le_mul_of_nonneg_right (mp_pow_gap_lb S U hcyc) hCS.le
      have h2 := mul_le_mul_of_nonneg_left hm_ineq (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ U)
      have h3 : ((2 ^ S - 3 ^ U : ℕ) : ℝ) < (9 : ℝ) ^ r1 * (c : ℝ) := by exact_mod_cast hD_lt
      nlinarith [h1, h2, h3, hCS]
    rw [show (3 : ℝ) ^ U = (3 : ℝ) ^ s1 * (9 : ℝ) ^ r1 by dsimp [U]; rw [pow_add, pow_mul]; norm_num] at h3U
    have hmain : (3 : ℝ) ^ s1 < (c : ℝ) * C₉ * (S : ℝ) ^ 9 :=
      lt_of_mul_lt_mul_right (by linarith [h3U] : (3 : ℝ) ^ s1 * (9 : ℝ) ^ r1 < ((c : ℝ) * C₉ * (S : ℝ) ^ 9) * (9 : ℝ) ^ r1) (by positivity)
    have hSlt : (S : ℝ) ^ 9 < ((11 * s1 : ℕ) : ℝ) ^ 9 :=
      pow_lt_pow_left₀ (by exact_mod_cast (b2_positive_slope_bounds hs1 hcyc).2.2) (by positivity) (by decide)
    exact ⟨hmain, lt_trans hmain (mul_lt_mul_of_pos_left hSlt (mul_pos (by exact_mod_cast hc) hmeas.2.1))⟩
  have hmin1 : ∀ r1 s1 m1 n1 : ℕ, 1 ≤ r1 → 1 ≤ s1 → 1 ≤ m1 → 1 ≤ n1 → min r1 s1 = 1 →
      3 ^ (s1 + 2 * r1) < 2 ^ (2 * s1 + 3 * r1) →
      ¬ ((2 ^ (2 * s1 + 3 * r1) - 3 ^ (s1 + 2 * r1)) * m1 = 4 ^ s1 - 3 ^ s1 ∧
         (2 ^ (2 * s1 + 3 * r1) - 3 ^ (s1 + 2 * r1)) * n1 = 9 ^ r1 - 8 ^ r1) := by
    intro r1 s1 m1 n1 hr1 hs1 hm1 hn1 hmin hcyc ⟨hDm, hDn⟩
    rcases min_eq_iff.mp hmin with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have hD1 : 2 ^ (2 * s1 + 3) - 3 ^ (s1 + 2) ≤ 1 := by
        simp only [mul_one] at hDn
        have := (Nat.le_mul_of_pos_right _ hn1).trans_eq hDn; omega
      have hcyc' : 3 ^ (s1 + 2) < 2 ^ (2 * s1 + 3) := by simpa [mul_one] using hcyc
      have h2m3 : 2 ^ (2 * s1 + 3) % 3 = 2 := by
        rw [show 2 ^ (2 * s1 + 3) = 8 * 4 ^ s1 by rw [pow_add, pow_mul]; norm_num; ring]
        have := mp_4pow_mod3 s1; omega
      have h3m3 : 3 ^ (s1 + 2) % 3 = 0 := by rw [pow_succ]; omega
      omega
    · have hD1 : 2 ^ (2 + 3 * r1) - 3 ^ (1 + 2 * r1) ≤ 1 := by
        simp only [mul_one] at hDm
        have := (Nat.le_mul_of_pos_right _ hm1).trans_eq hDm; omega
      have hr_lt : r1 < 3 := (b2_positive_slope_bounds (by decide : 1 ≤ 1) hcyc).1
      interval_cases r1 <;> norm_num at hD1
  refine ⟨hmin1, hgen, fun hmeas r1 s1 m1 n1 hr1 hs1 hm1 hn1 hcyc ⟨hDm, hDn⟩ => ?_⟩
  have hnat : 3 ^ s1 < (11 * s1) ^ 9 := by
    have := (hgen hmeas (c := 1) (by decide) hr1 hs1 hm1 hn1 hcyc (by simpa using hDn)).2
    rw [Nat.cast_one, one_mul, one_mul] at this; exact_mod_cast this
  have hs_le52 : s1 ≤ 52 := by
    by_contra hgt; push Not at hgt; exact absurd hnat (not_lt.mpr (ralt1_three_pow_gt_11s_pow9 s1 (by omega)).le)
  have hD_eq : 2 ^ (2 * s1 + 3 * r1) - 3 ^ (s1 + 2 * r1) = 8 ^ r1 * 4 ^ s1 - 9 ^ r1 * 3 ^ s1 := by
    rw [pow_add, pow_add, show 2 ^ (2 * s1) = 4 ^ s1 by rw [pow_mul]; norm_num,
      show 2 ^ (3 * r1) = 8 ^ r1 by rw [pow_mul]; norm_num,
      show 3 ^ (2 * r1) = 9 ^ r1 by rw [pow_mul]; norm_num]; ring_nf
  have hD_le9 : 8 ^ r1 * 4 ^ s1 - 9 ^ r1 * 3 ^ s1 ≤ 9 ^ r1 - 8 ^ r1 := hD_eq ▸ (Nat.le_mul_of_pos_right _ hn1).trans_eq hDn
  have hpos : 9 ^ r1 * 3 ^ s1 < 8 ^ r1 * 4 ^ s1 := by
    rwa [pow_add, pow_add, show 2 ^ (2 * s1) = 4 ^ s1 by rw [pow_mul]; norm_num,
      show 2 ^ (3 * r1) = 8 ^ r1 by rw [pow_mul]; norm_num,
      show 3 ^ (2 * r1) = 9 ^ r1 by rw [pow_mul]; norm_num,
      mul_comm (4 ^ s1) (8 ^ r1), mul_comm (3 ^ s1) (9 ^ r1)] at hcyc
  by_cases hs1_eq : s1 = 1
  · exact hmin1 r1 s1 m1 n1 hr1 hs1 hm1 hn1 (by omega) hcyc ⟨hDm, hDn⟩
  · by_cases hs2_eq : s1 = 2
    · subst hs2_eq; have hr_lt : r1 < 6 := (b2_positive_slope_bounds (by decide : 1 ≤ 2) hcyc).1
      have hD_le7 : 8 ^ r1 * 4 ^ 2 - 9 ^ r1 * 3 ^ 2 ≤ 7 := hD_eq ▸ (Nat.le_mul_of_pos_right _ hm1).trans_eq hDm
      interval_cases r1 <;> first | (norm_num at hpos; done) | norm_num at hD_le7
    · have hok := (List.all_eq_true.mp ralt1_table_ok) (s1 - 3) (List.mem_range.mpr (by omega))
      simp only [show s1 - 3 + 3 = s1 by omega, Bool.and_eq_true, decide_eq_true_eq] at hok
      set r0 := ralt1RMaxTable.getD (s1 - 3) 0
      have hr_le : r1 ≤ r0 := by
        by_contra hgt; push Not at hgt; exact absurd hpos (not_lt.mpr (mp_pow_mono_r hok.1 hgt))
      by_cases heq : r1 = r0
      · subst heq; have h2 := hok.2; rw [mul_add, mul_one] at h2
        have hlt_9 : 9 ^ r0 < 8 ^ r0 * 4 ^ s1 - 9 ^ r0 * 3 ^ s1 := by omega
        exact absurd (lt_of_lt_of_le hlt_9 hD_le9) (not_lt.mpr (Nat.sub_le _ _))
      · have hlt_next : 9 ^ (r1 + 1) * 3 ^ s1 < 8 ^ (r1 + 1) * 4 ^ s1 := by
          by_contra hge; push Not at hge
          have hle_r0 := mp_pow_mono_r hge (by omega : r1 + 1 ≤ r0)
          have h9 := hok.2; rw [mul_add, mul_one] at h9
          have := Nat.pow_pos (by decide : 0 < 9) (n := r0); omega
        have h3ge : 27 ≤ 3 ^ s1 := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 3 ≤ s1)
        have h8D : 9 ^ r1 * 3 ^ s1 < 8 * (8 ^ r1 * 4 ^ s1 - 9 ^ r1 * 3 ^ s1) := by
          rw [pow_succ, pow_succ] at hlt_next
          have hln : 9 * (9 ^ r1 * 3 ^ s1) < 8 * (8 ^ r1 * 4 ^ s1) := by linarith
          have hsub := Nat.mul_sub_left_distrib 8 (8 ^ r1 * 4 ^ s1) (9 ^ r1 * 3 ^ s1); omega
        have h9_mul : 8 * 9 ^ r1 < 9 ^ r1 * 3 ^ s1 := by
          calc 8 * 9 ^ r1 < 27 * 9 ^ r1 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
            _ ≤ 3 ^ s1 * 9 ^ r1 := Nat.mul_le_mul_right _ h3ge
            _ = 9 ^ r1 * 3 ^ s1 := mul_comm _ _
        have : 9 ^ r1 < 8 ^ r1 * 4 ^ s1 - 9 ^ r1 * 3 ^ s1 := by omega
        exact absurd (lt_of_lt_of_le this hD_le9) (not_lt.mpr (Nat.sub_le _ _))

/-! ## 4. Non-Trivial `c = 1` Climbing Macro-Phase Peak Floor (`W97-C1a`(iv), `W97-CAVEAT-3`) -/

private lemma mp_ge2_16_9 (s : ℕ) (hs : 2 ≤ s) : 16 * 3 ^ s ≤ 9 * 4 ^ s := by
  rw [show s = 2 + (s - 2) by omega, pow_add, pow_add]; nlinarith [Nat.pow_le_pow_left (by decide : 3 ≤ 4) (s - 2)]

private lemma mp_kill_s2 (A B m s : ℕ) (hAB : 9 * B + 16 < 16 * A) (hm : 1 ≤ m) (hs2 : 2 ≤ s)
    (hr : 4 ^ s * (A * m) ≤ 3 ^ s * (B * m) + (4 ^ s - 3 ^ s)) : False := by
  have h16 := mp_ge2_16_9 s hs2
  have hAm : 1 ≤ A * m := Nat.mul_pos (by omega) hm
  have hstep : (A * m - 1) * 4 ^ s ≤ B * m * 3 ^ s := by
    have hle : 4 ^ s * (A * m) ≤ 3 ^ s * (B * m) + 4 ^ s := le_trans hr (Nat.add_le_add_left (Nat.sub_le _ _) _)
    zify [hAm] at hle ⊢; linarith
  have hmul16 : 16 * (A * m - 1) * 4 ^ s ≤ 9 * B * m * 4 ^ s := by
    calc 16 * (A * m - 1) * 4 ^ s = 16 * ((A * m - 1) * 4 ^ s) := by ring
      _ ≤ 16 * (B * m * 3 ^ s) := Nat.mul_le_mul_left 16 hstep
      _ = B * m * (16 * 3 ^ s) := by ring
      _ ≤ B * m * (9 * 4 ^ s) := Nat.mul_le_mul_left _ h16
      _ = 9 * B * m * 4 ^ s := by ring
  have hcut : 16 * (A * m - 1) ≤ 9 * B * m := Nat.le_of_mul_le_mul_right hmul16 (by positivity)
  have hlt : 9 * B * m + 16 < 16 * A * m := by nlinarith
  zify [hAm] at hcut; linarith

private lemma mod32_add_eq {k a b : ℕ} (hk : k < 32) (ha : 0 < a) (hab : a + b = 32) (h : (k + a) % 32 = 0) : k = b := by omega

private lemma mp_r3_s1_m_ge61 {m n r' m' : ℕ} (hr' : 1 ≤ r') (hm'g : Nat.gcd m' 6 = 1) (h1 : 729 * m = 4 * n + 1) (h2 : 8 ^ r' * m' = 3 * n + 1) : 61 ≤ m := by
  obtain ⟨q, hq⟩ : 8 ∣ 3 * n + 1 := h2 ▸ dvd_mul_of_dvd_left (dvd_pow_self 8 (by omega)) m'
  set k := m % 32; have hk : k < 32 := Nat.mod_lt m (by decide)
  have hmod : (11 * k + 1) % 32 = 0 := by
    have h0 : (2187 * m + 1) % 32 = 0 := by rw [show 2187 * m + 1 = 32 * q by linarith]; exact Nat.mul_mod_right 32 q
    rw [Nat.add_mod, Nat.mul_mod, show 2187 % 32 = 11 by decide] at h0; simpa [k, Nat.add_mod] using h0
  have hm32 : k = 29 := mod32_add_eq hk (by decide) rfl (by
    have h3 : (3 * (11 * k + 1)) % 32 = 0 := by rw [Nat.mul_mod, hmod]
    rw [show 3 * (11 * k + 1) = 32 * k + (k + 3) by ring, Nat.add_mod, Nat.mul_mod_right] at h3; simpa using h3)
  by_contra hlt
  have hd := Nat.div_add_mod m 32
  have hm32' : m % 32 = 29 := hm32
  have hm29 : m = 29 := by
    have hq0 : m / 32 = 0 := by nlinarith
    nlinarith
  subst hm29
  have hn29 : n = 5285 := by omega
  subst hn29
  match r' with
  | 0 => omega
  | 1 =>
      have hm'e : m' = 1982 := by norm_num at h2; omega
      subst hm'e
      exact absurd hm'g (by decide)
  | r' + 2 =>
      have h64 : 64 ∣ 3 * 5285 + 1 := by
        rw [← h2]
        exact dvd_mul_of_dvd_left (dvd_trans (by decide : 64 ∣ 8 ^ 2) (pow_dvd_pow 8 (by omega))) m'
      exact absurd h64 (by decide)

/-- **`W97-C1a`(iv): Universal non-trivial `c = 1` climbing macro-phase peak floor (`W97-CAVEAT-3`).** -/
theorem b2_c1_climbing_peak_floor_355745 :
    (∀ (r s r' m n m' : ℕ),
      1 ≤ r → 1 ≤ s → 1 ≤ r' → 1 ≤ m → 1 ≤ n → 1 ≤ m' →
      Nat.gcd m 6 = 1 → Nat.gcd n 6 = 1 → Nat.gcd m' 6 = 1 →
      9 ^ r * m = 4 ^ s * n + 1 → 8 ^ r' * m' = 3 ^ s * n + 1 →
      6 * 8 ^ r * m - 5 ≤ 6 * 3 ^ s * n + 1 →
      187387 ≤ 6 * 8 ^ r * m - 5 ∧ 266809 ≤ 6 * 9 ^ r * m - 5 ∧
      355745 ≤ 8 * 9 ^ r * m - 7 ∧ 3 * (8 * 9 ^ r * m - 7) + 1 = 4 * (6 * 9 ^ r * m - 5)) ∧
    (8 * 9 ^ 3 * 61 - 7 = 355745 ∧ 6 * 8 ^ 3 * 61 - 5 = 187387 ∧
      6 * 9 ^ 3 * 61 - 5 = 266809 ∧ 6 * 3 ^ 1 * 11117 + 1 = 200107 ∧
      200107 + 5 = 6 * 8 ^ 1 * 4169 ∧ 9 ^ 3 * 61 = 4 ^ 1 * 11117 + 1 ∧ 8 ^ 1 * 4169 = 3 ^ 1 * 11117 + 1) := by
  refine ⟨fun r s r' m n m' hr hs hr' hm hn hm' _hmg _hng hm'g h1 h2 hclimb => ?_, by decide⟩
  have h9ge : 9 ≤ 9 ^ r := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 9) hr
  have h8ge : 8 ≤ 8 ^ r := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 8) hr
  have hpeak_eq : 3 * (8 * 9 ^ r * m - 7) + 1 = 4 * (6 * 9 ^ r * m - 5) := by
    have h7 : 7 ≤ 8 * 9 ^ r * m := by nlinarith
    have h5 : 5 ≤ 6 * 9 ^ r * m := by nlinarith
    zify [h7, h5]; ring
  have hratio : 4 ^ s * (8 ^ r * m) ≤ 3 ^ s * (9 ^ r * m) + (4 ^ s - 3 ^ s) := by
    have hmul := Nat.mul_le_mul_left (4 ^ s) (by
      have h5 : 5 ≤ 6 * (8 ^ r * m) := by nlinarith
      have hcl : 6 * (8 ^ r * m) - 5 ≤ 6 * (3 ^ s * n) + 1 := by simpa only [mul_assoc] using hclimb
      omega : 8 ^ r * m ≤ 3 ^ s * n + 1)
    have h34 : 3 ^ s ≤ 4 ^ s := Nat.pow_le_pow_left (by decide) s
    zify [h34] at hmul h1 ⊢
    linarith [congrArg ((3 : ℤ) ^ s * ·) h1]
  have hbound : 187387 ≤ 6 * 8 ^ r * m - 5 ∧ 266809 ≤ 6 * 9 ^ r * m - 5 ∧ 355745 ≤ 8 * 9 ^ r * m - 7 := by
    match r with
    | 0 => omega
    | 1 => by_cases hs1 : s = 1
           · subst hs1; linarith [show 4 * (8 * m) ≤ 3 * (9 * m) + 1 by simpa using hratio]
           · exact (mp_kill_s2 8 9 m s (by norm_num) hm (by omega) (by simpa using hratio)).elim
    | 2 => by_cases hs1 : s = 1
           · subst hs1; linarith [show 4 * (64 * m) ≤ 3 * (81 * m) + 1 by simpa using hratio]
           · exact (mp_kill_s2 64 81 m s (by norm_num) hm (by omega) (by simpa using hratio)).elim
    | 3 => by_cases hs1 : s = 1
           · subst hs1; have hm61 := mp_r3_s1_m_ge61 hr' hm'g (by simpa using h1) (by simpa using h2)
             exact ⟨(by decide : 187387 ≤ 6 * 8 ^ 3 * 61 - 5).trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hm61) 5), (by decide : 266809 ≤ 6 * 9 ^ 3 * 61 - 5).trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hm61) 5), (by decide : 355745 ≤ 8 * 9 ^ 3 * 61 - 7).trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hm61) 7)⟩
           · exact (mp_kill_s2 512 729 m s (by norm_num) hm (by omega) (by simpa using hratio)).elim
    | 4 => by_cases hs1 : s = 1
           · subst hs1
             obtain ⟨q, hq⟩ : 8 ∣ 3 * n + 1 := (by simpa using h2 : 8 ^ r' * m' = 3 * n + 1) ▸ dvd_mul_of_dvd_left (dvd_pow_self 8 (by omega)) m'
             set k := m % 32; have hk : k < 32 := Nat.mod_lt m (by decide)
             have hmod : (3 * k + 1) % 32 = 0 := by
               have h0 : (19683 * m + 1) % 32 = 0 := by
                 rw [show 19683 * m + 1 = 32 * q by linarith [show 6561 * m = 4 * n + 1 by simpa using h1]]; exact Nat.mul_mod_right 32 q
               rw [Nat.add_mod, Nat.mul_mod, show 19683 % 32 = 3 by decide] at h0; simpa [k, Nat.add_mod] using h0
             have hm32 : k = 21 := mod32_add_eq hk (by decide) rfl (by
               have h11 : (11 * (3 * k + 1)) % 32 = 0 := by rw [Nat.mul_mod, hmod]
               rw [show 11 * (3 * k + 1) = 32 * k + (k + 11) by ring, Nat.add_mod, Nat.mul_mod_right] at h11; simpa using h11)
             have hm21 : 21 ≤ m := hm32 ▸ Nat.mod_le m 32
             exact ⟨(by decide : 187387 ≤ 6 * 8 ^ 4 * 21 - 5).trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hm21) 5), (by decide : 266809 ≤ 6 * 9 ^ 4 * 21 - 5).trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hm21) 5), (by decide : 355745 ≤ 8 * 9 ^ 4 * 21 - 7).trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hm21) 7)⟩
           · exact (mp_kill_s2 4096 6561 m s (by norm_num) hm (by omega) (by simpa using hratio)).elim
    | r + 5 =>
        have h8r : 32768 ≤ 8 ^ (r + 5) := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 8) (by omega : 5 ≤ r + 5)
        have h9r : 59049 ≤ 9 ^ (r + 5) := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 9) (by omega : 5 ≤ r + 5)
        have h8m : 32768 ≤ 8 ^ (r + 5) * m := by nlinarith
        have h9m : 59049 ≤ 9 ^ (r + 5) * m := by nlinarith
        exact ⟨by rw [mul_assoc]; omega, by rw [mul_assoc]; omega, by rw [mul_assoc]; omega⟩
  exact ⟨hbound.1, hbound.2.1, hbound.2.2, hpeak_eq⟩

/-! ## 5. Zero-Constant Bidirectional Meet-in-the-Middle Floor (`W97-C1a`(v), `W97-CAVEAT-2`) -/

/-- Exact Meet-in-the-Middle growth constant `γ_alt = exp(ln(2α/3) ln(2/α) / ln(4/3))`. -/
def gammaAlt : ℝ :=
  let α : ℝ := Real.log 3 / Real.log 2
  Real.exp (Real.log (2 * α / 3) * Real.log (2 / α) / Real.log (4 / 3))

/-- Exact Meet-in-the-Middle split-sum prefactor (`53.0941872... < 53.3560467194`). -/
def cAltPref : ℝ :=
  let α : ℝ := Real.log 3 / Real.log 2; let g : ℝ := 2 * α / 3; let b : ℝ := 2 / α
  (1 + b) * (g / (g - 1) + b / (b - 1))

private lemma mp_log_tight_ub {x : ℝ} (hx : 1 < x) : Real.log x ≤ x - 1 - (x - 1) ^ 2 / (2 * x) := by
  let f : ℝ → ℝ := fun t => (t - 1) - (t - 1) * (t - 1) / (2 * t) - Real.log t
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt f ((t - 1) ^ 2 / (2 * t ^ 2)) t := fun t ht => by
    have h1 : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have hq := (h1.mul h1).div (by simpa using (hasDerivAt_id t).const_mul 2) (by linarith)
    convert (h1.sub hq).sub (Real.hasDerivAt_log ht.ne') using 1; field_simp [ht.ne']; dsimp [Pi.mul_apply]; ring
  have hmono : MonotoneOn f (Set.Ici 1) := monotoneOn_of_deriv_nonneg (convex_Ici 1)
    (fun t ht => (hd t (lt_of_lt_of_le one_pos ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (lt_trans one_pos (by simpa [interior_Ici] using ht))).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t (lt_trans one_pos (by simpa [interior_Ici] using ht))).deriv]; positivity)
  have h0 : 0 ≤ f x := by simpa [f] using hmono (by simp : (1 : ℝ) ∈ Set.Ici 1) hx.le hx.le
  dsimp [f] at h0; rw [← sq] at h0; linarith

private lemma mp_log_43_lb : (0.285 : ℝ) < Real.log (4 / 3) := by
  have heq : 3 * Real.log (4 / 3) = Real.log 2 + Real.log (32 / 27) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.log_pow, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h1 : Real.log (32 / 27) = -Real.log (27 / 32) := by rw [← Real.log_inv]; norm_num
  have hs : Real.sqrt (27 / 32 : ℝ) ^ 2 = 27 / 32 := Real.sq_sqrt (by norm_num)
  have hm : Real.log (27 / 32 : ℝ) = 2 * Real.log (Real.sqrt (27 / 32)) := by
    have := congrArg Real.log hs; rw [Real.log_pow] at this; push_cast at this; linarith
  have hsr : Real.sqrt (27 / 32 : ℝ) ≤ 0.91856 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.91856)]; exact Real.sqrt_le_sqrt (by norm_num)
  linarith [Real.log_two_gt_d9, Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 27 / 32))]

private lemma mp_mim_numeric_bounds :
    (1 : ℝ) < gammaAlt ∧ gammaAlt < 2 ∧ 0 < cAltPref ∧ cAltPref < 54 ∧ (22 : ℝ) < 1 / Real.log gammaAlt := by
  have hα := alpha_log2_three_bounds
  set g : ℝ := 2 * (Real.log 3 / Real.log 2) / 3; set b : ℝ := 2 / (Real.log 3 / Real.log 2)
  have hg_lb : (1.05663 : ℝ) < g := by dsimp [g]; linarith [hα.1]
  have hg_ub : g < 1.05666 := by dsimp [g]; linarith [hα.2]
  have hb_lb : (1.26184 : ℝ) < b := by dsimp [b]; rw [lt_div_iff₀ (by linarith [hα.1])]; linarith [hα.2]
  have hb_ub : b < 1.26187 := by dsimp [b]; rw [div_lt_iff₀ (by linarith [hα.1])]; linarith [hα.1]
  have hlg : 0 < Real.log g := Real.log_pos (by linarith); have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have hl43 : 0 < Real.log (4 / 3) := by linarith [mp_log_43_lb]
  have hl_g_ub : Real.log g < 0.05515 := by linarith [mp_log_tight_ub (by linarith : 1 < g), hg_ub, (by rw [lt_div_iff₀ (by linarith)]; nlinarith : (0.00151 : ℝ) < (g - 1) ^ 2 / (2 * g))]
  have hl_b_ub : Real.log b < 0.23471 := by linarith [mp_log_tight_ub (by linarith : 1 < b), hb_ub, (by rw [lt_div_iff₀ (by linarith)]; nlinarith : (0.02716 : ℝ) < (b - 1) ^ 2 / (2 * b))]
  have hlgam_eq : Real.log gammaAlt = Real.log g * Real.log b / Real.log (4 / 3) := Real.log_exp _
  have hlgam_pos : 0 < Real.log gammaAlt := by rw [hlgam_eq]; positivity
  have hlgam_ub : Real.log gammaAlt < 0.04545 := by rw [hlgam_eq, div_lt_iff₀ hl43]; nlinarith [hl_g_ub, hl_b_ub, mp_log_43_lb, hlg, hlb]
  have hg1 : g / (g - 1) < 18.67 := (div_lt_iff₀ (by linarith)).mpr (by linarith); have hb1 : b / (b - 1) < 4.83 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hgm1 : 0 < g - 1 := by linarith
  have hbm1 : 0 < b - 1 := by linarith
  refine ⟨by rw [← Real.exp_zero, show gammaAlt = Real.exp (Real.log gammaAlt) from (Real.exp_log (Real.exp_pos _)).symm, Real.exp_lt_exp]; exact hlgam_pos, by rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), show gammaAlt = Real.exp (Real.log gammaAlt) from (Real.exp_log (Real.exp_pos _)).symm, Real.exp_lt_exp]; linarith [Real.log_two_gt_d9], by change 0 < (1 + b) * (g / (g - 1) + b / (b - 1)); positivity, by change (1 + b) * (g / (g - 1) + b / (b - 1)) < 54; nlinarith [hg1, hb1, hb_ub], by rw [lt_div_iff₀ hlgam_pos]; linarith [hlgam_ub]⟩

private lemma mp_split_geom_sum {R : ℕ} {g b : ℝ} (hg : 1 < g) (hb : 1 < b) (hgb : g * b = 4 / 3) :
    ∑ i ∈ Finset.range R, min (g ^ i) (b ^ (R - i)) ≤
      (g / (g - 1) + b / (b - 1)) * Real.exp ((R : ℝ) * (Real.log g * Real.log b / Real.log (4 / 3))) := by
  have hl43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num); have hlg : 0 < Real.log g := Real.log_pos hg; have hlb : 0 < Real.log b := Real.log_pos hb
  have hadd : Real.log g + Real.log b = Real.log (4 / 3) := by rw [← Real.log_mul (by linarith) (by linarith), hgb]
  set q : ℝ := (R : ℝ) * Real.log b / Real.log (4 / 3); set T : ℕ := Nat.floor q; set E : ℝ := Real.exp ((R : ℝ) * (Real.log g * Real.log b / Real.log (4 / 3)))
  have hgT : g ^ T ≤ E := by
    rw [← Real.exp_log (by linarith : 0 < g), ← Real.exp_nat_mul, Real.exp_le_exp]
    have : q * Real.log g = (R : ℝ) * (Real.log g * Real.log b / Real.log (4 / 3)) := by dsimp [q]; ring
    nlinarith [Nat.floor_le (by positivity : 0 ≤ q)]
  have hL : ∑ i ∈ (Finset.range R).filter (· ≤ T), g ^ i ≤ g / (g - 1) * E :=
    calc ∑ i ∈ (Finset.range R).filter (· ≤ T), g ^ i ≤ ∑ i ∈ Finset.range (T + 1), g ^ i := Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx).2; omega)) (fun _ _ _ => by positivity)
      _ = (g ^ (T + 1) - 1) / (g - 1) := geom_sum_eq hg.ne' _
      _ ≤ g / (g - 1) * g ^ T := by rw [pow_succ', div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ g / (g - 1) * E := mul_le_mul_of_nonneg_left hgT (div_nonneg (by linarith) (by linarith))
  have hR' : ∑ i ∈ (Finset.range R).filter (fun i => ¬ i ≤ T), b ^ (R - i) ≤ b / (b - 1) * E := by
    by_cases hne : (Finset.range R).filter (fun i => ¬ i ≤ T) = ∅
    · rw [hne, Finset.sum_empty]; positivity
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne; simp only [Finset.mem_filter, Finset.mem_range] at hx; set M := R - (T + 1)
      have hbM : b ^ M ≤ E := by
        rw [← Real.exp_log (by linarith : 0 < b), ← Real.exp_nat_mul, Real.exp_le_exp]
        have hsub : (M : ℝ) ≤ (R : ℝ) - q := by rw [Nat.cast_sub (by omega)]; push_cast; linarith [Nat.lt_floor_add_one q]
        have heq : ((R : ℝ) - q) * Real.log b = (R : ℝ) * (Real.log g * Real.log b / Real.log (4 / 3)) := by dsimp [q]; field_simp [hl43.ne']; nlinarith [hadd]
        nlinarith [hsub, hlb, heq]
      have hbij : ∑ i ∈ (Finset.range R).filter (fun i => ¬ i ≤ T), b ^ (R - i) ≤ ∑ j ∈ Finset.range (M + 1), b ^ j := by
        rw [Finset.sum_nbij (t := Finset.Icc 1 M) (fun i => R - i)
          (fun i hi => by have h := Finset.mem_filter.mp hi; have hr := Finset.mem_range.mp h.1; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun i1 h1 i2 h2 heq => by have hr1 := Finset.mem_range.mp (Finset.mem_filter.mp h1).1; have hr2 := Finset.mem_range.mp (Finset.mem_filter.mp h2).1; dsimp at heq; omega)
          (fun j hj => by have h := Finset.mem_Icc.mp hj; exact ⟨R - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by dsimp; omega⟩) (fun _ _ => rfl)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)) (fun _ _ _ => by positivity)
      calc ∑ i ∈ (Finset.range R).filter (fun i => ¬ i ≤ T), b ^ (R - i) ≤ ∑ j ∈ Finset.range (M + 1), b ^ j := hbij
        _ = (b ^ (M + 1) - 1) / (b - 1) := geom_sum_eq hb.ne' _
        _ ≤ b / (b - 1) * b ^ M := by rw [pow_succ', div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ b / (b - 1) * E := mul_le_mul_of_nonneg_left hbM (div_nonneg (by linarith) (by linarith))
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range R) (· ≤ T)]
  linarith [Finset.sum_le_sum (s := (Finset.range R).filter (· ≤ T)) (fun i _ => min_le_left (g ^ i) (b ^ (R - i))),
    Finset.sum_le_sum (s := (Finset.range R).filter (fun i => ¬ i ≤ T)) (fun i _ => min_le_right (g ^ i) (b ^ (R - i)))]

/-- **`W97-C1a`(v): Zero-constant bidirectional Meet-in-the-Middle floor (`W97-CAVEAT-2`).** -/
theorem b2_zero_const_mim_floor_and_rate
    {R : ℕ} (rs ss : ℕ → ℕ) (xs ys : ℕ → ℤ) (ms ns : ℕ → ℤ) {c : ℤ}
    (hR : 1 ≤ R) (hc : 1 ≤ c) (hx0 : c < xs 0) (hmin : ∀ i ≤ R, xs 0 ≤ xs i) (hcyc : xs R = xs 0)
    (hr : ∀ i < R, 1 ≤ rs i) (hs : ∀ i < R, 1 ≤ ss i) (hm_pos : ∀ i < R, 1 ≤ ms i) (hn_pos : ∀ i < R, 1 ≤ ns i)
    (hxm : ∀ i < R, xs i + 5 * c = 6 * (8 : ℤ) ^ rs i * ms i) (hym : ∀ i < R, ys i + 5 * c = 6 * (9 : ℤ) ^ rs i * ms i)
    (hyn : ∀ i < R, ys i - c = 6 * (4 : ℤ) ^ ss i * ns i) (hxn : ∀ i < R, xs (i + 1) - c = 6 * (3 : ℤ) ^ ss i * ns i) :
    let L : ℤ → ℝ := fun z => Real.log (((z + 5 * c : ℤ) : ℝ) / 6) / Real.log 2
    let α : ℝ := Real.log 3 / Real.log 2; let g : ℝ := 2 * α / 3; let b : ℝ := 2 / α
    let S : ℕ := ∑ i ∈ Finset.range R, (3 * rs i + 2 * ss i)
    (∀ i < R, L (ys i) ≤ g * L (xs i) ∧ L (ys i) < b * L (xs (i + 1))) ∧
    (∀ i ≤ R, L (xs i) ≤ min (g ^ i) (b ^ (R - i)) * L (xs 0)) ∧
    ((S : ℝ) ≤ cAltPref * gammaAlt ^ R * L (xs 0)) ∧
    ((1 : ℝ) < gammaAlt ∧ gammaAlt < 2 ∧ 0 < cAltPref ∧ cAltPref < 54 ∧ (22 : ℝ) < 1 / Real.log gammaAlt) := by
  intro L α g b S
  have _ := hR
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num); have hα := alpha_log2_three_bounds
  have hg_gt1 : 1 < g := by dsimp [g, α]; linarith [hα.1]
  have hb_gt1 : 1 < b := by dsimp [b, α]; rw [one_lt_div (by linarith [hα.1])]; linarith [hα.2]
  have hgb_eq : g * b = 4 / 3 := by dsimp [g, b]; field_simp [(by dsimp [α]; linarith [hα.1] : α ≠ 0)]; norm_num
  have hL_pos : ∀ z : ℤ, c < z → 0 < L z := fun z hz => div_pos (Real.log_pos ((one_lt_div (by norm_num : (0 : ℝ) < 6)).mpr (by exact_mod_cast (by omega : (6 : ℤ) < z + 5 * c)))) hl2
  have hcontr : ∀ i < R, (3 * (rs i : ℝ) ≤ L (xs i) ∧ (ss i : ℝ) * α < L (xs (i + 1))) ∧
      (L (xs (i + 1)) < L (ys i) ∧ L (xs i) < L (ys i)) ∧
      (L (ys i) ≤ g * L (xs i) ∧ L (ys i) < b * L (xs (i + 1))) := fun i hi => by
    have hxi_gt : c < xs i := lt_of_lt_of_le hx0 (hmin i hi.le); have hxi1_gt : c < xs (i + 1) := lt_of_lt_of_le hx0 (hmin (i + 1) hi)
    have hxp : (0 : ℝ) < ((xs i + 5 * c : ℤ) : ℝ) / 6 := div_pos (by exact_mod_cast (by omega : 0 < xs i + 5 * c)) (by norm_num)
    have hxp1 : (0 : ℝ) < ((xs (i + 1) + 5 * c : ℤ) : ℝ) / 6 := div_pos (by exact_mod_cast (by omega : 0 < xs (i + 1) + 5 * c)) (by norm_num)
    have hyp : (0 : ℝ) < ((ys i + 5 * c : ℤ) : ℝ) / 6 := div_pos (by exact_mod_cast (by rw [hym i hi]; exact mul_pos (by positivity) (by linarith [hm_pos i hi]) : 0 < ys i + 5 * c)) (by norm_num)
    have h3r : 3 * (rs i : ℝ) ≤ L (xs i) := by
      dsimp [L]; rw [le_div_iff₀ hl2]
      have h8le : (2 : ℝ) ^ (3 * rs i) ≤ ((xs i + 5 * c : ℤ) : ℝ) / 6 := by
        rw [show (2 : ℝ) ^ (3 * rs i) = (8 : ℝ) ^ rs i by rw [pow_mul]; norm_num, show ((xs i + 5 * c : ℤ) : ℝ) = 6 * (8 : ℝ) ^ rs i * (ms i : ℝ) by exact_mod_cast hxm i hi]
        nlinarith [show (1 : ℝ) ≤ (ms i : ℝ) by exact_mod_cast hm_pos i hi, show (0 : ℝ) < (8 : ℝ) ^ rs i by positivity]
      have hl := Real.log_le_log (by positivity) h8le; rw [Real.log_pow] at hl; push_cast at hl ⊢; linarith
    have hsa : (ss i : ℝ) * α < L (xs (i + 1)) := by
      dsimp [L, α]; have h3lt : (3 : ℝ) ^ ss i < ((xs (i + 1) + 5 * c : ℤ) : ℝ) / 6 := by
        rw [show ((xs (i + 1) + 5 * c : ℤ) : ℝ) = 6 * (3 : ℝ) ^ ss i * (ns i : ℝ) + 6 * (c : ℝ) by exact_mod_cast (by linarith [hxn i hi] : xs (i + 1) + 5 * c = 6 * (3 : ℤ) ^ ss i * ns i + 6 * c)]
        nlinarith [show (1 : ℝ) ≤ (ns i : ℝ) by exact_mod_cast hn_pos i hi, show (1 : ℝ) ≤ (c : ℝ) by exact_mod_cast hc, show (0 : ℝ) < (3 : ℝ) ^ ss i by positivity]
      have hl := Real.log_lt_log (by positivity) h3lt; rw [Real.log_pow] at hl
      rw [show (ss i : ℝ) * (Real.log 3 / Real.log 2) = (ss i : ℝ) * Real.log 3 / Real.log 2 by ring]; exact div_lt_div_of_pos_right hl hl2
    have hxy_f : L (xs i) < L (ys i) := div_lt_div_of_pos_right (Real.log_lt_log hxp (div_lt_div_of_pos_right (by exact_mod_cast (by have := pow_lt_pow_left₀ (by norm_num : (8 : ℤ) < 9) (by norm_num) (Nat.ne_of_gt (hr i hi)); rw [hxm i hi, hym i hi]; nlinarith [hm_pos i hi] : xs i + 5 * c < ys i + 5 * c)) (by norm_num))) hl2
    have hxy_b : L (xs (i + 1)) < L (ys i) := div_lt_div_of_pos_right (Real.log_lt_log hxp1 (div_lt_div_of_pos_right (by
      exact_mod_cast (show xs (i + 1) + 5 * c < ys i + 5 * c by
        have h34 := pow_lt_pow_left₀ (by norm_num : (3 : ℤ) < 4) (by norm_num) (Nat.ne_of_gt (hs i hi))
        have hsub : xs (i + 1) - c < ys i - c := by rw [hxn i hi, hyn i hi]; nlinarith [hn_pos i hi]
        linarith)) (by norm_num))) hl2
    have hfwd : L (ys i) ≤ g * L (xs i) := by
      have heq : ((ys i + 5 * c : ℤ) : ℝ) / 6 = ((9 : ℝ) / 8) ^ rs i * (((xs i + 5 * c : ℤ) : ℝ) / 6) := by
        rw [show ((xs i + 5 * c : ℤ) : ℝ) = 6 * (8 : ℝ) ^ rs i * (ms i : ℝ) by exact_mod_cast hxm i hi, show ((ys i + 5 * c : ℤ) : ℝ) = 6 * (9 : ℝ) ^ rs i * (ms i : ℝ) by exact_mod_cast hym i hi, div_pow]; field_simp [show (8 : ℝ) ^ rs i ≠ 0 by positivity]
      have hLy : L (ys i) = L (xs i) + (rs i : ℝ) * (2 * α - 3) := by
        dsimp [L, α]; rw [heq, Real.log_mul (by positivity) hxp.ne', Real.log_pow, Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_pow]; field_simp [hl2.ne']; ring
      dsimp [g]; nlinarith [hLy, h3r, (show 0 < 2 * α - 3 by dsimp [α]; linarith [hα.1])]
    have hbwd : L (ys i) < b * L (xs (i + 1)) := by
      have hlt : ((ys i + 5 * c : ℤ) : ℝ) / 6 < ((4 : ℝ) / 3) ^ ss i * (((xs (i + 1) + 5 * c : ℤ) : ℝ) / 6) := by
        have h1 : ((ys i + 5 * c : ℤ) : ℝ) / 6 = (4 : ℝ) ^ ss i * (ns i : ℝ) + (c : ℝ) := by rw [show ((ys i + 5 * c : ℤ) : ℝ) = 6 * ((4 : ℝ) ^ ss i * (ns i : ℝ) + (c : ℝ)) by exact_mod_cast (by linarith [hyn i hi] : ys i + 5 * c = 6 * ((4 : ℤ) ^ ss i * ns i + c))]; ring
        have h2 : ((xs (i + 1) + 5 * c : ℤ) : ℝ) / 6 = (3 : ℝ) ^ ss i * (ns i : ℝ) + (c : ℝ) := by rw [show ((xs (i + 1) + 5 * c : ℤ) : ℝ) = 6 * ((3 : ℝ) ^ ss i * (ns i : ℝ) + (c : ℝ)) by exact_mod_cast (by linarith [hxn i hi] : xs (i + 1) + 5 * c = 6 * ((3 : ℤ) ^ ss i * ns i + c))]; ring
        rw [h1, h2, div_pow, mul_add, show (4 : ℝ) ^ ss i / (3 : ℝ) ^ ss i * ((3 : ℝ) ^ ss i * (ns i : ℝ)) = (4 : ℝ) ^ ss i * (ns i : ℝ) by field_simp [show (3 : ℝ) ^ ss i ≠ 0 by positivity]]
        nlinarith [(one_lt_div (by positivity)).mpr (pow_lt_pow_left₀ (by norm_num : (3 : ℝ) < 4) (by norm_num) (Nat.ne_of_gt (hs i hi))), (show (0 : ℝ) < (c : ℝ) by exact_mod_cast (by omega : 0 < c))]
      have hLy : L (ys i) < L (xs (i + 1)) + (ss i : ℝ) * (2 - α) := by
        have hl43 : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        have hlog := Real.log_lt_log hyp hlt; rw [Real.log_mul (by positivity) hxp1.ne', Real.log_pow, hl43] at hlog
        dsimp [L, α]; have hdiv := div_lt_div_of_pos_right hlog hl2; rw [add_div, mul_div_assoc, sub_div, mul_div_assoc, div_self hl2.ne'] at hdiv; linarith
      have hαp : 0 < α := by dsimp [α]; linarith [hα.1]
      dsimp [b]; linarith [mul_lt_mul_of_pos_right ((lt_div_iff₀ hαp).mpr hsa) (by dsimp [α]; linarith [hα.2] : 0 < 2 - α), show L (xs (i + 1)) + L (xs (i + 1)) / α * (2 - α) = 2 / α * L (xs (i + 1)) by field_simp [hαp.ne']; ring]
    exact ⟨⟨h3r, hsa⟩, ⟨hxy_b, hxy_f⟩, ⟨hfwd, hbwd⟩⟩
  have hfwd_pow : ∀ i ≤ R, L (xs i) ≤ g ^ i * L (xs 0) := fun i => by
    induction i with
    | zero => intro _; simp
    | succ i ih => intro hi; calc L (xs (i + 1)) ≤ g * L (xs i) := ((hcontr i hi).2.1.1.trans_le (hcontr i hi).2.2.1).le
        _ ≤ g * (g ^ i * L (xs 0)) := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
        _ = g ^ (i + 1) * L (xs 0) := by rw [pow_succ']; ring
  have hbwd_pow : ∀ d ≤ R, L (xs (R - d)) ≤ b ^ d * L (xs 0) := fun d => by
    induction d with
    | zero => intro _; simp [hcyc]
    | succ d ih => intro hd; set i := R - (d + 1); have hi : i < R := by omega
                   calc L (xs i) ≤ b * L (xs (i + 1)) := ((hcontr i hi).2.1.2.trans (hcontr i hi).2.2.2).le
                     _ ≤ b * (b ^ d * L (xs 0)) := by rw [show i + 1 = R - d by omega]; exact mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
                     _ = b ^ (d + 1) * L (xs 0) := by rw [pow_succ']; ring
  have henv : ∀ i ≤ R, L (xs i) ≤ min (g ^ i) (b ^ (R - i)) * L (xs 0) := fun i hi => by
    rw [min_mul_of_nonneg _ _ (hL_pos (xs 0) hx0).le]
    exact le_min (hfwd_pow i hi) (by have := hbwd_pow (R - i) (by omega); rwa [show R - (R - i) = i by omega] at this)
  have hS_sum : (S : ℝ) ≤ (1 + b) * ∑ i ∈ Finset.range R, L (xs i) := by
    have hshift : ∑ i ∈ Finset.range R, L (xs (i + 1)) = ∑ i ∈ Finset.range R, L (xs i) := by
      have h1 := Finset.sum_range_succ' (fun i => L (xs i)) R; have h2 := Finset.sum_range_succ (fun i => L (xs i)) R; rw [hcyc] at h2; linarith
    have hterm : (S : ℝ) ≤ ∑ i ∈ Finset.range R, (L (xs i) + b * L (xs (i + 1))) := by
      dsimp [S]; push_cast; refine Finset.sum_le_sum fun i hi => ?_
      have hc' := (hcontr i (Finset.mem_range.mp hi)).1; have hαp : 0 < α := by dsimp [α]; linarith [hα.1]
      linarith [hc'.1, (lt_div_iff₀ hαp).mpr hc'.2, show 2 / α * L (xs (i + 1)) = 2 * (L (xs (i + 1)) / α) by ring]
    calc (S : ℝ) ≤ ∑ i ∈ Finset.range R, (L (xs i) + b * L (xs (i + 1))) := hterm
      _ = (∑ i ∈ Finset.range R, L (xs i)) + b * (∑ i ∈ Finset.range R, L (xs (i + 1))) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (1 + b) * ∑ i ∈ Finset.range R, L (xs i) := by rw [hshift]; ring
  have hgam_eq : gammaAlt ^ R = Real.exp ((R : ℝ) * (Real.log g * Real.log b / Real.log (4 / 3))) := by dsimp [gammaAlt]; rw [← Real.exp_nat_mul]
  refine ⟨fun i hi => (hcontr i hi).2.2, henv, ?_, mp_mim_numeric_bounds⟩
  have hL0 : 0 < L (xs 0) := hL_pos (xs 0) hx0
  calc (S : ℝ) ≤ (1 + b) * ∑ i ∈ Finset.range R, L (xs i) := hS_sum
    _ ≤ (1 + b) * ∑ i ∈ Finset.range R, min (g ^ i) (b ^ (R - i)) * L (xs 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => henv i (Finset.mem_range.mp hi).le) (by linarith)
    _ = (1 + b) * ((∑ i ∈ Finset.range R, min (g ^ i) (b ^ (R - i))) * L (xs 0)) := by rw [Finset.sum_mul]
    _ ≤ (1 + b) * ((g / (g - 1) + b / (b - 1)) * gammaAlt ^ R * L (xs 0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hgam_eq.symm ▸ mp_split_geom_sum hg_gt1 hb_gt1 hgb_eq) hL0.le) (by linarith)
    _ = cAltPref * gammaAlt ^ R * L (xs 0) := by dsimp [cAltPref]; ring

/-! ## 6. Non-Vacuity & Multi-Foil Witnesses (`W97-C1a`) -/

/-- Exact non-vacuity and multi-foil witnesses for `W97-C1a` (`W97-CAVEAT-3` & `W97-CAVEAT-4`). -/
theorem w97_c1a_nonvacuity_and_foil_witnesses :
    ((2 : ℤ) ^ 5 - (3 : ℤ) ^ 3 = 5 ∧ (9 : ℤ) ^ 1 * 1 - (4 : ℤ) ^ 1 * 1 = 5 ∧
      (8 : ℤ) ^ 1 * 1 - (3 : ℤ) ^ 1 * 1 = 5 ∧ 5 * 1 = 5 * ((4 : ℤ) ^ 1 - (3 : ℤ) ^ 1) ∧ 5 * 1 = 5 * ((9 : ℤ) ^ 1 - (8 : ℤ) ^ 1)) ∧
    ((2 : ℤ) ^ 8 - (3 : ℤ) ^ 5 = 13 ∧ (9 : ℤ) ^ 2 * 1 - (4 : ℤ) ^ 1 * 17 = 13 ∧
      (8 : ℤ) ^ 2 * 1 - (3 : ℤ) ^ 1 * 17 = 13 ∧ 13 * 1 = 13 * ((4 : ℤ) ^ 1 - (3 : ℤ) ^ 1) ∧ 13 * 17 = 13 * ((9 : ℤ) ^ 2 - (8 : ℤ) ^ 2)) ∧
    ((2 : ℤ) ^ 3 - (3 : ℤ) ^ 2 = -1 ∧ (4 : ℤ) * 5 = 3 * 5 + 5) ∧
    ((9 : ℤ) ^ 1 * 3 - (4 : ℤ) ^ 1 * 6 = 3 ∧ Nat.gcd 3 6 ≠ 1) ∧
    ((8 : ℤ) ^ 3 * (266809 + 5) = (9 : ℤ) ^ 3 * (187387 + 5) ∧
      (4 : ℤ) ^ 1 * (200107 - 1) = (3 : ℤ) ^ 1 * (266809 - 1) ∧ 3 * (355745 : ℤ) + 1 = 4 * 266809 ∧ 200107 + 5 = 6 * 8 * 4169) := by decide

end

end CollatzAnalytic.B2MacroPhaseAutomatonAndMiMFloorBase

/- APAF Bioinformatics | B2MacroPhaseAutomatonAndMiMFloorBase.lean | Approved | 2026-12-30 -/
