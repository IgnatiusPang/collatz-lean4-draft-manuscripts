/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import CollatzAnalytic.MultiBlockTandemRunFiniteness
import CollatzAnalytic.SubshiftFreeSubwordVise
import CollatzAnalytic.LorenzBraidKnotRigidity

/-!
# Bidirectional Subword Collision Vise & Superlinear Height Floor (`C04` Phase 4)

Formalises the bidirectional past-and-future local subword collision lock, its concrete
`433M`-modulus exclusion on `wEvader65Short`, the adversarial Hamming-shell entropy pigeonhole,
the unconditional superlinear `S^{1/H_2(log_3 2) - ε}` cycle maximum height lower bound, and
the `ZMod (2^k)[X]` Witt-Frobenius Terras equivalence barrier:

1. **`bidirectional_local_subword_crt_state_lock`:** Any two trajectories executing the same
   past block `w_past` (`M = shortcutOnes w_past`) into `x_mid, y_mid` and the same future
   block `w_fut` (`W = w_fut.length`) out of `x_mid, y_mid` satisfy
   `((2 : ℤ)^W * (3 : ℤ)^M) ∣ (x_mid - y_mid)` and `x_mid % (2^W * 3^M) = y_mid % (2^W * 3^M)`.
2. **`distinct_cycle_states_bidirectional_collision_floor`:** Repeating `(w_past, w_fut)` at
   distinct primitive cycle indices `t₁ ≠ t₂ < S` forces
   `2^W * 3^M < max (iterShortcut t₁ x₀) (iterShortcut t₂ x₀) ≤ x_max`.
3. **`evader65_bidirectional_subword_433m_exclusion`:** Defines `wEvader65Short` from `ks65` and
   kernel-certifies via `decide` that cyclic positions `5` and `59` share length-`29` past
   (`M = 19`) and length-`10` future (`W = 10`), forcing `2^10 * 3^19 = 1190155742208` and
   excluding all rational/cycle denominators `q ≤ 433775791` (`433M`).
4. **`adversarial_weight_shell_entropy_pigeonhole`:** Proves the cyclic window weight identity
   `∑ t ∈ Finset.range S, shortcutOnes (cyclicSubword w t L) = L * shortcutOnes w` and the
   Hamming-shell pigeonhole collision theorem.
5. **`unconditional_superlinear_cycle_max_height_bound`:** Proves `1 / binEntropy (log 2 / log 3) >
   10526 / 10000`, `2^S ≤ 3^m * (x_max + 2)`, and for every primitive non-trivial positive
   Collatz cycle (`x₀ ∉ {1, 2}`):
   `∀ ε > 0, ∃ c_ε > 0, c_ε * S^(1 / binEntropy (log 2 / log 3) - ε) ≤ x_max`.
6. **`witt_frobenius_mod_two_pow_terras_equivalence_barrier`:** Proves `(C 2 - X) ∣ P ↔ P.eval 2 = 0`
   in `(ZMod (2^k))[X]` and kernel-certifies on `wEvader65Short` that `d65 % 2 = 1` while `1915`
   satisfies `2^13 ∣ ((3^41 - 2^65) * 1915 + d65)` and `¬ (2^14 ∣ ...)`.
-/

namespace CollatzAnalytic.BidirectionalSubwordCollisionVise

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.SubshiftFreeSubwordVise
open CollatzAnalytic.UniformSpreadCycleExclusion
open CollatzAnalytic.LorenzBraidKnotRigidity
open CollatzAnalytic.MultiBlockTandemRunFiniteness

/-! ## 1. Bidirectional Past/Future CRT Lock & Cycle Collision Floor -/

/-- Cyclic subword of length `L` starting at index `t` in `w : List Bool`. -/
def cyclicSubword (w : List Bool) (t L : ℕ) : List Bool :=
  (List.range L).map fun j => wordAt w ((t + j) % w.length)

private lemma cyclicSubword_length (w : List Bool) (t L : ℕ) :
    (cyclicSubword w t L).length = L := by
  simp [cyclicSubword]

private lemma wordAt_cyclicSubword (w : List Bool) (t L j : ℕ) (hj : j < L) :
    wordAt (cyclicSubword w t L) j = wordAt w ((t + j) % w.length) := by
  unfold cyclicSubword
  have hgen : ∀ (f : ℕ → Bool) (n k : ℕ), k < n → wordAt ((List.range n).map f) k = f k := by
    intro f n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      rw [List.range_succ, List.map_append, List.map_singleton]
      by_cases hkn : k < n
      · rw [wordAt_append_lt (by simp [hkn])]
        exact ih k hkn
      · have hkeq : k = n := by omega
        subst hkeq
        have hge : ((List.range k).map f).length ≤ k := by simp
        rw [wordAt_append_ge hge]
        simp [wordAt]
  exact hgen (fun i => wordAt w ((t + i) % w.length)) L j hj

private lemma isCoprime_two_three_pow (a b : ℕ) :
    IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ b) :=
  (Nat.Coprime.pow a b (by decide)).isCoprime

private lemma list_block_eq_z' (B : List Bool) (x : ℕ → ℕ)
    (hstep : ∀ k < B.length, IsCollatzStep (wordAt B k) (x k) (x (k + 1))) :
    (2 : ℤ) ^ B.length * (x B.length : ℤ) =
      (3 : ℤ) ^ shortcutOnes B * (x 0 : ℤ) + (shortcutWordDrift B : ℤ) := by
  have h := collatz_block_eq_wordC B.length (wordAt B) x hstep
  rw [onesTotal_eq_shortcutOnes B, wordC_eq_shortcutWordDrift B] at h
  exact_mod_cast h

/-- **Bidirectional Local Subword CRT State Lock:**
Any two trajectories `x, y` executing the same past word `w_past` (`M = shortcutOnes w_past`)
into `x_mid = x |w_past|`, `y_mid = y |w_past|` and the same future word `w_fut` (`W = |w_fut|`)
out of `x_mid, y_mid` obey
`((2 : ℤ) ^ W * (3 : ℤ) ^ M) ∣ ((x_mid : ℤ) - (y_mid : ℤ))` and
`x_mid % (2 ^ W * 3 ^ M) = y_mid % (2 ^ W * 3 ^ M)`. -/
theorem bidirectional_local_subword_crt_state_lock
    (w_past w_fut : List Bool) (x y : ℕ → ℕ)
    (hx : ∀ k < (w_past ++ w_fut).length,
      IsCollatzStep (wordAt (w_past ++ w_fut) k) (x k) (x (k + 1)))
    (hy : ∀ k < (w_past ++ w_fut).length,
      IsCollatzStep (wordAt (w_past ++ w_fut) k) (y k) (y (k + 1))) :
    let x_mid := x w_past.length
    let y_mid := y w_past.length
    let M := shortcutOnes w_past
    let W := w_fut.length
    ((2 : ℤ) ^ W * (3 : ℤ) ^ M) ∣ ((x_mid : ℤ) - (y_mid : ℤ)) ∧
    x_mid % (2 ^ W * 3 ^ M) = y_mid % (2 ^ W * 3 ^ M) := by
  set P := w_past.length
  set W := w_fut.length
  set M := shortcutOnes w_past
  set x_mid := x P
  set y_mid := y P
  have hpast_x : ∀ k < P, IsCollatzStep (wordAt w_past k) (x k) (x (k + 1)) := by
    intro k hk
    have hk' : k < (w_past ++ w_fut).length := by rw [List.length_append]; omega
    have hs := hx k hk'
    rwa [wordAt_append_lt hk] at hs
  have hpast_y : ∀ k < P, IsCollatzStep (wordAt w_past k) (y k) (y (k + 1)) := by
    intro k hk
    have hk' : k < (w_past ++ w_fut).length := by rw [List.length_append]; omega
    have hs := hy k hk'
    rwa [wordAt_append_lt hk] at hs
  have hfut_x : ∀ k < W, IsCollatzStep (wordAt w_fut k) (x (P + k)) (x (P + k + 1)) := by
    intro k hk
    have hk' : P + k < (w_past ++ w_fut).length := by rw [List.length_append]; omega
    have hs := hx (P + k) hk'
    rwa [wordAt_append_ge (Nat.le_add_right P k), Nat.add_sub_cancel_left] at hs
  have hfut_y : ∀ k < W, IsCollatzStep (wordAt w_fut k) (y (P + k)) (y (P + k + 1)) := by
    intro k hk
    have hk' : P + k < (w_past ++ w_fut).length := by rw [List.length_append]; omega
    have hs := hy (P + k) hk'
    rwa [wordAt_append_ge (Nat.le_add_right P k), Nat.add_sub_cancel_left] at hs
  have hpx := list_block_eq_z' w_past x hpast_x
  have hpy := list_block_eq_z' w_past y hpast_y
  have hfx := list_block_eq_z' w_fut (fun k => x (P + k)) (fun k hk => by
    rw [show P + (k + 1) = P + k + 1 by ring]; exact hfut_x k hk)
  have hfy := list_block_eq_z' w_fut (fun k => y (P + k)) (fun k hk => by
    rw [show P + (k + 1) = P + k + 1 by ring]; exact hfut_y k hk)
  simp only [Nat.add_zero] at hfx hfy
  have hdvd3 : (3 : ℤ) ^ M ∣ ((x_mid : ℤ) - (y_mid : ℤ)) := by
    have hmul : (2 : ℤ) ^ P * ((x_mid : ℤ) - (y_mid : ℤ)) =
        (3 : ℤ) ^ M * ((x 0 : ℤ) - (y 0 : ℤ)) := by
      dsimp only [x_mid, y_mid, M, P]
      linarith
    have hd : (3 : ℤ) ^ M ∣ (2 : ℤ) ^ P * ((x_mid : ℤ) - (y_mid : ℤ)) := by
      rw [hmul]; exact dvd_mul_right _ _
    exact (isCoprime_two_three_pow P M).symm.dvd_of_dvd_mul_left hd
  have hdvd2 : (2 : ℤ) ^ W ∣ ((x_mid : ℤ) - (y_mid : ℤ)) := by
    have hmul : (3 : ℤ) ^ shortcutOnes w_fut * ((x_mid : ℤ) - (y_mid : ℤ)) =
        (2 : ℤ) ^ W * ((x (P + W) : ℤ) - (y (P + W) : ℤ)) := by
      dsimp only [x_mid, y_mid, W]
      linarith
    have hd : (2 : ℤ) ^ W ∣ (3 : ℤ) ^ shortcutOnes w_fut * ((x_mid : ℤ) - (y_mid : ℤ)) := by
      rw [hmul]; exact dvd_mul_right _ _
    exact (isCoprime_two_three_pow W (shortcutOnes w_fut)).dvd_of_dvd_mul_left hd
  have hdvd_prod : ((2 : ℤ) ^ W * (3 : ℤ) ^ M) ∣ ((x_mid : ℤ) - (y_mid : ℤ)) :=
    (isCoprime_two_three_pow W M).mul_dvd hdvd2 hdvd3
  have hmod : x_mid % (2 ^ W * 3 ^ M) = y_mid % (2 ^ W * 3 ^ M) := by
    have hz : ((x_mid : ℕ) : ZMod (2 ^ W * 3 ^ M)) = ((y_mid : ℕ) : ZMod (2 ^ W * 3 ^ M)) := by
      rw [← sub_eq_zero]
      have hdvd_nat : ((2 ^ W * 3 ^ M : ℕ) : ℤ) ∣ ((x_mid : ℤ) - (y_mid : ℤ)) := by
        simpa [Nat.cast_mul, Nat.cast_pow] using hdvd_prod
      have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((x_mid : ℤ) - (y_mid : ℤ)) (2 ^ W * 3 ^ M)).mpr hdvd_nat
      simpa [Int.cast_sub, Int.cast_natCast] using h2
    exact (ZMod.natCast_eq_natCast_iff' x_mid y_mid (2 ^ W * 3 ^ M)).mp hz
  exact ⟨hdvd_prod, hmod⟩

private lemma iterShortcut_periodic_add_b {S x₀ : ℕ} (hcyc : iterShortcut S x₀ = x₀) :
    ∀ k : ℕ, iterShortcut (k + S) x₀ = iterShortcut k x₀ := by
  intro k
  induction k with
  | zero => simp [iterShortcut, hcyc]
  | succ k ih =>
    rw [show k + 1 + S = k + S + 1 by omega, iterShortcut_succ_right, ih,
      ← iterShortcut_succ_right]

private lemma iterShortcut_periodic_mod_b {S x₀ : ℕ} (hcyc : iterShortcut S x₀ = x₀) :
    ∀ k : ℕ, iterShortcut k x₀ = iterShortcut (k % S) x₀ := by
  intro k
  have hper := iterShortcut_periodic_add_b hcyc
  have hmul : ∀ q r : ℕ, iterShortcut (r + q * S) x₀ = iterShortcut r x₀ := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  have hdm : k % S + k / S * S = k := by
    rw [mul_comm]; exact Nat.mod_add_div k S
  calc iterShortcut k x₀
      = iterShortcut (k % S + k / S * S) x₀ := by rw [hdm]
    _ = iterShortcut (k % S) x₀ := hmul (k / S) (k % S)

private lemma iterShortcut_pos_b {x₀ : ℕ} (hx : 1 ≤ x₀) : ∀ t, 1 ≤ iterShortcut t x₀
  | 0 => hx
  | t + 1 => iterShortcut_pos_b (by unfold shortcutStep; split <;> omega) t

private lemma isCollatzStep_shortcutStep_b (n : ℕ) :
    IsCollatzStep (n % 2 == 1) n (shortcutStep n) := by
  unfold IsCollatzStep shortcutStep
  by_cases he : n % 2 = 0
  · have hfalse : (n % 2 == 1) = false := by simp [he]
    rw [hfalse]
    simp only [Bool.false_eq_true, ↓reduceIte, he]
    exact ⟨⟨n / 2, by omega⟩, by omega⟩
  · have htrue : (n % 2 == 1) = true := by simp; omega
    rw [htrue]
    simp only [↓reduceIte, he]
    exact ⟨⟨n / 2, by omega⟩, by omega⟩

private lemma wordAt_parityVec_b (t x : ℕ) :
    ∀ k < t, wordAt (parityVec t x) k = (iterShortcut k x % 2 == 1) := by
  induction t generalizing x with
  | zero => intro k hk; omega
  | succ t ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      simpa [parityVec, wordAt, iterShortcut] using ih (shortcutStep x) k (by omega)

private lemma primitive_cycle_orbit_injOn_b {S x₀ : ℕ} (hS : 1 ≤ S)
    (hcyc : iterShortcut S x₀ = x₀)
    (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) :
    Set.InjOn (fun t => iterShortcut t x₀) (Finset.range S : Set ℕ) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have ht1 : t₁ < S := Finset.mem_range.mp ht₁
  have ht2 : t₂ < S := Finset.mem_range.mp ht₂
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exfalso
    have hpush := congrArg (iterShortcut (S - t₁)) heq
    have hl : iterShortcut (S - t₁) (iterShortcut t₁ x₀) = x₀ := by
      rw [← iterShortcut_add, show t₁ + (S - t₁) = S by omega, hcyc]
    have hr : iterShortcut (S - t₁) (iterShortcut t₂ x₀) = iterShortcut (t₂ - t₁) x₀ := by
      rw [← iterShortcut_add, show t₂ + (S - t₁) = (t₂ - t₁) + S by omega,
        iterShortcut_periodic_add_b hcyc]
    rw [hl, hr] at hpush
    exact hprim (t₂ - t₁) (by omega) (by omega) hpush.symm
  · rfl
  · exfalso
    have hpush := congrArg (iterShortcut (S - t₂)) heq
    have hl : iterShortcut (S - t₂) (iterShortcut t₁ x₀) = iterShortcut (t₁ - t₂) x₀ := by
      rw [← iterShortcut_add, show t₁ + (S - t₂) = (t₁ - t₂) + S by omega,
        iterShortcut_periodic_add_b hcyc]
    have hr : iterShortcut (S - t₂) (iterShortcut t₂ x₀) = x₀ := by
      rw [← iterShortcut_add, show t₂ + (S - t₂) = S by omega, hcyc]
    rw [hl, hr] at hpush
    exact hprim (t₁ - t₂) (by omega) (by omega) hpush

/-- **Distinct Cycle States Bidirectional Collision Floor:**
Repeating `(w_past, w_fut)` (`|w_past| = P`, `|w_fut| = W`) at distinct primitive cycle indices
`t₁ ≠ t₂ < S` forces `2 ^ W * 3 ^ shortcutOnes w_past < max (iterShortcut t₁ x₀) (iterShortcut t₂ x₀) ≤ x_max`. -/
theorem distinct_cycle_states_bidirectional_collision_floor
    (S x₀ P W t₁ t₂ x_max : ℕ) (hS : 1 ≤ S) (hx : 1 ≤ x₀)
    (hcyc : iterShortcut S x₀ = x₀)
    (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀)
    (ht1 : t₁ < S) (ht2 : t₂ < S) (hne : t₁ ≠ t₂)
    (hx_max : ∀ t < S, iterShortcut t x₀ ≤ x_max)
    (w_past w_fut : List Bool) (hP : w_past.length = P) (hW : w_fut.length = W)
    (hpast1 : cyclicSubword (parityVec S x₀) (t₁ + P * S - P) P = w_past)
    (hpast2 : cyclicSubword (parityVec S x₀) (t₂ + P * S - P) P = w_past)
    (hfut1 : cyclicSubword (parityVec S x₀) t₁ W = w_fut)
    (hfut2 : cyclicSubword (parityVec S x₀) t₂ W = w_fut) :
    2 ^ W * 3 ^ shortcutOnes w_past < max (iterShortcut t₁ x₀) (iterShortcut t₂ x₀) ∧
    max (iterShortcut t₁ x₀) (iterShortcut t₂ x₀) ≤ x_max := by
  have hPS : P ≤ P * S := Nat.le_mul_of_pos_right P hS
  have hlen_pv : (parityVec S x₀).length = S := parityVec_length S x₀
  have hstep_gen : ∀ t < S, ∀ k < (w_past ++ w_fut).length,
      cyclicSubword (parityVec S x₀) (t + P * S - P) P = w_past →
      cyclicSubword (parityVec S x₀) t W = w_fut →
      IsCollatzStep (wordAt (w_past ++ w_fut) k)
        (iterShortcut (t + P * S - P + k) x₀) (iterShortcut (t + P * S - P + k + 1) x₀) := by
    intro t ht k hk hpast hfut
    rw [List.length_append, hP, hW] at hk
    have hwat : wordAt (w_past ++ w_fut) k =
        ((iterShortcut (t + P * S - P + k) x₀) % 2 == 1) := by
      by_cases hkP : k < P
      · have hk_past : k < w_past.length := by rwa [hP]
        rw [wordAt_append_lt hk_past, ← hpast, wordAt_cyclicSubword (parityVec S x₀) _ P k hkP,
          hlen_pv, wordAt_parityVec_b S x₀ _ (Nat.mod_lt _ hS),
          ← iterShortcut_periodic_mod_b hcyc]
      · have hk_ge : w_past.length ≤ k := by rw [hP]; omega
        have hkW : k - P < W := by omega
        rw [wordAt_append_ge hk_ge, hP, ← hfut, wordAt_cyclicSubword (parityVec S x₀) t W (k - P) hkW,
          hlen_pv, wordAt_parityVec_b S x₀ _ (Nat.mod_lt _ hS)]
        have hmod_eq : (t + (k - P)) % S = (t + P * S - P + k) % S := by
          have h1 : t + P * S - P + k = (t + (k - P)) + P * S := by omega
          rw [h1, Nat.add_mul_mod_self_right]
        rw [hmod_eq, ← iterShortcut_periodic_mod_b hcyc]
    rw [hwat, iterShortcut_succ_right]
    exact isCollatzStep_shortcutStep_b (iterShortcut (t + P * S - P + k) x₀)
  have hx_steps := hstep_gen t₁ ht1
  have hy_steps := hstep_gen t₂ ht2
  have hlock := bidirectional_local_subword_crt_state_lock w_past w_fut
    (fun k => iterShortcut (t₁ + P * S - P + k) x₀)
    (fun k => iterShortcut (t₂ + P * S - P + k) x₀)
    (fun k hk => by
      rw [show t₁ + P * S - P + (k + 1) = t₁ + P * S - P + k + 1 by ring]
      exact hx_steps k hk hpast1 hfut1)
    (fun k hk => by
      rw [show t₂ + P * S - P + (k + 1) = t₂ + P * S - P + k + 1 by ring]
      exact hy_steps k hk hpast2 hfut2)
  dsimp only at hlock
  have hmid1 : iterShortcut (t₁ + P * S - P + w_past.length) x₀ = iterShortcut t₁ x₀ := by
    rw [hP, show t₁ + P * S - P + P = t₁ + P * S by omega,
      iterShortcut_periodic_mod_b hcyc, Nat.add_mul_mod_self_right,
      ← iterShortcut_periodic_mod_b hcyc]
  have hmid2 : iterShortcut (t₂ + P * S - P + w_past.length) x₀ = iterShortcut t₂ x₀ := by
    rw [hP, show t₂ + P * S - P + P = t₂ + P * S by omega,
      iterShortcut_periodic_mod_b hcyc, Nat.add_mul_mod_self_right,
      ← iterShortcut_periodic_mod_b hcyc]
  rw [hmid1, hmid2, hW] at hlock
  have hne_val : iterShortcut t₁ x₀ ≠ iterShortcut t₂ x₀ := by
    intro heq
    exact hne (primitive_cycle_orbit_injOn_b hS hcyc hprim
      (Finset.mem_range.mpr ht1) (Finset.mem_range.mpr ht2) heq)
  have hne_z : (iterShortcut t₁ x₀ : ℤ) - (iterShortcut t₂ x₀ : ℤ) ≠ 0 := by
    intro h0; apply hne_val; omega
  have hdvd_nat : 2 ^ W * 3 ^ shortcutOnes w_past ∣
      ((iterShortcut t₁ x₀ : ℤ) - (iterShortcut t₂ x₀ : ℤ)).natAbs := by
    have hcast : ((2 ^ W * 3 ^ shortcutOnes w_past : ℕ) : ℤ) ∣
        ((iterShortcut t₁ x₀ : ℤ) - (iterShortcut t₂ x₀ : ℤ)) := by
      push_cast; exact hlock.1
    exact Int.natCast_dvd.mp hcast
  have hle_abs : 2 ^ W * 3 ^ shortcutOnes w_past ≤
      ((iterShortcut t₁ x₀ : ℤ) - (iterShortcut t₂ x₀ : ℤ)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hne_z) hdvd_nat
  have hpos1 : 1 ≤ iterShortcut t₁ x₀ := iterShortcut_pos_b hx t₁
  have hpos2 : 1 ≤ iterShortcut t₂ x₀ := iterShortcut_pos_b hx t₂
  have habs_lt : ((iterShortcut t₁ x₀ : ℤ) - (iterShortcut t₂ x₀ : ℤ)).natAbs <
      max (iterShortcut t₁ x₀) (iterShortcut t₂ x₀) := by
    zify
    rcases le_or_gt (iterShortcut t₁ x₀) (iterShortcut t₂ x₀) with hle | hgt
    · have hle_z : (iterShortcut t₁ x₀ : ℤ) ≤ (iterShortcut t₂ x₀ : ℤ) := by exact_mod_cast hle
      rw [max_eq_right hle_z, abs_of_nonpos (by omega)]
      omega
    · have hgt_z : (iterShortcut t₂ x₀ : ℤ) < (iterShortcut t₁ x₀ : ℤ) := by exact_mod_cast hgt
      rw [max_eq_left hgt_z.le, abs_of_nonneg (by omega)]
      omega
  exact ⟨lt_of_le_of_lt hle_abs habs_lt, max_le (hx_max t₁ ht1) (hx_max t₂ ht2)⟩

/-! ## 2. `wEvader65Short` Bidirectional `433M`-Modulus Exclusion -/

/-- Odd-interval sequence of length `41` summing to `65`. -/
def ks65 : List ℕ :=
  [1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2,
   1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2]

/-- `65`-bit dual-generator evader word constructed from `ks65` via `k ↦ 1 0^{k-1}`. -/
def wEvader65Short : List Bool :=
  ks65.flatMap (fun k => true :: List.replicate (k - 1) false)

private lemma wEvader65Short_certs :
    wEvader65Short.length = 65 ∧
    shortcutOnes wEvader65Short = 41 ∧
    cyclicSubword wEvader65Short ((5 + 65 - 29) % 65) 29 =
      cyclicSubword wEvader65Short ((59 + 65 - 29) % 65) 29 ∧
    shortcutOnes (cyclicSubword wEvader65Short ((5 + 65 - 29) % 65) 29) = 19 ∧
    cyclicSubword wEvader65Short 5 10 = cyclicSubword wEvader65Short 59 10 ∧
    2 ^ 10 * 3 ^ 19 = 1190155742208 ∧
    433730226 * 2744 < 2 ^ 10 * 3 ^ 19 := by
  decide

private lemma wEvader65Short_rotC_certs :
    (List.range 65).all (fun r =>
      decide ((fastOnesDrift (rotateWordLeft r wEvader65Short)).2 < 2744 * (2 ^ 65 - 3 ^ 41))) = true ∧
    (List.range 65).all (fun r =>
      decide (433775791 * (fastOnesDrift (rotateWordLeft r wEvader65Short)).2 <
        (2 ^ 10 * 3 ^ 19) * (2 ^ 65 - 3 ^ 41))) = true := by
  set_option maxRecDepth 8192 in
  set_option exponentiation.threshold 256 in
  decide

private lemma cyclicSubword_mod (w : List Bool) (t L : ℕ) :
    cyclicSubword w (t % w.length) L = cyclicSubword w t L := by
  unfold cyclicSubword
  congr 1
  funext j
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- **`wEvader65Short` Bidirectional Subword `433M`-Exclusion Certificate:**
1. `wEvader65Short` has length `65` and weight `41`.
2. Cyclic positions `5` and `59` share the exact length-`29` past (`M = 19`) and length-`10`
   future (`W = 10`), giving modulus `2^10 * 3^19 = 1190155742208`.
3. Every cyclic rotation `r < 65` satisfies `rotC wEvader65Short r < 2744 * cycleDen wEvader65Short`
   and `433775791 * rotC wEvader65Short r < (2^10 * 3^19) * cycleDen wEvader65Short`
   (alongside `433730226 * 2744 < 2^10 * 3^19`), excluding all denominators `q ≤ 433775791`.
4. Any primitive `65`-periodic positive shortcut cycle realising `wEvader65Short` satisfies
   `1190155742208 < max (iterShortcut 5 x₀) (iterShortcut 59 x₀)`. -/
theorem evader65_bidirectional_subword_433m_exclusion :
    wEvader65Short.length = 65 ∧
    shortcutOnes wEvader65Short = 41 ∧
    cyclicSubword wEvader65Short ((5 + 65 - 29) % 65) 29 =
      cyclicSubword wEvader65Short ((59 + 65 - 29) % 65) 29 ∧
    shortcutOnes (cyclicSubword wEvader65Short ((5 + 65 - 29) % 65) 29) = 19 ∧
    cyclicSubword wEvader65Short 5 10 = cyclicSubword wEvader65Short 59 10 ∧
    2 ^ 10 * 3 ^ 19 = 1190155742208 ∧
    433730226 * 2744 < 2 ^ 10 * 3 ^ 19 ∧
    (∀ r < 65, rotC wEvader65Short r < 2744 * cycleDen wEvader65Short) ∧
    (∀ r < 65, 433775791 * rotC wEvader65Short r <
      (2 ^ 10 * 3 ^ 19) * cycleDen wEvader65Short) ∧
    (∀ x₀ : ℕ, 1 ≤ x₀ → iterShortcut 65 x₀ = x₀ →
      (∀ p, 1 ≤ p → p < 65 → iterShortcut p x₀ ≠ x₀) →
      parityVec 65 x₀ = wEvader65Short →
      2 ^ 10 * 3 ^ 19 < max (iterShortcut 5 x₀) (iterShortcut 59 x₀)) := by
  have hc := wEvader65Short_certs
  have hr := wEvader65Short_rotC_certs
  have hden : cycleDen wEvader65Short = 2 ^ 65 - 3 ^ 41 := by
    unfold cycleDen; rw [hc.1, hc.2.1]
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2, ?_, ?_, ?_⟩
  · intro r hr_lt
    have hall := hr.1
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
    have h := hall r hr_lt
    rw [congrArg Prod.snd (fastOnesDrift_eq (rotateWordLeft r wEvader65Short))] at h
    change rotC wEvader65Short r < 2744 * (2 ^ 65 - 3 ^ 41) at h
    rwa [hden]
  · intro r hr_lt
    have hall := hr.2
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
    have h := hall r hr_lt
    rw [congrArg Prod.snd (fastOnesDrift_eq (rotateWordLeft r wEvader65Short))] at h
    change 433775791 * rotC wEvader65Short r < (2 ^ 10 * 3 ^ 19) * (2 ^ 65 - 3 ^ 41) at h
    rwa [hden]
  · intro x₀ hx hcyc hprim hpv
    set w_past := cyclicSubword wEvader65Short ((5 + 65 - 29) % 65) 29
    set w_fut := cyclicSubword wEvader65Short 5 10
    have hP : w_past.length = 29 := cyclicSubword_length _ _ _
    have hW : w_fut.length = 10 := cyclicSubword_length _ _ _
    have hmod_cyc : ∀ t, cyclicSubword wEvader65Short (t % 65) 29 =
        cyclicSubword wEvader65Short t 29 := by
      intro t
      rw [← hc.1]
      exact cyclicSubword_mod wEvader65Short t 29
    have hpast1 : cyclicSubword (parityVec 65 x₀) (5 + 29 * 65 - 29) 29 = w_past := by
      rw [hpv]
      have hmod1 : (5 + 29 * 65 - 29) % 65 = (5 + 65 - 29) % 65 := by decide
      rw [← hmod_cyc, hmod1]
    have hpast2 : cyclicSubword (parityVec 65 x₀) (59 + 29 * 65 - 29) 29 = w_past := by
      rw [hpv]
      have hmod2 : (59 + 29 * 65 - 29) % 65 = (59 + 65 - 29) % 65 := by decide
      rw [← hmod_cyc, hmod2, ← hc.2.2.1]
    have hfut1 : cyclicSubword (parityVec 65 x₀) 5 10 = w_fut := by rw [hpv]
    have hfut2 : cyclicSubword (parityVec 65 x₀) 59 10 = w_fut := by
      rw [hpv]; exact hc.2.2.2.2.1.symm
    have hcol := distinct_cycle_states_bidirectional_collision_floor 65 x₀ 29 10 5 59
      ((Finset.range 65).sup (fun t => iterShortcut t x₀)) (by decide) hx hcyc hprim
      (by decide) (by decide) (by decide)
      (fun t ht => Finset.le_sup (f := fun t => iterShortcut t x₀) (Finset.mem_range.mpr ht))
      w_past w_fut hP hW hpast1 hpast2 hfut1 hfut2
    rw [hc.2.2.2.1] at hcol
    exact hcol.1

/-! ## 3. Adversarial Hamming-Shell Entropy Pigeonhole -/

private lemma shortcutOnes_map_range (f : ℕ → Bool) (L : ℕ) :
    shortcutOnes ((List.range L).map f) = ∑ j ∈ Finset.range L, if f j then 1 else 0 := by
  induction L with
  | zero => simp [shortcutOnes]
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, shortcutOnes_append,
      Finset.sum_range_succ, ih]
    simp [shortcutOnes]

private lemma shortcutOnes_eq_sum_wordAt (w : List Bool) :
    shortcutOnes w = ∑ t ∈ Finset.range w.length, if wordAt w t then 1 else 0 := by
  induction w with
  | nil => simp [shortcutOnes]
  | cons b bs ih =>
    rw [shortcutOnes, List.length_cons, Finset.sum_range_succ']
    simp only [wordAt, Nat.add_comm]
    rw [ih, add_comm]
    congr 1

private lemma word_list_card_eq_choose (L M : ℕ) :
    ∃ s : Finset (List Bool),
      (∀ u : List Bool, u.length = L → shortcutOnes u = M → u ∈ s) ∧
      s.card = Nat.choose L M := by
  let toFinset : List Bool → Finset (Fin L) :=
    fun u => Finset.univ.filter (fun i : Fin L => u.getD i.1 false = true)
  let fromFinset : Finset (Fin L) → List Bool :=
    fun A => (List.finRange L).map (fun i => decide (i ∈ A))
  refine ⟨(Finset.univ.powersetCard M).image fromFinset, ?_, ?_⟩
  · intro u hu hM
    refine Finset.mem_image.mpr ⟨toFinset u, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hcard_eq : (toFinset u).card = shortcutOnes u := by
        have h1 : (toFinset u).card = ∑ i : Fin L, if u.getD i.1 false = true then 1 else 0 := by
          rw [Finset.card_filter]
        have h2 : (∑ i : Fin L, if u.getD i.1 false = true then 1 else 0) =
            ∑ k ∈ Finset.range L, if u.getD k false = true then 1 else 0 :=
          Fin.sum_univ_eq_sum_range (fun k => if u.getD k false = true then 1 else 0) L
        rw [h1, h2, shortcutOnes_eq_sum_wordAt u, hu]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hget : u.getD k false = wordAt u k := by
          clear h1 h2 hM
          have hgen : ∀ (v : List Bool) (j : ℕ), j < v.length → v.getD j false = wordAt v j := by
            intro v
            induction v with
            | nil => intro j hj; simp at hj
            | cons b bs ih =>
              intro j hj
              cases j with
              | zero => rfl
              | succ j =>
                rw [List.length_cons] at hj
                exact ih j (by omega)
          exact hgen u k (by rw [hu]; exact Finset.mem_range.mp hk)
        rw [hget]
      rw [hcard_eq, hM]
    · apply List.ext_getElem
      · simp [fromFinset, hu]
      · intro i hi1 hi2
        simp only [fromFinset, List.getElem_map, List.getElem_finRange]
        have hiL : i < L := by simpa [fromFinset] using hi1
        have hmem : (⟨i, hiL⟩ : Fin L) ∈ toFinset u ↔ u[i] = true := by
          simp only [toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          have hget : u.getD i false = u[i] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
          rw [hget]
        cases hu_i : u[i]
        · simp [hmem, hu_i]
        · simp [hmem, hu_i]
  · have hinj : Set.InjOn fromFinset
        ((Finset.univ : Finset (Fin L)).powersetCard M : Set (Finset (Fin L))) := by
      intro A _ B _ hab
      ext i
      have hget := congrArg (fun l : List Bool => l[i.1]?) hab
      have hlen : (List.finRange L).length = L := List.length_finRange
      simp only [fromFinset, List.getElem?_map] at hget
      rw [List.getElem?_eq_getElem (by omega : i.1 < (List.finRange L).length),
        List.getElem_finRange] at hget
      simpa using hget
    rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, Finset.card_fin]

private lemma cyclic_shift_sum_eq (S j : ℕ) (hS : 1 ≤ S) (f : ℕ → ℕ) :
    (∑ t ∈ Finset.range S, f ((t + j) % S)) = ∑ t ∈ Finset.range S, f t := by
  refine Finset.sum_bij (fun t _ => (t + j) % S)
    (fun t _ => Finset.mem_range.mpr (Nat.mod_lt _ hS))
    (fun t₁ ht1 t₂ ht2 heq => ?_)
    (fun u hu => ?_)
    (fun t _ => rfl)
  · have ht1' := Finset.mem_range.mp ht1
    have ht2' := Finset.mem_range.mp ht2
    have hz : (((t₁ : ℤ) + (j : ℤ)) - ((t₂ : ℤ) + (j : ℤ))) % (S : ℤ) = 0 := by
      have hmod : (((t₁ + j : ℕ) : ℤ) % (S : ℤ)) = (((t₂ + j : ℕ) : ℤ) % (S : ℤ)) := by
        exact_mod_cast heq
      have hsub := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
      push_cast at hsub
      exact hsub
    have hdiff : ((t₁ : ℤ) - (t₂ : ℤ)) % (S : ℤ) = 0 := by
      simpa [show (t₁ : ℤ) + j - ((t₂ : ℤ) + j) = (t₁ : ℤ) - t₂ by ring] using hz
    have hdvd : (S : ℤ) ∣ ((t₁ : ℤ) - (t₂ : ℤ)) := Int.dvd_of_emod_eq_zero hdiff
    rcases hdvd with ⟨q, hq⟩
    rcases lt_trichotomy q 0 with hqn | rfl | hqp
    · have : (S : ℤ) * q ≤ -(S : ℤ) := by nlinarith
      omega
    · omega
    · have : (S : ℤ) ≤ (S : ℤ) * q := by nlinarith
      omega
  · have hu' := Finset.mem_range.mp hu
    refine ⟨(u + (S - j % S)) % S, Finset.mem_range.mpr (Nat.mod_lt _ hS), ?_⟩
    have hj_lt : j % S ≤ S := (Nat.mod_lt j hS).le
    calc ((u + (S - j % S)) % S + j) % S
        = ((u + (S - j % S)) + j) % S := Nat.mod_add_mod _ _ _
      _ = ((u + (S - j % S)) + j % S) % S := (Nat.add_mod_mod _ _ _).symm
      _ = (u + S) % S := by rw [Nat.add_assoc, Nat.sub_add_cancel hj_lt]
      _ = u % S := Nat.add_mod_right u S
      _ = u := Nat.mod_eq_of_lt hu'

/-- **Adversarial Hamming-Shell Entropy Pigeonhole:**
1. Exact cyclic window weight identity:
   `∑ t ∈ Finset.range w.length, shortcutOnes (cyclicSubword w t L) = L * shortcutOnes w`.
2. If `M₀ ≤ L` and `L * shortcutOnes w > (M₀ - 1) * w.length + L * ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M`,
   then two distinct cyclic positions `t₁ ≠ t₂ < w.length` share the same length-`L` subword
   in some Hamming shell `M₀ ≤ shortcutOnes (cyclicSubword w t₁ L)`. -/
theorem adversarial_weight_shell_entropy_pigeonhole :
    (∀ (w : List Bool) (L : ℕ), 1 ≤ w.length →
      ∑ t ∈ Finset.range w.length, shortcutOnes (cyclicSubword w t L) = L * shortcutOnes w) ∧
    (∀ (w : List Bool) (L M₀ : ℕ), 1 ≤ w.length → M₀ ≤ L →
      (M₀ - 1) * w.length + L * ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M < L * shortcutOnes w →
      ∃ t₁ t₂, t₁ < w.length ∧ t₂ < w.length ∧ t₁ ≠ t₂ ∧
        cyclicSubword w t₁ L = cyclicSubword w t₂ L ∧
        M₀ ≤ shortcutOnes (cyclicSubword w t₁ L)) := by
  have hsum_id : ∀ (w : List Bool) (L : ℕ), 1 ≤ w.length →
      ∑ t ∈ Finset.range w.length, shortcutOnes (cyclicSubword w t L) = L * shortcutOnes w := by
    intro w L hw
    have h1 : ∀ t, shortcutOnes (cyclicSubword w t L) =
        ∑ j ∈ Finset.range L, if wordAt w ((t + j) % w.length) then 1 else 0 :=
      fun t => shortcutOnes_map_range (fun j => wordAt w ((t + j) % w.length)) L
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range L,
        (∑ t ∈ Finset.range w.length, if wordAt w ((t + j) % w.length) then 1 else 0) =
          shortcutOnes w := by
      intro j _
      rw [shortcutOnes_eq_sum_wordAt]
      exact cyclic_shift_sum_eq w.length j hw (fun t => if wordAt w t then 1 else 0)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul]
  refine ⟨hsum_id, ?_⟩
  intro w L M₀ hw hM0 hstrict
  by_contra hnocoll
  push_neg at hnocoll
  set S := w.length
  set A_lo := (Finset.range S).filter (fun t => shortcutOnes (cyclicSubword w t L) < M₀)
  set A_hi := (Finset.range S).filter (fun t => M₀ ≤ shortcutOnes (cyclicSubword w t L))
  have hinj : Set.InjOn (fun t => cyclicSubword w t L) (A_hi : Set ℕ) := by
    intro t₁ ht1 t₂ ht2 heq
    by_contra hne
    have h1 := Finset.mem_filter.mp ht1
    have h2 := Finset.mem_filter.mp ht2
    exact Nat.not_lt_of_ge h1.2
      (hnocoll t₁ t₂ (Finset.mem_range.mp h1.1) (Finset.mem_range.mp h2.1) hne heq)
  choose sM hsM_mem hsM_card using word_list_card_eq_choose L
  have himg_sub : A_hi.image (fun t => cyclicSubword w t L) ⊆
      (Finset.Icc M₀ L).biUnion sM := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
    have htf := Finset.mem_filter.mp ht
    refine Finset.mem_biUnion.mpr ⟨shortcutOnes (cyclicSubword w t L), ?_, ?_⟩
    · refine Finset.mem_Icc.mpr ⟨htf.2, ?_⟩
      simpa [cyclicSubword_length] using shortcutOnes_le_length (cyclicSubword w t L)
    · exact hsM_mem (shortcutOnes (cyclicSubword w t L)) (cyclicSubword w t L)
        (cyclicSubword_length w t L) rfl
  have hcard_hi : A_hi.card ≤ ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M := by
    calc A_hi.card = (A_hi.image (fun t => cyclicSubword w t L)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.Icc M₀ L).biUnion sM).card := Finset.card_le_card himg_sub
      _ ≤ ∑ M ∈ Finset.Icc M₀ L, (sM M).card := Finset.card_biUnion_le
      _ = ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M := Finset.sum_congr rfl fun M _ => hsM_card M
  have hsum_split : L * shortcutOnes w =
      (∑ t ∈ A_lo, shortcutOnes (cyclicSubword w t L)) +
      (∑ t ∈ A_hi, shortcutOnes (cyclicSubword w t L)) := by
    rw [← hsum_id w L hw]
    have heq := Finset.sum_filter_add_sum_filter_not (Finset.range S)
      (fun t => shortcutOnes (cyclicSubword w t L) < M₀)
      (fun t => shortcutOnes (cyclicSubword w t L))
    have hA_hi : A_hi = (Finset.range S).filter (fun t => ¬ shortcutOnes (cyclicSubword w t L) < M₀) := by
      ext t; simp [A_hi]
    rw [← hA_hi] at heq
    exact heq.symm
  have hlo_le : ∑ t ∈ A_lo, shortcutOnes (cyclicSubword w t L) ≤ (M₀ - 1) * S := by
    have h1 : ∑ t ∈ A_lo, shortcutOnes (cyclicSubword w t L) ≤ ∑ _t ∈ A_lo, (M₀ - 1) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have hlt := (Finset.mem_filter.mp ht).2
      omega
    have h2 : A_lo.card ≤ S := by
      calc A_lo.card ≤ (Finset.range S).card := Finset.card_filter_le _ _
        _ = S := Finset.card_range S
    rw [Finset.sum_const, smul_eq_mul, mul_comm A_lo.card (M₀ - 1)] at h1
    exact le_trans h1 (Nat.mul_le_mul_left (M₀ - 1) h2)
  have hhi_le : ∑ t ∈ A_hi, shortcutOnes (cyclicSubword w t L) ≤
      L * ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M := by
    have h1 : ∑ t ∈ A_hi, shortcutOnes (cyclicSubword w t L) ≤ ∑ _t ∈ A_hi, L := by
      refine Finset.sum_le_sum fun t _ => ?_
      simpa [cyclicSubword_length] using shortcutOnes_le_length (cyclicSubword w t L)
    rw [Finset.sum_const, smul_eq_mul, mul_comm A_hi.card L] at h1
    exact le_trans h1 (Nat.mul_le_mul_left L hcard_hi)
  omega

/-! ## 4. Binary Entropy Bound & Unconditional Superlinear Cycle Height Floor -/

/-- Binary Shannon entropy `H_2(p) = (-p log p - (1 - p) log (1 - p)) / log 2`. -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  (-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2

private lemma binEntropy_strictAntiOn :
    StrictAntiOn binEntropy (Set.Ico (1 / 2 : ℝ) 1) := by
  have hconv : Convex ℝ (Set.Ico (1 / 2 : ℝ) 1) := convex_Ico _ _
  have hcont : ContinuousOn binEntropy (Set.Ico (1 / 2 : ℝ) 1) := by
    unfold binEntropy
    refine ContinuousOn.div_const ?_ _
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.mul continuousOn_id.neg ?_
      exact Real.continuousOn_log.mono (fun x hx => ne_of_gt (by linarith [hx.1]))
    · refine ContinuousOn.mul (continuousOn_const.sub continuousOn_id) ?_
      refine ContinuousOn.comp Real.continuousOn_log (continuousOn_const.sub continuousOn_id)
        (fun x hx => ne_of_gt (by linarith [hx.2]))
  refine strictAntiOn_of_deriv_neg hconv hcont ?_
  intro p hp
  rw [interior_Ico] at hp
  have hp0 : 0 < p := by linarith [hp.1]
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd1 : HasDerivAt (fun x : ℝ => -x * Real.log x) (-Real.log p - 1) p := by
    convert (hasDerivAt_id' p).neg.mul (Real.hasDerivAt_log hp0.ne') using 1
    simp only [Pi.neg_apply]; field_simp [hp0.ne']; ring
  have hd2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) (-Real.log (1 - p) - 1) p := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
      convert (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id' p) using 1
      norm_num
    have hlog := HasDerivAt.comp p (Real.hasDerivAt_log hp1.ne') hsub
    convert hsub.mul hlog using 1
    · funext x; rfl
    · dsimp only [Function.comp_def]; field_simp [hp1.ne']; ring
  have hbin : HasDerivAt binEntropy ((Real.log (1 - p) - Real.log p) / Real.log 2) p := by
    convert (hd1.sub hd2).div_const (Real.log 2) using 1
    · funext x; unfold binEntropy; rfl
    · ring
  rw [hbin.deriv]
  refine div_neg_of_neg_of_pos ?_ hlog2_pos
  exact sub_neg.mpr (Real.log_lt_log hp1 (by linarith [hp.1]))

private lemma binEntropy_p0_bounds :
    0 < binEntropy (Real.log 2 / Real.log 3) ∧
    (10526 / 10000 : ℝ) < 1 / binEntropy (Real.log 2 / Real.log 3) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set p₀ : ℝ := Real.log 2 / Real.log 3
  have hp0_gt_q : (306 / 485 : ℝ) < p₀ := by
    dsimp only [p₀]
    rw [div_lt_div_iff₀ (by norm_num) hlog3_pos]
    have hnat : ((3 ^ 17) ^ 6) ^ 3 < ((2 ^ 11) ^ 11) ^ 4 * 2 := by
      set_option exponentiation.threshold 512 in decide
    have hR : (((3 : ℝ) ^ 17) ^ 6) ^ 3 < (((2 : ℝ) ^ 11) ^ 11) ^ 4 * 2 := by
      have h := (Nat.cast_lt (α := ℝ)).mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    have hl := Real.log_lt_log (by positivity) hR
    rw [Real.log_mul (by positivity) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    linarith only [hl]
  have hp0_lt_1 : p₀ < 1 := by
    dsimp only [p₀]
    rw [div_lt_one hlog3_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hp0_pos : 0 < p₀ := div_pos hlog2_pos hlog3_pos
  have h1p0_pos : 0 < 1 - p₀ := by linarith
  have hH_pos : 0 < binEntropy p₀ := by
    unfold binEntropy
    refine div_pos ?_ hlog2_pos
    have h1 : 0 < -p₀ * Real.log p₀ := by
      have hl : Real.log p₀ < 0 := Real.log_neg hp0_pos hp0_lt_1
      nlinarith
    have h2 : 0 < -(1 - p₀) * Real.log (1 - p₀) := by
      have hl : Real.log (1 - p₀) < 0 := Real.log_neg h1p0_pos (by linarith)
      nlinarith
    linarith
  have hH_lt_q : binEntropy p₀ < binEntropy (306 / 485 : ℝ) := by
    apply binEntropy_strictAntiOn
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by linarith, hp0_lt_1⟩
    · exact hp0_gt_q
  have hlog_b1 : Real.log (485 / 306 : ℝ) < 4606 / 10000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4606 / 10000) 6
    have hnum : (485 / 306 : ℝ) < ∑ i ∈ Finset.range 6, (4606 / 10000 : ℝ) ^ i / i.factorial := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hlog_b2 : Real.log (485 / 179 : ℝ) < 9968 / 10000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9968 / 10000) 8
    have hnum : (485 / 179 : ℝ) < ∑ i ∈ Finset.range 8, (9968 / 10000 : ℝ) ^ i / i.factorial := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hHq_lt : binEntropy (306 / 485 : ℝ) < 10000 / 10526 := by
    unfold binEntropy
    have hinv1 : -Real.log (306 / 485 : ℝ) = Real.log (485 / 306 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    have hinv2 : -Real.log (1 - 306 / 485 : ℝ) = Real.log (485 / 179 : ℝ) := by
      rw [show (1 - 306 / 485 : ℝ) = 179 / 485 by norm_num, ← Real.log_inv]; norm_num
    have hnum_eq : -(306 / 485 : ℝ) * Real.log (306 / 485 : ℝ) -
        (1 - 306 / 485 : ℝ) * Real.log (1 - 306 / 485 : ℝ) =
        (306 / 485 : ℝ) * Real.log (485 / 306 : ℝ) +
          (179 / 485 : ℝ) * Real.log (485 / 179 : ℝ) := by
      calc -(306 / 485 : ℝ) * Real.log (306 / 485 : ℝ) -
            (1 - 306 / 485 : ℝ) * Real.log (1 - 306 / 485 : ℝ)
          = (306 / 485 : ℝ) * (-Real.log (306 / 485 : ℝ)) +
              (179 / 485 : ℝ) * (-Real.log (1 - 306 / 485 : ℝ)) := by ring
        _ = (306 / 485 : ℝ) * Real.log (485 / 306 : ℝ) +
              (179 / 485 : ℝ) * Real.log (485 / 179 : ℝ) := by rw [hinv1, hinv2]
    rw [hnum_eq, div_lt_iff₀ hlog2_pos]
    have hlog2_gt := Real.log_two_gt_d9
    have hnum_lt : (306 / 485 : ℝ) * Real.log (485 / 306 : ℝ) +
        (179 / 485 : ℝ) * Real.log (485 / 179 : ℝ) <
        (306 / 485 : ℝ) * (4606 / 10000) + (179 / 485 : ℝ) * (9968 / 10000) := by
      linarith
    have hnum2 : (306 / 485 : ℝ) * (4606 / 10000 : ℝ) + (179 / 485 : ℝ) * (9968 / 10000) <
        (10000 / 10526 : ℝ) * 0.6931471803 := by norm_num
    nlinarith
  have hH_lt : binEntropy p₀ < 10000 / 10526 := lt_trans hH_lt_q hHq_lt
  refine ⟨hH_pos, ?_⟩
  rw [lt_div_iff₀ hH_pos]
  linarith

private lemma two_pow_le_three_pow_mul_max_add_two
    (S x₀ x_max : ℕ) (hS : 1 ≤ S) (hx : 1 ≤ x₀)
    (hcyc : iterShortcut S x₀ = x₀)
    (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀)
    (hx_max : ∀ t < S, iterShortcut t x₀ ≤ x_max) :
    2 ^ S ≤ 3 ^ shortcutOnes (parityVec S x₀) * (x_max + 2) := by
  set O := (Finset.range S).filter (fun t => iterShortcut t x₀ % 2 = 1)
  have hm_eq : O.card = shortcutOnes (parityVec S x₀) := by
    have h1 : shortcutOnes (parityVec S x₀) =
        ∑ t ∈ Finset.range S, if iterShortcut t x₀ % 2 = 1 then 1 else 0 := by
      rw [shortcutOnes_eq_sum_wordAt, parityVec_length]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [wordAt_parityVec_b S x₀ t (Finset.mem_range.mp ht)]
      simp
    rw [h1, Finset.card_filter]
  set m := shortcutOnes (parityVec S x₀)
  have hprod_step : 2 ^ S * ∏ t ∈ Finset.range S, iterShortcut (t + 1) x₀ =
      (∏ t ∈ (Finset.range S).filter (fun t => iterShortcut t x₀ % 2 ≠ 1), iterShortcut t x₀) *
      (∏ t ∈ O, (3 * iterShortcut t x₀ + 1)) := by
    have h2 : 2 ^ S * ∏ t ∈ Finset.range S, iterShortcut (t + 1) x₀ =
        ∏ t ∈ Finset.range S, (2 * iterShortcut (t + 1) x₀) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [h2]
    have hstep_eq : ∀ t, 2 * iterShortcut (t + 1) x₀ =
        if iterShortcut t x₀ % 2 = 1 then 3 * iterShortcut t x₀ + 1 else iterShortcut t x₀ := by
      intro t
      rw [iterShortcut_succ_right]
      unfold shortcutStep
      split_ifs with h1 h2
      · omega
      · omega
      · omega
      · omega
    have heq1 : (∏ t ∈ Finset.range S, (2 * iterShortcut (t + 1) x₀)) =
        (∏ t ∈ Finset.range S,
          if iterShortcut t x₀ % 2 = 1 then 3 * iterShortcut t x₀ + 1 else iterShortcut t x₀) :=
      Finset.prod_congr rfl fun t _ => hstep_eq t
    rw [heq1, ← Finset.prod_filter_mul_prod_filter_not (Finset.range S)
      (fun t => iterShortcut t x₀ % 2 = 1)]
    rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun t ht => ?_
      simp [(Finset.mem_filter.mp ht).2]
    · refine Finset.prod_congr rfl fun t ht => ?_
      simp [(Finset.mem_filter.mp ht).2]
  have hprod_shift : ∏ t ∈ Finset.range S, iterShortcut (t + 1) x₀ =
      ∏ t ∈ Finset.range S, iterShortcut t x₀ := by
    have hS1 : S = (S - 1) + 1 := by omega
    conv_lhs => rw [hS1, Finset.prod_range_succ, show (S - 1) + 1 = S by omega, hcyc]
    conv_rhs => rw [hS1, Finset.prod_range_succ']
    simp only [iterShortcut]
  have hprod_split : ∏ t ∈ Finset.range S, iterShortcut t x₀ =
      (∏ t ∈ (Finset.range S).filter (fun t => iterShortcut t x₀ % 2 ≠ 1), iterShortcut t x₀) *
      (∏ t ∈ O, iterShortcut t x₀) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range S)
      (fun t => iterShortcut t x₀ % 2 = 1), mul_comm]
  rw [hprod_shift, hprod_split] at hprod_step
  have heven_pos : 0 < ∏ t ∈ (Finset.range S).filter (fun t => iterShortcut t x₀ % 2 ≠ 1),
      iterShortcut t x₀ :=
    Finset.prod_pos fun t _ => iterShortcut_pos_b hx t
  have hcycle_prod : 2 ^ S * ∏ t ∈ O, iterShortcut t x₀ = ∏ t ∈ O, (3 * iterShortcut t x₀ + 1) := by
    have hmul : (∏ t ∈ (Finset.range S).filter (fun t => iterShortcut t x₀ % 2 ≠ 1), iterShortcut t x₀) *
        (2 ^ S * ∏ t ∈ O, iterShortcut t x₀) =
        (∏ t ∈ (Finset.range S).filter (fun t => iterShortcut t x₀ % 2 ≠ 1), iterShortcut t x₀) *
        (∏ t ∈ O, (3 * iterShortcut t x₀ + 1)) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left heven_pos hmul
  have hinj_O : Set.InjOn (fun t => iterShortcut t x₀) (O : Set ℕ) := by
    intro a ha b hb hab
    exact primitive_cycle_orbit_injOn_b hS hcyc hprim
      (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  set O_vals := O.image (fun t => iterShortcut t x₀)
  have hO_card : O_vals.card = m := by
    rw [Finset.card_image_of_injOn hinj_O, hm_eq]
  have hvals_sub : O_vals ⊆ Finset.Icc 1 x_max := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    exact Finset.mem_Icc.mpr ⟨iterShortcut_pos_b hx t, hx_max t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)⟩
  have hm_le_xmax : m ≤ x_max := by
    calc m = O_vals.card := hO_card.symm
      _ ≤ (Finset.Icc 1 x_max).card := Finset.card_le_card hvals_sub
      _ = x_max := by simp
  have hcycle_vals : 2 ^ S * ∏ y ∈ O_vals, y = ∏ y ∈ O_vals, (3 * y + 1) := by
    rw [Finset.prod_image hinj_O, Finset.prod_image hinj_O]
    exact hcycle_prod
  let f := O_vals.orderEmbOfFin hO_card
  have hf_pos : ∀ k : Fin m, k.1 + 1 ≤ f k := by
    intro k
    have h1 : ∀ i : ℕ, (hi : i < m) → i + 1 ≤ f ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero =>
        intro hi
        have hmem : f ⟨0, hi⟩ ∈ O_vals := Finset.orderEmbOfFin_mem O_vals hO_card ⟨0, hi⟩
        exact (Finset.mem_Icc.mp (hvals_sub hmem)).1
      | succ i ih =>
        intro hi
        have hi' : i < m := by omega
        have ih' := ih hi'
        have hlt : f ⟨i, hi'⟩ < f ⟨i + 1, hi⟩ := f.strictMono (by simp [Fin.lt_def])
        omega
    exact h1 k.1 k.2
  have hterm : ∀ k : Fin m, (3 * f k + 1) * (k.1 + 2) ≤ 3 * (k.1 + 3) * f k := by
    intro k
    have hk := hf_pos k
    nlinarith
  have hO_eq : O_vals = Finset.univ.image f := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hy
      have hmem : y ∈ Set.range f := by
        rw [Finset.range_orderEmbOfFin O_vals hO_card]
        exact hy
      exact hmem
    · rintro ⟨k, rfl⟩
      exact Finset.orderEmbOfFin_mem O_vals hO_card k
  have hprod_ord : (∏ y ∈ O_vals, (3 * y + 1)) = ∏ k : Fin m, (3 * f k + 1) := by
    rw [hO_eq, Finset.prod_image (fun a _ b _ h => f.injective h)]
  have hprod_ord2 : (∏ y ∈ O_vals, y) = ∏ k : Fin m, f k := by
    rw [hO_eq, Finset.prod_image (fun a _ b _ h => f.injective h)]
  have hprod_ineq : (∏ k : Fin m, (3 * f k + 1)) * (∏ k : Fin m, (k.1 + 2)) ≤
      3 ^ m * (∏ k : Fin m, (k.1 + 3)) * (∏ k : Fin m, f k) := by
    calc (∏ k : Fin m, (3 * f k + 1)) * (∏ k : Fin m, (k.1 + 2))
        = ∏ k : Fin m, ((3 * f k + 1) * (k.1 + 2)) := (Finset.prod_mul_distrib).symm
      _ ≤ ∏ k : Fin m, (3 * (k.1 + 3) * f k) := Finset.prod_le_prod fun k _ => hterm k
      _ = (∏ k : Fin m, (3 * (k.1 + 3))) * (∏ k : Fin m, f k) := Finset.prod_mul_distrib
      _ = (3 ^ m * ∏ k : Fin m, (k.1 + 3)) * (∏ k : Fin m, f k) := by
          congr 1
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htel : ∀ n : ℕ, 2 * ∏ k ∈ Finset.range n, (k + 3) =
      (n + 2) * ∏ k ∈ Finset.range n, (k + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      calc 2 * ((∏ k ∈ Finset.range n, (k + 3)) * (n + 3))
          = (2 * ∏ k ∈ Finset.range n, (k + 3)) * (n + 3) := by ring
        _ = ((n + 2) * ∏ k ∈ Finset.range n, (k + 2)) * (n + 3) := by rw [ih]
        _ = (n + 1 + 2) * ((∏ k ∈ Finset.range n, (k + 2)) * (n + 2)) := by ring
  have htel_fin : 2 * ∏ k : Fin m, (k.1 + 3) = (m + 2) * ∏ k : Fin m, (k.1 + 2) := by
    rw [Fin.prod_univ_eq_prod_range (fun k => k + 3) m,
      Fin.prod_univ_eq_prod_range (fun k => k + 2) m]
    exact htel m
  have hden_pos : 0 < ∏ k : Fin m, (k.1 + 2) := Finset.prod_pos fun k _ => by omega
  have hvals_pos : 0 < ∏ k : Fin m, f k := by
    rw [← hprod_ord2]
    exact Finset.prod_pos fun y hy => (Finset.mem_Icc.mp (hvals_sub hy)).1
  have h2_mul : 2 * 2 ^ S * (∏ k : Fin m, (k.1 + 2)) * (∏ k : Fin m, f k) ≤
      3 ^ m * (m + 2) * (∏ k : Fin m, (k.1 + 2)) * (∏ k : Fin m, f k) := by
    calc 2 * 2 ^ S * (∏ k : Fin m, (k.1 + 2)) * (∏ k : Fin m, f k)
        = 2 * ((2 ^ S * ∏ k : Fin m, f k) * ∏ k : Fin m, (k.1 + 2)) := by ring
      _ = 2 * ((∏ k : Fin m, (3 * f k + 1)) * ∏ k : Fin m, (k.1 + 2)) := by
          rw [← hprod_ord, ← hprod_ord2, hcycle_vals]
      _ ≤ 2 * (3 ^ m * (∏ k : Fin m, (k.1 + 3)) * ∏ k : Fin m, f k) :=
          Nat.mul_le_mul_left 2 hprod_ineq
      _ = 3 ^ m * (2 * ∏ k : Fin m, (k.1 + 3)) * ∏ k : Fin m, f k := by ring
      _ = 3 ^ m * ((m + 2) * ∏ k : Fin m, (k.1 + 2)) * ∏ k : Fin m, f k := by rw [htel_fin]
      _ = 3 ^ m * (m + 2) * (∏ k : Fin m, (k.1 + 2)) * (∏ k : Fin m, f k) := by ring
  have h2_le : 2 * 2 ^ S ≤ 3 ^ m * (m + 2) := by
    have h1 := Nat.le_of_mul_le_mul_right h2_mul hvals_pos
    exact Nat.le_of_mul_le_mul_right h1 hden_pos
  have hm2_le : m + 2 ≤ 2 * (x_max + 2) := by omega
  have h2_le2 : 2 * 2 ^ S ≤ 2 * (3 ^ m * (x_max + 2)) := by
    calc 2 * 2 ^ S ≤ 3 ^ m * (m + 2) := h2_le
      _ ≤ 3 ^ m * (2 * (x_max + 2)) := Nat.mul_le_mul_left _ hm2_le
      _ = 2 * (3 ^ m * (x_max + 2)) := by ring
  exact Nat.le_of_mul_le_mul_left h2_le2 (by decide)

private lemma choose_antitone_tail (L M : ℕ) (hML : L ≤ 2 * M + 1) :
    Nat.choose L (M + 1) ≤ Nat.choose L M := by
  by_cases hM : M < L
  · have h1 := Nat.choose_succ_right_eq L M
    have h2 : Nat.choose L M * (L - M) ≤ Nat.choose L M * (M + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [← h1] at h2
    exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos M)
  · have hge : L < M + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hge]
    exact Nat.zero_le _

private lemma sum_Icc_choose_le (L M₀ : ℕ) (hM0 : M₀ ≤ L) (hhalf : L ≤ 2 * M₀) :
    ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M ≤ (L + 1) * Nat.choose L M₀ := by
  have hmono_d : ∀ d, M₀ + d ≤ L → Nat.choose L (M₀ + d) ≤ Nat.choose L M₀ := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 : Nat.choose L (M₀ + d + 1) ≤ Nat.choose L (M₀ + d) :=
        choose_antitone_tail L (M₀ + d) (by omega)
      exact le_trans h1 (ih (by omega))
  have hmono : ∀ M ∈ Finset.Icc M₀ L, Nat.choose L M ≤ Nat.choose L M₀ := by
    intro M hM
    have hM' := Finset.mem_Icc.mp hM
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM'.1
    exact hmono_d d hM'.2
  calc ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M
      ≤ ∑ _M ∈ Finset.Icc M₀ L, Nat.choose L M₀ := Finset.sum_le_sum hmono
    _ = (Finset.Icc M₀ L).card * Nat.choose L M₀ := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (L + 1) * Nat.choose L M₀ := by
        apply Nat.mul_le_mul_right
        rw [Nat.card_Icc]
        omega

private lemma choose_le_two_pow_binEntropy (L M : ℕ) (hM_pos : 1 ≤ M) (hML : M < L) :
    (Nat.choose L M : ℝ) ≤
      Real.exp ((L : ℝ) * binEntropy ((M : ℝ) / (L : ℝ)) * Real.log 2) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set p : ℝ := (M : ℝ) / (L : ℝ)
  have hp_pos : 0 < p := div_pos (by exact_mod_cast hM_pos) hL_pos
  have hp_lt1 : p < 1 := by
    rw [div_lt_one hL_pos]; exact_mod_cast hML
  have h1p_pos : 0 < 1 - p := by linarith
  have hsum_one : ∑ k ∈ Finset.range (L + 1),
      (Nat.choose L k : ℝ) * p ^ k * (1 - p) ^ (L - k) = 1 := by
    calc ∑ k ∈ Finset.range (L + 1), (Nat.choose L k : ℝ) * p ^ k * (1 - p) ^ (L - k)
        = ∑ k ∈ Finset.range (L + 1), p ^ k * (1 - p) ^ (L - k) * (Nat.choose L k : ℝ) :=
            Finset.sum_congr rfl fun k _ => by ring
      _ = (p + (1 - p)) ^ L := (add_pow p (1 - p) L).symm
      _ = 1 := by simp
  have hsingle : (Nat.choose L M : ℝ) * p ^ M * (1 - p) ^ (L - M) ≤ 1 := by
    have hs := Finset.single_le_sum
      (f := fun k => (Nat.choose L k : ℝ) * p ^ k * (1 - p) ^ (L - k))
      (fun k _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_pos.le _))
        (pow_nonneg h1p_pos.le _))
      (Finset.mem_range.mpr (by omega : M < L + 1))
    rwa [hsum_one] at hs
  have hprod_pos : 0 < p ^ M * (1 - p) ^ (L - M) := by positivity
  have hle_inv : (Nat.choose L M : ℝ) ≤ (p ^ M * (1 - p) ^ (L - M))⁻¹ := by
    rw [← one_mul ((p ^ M * (1 - p) ^ (L - M))⁻¹)]
    refine (le_mul_inv_iff₀ hprod_pos).mpr ?_
    calc (Nat.choose L M : ℝ) * (p ^ M * (1 - p) ^ (L - M))
        = (Nat.choose L M : ℝ) * p ^ M * (1 - p) ^ (L - M) := by ring
      _ ≤ 1 := hsingle
  have hexp_eq : (p ^ M * (1 - p) ^ (L - M))⁻¹ =
      Real.exp ((L : ℝ) * binEntropy p * Real.log 2) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hML_real : ((L - M : ℕ) : ℝ) = (L : ℝ) - (M : ℝ) := by
      rw [Nat.cast_sub hML.le]
    have hL_p : (L : ℝ) * p = (M : ℝ) := by
      dsimp only [p]; field_simp [hL_pos.ne']
    have hL_1p : (L : ℝ) * (1 - p) = (L : ℝ) - (M : ℝ) := by
      dsimp only [p]; field_simp [hL_pos.ne']
    rw [← Real.exp_log (inv_pos.mpr hprod_pos)]
    congr 1
    rw [Real.log_inv, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      hML_real]
    unfold binEntropy
    calc -((M : ℝ) * Real.log p + ((L : ℝ) - (M : ℝ)) * Real.log (1 - p))
        = -((L : ℝ) * p * Real.log p + (L : ℝ) * (1 - p) * Real.log (1 - p)) := by
            rw [hL_p, hL_1p]
      _ = (L : ℝ) * (-p * Real.log p - (1 - p) * Real.log (1 - p)) := by ring
      _ = (L : ℝ) * ((-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2) * Real.log 2 := by
            field_simp [hlog2_pos.ne']
  exact le_trans hle_inv (le_of_eq hexp_eq)

private lemma mod_sub_add_cancel_left (t L S : ℕ) (hS : 0 < S) :
    ((t + L) % S + L * S - L) % S = t % S := by
  have h1 : (t + L) % S + L * S - L + L = (t + L) % S + L * S := by
    have : L ≤ L * S := Nat.le_mul_of_pos_right L hS
    omega
  have hz : ((((t + L) % S + L * S - L : ℕ) : ℤ) - (t : ℤ)) % (S : ℤ) = 0 := by
    have hmod_eq : ((t + L) % S + L * S - L + L) % S = (t + L) % S := by
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_mod]
    have hmod : (((((t + L) % S + L * S - L + L : ℕ) : ℤ)) % (S : ℤ)) =
        (((t + L : ℕ) : ℤ) % (S : ℤ)) := by exact_mod_cast hmod_eq
    have hs := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
    push_cast at hs
    simpa [show (((t + L) % S + L * S - L : ℕ) : ℤ) + L - (t + L) =
      (((t + L) % S + L * S - L : ℕ) : ℤ) - t by ring] using hs
  exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hz

private lemma add_mod_ne_add_mod (t₁ t₂ L S : ℕ) (h1 : t₁ < S) (h2 : t₂ < S) (hne : t₁ ≠ t₂) :
    (t₁ + L) % S ≠ (t₂ + L) % S := by
  intro heq
  have hmod : (((t₁ + L : ℕ) : ℤ) % (S : ℤ)) = (((t₂ + L : ℕ) : ℤ) % (S : ℤ)) := by
    exact_mod_cast heq
  have hs := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
  push_cast at hs
  have hdiff : ((t₁ : ℤ) - (t₂ : ℤ)) % (S : ℤ) = 0 := by
    simpa [show (t₁ : ℤ) + L - ((t₂ : ℤ) + L) = (t₁ : ℤ) - t₂ by ring] using hs
  rcases Int.dvd_of_emod_eq_zero hdiff with ⟨q, hq⟩
  rcases lt_trichotomy q 0 with hqn | rfl | hqp
  · have hq1 : q ≤ -1 := by omega
    have := Int.mul_le_mul_of_nonneg_left hq1 (by omega : (0 : ℤ) ≤ S)
    omega
  · apply hne; omega
  · have hq1 : 1 ≤ q := by omega
    have := Int.mul_le_mul_of_nonneg_left hq1 (by omega : (0 : ℤ) ≤ S)
    omega

private lemma h3_algebra (p₀ δ' h₀ δ log2 log3 logS η : ℝ)
    (hp0 : p₀ = log2 / log3) (hl2 : log2 ≠ 0) (hl3 : log3 ≠ 0) (hh : h₀ + δ ≠ 0) :
    (p₀ - 2 * η) * (((1 - δ') / (log2 * (h₀ + δ))) * logS) * log3 =
      (((p₀ - 2 * η) / p₀) * (1 - δ') / (h₀ + δ)) * logS := by
  subst hp0; field_simp

private lemma one_third_rpow_le_three_pow
    (S L M₀ : ℕ) (α p₀ η δ' h₀ δ L_real A_L : ℝ)
    (hS : 1 ≤ S) (hp0 : p₀ = Real.log 2 / Real.log 3)
    (hAL : A_L = (1 - δ') / (Real.log 2 * (h₀ + δ)))
    (hLreal : L_real = A_L * Real.log (S : ℝ))
    (hH_pos : 0 < h₀) (hδ_pos : 0 < δ)
    (hη_half : 1 / 2 < p₀ - 2 * η) (hp0_lt1 : p₀ < 1) (hη_pos : 0 < η)
    (hM0_ge : (p₀ - 2 * η) * (L : ℝ) ≤ (M₀ : ℝ))
    (hL_lb : L_real - 1 ≤ (L : ℝ))
    (hexp : α ≤ ((p₀ - 2 * η) / p₀) * (1 - δ') / (h₀ + δ)) :
    (1 / 3 : ℝ) * (S : ℝ) ^ α ≤ (3 : ℝ) ^ M₀ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have h_exp : α * Real.log (S : ℝ) - Real.log 3 ≤ (M₀ : ℝ) * Real.log 3 := by
    have h1 : (p₀ - 2 * η) * (L : ℝ) * Real.log 3 ≤ (M₀ : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_right hM0_ge hlog3_pos.le
    have hnn : 0 ≤ (p₀ - 2 * η) * Real.log 3 :=
      mul_nonneg (by linarith only [hη_half]) hlog3_pos.le
    have h2 : (p₀ - 2 * η) * (L_real - 1) * Real.log 3 ≤ (p₀ - 2 * η) * (L : ℝ) * Real.log 3 := by
      have hmul := mul_le_mul_of_nonneg_left hL_lb hnn
      linarith only [hmul]
    have h3 : (p₀ - 2 * η) * L_real * Real.log 3 =
        (((p₀ - 2 * η) / p₀) * (1 - δ') / (h₀ + δ)) * Real.log (S : ℝ) := by
      rw [hLreal, hAL]
      exact h3_algebra p₀ δ' h₀ δ (Real.log 2) (Real.log 3) (Real.log (S : ℝ)) η
        hp0 hlog2_pos.ne' hlog3_pos.ne' (by linarith only [hH_pos, hδ_pos])
    have h4 : α * Real.log (S : ℝ) ≤
        (((p₀ - 2 * η) / p₀) * (1 - δ') / (h₀ + δ)) * Real.log (S : ℝ) :=
      mul_le_mul_of_nonneg_right hexp (Real.log_nonneg (by exact_mod_cast hS))
    have h5 : (p₀ - 2 * η) * Real.log 3 ≤ Real.log 3 := by
      have hle1 : p₀ - 2 * η ≤ 1 := by linarith only [hp0_lt1, hη_pos]
      calc (p₀ - 2 * η) * Real.log 3 ≤ 1 * Real.log 3 := mul_le_mul_of_nonneg_right hle1 hlog3_pos.le
        _ = Real.log 3 := one_mul _
    linarith only [h1, h2, h3, h4, h5]
  have h_exps := Real.exp_le_exp.mpr h_exp
  rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 3), mul_comm α (Real.log (S : ℝ)),
    ← Real.rpow_def_of_pos hS_posR, mul_comm (M₀ : ℝ) (Real.log 3)] at h_exps
  have h3pow : Real.exp (Real.log 3 * (M₀ : ℝ)) = (3 : ℝ) ^ M₀ := by
    rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast]
  rw [h3pow] at h_exps
  linarith only [h_exps, show (S : ℝ) ^ α / 3 = (1 / 3 : ℝ) * (S : ℝ) ^ α by ring]

/-- **Unconditional Superlinear Cycle Maximum Height Bound:**
1. `10526 / 10000 < 1 / binEntropy (Real.log 2 / Real.log 3)`.
2. For every primitive positive shortcut cycle (`2^S ≤ 3^m * (x_max + 2)`).
3. For every `ε > 0`, there exists `c_ε > 0` such that every primitive non-trivial positive
   Collatz cycle (`x₀ ∉ {1, 2}`) obeys
   `c_ε * (S : ℝ) ^ (1 / binEntropy (Real.log 2 / Real.log 3) - ε) ≤ (x_max : ℝ)`. -/
theorem unconditional_superlinear_cycle_max_height_bound :
    ((10526 / 10000 : ℝ) < 1 / binEntropy (Real.log 2 / Real.log 3)) ∧
    (∀ (S x₀ x_max : ℕ), 1 ≤ S → 1 ≤ x₀ →
      iterShortcut S x₀ = x₀ →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
      (∀ t < S, iterShortcut t x₀ ≤ x_max) →
      2 ^ S ≤ 3 ^ shortcutOnes (parityVec S x₀) * (x_max + 2)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ c_ε : ℝ, 0 < c_ε ∧
      ∀ (S x₀ x_max : ℕ), 1 ≤ S → 1 ≤ x₀ → ¬(x₀ = 1 ∨ x₀ = 2) →
        iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        (∀ t < S, iterShortcut t x₀ ≤ x_max) →
        c_ε * (S : ℝ) ^ (1 / binEntropy (Real.log 2 / Real.log 3) - ε) ≤ (x_max : ℝ)) := by
  have hH_bds := binEntropy_p0_bounds
  refine ⟨hH_bds.2, two_pow_le_three_pow_mul_max_add_two, ?_⟩
  intro ε hε
  set p₀ : ℝ := Real.log 2 / Real.log 3
  set h₀ : ℝ := binEntropy p₀
  have hH_pos : 0 < h₀ := hH_bds.1
  have hH_lt_1 : h₀ < 1 := by
    have : 1 < 1 / h₀ := lt_trans (by norm_num) hH_bds.2
    exact (one_lt_div hH_pos).mp this
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  by_cases hα_nonpos : 1 / h₀ - ε ≤ 0
  · refine ⟨1, by norm_num, fun S x₀ x_max hS hx _ _ _ hx_max => ?_⟩
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hrpow : (S : ℝ) ^ (1 / h₀ - ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 hα_nonpos
    have hxm1 : (1 : ℝ) ≤ (x_max : ℝ) := by
      exact_mod_cast le_trans hx (hx_max 0 hS)
    linarith
  · have hα_pos : 0 < 1 / h₀ - ε := lt_of_not_ge hα_nonpos
    set α : ℝ := 1 / h₀ - ε
    have hα_lt_2 : α < 2 := by
      have h1h : 1 / h₀ < 2 := by
        have hp0_gt : (1 / 2 : ℝ) < p₀ := by
          dsimp only [p₀]
          rw [lt_div_iff₀ hlog3_pos]
          have h23 : Real.log ((3 : ℝ) ^ 1) < Real.log ((2 : ℝ) ^ 2) :=
            Real.log_lt_log (by norm_num) (by norm_num)
          rw [Real.log_pow, Real.log_pow] at h23
          norm_num at h23; linarith only [h23]
        have hp0_lt : p₀ < 2 / 3 := by
          dsimp only [p₀]
          rw [div_lt_iff₀ hlog3_pos]
          have h23 : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
            Real.log_lt_log (by norm_num) (by norm_num)
          rw [Real.log_pow, Real.log_pow] at h23
          norm_num at h23; linarith only [h23]
        have hH_gt : binEntropy (2 / 3 : ℝ) < h₀ := by
          apply binEntropy_strictAntiOn
          · exact ⟨by linarith only [hp0_gt], by
              dsimp only [p₀]; rw [div_lt_one hlog3_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)⟩
          · exact ⟨by norm_num, by norm_num⟩
          · exact hp0_lt
        have hH23 : (1 / 2 : ℝ) < binEntropy (2 / 3 : ℝ) := by
          unfold binEntropy
          rw [lt_div_iff₀ hlog2_pos]
          have h1 : (1 / 2 : ℝ) * Real.log 2 < Real.log (3 / 2 : ℝ) := by
            have hl : Real.log ((2 : ℝ) ^ 1) < Real.log (((3 / 2 : ℝ)) ^ 2) :=
              Real.log_lt_log (by norm_num) (by norm_num)
            rw [Real.log_pow, Real.log_pow] at hl
            norm_num at hl; linarith only [hl]
          have h2 : Real.log (3 / 2 : ℝ) < -(2 / 3 : ℝ) * Real.log (2 / 3 : ℝ) -
              (1 - 2 / 3 : ℝ) * Real.log (1 - 2 / 3 : ℝ) := by
            have hinv1 : -Real.log (2 / 3 : ℝ) = Real.log (3 / 2 : ℝ) := by
              rw [← Real.log_inv]; norm_num
            have hinv2 : -Real.log (1 - 2 / 3 : ℝ) = Real.log 3 := by
              rw [show (1 - 2 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
            have h32 : Real.log (3 / 2 : ℝ) < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
            have heq : -(2 / 3 : ℝ) * Real.log (2 / 3 : ℝ) -
                (1 - 2 / 3 : ℝ) * Real.log (1 - 2 / 3 : ℝ) =
                (2 / 3 : ℝ) * Real.log (3 / 2 : ℝ) + (1 / 3 : ℝ) * Real.log 3 := by
              rw [show (2 / 3 : ℝ) * Real.log (3 / 2 : ℝ) = -(2 / 3 : ℝ) * Real.log (2 / 3 : ℝ) by
                rw [← hinv1]; ring, show (1 / 3 : ℝ) * Real.log 3 = -(1 - 2 / 3 : ℝ) * Real.log (1 - 2 / 3 : ℝ) by
                rw [← hinv2]; ring]
              ring
            linarith only [h32, heq]
          linarith only [h1, h2]
        have h12 : 1 / 2 < h₀ := lt_trans hH23 hH_gt
        rw [div_lt_iff₀ hH_pos]; linarith only [h12]
      linarith only [h1h, hε]
    have hp0_gt_half : (1 / 2 : ℝ) < p₀ := by
      dsimp only [p₀]
      rw [lt_div_iff₀ hlog3_pos]
      have h23 : Real.log ((3 : ℝ) ^ 1) < Real.log ((2 : ℝ) ^ 2) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at h23
      norm_num at h23; linarith only [h23]
    have hp0_lt_1 : p₀ < 1 := by
      dsimp only [p₀]; rw [div_lt_one hlog3_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
    -- Choose small parameters δ, δ', η > 0 so that ((1 - 2*η/p₀)*(1 - δ'))/(h₀ + δ) ≥ α
    have hcont : ContinuousAt binEntropy p₀ := by
      unfold binEntropy
      refine ContinuousAt.div_const ?_ _
      refine ContinuousAt.sub ?_ ?_
      · exact (continuousAt_id.neg).mul (Real.continuousAt_log (by linarith))
      · exact (continuousAt_const.sub continuousAt_id).mul
          ((Real.continuousAt_log (by linarith)).comp (continuousAt_const.sub continuousAt_id))
    have hgap_pos : 0 < 1 - α * h₀ := by
      have h1 : α * h₀ < (1 / h₀) * h₀ := mul_lt_mul_of_pos_right (by dsimp only [α]; linarith) hH_pos
      rw [one_div_mul_cancel hH_pos.ne'] at h1
      linarith
    set gap : ℝ := 1 - α * h₀
    set δ : ℝ := min 1 (gap / (4 * α))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hcont_iff := Metric.continuousAt_iff.mp hcont δ hδ_pos
    rcases hcont_iff with ⟨r_η, hrη_pos, hrη_bound⟩
    set η : ℝ := min ((p₀ - 1 / 2) / 4) (min (r_η / 3) (min (p₀ * gap / 8) (1 / 100)))
    have hη_pos : 0 < η := by
      dsimp only [η]
      refine lt_min (by linarith) (lt_min (by linarith) (lt_min (by positivity) (by norm_num)))
    have hη_half : 1 / 2 < p₀ - 2 * η := by
      have : η ≤ (p₀ - 1 / 2) / 4 := min_le_left _ _
      linarith
    have hη_cont : ∀ q : ℝ, p₀ - 2 * η ≤ q → q ≤ p₀ → binEntropy q ≤ h₀ + δ := by
      intro q hq1 hq2
      have hdist : dist q p₀ < r_η := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        have hle : η ≤ r_η / 3 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      have hbd := hrη_bound hdist
      rw [Real.dist_eq] at hbd
      linarith [(abs_lt.mp hbd).2]
    set δ' : ℝ := min (1 / 4 : ℝ) (gap / 4)
    have hδ'_pos : 0 < δ' := lt_min (by norm_num) (by positivity)
    have hδ'_lt1 : δ' < 1 := by
      have : δ' ≤ 1 / 4 := min_le_left _ _; linarith
    have hgap_lt1 : gap < 1 := by
      dsimp only [gap]; nlinarith
    have hexp_ge_α : α ≤ ((p₀ - 2 * η) / p₀) * (1 - δ') / (h₀ + δ) := by
      have h1 : (p₀ - 2 * η) / p₀ = 1 - 2 * η / p₀ := by field_simp [hp0_gt_half.ne']
      have hη1 : 2 * η / p₀ ≤ gap / 4 := by
        have hle : η ≤ p₀ * gap / 8 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hδ1 : δ' ≤ gap / 4 := min_le_right _ _
      have hprod_ge : (1 - gap / 4) * (1 - gap / 4) ≤ ((p₀ - 2 * η) / p₀) * (1 - δ') := by
        rw [h1]
        exact mul_le_mul (by linarith only [hη1]) (by linarith only [hδ1])
          (by linarith only [hgap_lt1]) (by linarith only [hη1, hgap_lt1])
      have hprod2 : 1 - gap / 2 ≤ (1 - gap / 4) * (1 - gap / 4) := by
        have : (0 : ℝ) ≤ gap ^ 2 / 16 := by positivity
        linarith
      have hαδ : α * δ ≤ gap / 4 := by
        have hle : δ ≤ gap / (4 * α) := min_le_right _ _
        calc α * δ ≤ α * (gap / (4 * α)) := mul_le_mul_of_nonneg_left hle hα_pos.le
          _ = gap / 4 := by field_simp [hα_pos.ne']
      have hmain : α * (h₀ + δ) ≤ ((p₀ - 2 * η) / p₀) * (1 - δ') := by
        have h2 : α * (h₀ + δ) ≤ 1 - 3 * gap / 4 := by dsimp only [gap]; linarith
        linarith
      exact (le_div_iff₀ (by linarith)).mpr hmain
    -- Now pick explicit threshold S₀ ≥ 3
    have hlog_rpow : ∀ (r : ℝ) (x : ℝ), 0 < r → 1 ≤ x → Real.log x ≤ (1 / r) * x ^ r := by
      intro r x hr hx1
      have hx0 : 0 < x := by linarith
      have hpow_pos : 0 < x ^ r := Real.rpow_pos_of_pos hx0 r
      have hle := Real.log_le_sub_one_of_pos hpow_pos
      rw [Real.log_rpow hx0] at hle
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      linarith
    set A_L : ℝ := (1 - δ') / (Real.log 2 * (h₀ + δ))
    have hAL_pos : 0 < A_L := by dsimp only [A_L]; positivity
    set C_tail : ℝ := A_L * (2 / δ') + 1
    have hCtail_pos : 0 < C_tail := by dsimp only [C_tail]; positivity
    set S₁ : ℝ := (12 / (η * Real.log 3)) ^ 2 + 3
    set S₂ : ℝ := Real.exp (((2 / η + 3) * (h₀ + δ)) * Real.log 2 / (1 - δ')) + 3
    set S₃ : ℝ := (2 * A_L + 1) ^ 2 + 3
    set S₄ : ℝ := (2 * C_tail / η + 1) ^ (2 / δ') + 3
    set S₀_real : ℝ := max (max S₁ S₂) (max S₃ S₄)
    obtain ⟨S₀, hS0_ge⟩ := exists_nat_ge S₀_real
    have hS0_ge3 : 3 ≤ S₀ := by
      have h1 : (3 : ℝ) ≤ S₀_real := le_trans (by
          dsimp only [S₁]; linarith only [sq_nonneg (12 / (η * Real.log 3))])
        (le_trans (le_max_left _ _) (le_max_left _ _))
      exact_mod_cast le_trans h1 hS0_ge
    set c_ε : ℝ := min (1 / 3 : ℝ) (1 / (S₀ : ℝ) ^ 2)
    have hc_pos : 0 < c_ε := lt_min (by norm_num) (by positivity)
    refine ⟨c_ε, hc_pos, ?_⟩
    intro S x₀ x_max hS hx hnontriv hcyc hprim hx_max
    have hxm_ge1 : (1 : ℝ) ≤ (x_max : ℝ) := by exact_mod_cast le_trans hx (hx_max 0 hS)
    by_cases hsmall : S < S₀
    · have hS_le : (S : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hsmall.le
      have hS_pow : (S : ℝ) ^ α ≤ (S₀ : ℝ) ^ 2 := by
        have h1 : (S : ℝ) ^ α ≤ (S : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hS) hα_lt_2.le
        have h2 : (S : ℝ) ^ (2 : ℝ) ≤ (S₀ : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hS_le (by norm_num)
        simpa [Real.rpow_natCast] using le_trans h1 h2
      have hc_le : c_ε ≤ 1 / (S₀ : ℝ) ^ 2 := min_le_right _ _
      calc c_ε * (S : ℝ) ^ α
          ≤ (1 / (S₀ : ℝ) ^ 2) * (S₀ : ℝ) ^ 2 := by
            exact mul_le_mul hc_le hS_pow (by positivity) (by positivity)
        _ = 1 := by field_simp [Nat.cast_ne_zero.mpr (by omega : S₀ ≠ 0)]
        _ ≤ (x_max : ℝ) := hxm_ge1
    · have hS_ge_S0 : S₀ ≤ S := not_lt.mp hsmall
      have hS_ge_real : S₀_real ≤ (S : ℝ) := le_trans hS0_ge (by exact_mod_cast hS_ge_S0)
      by_cases hbig : S ^ 2 ≤ x_max
      · have hS_pow : (S : ℝ) ^ α ≤ (S : ℝ) ^ 2 := by
          have h1 : (S : ℝ) ^ α ≤ (S : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hS) hα_lt_2.le
          simpa using h1
        have hc_le : c_ε ≤ 1 / 3 := min_le_left _ _
        have hxm_R : (S : ℝ) ^ 2 ≤ (x_max : ℝ) := by exact_mod_cast hbig
        calc c_ε * (S : ℝ) ^ α ≤ 1 * (S : ℝ) ^ 2 :=
              mul_le_mul (by linarith) hS_pow (by positivity) (by norm_num)
          _ ≤ (x_max : ℝ) := by linarith
      · have hxm_lt : x_max < S ^ 2 := not_le.mp hbig
        have hS_ge_S1 : S₁ ≤ (S : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hS_ge_real
        have hS_ge_S2 : S₂ ≤ (S : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hS_ge_real
        have hS_ge_S3 : S₃ ≤ (S : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hS_ge_real
        have hS_ge_S4 : S₄ ≤ (S : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hS_ge_real
        have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
        have hS_ge3 : 3 ≤ S := le_trans hS0_ge3 hS_ge_S0
        set w := parityVec S x₀
        set m := shortcutOnes w
        have h2pow := two_pow_le_three_pow_mul_max_add_two S x₀ x_max hS hx hcyc hprim hx_max
        have h2pow_S2 : 2 ^ S ≤ 3 ^ m * (S ^ 2 + 2) := by
          have h1 : x_max + 2 ≤ S ^ 2 + 2 := by omega
          exact le_trans h2pow (Nat.mul_le_mul_left _ h1)
        have hm_lb : (p₀ - η / 2) * (S : ℝ) ≤ (m : ℝ) := by
          have hR : (2 : ℝ) ^ S ≤ (3 : ℝ) ^ m * ((S : ℝ) ^ 2 + 2) := by exact_mod_cast h2pow_S2
          have hl := Real.log_le_log (by positivity) hR
          rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
          have hS2_le : (S : ℝ) ^ 2 + 2 ≤ (S : ℝ) ^ 3 := by
            have hS3R : (3 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_ge3
            nlinarith
          have hlog_S2 : Real.log ((S : ℝ) ^ 2 + 2) ≤ 3 * Real.log (S : ℝ) := by
            have h := Real.log_le_log (by positivity) hS2_le
            rwa [Real.log_pow] at h
          have hlog_half : Real.log (S : ℝ) ≤ 2 * Real.sqrt (S : ℝ) := by
            have h := hlog_rpow (1 / 2) (S : ℝ) (by norm_num) (by exact_mod_cast hS)
            simpa [Real.sqrt_eq_rpow] using h
          have hsqrt_ge : 12 / (η * Real.log 3) ≤ Real.sqrt (S : ℝ) := by
            have h1 : (12 / (η * Real.log 3)) ^ 2 ≤ (S : ℝ) := by dsimp only [S₁] at hS_ge_S1; linarith
            rw [← Real.sqrt_sq (by positivity : 0 ≤ 12 / (η * Real.log 3))]
            exact Real.sqrt_le_sqrt h1
          have hdiv_err : 6 * Real.sqrt (S : ℝ) / ((S : ℝ) * Real.log 3) ≤ η / 2 := by
            have hsq : Real.sqrt (S : ℝ) * Real.sqrt (S : ℝ) = (S : ℝ) := Real.mul_self_sqrt hS_posR.le
            have hsqrt_pos : 0 < Real.sqrt (S : ℝ) := Real.sqrt_pos.mpr hS_posR
            rw [div_le_iff₀ (mul_pos hS_posR hlog3_pos)]
            calc 6 * Real.sqrt (S : ℝ)
                ≤ (η / 2 * (Real.sqrt (S : ℝ) * Real.log 3)) * Real.sqrt (S : ℝ) := by
                  have hmul : 12 ≤ η * Real.log 3 * Real.sqrt (S : ℝ) := by
                    have h := (div_le_iff₀ (mul_pos hη_pos hlog3_pos)).mp hsqrt_ge
                    linarith only [h]
                  nlinarith only [hmul, hsqrt_pos]
              _ = (η / 2) * ((Real.sqrt (S : ℝ) * Real.sqrt (S : ℝ)) * Real.log 3) := by ring
              _ = (η / 2) * ((S : ℝ) * Real.log 3) := by rw [hsq]
          have hfin : (S : ℝ) * Real.log 2 - 6 * Real.sqrt (S : ℝ) ≤ (m : ℝ) * Real.log 3 := by
            linarith only [hl, hlog_S2, hlog_half]
          have hfin2 := div_le_div_of_nonneg_right hfin hlog3_pos.le
          have heq1 : ((S : ℝ) * Real.log 2 - 6 * Real.sqrt (S : ℝ)) / Real.log 3 =
              p₀ * (S : ℝ) - (6 * Real.sqrt (S : ℝ) / ((S : ℝ) * Real.log 3)) * (S : ℝ) := by
            dsimp only [p₀]; field_simp [hlog3_pos.ne', hS_posR.ne']
          have heq2 : (m : ℝ) * Real.log 3 / Real.log 3 = (m : ℝ) := by field_simp [hlog3_pos.ne']
          rw [heq1, heq2] at hfin2
          have hmul_err : (6 * Real.sqrt (S : ℝ) / ((S : ℝ) * Real.log 3)) * (S : ℝ) ≤ (η / 2) * (S : ℝ) :=
            mul_le_mul_of_nonneg_right hdiv_err hS_posR.le
          linarith only [hfin2, hmul_err]
        set L_real : ℝ := A_L * Real.log (S : ℝ)
        set L : ℕ := Nat.floor L_real
        have hL_real_ge : 2 / η + 3 ≤ L_real := by
          have hS2_le : Real.exp (((2 / η + 3) * (h₀ + δ)) * Real.log 2 / (1 - δ')) ≤ (S : ℝ) := by
            dsimp only [S₂] at hS_ge_S2; linarith
          have hl := Real.log_le_log (Real.exp_pos _) hS2_le
          rw [Real.log_exp] at hl
          dsimp only [L_real, A_L]
          rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hlog2_pos (by linarith))]
          have h1 : (2 / η + 3) * (Real.log 2 * (h₀ + δ)) ≤ (1 - δ') * Real.log (S : ℝ) := by
            have h2 := (div_le_iff₀ (by linarith : 0 < 1 - δ')).mp hl
            linarith
          exact h1
        have hL_ge : 2 / η + 2 ≤ (L : ℝ) := by
          have h1 : L_real - 1 < (L : ℝ) := Nat.sub_one_lt_floor L_real
          linarith
        have hL_le : (L : ℝ) ≤ L_real := Nat.floor_le (by positivity)
        have hL_ge2 : 2 ≤ L := by
          have h2 : (2 : ℝ) ≤ (L : ℝ) := by linarith [show 0 < 2 / η by positivity]
          exact_mod_cast h2
        have hL_lt_S : L < S := by
          have hlog_half : Real.log (S : ℝ) ≤ 2 * Real.sqrt (S : ℝ) := by
            have h := hlog_rpow (1 / 2) (S : ℝ) (by norm_num) (by exact_mod_cast hS)
            simpa [Real.sqrt_eq_rpow] using h
          have hsqrt_gt : 2 * A_L < Real.sqrt (S : ℝ) := by
            have h1 : (2 * A_L + 1) ^ 2 ≤ (S : ℝ) := by dsimp only [S₃] at hS_ge_S3; linarith
            have h2 : 2 * A_L + 1 ≤ Real.sqrt (S : ℝ) := by
              rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * A_L + 1)]
              exact Real.sqrt_le_sqrt h1
            linarith
          have hLR_lt : (L : ℝ) < (S : ℝ) := by
            calc (L : ℝ) ≤ A_L * Real.log (S : ℝ) := hL_le
              _ ≤ A_L * (2 * Real.sqrt (S : ℝ)) := mul_le_mul_of_nonneg_left hlog_half hAL_pos.le
              _ = (2 * A_L) * Real.sqrt (S : ℝ) := by ring
              _ < Real.sqrt (S : ℝ) * Real.sqrt (S : ℝ) :=
                  mul_lt_mul_of_pos_right hsqrt_gt (Real.sqrt_pos.mpr hS_posR)
              _ = (S : ℝ) := Real.mul_self_sqrt hS_posR.le
          exact_mod_cast hLR_lt
        set M₀ : ℕ := Nat.floor ((p₀ - η) * (L : ℝ))
        have hM0_le_real : (M₀ : ℝ) ≤ (p₀ - η) * (L : ℝ) := Nat.floor_le (by
          have : 0 ≤ p₀ - η := by linarith only [hη_half, hη_pos]
          positivity)
        have hM0_ge_real : (p₀ - 2 * η) * (L : ℝ) ≤ (M₀ : ℝ) := by
          have h1 : (p₀ - η) * (L : ℝ) - 1 < (M₀ : ℝ) := Nat.sub_one_lt_floor _
          have h2 : 1 ≤ η * (L : ℝ) := by
            have : 2 / η ≤ (L : ℝ) := by linarith only [hL_ge]
            have := mul_le_mul_of_nonneg_left this hη_pos.le
            have heq : η * (2 / η) = 2 := by field_simp [hη_pos.ne']
            linarith only [this, heq]
          linarith only [h1, h2]
        have hM0_lt_L : M₀ < L := by
          have h1 : (M₀ : ℝ) < (L : ℝ) := by
            have : p₀ - η < 1 := by linarith only [hp0_lt_1, hη_pos]
            calc (M₀ : ℝ) ≤ (p₀ - η) * (L : ℝ) := hM0_le_real
              _ < 1 * (L : ℝ) := mul_lt_mul_of_pos_right this (by exact_mod_cast (by omega : 0 < L))
              _ = (L : ℝ) := one_mul _
          exact_mod_cast h1
        have hM0_half : L ≤ 2 * M₀ := by
          have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
          have hmul : (1 / 2 : ℝ) * (L : ℝ) ≤ (p₀ - 2 * η) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right hη_half.le hL_posR.le
          have h1 : (L : ℝ) ≤ 2 * (M₀ : ℝ) := by linarith only [hmul, hM0_ge_real]
          exact_mod_cast h1
        have hM0_pos : 1 ≤ M₀ := by omega
        have hbin_le : binEntropy ((M₀ : ℝ) / (L : ℝ)) ≤ h₀ + δ := by
          apply hη_cont
          · rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < L))]
            exact hM0_ge_real
          · rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < L))]
            calc (M₀ : ℝ) ≤ (p₀ - η) * (L : ℝ) := hM0_le_real
              _ ≤ p₀ * (L : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hη_pos]) (Nat.cast_nonneg _)
        have hchoose_sum : (∑ M ∈ Finset.Icc M₀ L, Nat.choose L M : ℝ) ≤
            ((L : ℝ) + 1) * (S : ℝ) ^ (1 - δ') := by
          have h1 : (∑ M ∈ Finset.Icc M₀ L, Nat.choose L M : ℝ) ≤
              ((L : ℝ) + 1) * (Nat.choose L M₀ : ℝ) := by
            exact_mod_cast sum_Icc_choose_le L M₀ hM0_lt_L.le hM0_half
          have h2 : (Nat.choose L M₀ : ℝ) ≤
              Real.exp ((L : ℝ) * binEntropy ((M₀ : ℝ) / (L : ℝ)) * Real.log 2) :=
            choose_le_two_pow_binEntropy L M₀ hM0_pos hM0_lt_L
          have h3 : Real.exp ((L : ℝ) * binEntropy ((M₀ : ℝ) / (L : ℝ)) * Real.log 2) ≤
              Real.exp ((L : ℝ) * (h₀ + δ) * Real.log 2) := by
            apply Real.exp_le_exp.mpr
            apply mul_le_mul_of_nonneg_right _ hlog2_pos.le
            exact mul_le_mul_of_nonneg_left hbin_le (Nat.cast_nonneg _)
          have h4 : Real.exp ((L : ℝ) * (h₀ + δ) * Real.log 2) ≤ (S : ℝ) ^ (1 - δ') := by
            rw [Real.rpow_def_of_pos hS_posR]
            apply Real.exp_le_exp.mpr
            have hstep : (L : ℝ) * (h₀ + δ) * Real.log 2 ≤ (A_L * Real.log (S : ℝ)) * (h₀ + δ) * Real.log 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hL_le (by linarith only [hH_pos, hδ_pos])) hlog2_pos.le
            have heq : (A_L * Real.log (S : ℝ)) * (h₀ + δ) * Real.log 2 = Real.log (S : ℝ) * (1 - δ') := by
              dsimp only [A_L]; field_simp [hlog2_pos.ne', (by linarith only [hH_pos, hδ_pos] : h₀ + δ ≠ 0)]
            linarith only [hstep, heq]
          exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 (le_trans h3 h4)) (by positivity))
        have hL1_le : (L : ℝ) + 1 ≤ C_tail * (S : ℝ) ^ (δ' / 2) := by
          have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
          have hlog_δ : Real.log (S : ℝ) ≤ (2 / δ') * (S : ℝ) ^ (δ' / 2) := by
            have h := hlog_rpow (δ' / 2) (S : ℝ) (by positivity) hS_ge1
            simpa [one_div_div] using h
          have hrpow_ge1 : 1 ≤ (S : ℝ) ^ (δ' / 2) := Real.one_le_rpow hS_ge1 (by positivity)
          dsimp only [C_tail]
          calc (L : ℝ) + 1 ≤ A_L * Real.log (S : ℝ) + 1 := by linarith only [hL_le]
            _ ≤ A_L * ((2 / δ') * (S : ℝ) ^ (δ' / 2)) + 1 * (S : ℝ) ^ (δ' / 2) := by
                have hALm := mul_le_mul_of_nonneg_left hlog_δ hAL_pos.le
                linarith only [hALm, hrpow_ge1]
            _ = (A_L * (2 / δ') + 1) * (S : ℝ) ^ (δ' / 2) := by ring
        have hS4_lt : C_tail < (η / 2) * (S : ℝ) ^ (δ' / 2) := by
          have h1 : (2 * C_tail / η + 1) ^ (2 / δ') ≤ (S : ℝ) := by dsimp only [S₄] at hS_ge_S4; linarith only [hS_ge_S4]
          have h2 : ((2 * C_tail / η + 1) ^ (2 / δ')) ^ (δ' / 2) ≤ (S : ℝ) ^ (δ' / 2) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
          rw [← Real.rpow_mul (by positivity), show (2 / δ') * (δ' / 2) = 1 by field_simp [hδ'_pos.ne'],
            Real.rpow_one] at h2
          have h3 : 2 * C_tail / η < (S : ℝ) ^ (δ' / 2) := by linarith only [h2]
          have h4 := (div_lt_iff₀ hη_pos).mp h3
          linarith only [h4]
        have htail_lt : ((L : ℝ) * ∑ M ∈ Finset.Icc M₀ L, (Nat.choose L M : ℝ)) <
            (η / 2) * (L : ℝ) * (S : ℝ) := by
          have hrpow_mul : (S : ℝ) ^ (δ' / 2) * (S : ℝ) ^ (1 - δ') ≤ (S : ℝ) ^ (1 - δ' / 2) := by
            rw [← Real.rpow_add hS_posR]
            apply le_of_eq; congr 1; ring
          have hprod_S : (S : ℝ) ^ (δ' / 2) * (S : ℝ) ^ (1 - δ' / 2) = (S : ℝ) := by
            rw [← Real.rpow_add hS_posR, show δ' / 2 + (1 - δ' / 2) = 1 by ring, Real.rpow_one]
          have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
          calc (L : ℝ) * ∑ M ∈ Finset.Icc M₀ L, (Nat.choose L M : ℝ)
              ≤ (L : ℝ) * (((L : ℝ) + 1) * (S : ℝ) ^ (1 - δ')) :=
                  mul_le_mul_of_nonneg_left hchoose_sum hL_posR.le
            _ ≤ (L : ℝ) * ((C_tail * (S : ℝ) ^ (δ' / 2)) * (S : ℝ) ^ (1 - δ')) := by
                  apply mul_le_mul_of_nonneg_left _ hL_posR.le
                  exact mul_le_mul_of_nonneg_right hL1_le (by positivity)
            _ = (L : ℝ) * (C_tail * ((S : ℝ) ^ (δ' / 2) * (S : ℝ) ^ (1 - δ'))) := by ring
            _ ≤ (L : ℝ) * (C_tail * (S : ℝ) ^ (1 - δ' / 2)) := by
                  apply mul_le_mul_of_nonneg_left _ hL_posR.le
                  exact mul_le_mul_of_nonneg_left hrpow_mul hCtail_pos.le
            _ < (L : ℝ) * (((η / 2) * (S : ℝ) ^ (δ' / 2)) * (S : ℝ) ^ (1 - δ' / 2)) := by
                  apply mul_lt_mul_of_pos_left _ hL_posR
                  exact mul_lt_mul_of_pos_right hS4_lt (Real.rpow_pos_of_pos hS_posR _)
            _ = (η / 2) * (L : ℝ) * ((S : ℝ) ^ (δ' / 2) * (S : ℝ) ^ (1 - δ' / 2)) := by ring
            _ = (η / 2) * (L : ℝ) * (S : ℝ) := by rw [hprod_S]
        have hpig_cond : (M₀ - 1) * S + L * ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M < L * m := by
          have hpig_real : ((M₀ - 1 : ℕ) : ℝ) * (S : ℝ) +
              (L : ℝ) * ∑ M ∈ Finset.Icc M₀ L, (Nat.choose L M : ℝ) < (L : ℝ) * (m : ℝ) := by
            have hM0_sub : ((M₀ - 1 : ℕ) : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast Nat.sub_le M₀ 1
            have h1 : ((M₀ - 1 : ℕ) : ℝ) * (S : ℝ) ≤ (p₀ - η) * (L : ℝ) * (S : ℝ) := by
              calc ((M₀ - 1 : ℕ) : ℝ) * (S : ℝ) ≤ (M₀ : ℝ) * (S : ℝ) :=
                    mul_le_mul_of_nonneg_right hM0_sub hS_posR.le
                _ ≤ ((p₀ - η) * (L : ℝ)) * (S : ℝ) :=
                    mul_le_mul_of_nonneg_right hM0_le_real hS_posR.le
                _ = (p₀ - η) * (L : ℝ) * (S : ℝ) := by ring
            have h2 : (p₀ - η / 2) * (L : ℝ) * (S : ℝ) ≤ (L : ℝ) * (m : ℝ) := by
              have hLm := mul_le_mul_of_nonneg_left hm_lb (Nat.cast_nonneg L)
              linarith only [hLm]
            linarith only [h1, h2, htail_lt]
          have hpig_cast : (((M₀ - 1) * S + L * ∑ M ∈ Finset.Icc M₀ L, Nat.choose L M : ℕ) : ℝ) <
              ((L * m : ℕ) : ℝ) := by
            push_cast; exact hpig_real
          exact_mod_cast hpig_cast
        have hw_len : w.length = S := parityVec_length S x₀
        obtain ⟨t₁, t₂, ht1, ht2, hne, hsub_eq, hones_ge⟩ :=
          adversarial_weight_shell_entropy_pigeonhole.2 w L M₀ (by rw [hw_len]; exact hS)
            hM0_lt_L.le (by rwa [hw_len])
        rw [hw_len] at ht1 ht2
        set t₁' := (t₁ + L) % S
        set t₂' := (t₂ + L) % S
        have ht1' : t₁' < S := Nat.mod_lt _ hS
        have ht2' : t₂' < S := Nat.mod_lt _ hS
        have hne' : t₁' ≠ t₂' := add_mod_ne_add_mod t₁ t₂ L S ht1 ht2 hne
        set w_past := cyclicSubword w t₁ L
        have hP : w_past.length = L := cyclicSubword_length w t₁ L
        have hmod_cyc : ∀ a b, a % S = b % S → cyclicSubword w a L = cyclicSubword w b L := by
          intro a b hab
          unfold cyclicSubword
          congr 1; funext j
          rw [hw_len, Nat.add_mod, hab, ← Nat.add_mod]
        have hpast1 : cyclicSubword w (t₁' + L * S - L) L = w_past := by
          apply hmod_cyc
          rw [mod_sub_add_cancel_left t₁ L S hS, Nat.mod_eq_of_lt ht1]
        have hpast2 : cyclicSubword w (t₂' + L * S - L) L = w_past := by
          rw [hsub_eq]
          apply hmod_cyc
          rw [mod_sub_add_cancel_left t₂ L S hS, Nat.mod_eq_of_lt ht2]
        have hfut1 : cyclicSubword w t₁' 0 = [] := rfl
        have hfut2 : cyclicSubword w t₂' 0 = [] := rfl
        have hcol := distinct_cycle_states_bidirectional_collision_floor S x₀ L 0 t₁' t₂' x_max
          hS hx hcyc hprim ht1' ht2' hne' hx_max w_past [] hP rfl hpast1 hpast2 hfut1 hfut2
        have h3M0_lt : 3 ^ M₀ < x_max := by
          have h1 : 3 ^ M₀ ≤ 2 ^ 0 * 3 ^ shortcutOnes w_past := by
            rw [pow_zero, one_mul]; exact Nat.pow_le_pow_right (by decide) hones_ge
          exact lt_of_le_of_lt h1 (lt_of_lt_of_le hcol.1 hcol.2)
        have h3M0_ge : (1 / 3 : ℝ) * (S : ℝ) ^ α ≤ (3 : ℝ) ^ M₀ :=
          one_third_rpow_le_three_pow S L M₀ α p₀ η δ' h₀ δ L_real A_L
            hS rfl rfl rfl hH_pos hδ_pos hη_half hp0_lt_1 hη_pos
            hM0_ge_real (Nat.sub_one_lt_floor L_real).le hexp_ge_α
        have hxm_gt : (3 : ℝ) ^ M₀ < (x_max : ℝ) := by exact_mod_cast h3M0_lt
        have hc_le : c_ε ≤ 1 / 3 := min_le_left _ _
        have hc_mul : c_ε * (S : ℝ) ^ α ≤ (1 / 3 : ℝ) * (S : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right hc_le (by positivity)
        linarith only [h3M0_ge, hxm_gt, hc_mul]

/-! ## 5. Witt-Frobenius `(ZMod (2^k))[X]` Terras Equivalence Barrier -/

/-- **Witt-Frobenius `ZMod (2^k)` Polynomial Terras Equivalence Barrier:**
1. Over `ZMod (2^k)` for every `k : ℕ`, `(Polynomial.C 2 - Polynomial.X) ∣ P ↔ P.eval 2 = 0`.
2. On `wEvader65Short`, `shortcutWordDrift wEvader65Short % 2 = 1`, while `1915` obeys
   `(2 : ℤ)^13 ∣ ((3^41 - 2^65) * 1915 + d65)` and `¬ ((2 : ℤ)^14 ∣ ((3^41 - 2^65) * 1915 + d65))`. -/
theorem witt_frobenius_mod_two_pow_terras_equivalence_barrier :
    (∀ (k : ℕ) (P : Polynomial (ZMod (2 ^ k))),
      (Polynomial.C (2 : ZMod (2 ^ k)) - Polynomial.X) ∣ P ↔ P.eval 2 = 0) ∧
    shortcutWordDrift wEvader65Short % 2 = 1 ∧
    (2 : ℤ) ^ 13 ∣ (((3 : ℤ) ^ 41 - (2 : ℤ) ^ 65) * 1915 +
      (shortcutWordDrift wEvader65Short : ℤ)) ∧
    ¬ ((2 : ℤ) ^ 14 ∣ (((3 : ℤ) ^ 41 - (2 : ℤ) ^ 65) * 1915 +
      (shortcutWordDrift wEvader65Short : ℤ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k P
    have hneg : -(Polynomial.C (2 : ZMod (2 ^ k)) - Polynomial.X) =
        Polynomial.X - Polynomial.C (2 : ZMod (2 ^ k)) := by ring
    rw [← neg_dvd, hneg, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
  · have hd : shortcutWordDrift wEvader65Short = (fastOnesDrift wEvader65Short).2 :=
      (congrArg Prod.snd (fastOnesDrift_eq wEvader65Short)).symm
    rw [hd]; decide
  · have hd : shortcutWordDrift wEvader65Short = (fastOnesDrift wEvader65Short).2 :=
      (congrArg Prod.snd (fastOnesDrift_eq wEvader65Short)).symm
    rw [hd]; set_option exponentiation.threshold 256 in decide
  · have hd : shortcutWordDrift wEvader65Short = (fastOnesDrift wEvader65Short).2 :=
      (congrArg Prod.snd (fastOnesDrift_eq wEvader65Short)).symm
    rw [hd]; set_option exponentiation.threshold 256 in decide

end CollatzAnalytic.BidirectionalSubwordCollisionVise

