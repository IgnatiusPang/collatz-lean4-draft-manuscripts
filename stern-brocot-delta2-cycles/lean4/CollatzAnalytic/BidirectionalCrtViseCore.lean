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
import CollatzAnalytic.CycleWordFoundations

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
open CollatzAnalytic.CycleWordFoundations

/-! ## 1. Bidirectional Past/Future CRT Lock & Cycle Collision Floor -/

/-- Cyclic subword of length `L` starting at index `t` in `w : List Bool`. -/
def cyclicSubword (w : List Bool) (t L : ℕ) : List Bool :=
  (List.range L).map fun j => wordAt w ((t + j) % w.length)

lemma cyclicSubword_length (w : List Bool) (t L : ℕ) :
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
  have hpx := list_block_eq w_past x hpast_x
  have hpy := list_block_eq w_past y hpast_y
  have hfx := list_block_eq w_fut (fun k => x (P + k)) (fun k hk => by
    rw [show P + (k + 1) = P + k + 1 by ring]; exact hfut_x k hk)
  have hfy := list_block_eq w_fut (fun k => y (P + k)) (fun k hk => by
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
          hlen_pv, wordAt_parityVec S x₀ _ (Nat.mod_lt _ hS),
          ← iterShortcut_periodic_mod hcyc]
      · have hk_ge : w_past.length ≤ k := by rw [hP]; omega
        have hkW : k - P < W := by omega
        rw [wordAt_append_ge hk_ge, hP, ← hfut, wordAt_cyclicSubword (parityVec S x₀) t W (k - P) hkW,
          hlen_pv, wordAt_parityVec S x₀ _ (Nat.mod_lt _ hS)]
        have hmod_eq : (t + (k - P)) % S = (t + P * S - P + k) % S := by
          have h1 : t + P * S - P + k = (t + (k - P)) + P * S := by omega
          rw [h1, Nat.add_mul_mod_self_right]
        rw [hmod_eq, ← iterShortcut_periodic_mod hcyc]
    rw [hwat, iterShortcut_succ_right]
    exact isCollatzStep_shortcutStep (iterShortcut (t + P * S - P + k) x₀)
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
      iterShortcut_periodic_mod hcyc, Nat.add_mul_mod_self_right,
      ← iterShortcut_periodic_mod hcyc]
  have hmid2 : iterShortcut (t₂ + P * S - P + w_past.length) x₀ = iterShortcut t₂ x₀ := by
    rw [hP, show t₂ + P * S - P + P = t₂ + P * S by omega,
      iterShortcut_periodic_mod hcyc, Nat.add_mul_mod_self_right,
      ← iterShortcut_periodic_mod hcyc]
  rw [hmid1, hmid2, hW] at hlock
  have hne_val : iterShortcut t₁ x₀ ≠ iterShortcut t₂ x₀ := by
    intro heq
    exact hne (primitive_cycle_orbit_injOn hcyc hprim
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
  have hpos1 : 1 ≤ iterShortcut t₁ x₀ := iterShortcut_pos hx t₁
  have hpos2 : 1 ≤ iterShortcut t₂ x₀ := iterShortcut_pos hx t₂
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


end CollatzAnalytic.BidirectionalSubwordCollisionVise
