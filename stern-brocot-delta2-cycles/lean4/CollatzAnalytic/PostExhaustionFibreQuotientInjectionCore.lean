/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ThreeBlockSwapHypercubeCore
import CollatzAnalytic.AboveValleyFiberAmplificationCore

/-!
# Post-Exhaustion Dyadic Box Closure, Carry-Quotient Injection, & Bilinear Split (`Track 31B`)

Formalises the exact algebraic mechanics of strict-ballot preimages beyond bit exhaustion `K`:
1. **`boxSeed_mem_dyadic_shell_and_iterShortcut_eq`:** `100%` containment of `ballotWords K` and
   `fiberFinset3 K w₀` seeds `boxSeed K w ∈ [2 ^ K, 2 ^ (K + 1))`, injectivity of `boxSeed K`,
   exact `K`-step evaluation `iterShortcut K (boxSeed K w) = postExhaustionState K w`, and strict-valley
   preservation across `[1, K]`.
2. **`carry_quotient_swap_injection_identity`:** exact `ℤ`-valued Carry-Quotient Identity for every
   `10 → 01` swap `(postExhaustionState K w' : ℤ) - w = 3 ^ (A - a_i - 1) * carryQuotient K w i ≠ 0`
   with `¬ ((3 : ℤ) ∣ carryQuotient K w i)`.
3. **`active_pair_hypercube_postExhaustionState_injOn` & `active_triple_block_three_states_distinct`:**
   exact `3`-adic valuation separation proving `postExhaustionState K` is injective across every full
   `2 ^ m` disjoint active-pair hypercube `fiberFinset K w₀` and pairwise distinct across all `3`
   local states of every active `3`-block.
4. **`moderate_overhang_post_exhaustion_bilinear_split`:** exact `(K, M)` bilinear reduction of
   post-exhaustion lifts `L_big = K + M` (`1 ≤ M`) to `x₀ = boxSeed K w_pre` paired with
   `2 ^ M ∣ 3 ^ A_suf * postExhaustionState K w_pre + wordC M w_suf`.
-/

namespace CollatzAnalytic.PostExhaustionFibreQuotientInjectionCore

open scoped BigOperators
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.SharpEntropyCarryAndTilt
open CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapHypercubeCore
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.AboveValleyFiberAmplificationCore

private instance instNeZeroTwoPowPEFQ (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Canonical Dyadic Shell Lift `boxSeed` & `postExhaustionState` -/

/-- Canonical seed in `[2 ^ K, 2 ^ (K + 1))` realising parity word `w : Fin K → Bool`. -/
noncomputable def boxSeed (K : ℕ) (w : Fin K → Bool) : ℕ :=
  2 ^ K + (wordLift K (extendWord K w)).val

/-- Exact post-exhaustion iterate `iterShortcut K (boxSeed K w)` after exhausting the `K`-bit word `w`. -/
noncomputable def postExhaustionState (K : ℕ) (w : Fin K → Bool) : ℕ :=
  (3 ^ onesTotal K (extendWord K w) * boxSeed K w + wordC K (extendWord K w)) / 2 ^ K

/-- Exact integer carry quotient produced by swapping adjacent bits `i, i + 1` (`10 → 01`) in `w`. -/
noncomputable def carryQuotient (K : ℕ) (w : Fin K → Bool) (i : ℕ) : ℤ :=
  ((3 : ℤ) ^ (onesTotal i (extendWord K w) + 1) *
      ((boxSeed K (fun j => flipAdjPair i (extendWord K w) j.1) : ℤ) - (boxSeed K w : ℤ)) +
    (2 : ℤ) ^ i) / (2 : ℤ) ^ K

/-- Concatenated `ℕ → Bool` word formed by a length-`K` prefix and a length-`M` suffix. -/
def concatWord (K M : ℕ) (w_pre : Fin K → Bool) (w_suf : Fin M → Bool) : ℕ → Bool :=
  fun j => if j < K then extendWord K w_pre j else extendWord M w_suf (j - K)

/-- `3`-block replacement of block `r` (`3 * r + 2 < K`) by `(b₀, b₁, b₂)`. -/
def setTripleBits (K r : ℕ) (b₀ b₁ b₂ : Bool) (w : Fin K → Bool) : Fin K → Bool :=
  fun j =>
    if j.1 = 3 * r then b₀
    else if j.1 = 3 * r + 1 then b₁
    else if j.1 = 3 * r + 2 then b₂
    else w j

lemma boxSeed_ge_pow (K : ℕ) (w : Fin K → Bool) : 2 ^ K ≤ boxSeed K w :=
  Nat.le_add_right _ _

lemma boxSeed_lt_pow_succ (K : ℕ) (w : Fin K → Bool) : boxSeed K w < 2 ^ (K + 1) := by
  unfold boxSeed
  have hlt : (wordLift K (extendWord K w)).val < 2 ^ K := ZMod.val_lt _
  rw [pow_succ, mul_two]; omega

lemma boxSeed_injective (K : ℕ) : Function.Injective (boxSeed K) := by
  intro w₁ w₂ heq
  unfold boxSeed at heq
  have hval : (wordLift K (extendWord K w₁)).val = (wordLift K (extendWord K w₂)).val := by omega
  exact wordLift_inj K (ZMod.val_injective (2 ^ K) hval)

lemma two_pow_dvd_postExhaustion_num (K : ℕ) (w : Fin K → Bool) :
    2 ^ K ∣ 3 ^ onesTotal K (extendWord K w) * boxSeed K w + wordC K (extendWord K w) := by
  have hb : ((boxSeed K w : ℕ) : ZMod (2 ^ K)) =
      ((wordLift K (extendWord K w)).val : ZMod (2 ^ K)) := by
    unfold boxSeed; rw [Nat.cast_add, ZMod.natCast_self, zero_add]
  have hz : ((3 ^ onesTotal K (extendWord K w) * boxSeed K w + wordC K (extendWord K w) : ℕ) :
      ZMod (2 ^ K)) = 0 := by
    rw [Nat.cast_add, Nat.cast_mul, hb, ← Nat.cast_mul, ← Nat.cast_add]
    exact wordLift_linear_eq_zero K (extendWord K w)
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

lemma two_pow_mul_postExhaustionState (K : ℕ) (w : Fin K → Bool) :
    2 ^ K * postExhaustionState K w =
      3 ^ onesTotal K (extendWord K w) * boxSeed K w + wordC K (extendWord K w) :=
  Nat.mul_div_cancel' (two_pow_dvd_postExhaustion_num K w)

private lemma wordLift_eq_natCast_of_two_pow_dvd {L : ℕ} (u : ℕ → Bool) (n : ℕ)
    (hdvd : 2 ^ L ∣ 3 ^ onesTotal L u * n + wordC L u) :
    wordLift L u = (n : ZMod (2 ^ L)) := by
  have hlin1 := wordLift_linear_eq_zero L u
  have hlin2 : ((3 ^ onesTotal L u * n + wordC L u : ℕ) : ZMod (2 ^ L)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hlin1 hlin2
  rw [ZMod.natCast_zmod_val] at hlin1
  have hdiff : (3 : ZMod (2 ^ L)) ^ onesTotal L u * (wordLift L u - (n : ZMod (2 ^ L))) = 0 := by
    linear_combination hlin1 - hlin2
  have hmul := congrArg ((inv3ZMod L) ^ onesTotal L u * ·) hdiff
  rw [← mul_assoc, mul_comm ((inv3ZMod L) ^ _), inv3_pow_cancel, one_mul, mul_zero] at hmul
  exact sub_eq_zero.mp hmul

/-- Prefix shortcut trajectory identity deduced directly from any exact `2 ^ L` lift divisibility. -/
lemma iterShortcut_prefix_eq_of_two_pow_dvd {L : ℕ} (u : ℕ → Bool) (n : ℕ)
    (hdvd : 2 ^ L ∣ 3 ^ onesTotal L u * n + wordC L u) :
    ∀ t ≤ L, 2 ^ t * iterShortcut t n = 3 ^ onesTotal t u * n + wordC t u := by
  have hwl : wordLift L u = (n : ZMod (2 ^ L)) := wordLift_eq_natCast_of_two_pow_dvd u n hdvd
  intro t ht
  induction t with
  | zero => simp [iterShortcut, onesTotal, wordC]
  | succ k ih =>
    have hk_eq := ih (Nat.le_of_succ_le ht)
    have hstep_dvd : 2 ^ (k + 1) ∣ 3 ^ onesTotal (k + 1) u * n + wordC (k + 1) u := by
      have hlin := wordLift_linear_eq_zero (k + 1) u
      have hcast : wordLift (k + 1) u = (n : ZMod (2 ^ (k + 1))) := by
        rw [← wordLift_prefix_cast ht u, hwl, map_natCast]
      have hcast_val : ((wordLift (k + 1) u).val : ZMod (2 ^ (k + 1))) = (n : ZMod (2 ^ (k + 1))) := by
        rw [ZMod.natCast_zmod_val, hcast]
      rw [Nat.cast_add, Nat.cast_mul, hcast_val, ← Nat.cast_mul, ← Nat.cast_add] at hlin
      exact (ZMod.natCast_eq_zero_iff _ _).mp hlin
    have h2pos : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
    rw [iterShortcut_succ_right, onesTotal_succ, wordC_succ]
    cases huk : u k with
    | false =>
      rw [onesTotal_succ, wordC_succ, huk] at hstep_dvd
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hstep_dvd ⊢
      have hd2k : 2 ^ k * 2 ∣ 2 ^ k * iterShortcut k n := by rw [hk_eq, ← pow_succ]; exact hstep_dvd
      have h2dvd : 2 ∣ iterShortcut k n := (Nat.mul_dvd_mul_iff_left h2pos).mp hd2k
      have hs : shortcutStep (iterShortcut k n) = iterShortcut k n / 2 := by
        simp [shortcutStep, Nat.dvd_iff_mod_eq_zero.mp h2dvd]
      rw [hs, pow_succ, mul_assoc, Nat.mul_div_cancel' h2dvd, hk_eq]
    | true =>
      rw [onesTotal_succ, wordC_succ, huk] at hstep_dvd
      simp only [↓reduceIte] at hstep_dvd ⊢
      have hstep_fac : 3 ^ (onesTotal k u + 1) * n + (3 * wordC k u + 2 ^ k) =
          2 ^ k * (3 * iterShortcut k n + 1) := by
        calc 3 ^ (onesTotal k u + 1) * n + (3 * wordC k u + 2 ^ k)
            = 3 * (3 ^ onesTotal k u * n + wordC k u) + 2 ^ k := by rw [pow_succ]; ring
          _ = 3 * (2 ^ k * iterShortcut k n) + 2 ^ k := by rw [hk_eq]
          _ = 2 ^ k * (3 * iterShortcut k n + 1) := by ring
      rw [hstep_fac] at hstep_dvd
      have hd2k : 2 ^ k * 2 ∣ 2 ^ k * (3 * iterShortcut k n + 1) := by rwa [← pow_succ]
      have h2dvd : 2 ∣ 3 * iterShortcut k n + 1 := (Nat.mul_dvd_mul_iff_left h2pos).mp hd2k
      have hs : shortcutStep (iterShortcut k n) = (3 * iterShortcut k n + 1) / 2 := by
        simp [shortcutStep, show iterShortcut k n % 2 ≠ 0 by omega]
      rw [hs, pow_succ, mul_assoc, Nat.mul_div_cancel' h2dvd, ← hstep_fac]

/-- **Box Closure, Injectivity, & Exact `K`-Step Evaluation:**
every strict-ballot word `w ∈ ballotWords K` maps injectively via `boxSeed K` into `[2 ^ K, 2 ^ (K + 1))`,
satisfies `iterShortcut K (boxSeed K w) = postExhaustionState K w`, and strictly increases across `[1, K]`. -/
theorem boxSeed_mem_dyadic_shell_and_iterShortcut_eq (K : ℕ) (w₀ : Fin K → Bool) :
    (∀ w : Fin K → Bool, boxSeed K w ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1))) ∧
    ((fiberFinset3 K w₀).image (boxSeed K)).card = (fiberFinset3 K w₀).card ∧
    (∀ w : Fin K → Bool,
      2 ^ K * postExhaustionState K w = 3 ^ onesTotal K (extendWord K w) * boxSeed K w + wordC K (extendWord K w) ∧
      iterShortcut K (boxSeed K w) = postExhaustionState K w) ∧
    (∀ w ∈ ballotWords K, ∀ t : Fin K, boxSeed K w < iterShortcut (t.1 + 1) (boxSeed K w)) := by
  refine ⟨fun w => Finset.mem_Ico.mpr ⟨boxSeed_ge_pow K w, boxSeed_lt_pow_succ K w⟩, ?_, ?_, ?_⟩
  · exact Finset.card_image_of_injective _ (boxSeed_injective K)
  · intro w
    have hmul := two_pow_mul_postExhaustionState K w
    have hpre := iterShortcut_prefix_eq_of_two_pow_dvd (extendWord K w) (boxSeed K w)
      (two_pow_dvd_postExhaustion_num K w) K le_rfl
    exact ⟨hmul, Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) K) (hpre.trans hmul.symm)⟩
  · intro w hw t
    have hpow := (Finset.mem_filter.mp hw).2 t
    simp only [Nat.mul_one] at hpow
    have hpre := iterShortcut_prefix_eq_of_two_pow_dvd (extendWord K w) (boxSeed K w)
      (two_pow_dvd_postExhaustion_num K w) (t.1 + 1) t.2
    have hseed_pos : 1 ≤ boxSeed K w := le_trans (Nat.one_le_pow K 2 (by decide)) (boxSeed_ge_pow K w)
    exact Nat.lt_of_mul_lt_mul_left (by rw [hpre]; nlinarith [hpow, hseed_pos])

/-! ## 2. `3`-Adic Separation Helper & Carry-Quotient Injection Identity -/

private lemma three_pow_not_dvd_two_pow_mul (v k m : ℕ) (hm : ¬ (3 ∣ m)) :
    ¬ ((3 : ℤ) ^ (v + 1) ∣ (3 : ℤ) ^ v * (m : ℤ) * (2 : ℤ) ^ k) := by
  intro hdvd
  rw [pow_succ] at hdvd
  have h3v_pos : (3 : ℤ) ^ v ≠ 0 := by positivity
  have hdvd' : (3 : ℤ) ∣ (m : ℤ) * (2 : ℤ) ^ k := by
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q, mul_left_cancel₀ h3v_pos ?_⟩
    calc (3 : ℤ) ^ v * ((m : ℤ) * (2 : ℤ) ^ k) = (3 : ℤ) ^ v * (m : ℤ) * (2 : ℤ) ^ k := by ring
      _ = (3 : ℤ) ^ v * 3 * q := hq
      _ = (3 : ℤ) ^ v * (3 * q) := by ring
  have hnat : 3 ∣ m * 2 ^ k := Int.ofNat_dvd.mp (by simpa using hdvd')
  have hp3 : Nat.Prime 3 := by decide
  rcases hp3.dvd_mul.mp hnat with hdm | hdp
  · exact hm hdm
  · exact (by decide : ¬ (3 ∣ 2)) (hp3.dvd_of_dvd_pow hdp)

private lemma postExhaustionState_ne_of_wordC_mod3 {K v : ℕ} {w₁ w₂ : Fin K → Bool}
    (hA : onesTotal K (extendWord K w₁) = onesTotal K (extendWord K w₂))
    (hv : v + 1 ≤ onesTotal K (extendWord K w₁))
    (hndvd : ¬ ((3 : ℤ) ^ (v + 1) ∣ (wordC K (extendWord K w₂) : ℤ) - (wordC K (extendWord K w₁) : ℤ))) :
    postExhaustionState K w₁ ≠ postExhaustionState K w₂ := by
  intro heq
  have hm1 := two_pow_mul_postExhaustionState K w₁
  have hm2 := two_pow_mul_postExhaustionState K w₂
  rw [← heq, ← hA] at hm2
  have h1z : ((2 ^ K * postExhaustionState K w₁ : ℕ) : ℤ) =
      ((3 ^ onesTotal K (extendWord K w₁) * boxSeed K w₂ + wordC K (extendWord K w₂) : ℕ) : ℤ) :=
    congrArg Nat.cast hm2
  have h2z : ((2 ^ K * postExhaustionState K w₁ : ℕ) : ℤ) =
      ((3 ^ onesTotal K (extendWord K w₁) * boxSeed K w₁ + wordC K (extendWord K w₁) : ℕ) : ℤ) :=
    congrArg Nat.cast hm1
  push_cast at h1z h2z
  have hsub : (3 : ℤ) ^ onesTotal K (extendWord K w₁) * ((boxSeed K w₂ : ℤ) - (boxSeed K w₁ : ℤ)) +
      ((wordC K (extendWord K w₂) : ℤ) - (wordC K (extendWord K w₁) : ℤ)) = 0 := by
    linear_combination -h1z + h2z
  rcases pow_dvd_pow (3 : ℤ) hv with ⟨q, hq⟩
  apply hndvd
  refine ⟨-(q * ((boxSeed K w₂ : ℤ) - (boxSeed K w₁ : ℤ))), ?_⟩
  linear_combination hsub - ((boxSeed K w₂ : ℤ) - (boxSeed K w₁ : ℤ)) * hq

private lemma onesTotal_split_index {K p : ℕ} (u : ℕ → Bool) (hp : p + 1 < K)
    (hup : u p = true) (hup1 : u (p + 1) = false) :
    onesTotal K u = onesTotal p u + 1 + onesAfter K u (p + 1) := by
  have h2 := onesTotal_append (p + 2) (K - (p + 2)) u
  rw [show p + 2 + (K - (p + 2)) = K by omega] at h2
  have ho2 : onesTotal (p + 2) u = onesTotal p u + 1 := by
    rw [onesTotal_succ, onesTotal_succ, hup, hup1]; simp
  have ho_after : onesTotal (K - (p + 2)) (fun k => u (k + (p + 2))) = onesAfter K u (p + 1) := by
    unfold onesTotal onesAfter
    refine Finset.card_bij (fun k _ => k + (p + 2)) ?_ (fun _ _ _ _ h => by omega) ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hk.2⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hj
      refine ⟨j - (p + 2), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      simpa [show j - (p + 2) + (p + 2) = j by omega] using hj.2
  rw [h2, ho2, ho_after]

/-- **Post-Exhaustion Carry-Quotient Swap-Injection Identity:**
for every adjacent `10 → 01` flip `w → w'` at `(i, i + 1)` (`i + 1 < K`),
`2 ^ K ∣ 3 ^ (a_i + 1) * (boxSeed w' - boxSeed w) + 2 ^ i`, `3 ∤ carryQuotient K w i`, and
`(postExhaustionState K w' : ℤ) - (postExhaustionState K w : ℤ) = 3 ^ (A - a_i - 1) * carryQuotient K w i ≠ 0`. -/
theorem carry_quotient_swap_injection_identity {K i : ℕ} (hi : i + 1 < K) (w : Fin K → Bool)
    (hw_t : w ⟨i, by omega⟩ = true) (hw_f : w ⟨i + 1, hi⟩ = false) :
    let w' : Fin K → Bool := fun j => flipAdjPair i (extendWord K w) j.1
    let A := onesTotal K (extendWord K w)
    let a_i := onesTotal i (extendWord K w)
    onesTotal K (extendWord K w') = A ∧
    a_i + 1 ≤ A ∧
    ((2 : ℤ) ^ K ∣ (3 : ℤ) ^ (a_i + 1) * ((boxSeed K w' : ℤ) - (boxSeed K w : ℤ)) + (2 : ℤ) ^ i) ∧
    carryQuotient K w i ≠ 0 ∧
    ¬ ((3 : ℤ) ∣ carryQuotient K w i) ∧
    (postExhaustionState K w' : ℤ) - (postExhaustionState K w : ℤ) =
      (3 : ℤ) ^ (A - a_i - 1) * carryQuotient K w i ∧
    postExhaustionState K w' ≠ postExhaustionState K w := by
  intro w' A a_i
  have hext_w' : extendWord K w' = flipAdjPair i (extendWord K w) := by
    funext j; by_cases hjK : j < K
    · simp only [extendWord, hjK, ↓reduceDIte, w']
    · simp only [extendWord, hjK, ↓reduceDIte, flipAdjPair,
        show j ≠ i by omega, show j ≠ i + 1 by omega, ↓reduceIte]
  have hwt : extendWord K w i = true := by simp [extendWord, show i < K by omega, hw_t]
  have hwf : extendWord K w (i + 1) = false := by simp [extendWord, hi, hw_f]
  have hstep := adjacent_pair_flip_wordC_and_two_adic_lift_step K 0 i (extendWord K w)
    hi hwt hwf (boxSeed K w) (boxSeed K w') (two_pow_dvd_postExhaustion_num K w)
    (hext_w' ▸ two_pow_dvd_postExhaustion_num K w')
  have htot : onesTotal K (extendWord K w') = A := by rw [hext_w']; exact hstep.1
  have ho_split : A = a_i + 1 + onesAfter K (extendWord K w) (i + 1) :=
    onesTotal_split_index (extendWord K w) hi hwt hwf
  have ha_le : a_i + 1 ≤ A := by omega
  have hoa_eq : onesAfter K (extendWord K w) (i + 1) = A - a_i - 1 := by omega
  have hwordC_eq : wordC K (extendWord K w') = wordC K (extendWord K w) + 3 ^ (A - a_i - 1) * 2 ^ i := by
    rw [hext_w', hstep.2.2.1, hoa_eq]
  have hm1 := two_pow_mul_postExhaustionState K w
  have hm2 := two_pow_mul_postExhaustionState K w'
  have hlin_z : (2 : ℤ) ^ K * ((postExhaustionState K w' : ℤ) - (postExhaustionState K w : ℤ)) =
      (3 : ℤ) ^ (A - a_i - 1) *
        ((3 : ℤ) ^ (a_i + 1) * ((boxSeed K w' : ℤ) - (boxSeed K w : ℤ)) + (2 : ℤ) ^ i) := by
    have h1z : ((2 ^ K * postExhaustionState K w' : ℕ) : ℤ) =
        ((3 ^ A * boxSeed K w' + (wordC K (extendWord K w) + 3 ^ (A - a_i - 1) * 2 ^ i) : ℕ) : ℤ) := by
      rw [← hwordC_eq, ← htot]; exact congrArg Nat.cast hm2
    have h2z : ((2 ^ K * postExhaustionState K w : ℕ) : ℤ) =
        ((3 ^ A * boxSeed K w + wordC K (extendWord K w) : ℕ) : ℤ) := congrArg Nat.cast hm1
    have hpow3 : (3 : ℤ) ^ A = (3 : ℤ) ^ (A - a_i - 1) * (3 : ℤ) ^ (a_i + 1) := by
      rw [← pow_add, show A - a_i - 1 + (a_i + 1) = A by omega]
    push_cast at h1z h2z ⊢
    linear_combination h1z - h2z + ((boxSeed K w' : ℤ) - (boxSeed K w : ℤ)) * hpow3
  have hcop0 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have hcop : IsCoprime ((2 : ℤ) ^ K) ((3 : ℤ) ^ (A - a_i - 1)) := hcop0.pow
  have hdvd_cq : (2 : ℤ) ^ K ∣
      (3 : ℤ) ^ (a_i + 1) * ((boxSeed K w' : ℤ) - (boxSeed K w : ℤ)) + (2 : ℤ) ^ i :=
    hcop.dvd_of_dvd_mul_left ⟨(postExhaustionState K w' : ℤ) - (postExhaustionState K w : ℤ), hlin_z.symm⟩
  have hcq_mul : (2 : ℤ) ^ K * carryQuotient K w i =
      (3 : ℤ) ^ (a_i + 1) * ((boxSeed K w' : ℤ) - (boxSeed K w : ℤ)) + (2 : ℤ) ^ i :=
    Int.mul_ediv_cancel' hdvd_cq
  have hndvd3_cq : ¬ ((3 : ℤ) ∣ carryQuotient K w i) := by
    intro h3cq
    have h3mul : (3 : ℤ) ∣ (2 : ℤ) ^ K * carryQuotient K w i := dvd_mul_of_dvd_right h3cq _
    rw [hcq_mul] at h3mul
    have h3two : (3 : ℤ) ∣ (2 : ℤ) ^ i :=
      (Int.dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self (3 : ℤ) (by omega)) _)).mp h3mul
    exact (by decide : ¬ (3 ∣ 2)) ((by decide : Nat.Prime 3).dvd_of_dvd_pow (Int.ofNat_dvd.mp (by simpa using h3two)))
  have hcq_ne0 : carryQuotient K w i ≠ 0 := fun h0 => hndvd3_cq (h0 ▸ dvd_zero 3)
  have hdiff_eq : (postExhaustionState K w' : ℤ) - (postExhaustionState K w : ℤ) =
      (3 : ℤ) ^ (A - a_i - 1) * carryQuotient K w i := by
    apply mul_left_cancel₀ (by positivity : (2 : ℤ) ^ K ≠ 0)
    rw [hlin_z, ← hcq_mul]; ring
  have hstate_ne : postExhaustionState K w' ≠ postExhaustionState K w := by
    intro heq
    have hzero : (3 : ℤ) ^ (A - a_i - 1) * carryQuotient K w i = 0 := by rw [← hdiff_eq, heq, sub_self]
    rcases mul_eq_zero.mp hzero with h30 | hcq0
    · exact (by positivity : (3 : ℤ) ^ (A - a_i - 1) ≠ 0) h30
    · exact hcq_ne0 hcq0
  exact ⟨htot, ha_le, hdvd_cq, hcq_ne0, hndvd3_cq, hdiff_eq, hstate_ne⟩

/-! ## 3. Full `2 ^ m` Active-Pair Hypercube & Active `3`-Block Injectivity -/

private lemma wordC_applySubFlips_int {K : ℕ} (w₀ : Fin K → Bool)
    (hw0_even : ∀ r ∈ activePairSet K w₀, w₀ ⟨2 * r.1, by omega⟩ = true)
    (hw0_odd : ∀ r ∈ activePairSet K w₀, w₀ ⟨2 * r.1 + 1, by omega⟩ = false)
    {T : Finset (Fin (K / 2))} (hT : T ⊆ activePairSet K w₀) :
    onesTotal K (extendWord K (applySubFlips K w₀ T)) = onesTotal K (extendWord K w₀) ∧
    (wordC K (extendWord K (applySubFlips K w₀ T)) : ℤ) =
      (wordC K (extendWord K w₀) : ℤ) +
        ∑ r ∈ T, (3 : ℤ) ^ (onesTotal K (extendWord K w₀) - pairOnesBefore K w₀ r.1 - 1) *
          (2 : ℤ) ^ (2 * r.1) := by
  induction T using Finset.induction_on with
  | empty => simp [applySubFlips_empty]
  | insert r T hrT ih =>
    have hTsub : T ⊆ activePairSet K w₀ := Finset.Subset.trans (Finset.subset_insert r T) hT
    have ihT := ih hTsub
    have hr_act : r ∈ activePairSet K w₀ := hT (Finset.mem_insert_self r T)
    let u := applySubFlips K w₀ T
    let u' := applySubFlips K w₀ (insert r T)
    have hr_p1 : 2 * r.1 + 1 < K := by omega
    have hu_even : extendWord K u (2 * r.1) = true := by
      simp only [extendWord, show 2 * r.1 < K by omega, ↓reduceDIte, u]
      rw [show (⟨2 * r.1, by omega⟩ : Fin K) = ⟨2 * r.1, by omega⟩ from rfl, applySubFlips_even]
      simp only [hrT, ↓reduceIte]; exact hw0_even r hr_act
    have hu_odd : extendWord K u (2 * r.1 + 1) = false := by
      simp only [extendWord, hr_p1, ↓reduceDIte, u]
      rw [show (⟨2 * r.1 + 1, hr_p1⟩ : Fin K) = ⟨2 * r.1 + 1, by omega⟩ from rfl, applySubFlips_odd]
      simp only [hrT, ↓reduceIte]; exact hw0_odd r hr_act
    have hflip_eq : extendWord K u' = flipAdjPair (2 * r.1) (extendWord K u) := by
      funext i; by_cases hiK : i < K
      · simp only [extendWord, hiK, ↓reduceDIte, u', u, flipAdjPair]
        by_cases hi1 : i = 2 * r.1
        · subst hi1; simp only [↓reduceIte, applySubFlips_even, Finset.mem_insert_self]
          exact hw0_odd r hr_act
        · by_cases hi2 : i = 2 * r.1 + 1
          · subst hi2; simp only [hi1, ↓reduceIte, applySubFlips_odd, Finset.mem_insert_self]
            exact hw0_even r hr_act
          · simp only [hi1, hi2, ↓reduceIte]
            by_cases hidiv : i / 2 < K / 2
            · let r' : Fin (K / 2) := ⟨i / 2, hidiv⟩
              have hr'_ne : r' ≠ r := fun h => by
                have hv := congrArg Fin.val h; change i / 2 = r.1 at hv; omega
              by_cases himod : i % 2 = 0
              · rw [show (⟨i, hiK⟩ : Fin K) = ⟨2 * r'.1, by dsimp [r']; omega⟩ from Fin.ext (by dsimp [r']; omega),
                  applySubFlips_even, applySubFlips_even]
                by_cases hmem : r' ∈ T <;> simp [hmem, hr'_ne]
              · rw [show (⟨i, hiK⟩ : Fin K) = ⟨2 * r'.1 + 1, by dsimp [r']; omega⟩ from Fin.ext (by dsimp [r']; omega),
                  applySubFlips_odd, applySubFlips_odd]
                by_cases hmem : r' ∈ T <;> simp [hmem, hr'_ne]
            · have htail : 2 * (K / 2) ≤ (⟨i, hiK⟩ : Fin K).1 := by dsimp; omega
              rw [applySubFlips_tail w₀ (insert r T) htail, applySubFlips_tail w₀ T htail]
      · simp only [extendWord, hiK, ↓reduceDIte, flipAdjPair,
          show i ≠ 2 * r.1 by omega, show i ≠ 2 * r.1 + 1 by omega, ↓reduceIte]
    have hstep := adjacent_pair_flip_wordC_and_two_adic_lift_step K 0 (2 * r.1) (extendWord K u)
      hr_p1 hu_even hu_odd (boxSeed K u) (boxSeed K u')
      (two_pow_dvd_postExhaustion_num K u) (hflip_eq ▸ two_pow_dvd_postExhaustion_num K u')
    have htot' : onesTotal K (extendWord K u') = onesTotal K (extendWord K w₀) := by
      rw [hflip_eq, hstep.1, ihT.1]
    have ho_split := onesTotal_split_index (extendWord K u) hr_p1 hu_even hu_odd
    have hpb : onesTotal (2 * r.1) (extendWord K u) = pairOnesBefore K w₀ r.1 :=
      pairOnesBefore_applySubFlips K w₀ T (by omega)
    have hoa : onesAfter K (extendWord K u) (2 * r.1 + 1) =
        onesTotal K (extendWord K w₀) - pairOnesBefore K w₀ r.1 - 1 := by
      rw [ihT.1, hpb] at ho_split; omega
    have hwc_eq : (wordC K (extendWord K u') : ℤ) =
        (wordC K (extendWord K u) : ℤ) +
          (3 : ℤ) ^ (onesTotal K (extendWord K w₀) - pairOnesBefore K w₀ r.1 - 1) * (2 : ℤ) ^ (2 * r.1) := by
      have hnat : wordC K (extendWord K u') =
          wordC K (extendWord K u) + 3 ^ (onesTotal K (extendWord K w₀) - pairOnesBefore K w₀ r.1 - 1) * 2 ^ (2 * r.1) := by
        rw [hflip_eq, hstep.2.2.1, hoa]
      rw [hnat]; push_cast; rfl
    refine ⟨htot', ?_⟩
    rw [Finset.sum_insert hrT, hwc_eq, ihT.2]; ring

/-- **Full `2 ^ m` Active-Pair Hypercube Post-Exhaustion Injection:**
for every canonical word `w₀ ∈ canonBallotWords K`, `postExhaustionState K` is injective across
`fiberFinset K w₀`, yielding `((fiberFinset K w₀).image (postExhaustionState K)).card = 2 ^ (activePairSet K w₀).card`. -/
theorem active_pair_hypercube_postExhaustionState_injOn {K : ℕ} {w₀ : Fin K → Bool}
    (hw₀ : w₀ ∈ canonBallotWords K) :
    Set.InjOn (postExhaustionState K) ↑(fiberFinset K w₀) ∧
    ((fiberFinset K w₀).image (postExhaustionState K)).card = 2 ^ (activePairSet K w₀).card := by
  have hcanon : canonWord K w₀ = w₀ := (Finset.mem_filter.mp hw₀).2
  have hw0_even : ∀ r ∈ activePairSet K w₀, w₀ ⟨2 * r.1, by omega⟩ = true := by
    intro r hr; rw [← hcanon]; exact canonWord_mem_active_even w₀ hr
  have hw0_odd : ∀ r ∈ activePairSet K w₀, w₀ ⟨2 * r.1 + 1, by omega⟩ = false := by
    intro r hr; rw [← hcanon]; exact canonWord_mem_active_odd w₀ hr
  have hinj_on : Set.InjOn (postExhaustionState K) ↑(fiberFinset K w₀) := by
    intro u₁ hu₁ u₂ hu₂ heq_state
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₁) with ⟨T₁, hT₁p, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₂) with ⟨T₂, hT₂p, rfl⟩
    have hT₁ : T₁ ⊆ activePairSet K w₀ := Finset.mem_powerset.mp hT₁p
    have hT₂ : T₂ ⊆ activePairSet K w₀ := Finset.mem_powerset.mp hT₂p
    by_contra hne_u
    have hne_T : T₁ ≠ T₂ := fun h => hne_u (by rw [h])
    let D : Finset (Fin (K / 2)) := (T₁ \ T₂) ∪ (T₂ \ T₁)
    have hD_ne : D.Nonempty := by
      by_contra hDe
      rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
        Finset.sdiff_eq_empty_iff_subset] at hDe
      exact hne_T (Finset.Subset.antisymm hDe.1 hDe.2)
    let r_max := D.max' hD_ne
    have hr_max_mem : r_max ∈ D := Finset.max'_mem D hD_ne
    have hr_max_act : r_max ∈ activePairSet K w₀ := by
      rcases Finset.mem_union.mp hr_max_mem with hm | hm
      · exact hT₁ (Finset.mem_sdiff.mp hm).1
      · exact hT₂ (Finset.mem_sdiff.mp hm).1
    have hr_act_spec := hr_max_act
    rw [activePairSet, Finset.mem_filter] at hr_act_spec
    obtain ⟨h2r_p1, hpow_gt, _⟩ := (isActivePairB_iff K w₀ r_max.1).mp hr_act_spec.2
    let A := onesTotal K (extendWord K w₀)
    let b := pairOnesBefore K w₀ r_max.1
    have hb_pos : 1 ≤ b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      dsimp [b] at hb0; rw [hb0, pow_zero] at hpow_gt
      have hge1 : 1 ≤ 2 ^ (2 * r_max.1 + 1) := Nat.one_le_pow _ 2 (by decide)
      omega
    have hsplit_max := onesTotal_split_index (extendWord K w₀) h2r_p1
      (by simp [extendWord, show 2 * r_max.1 < K by omega, hw0_even r_max hr_max_act])
      (by simp [extendWord, h2r_p1, hw0_odd r_max hr_max_act])
    have hb1_le_A : b + 1 ≤ A := by dsimp [A, b, pairOnesBefore]; omega
    let v := A - b - 1
    have hv1_le_A : v + 1 ≤ A := by omega
    have hc1 := wordC_applySubFlips_int w₀ hw0_even hw0_odd hT₁
    have hc2 := wordC_applySubFlips_int w₀ hw0_even hw0_odd hT₂
    have hwc_lt_dvd : ∀ r ∈ D, r < r_max →
        (3 : ℤ) ^ (v + 1) ∣ (3 : ℤ) ^ (A - pairOnesBefore K w₀ r.1 - 1) * (2 : ℤ) ^ (2 * r.1) := by
      intro r hrD hr_lt
      have hr_act : r ∈ activePairSet K w₀ := by
        rcases Finset.mem_union.mp hrD with hm | hm
        · exact hT₁ (Finset.mem_sdiff.mp hm).1
        · exact hT₂ (Finset.mem_sdiff.mp hm).1
      have h2r_le : 2 * r.1 + 1 ≤ 2 * r_max.1 := by have : r.1 < r_max.1 := hr_lt; omega
      have hp_lt : pairOnesBefore K w₀ r.1 + 1 ≤ b := by
        dsimp [b, pairOnesBefore]
        have h1 : onesTotal (2 * r.1 + 1) (extendWord K w₀) = onesTotal (2 * r.1) (extendWord K w₀) + 1 := by
          rw [onesTotal_succ]
          simp [extendWord, show 2 * r.1 < K by omega, hw0_even r hr_act]
        rw [← h1]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h2r_le))
      exact dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) (by omega)) _
    let term : Fin (K / 2) → ℤ := fun r =>
      (3 : ℤ) ^ (A - pairOnesBefore K w₀ r.1 - 1) * (2 : ℤ) ^ (2 * r.1)
    have hsplit1 : (∑ r ∈ T₁, term r) = (∑ r ∈ T₁ \ T₂, term r) + ∑ r ∈ T₁ ∩ T₂, term r := by
      have h := (Finset.sum_sdiff (Finset.inter_subset_left : T₁ ∩ T₂ ⊆ T₁) (f := term)).symm
      rwa [show T₁ \ (T₁ ∩ T₂) = T₁ \ T₂ by ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto] at h
    have hsplit2 : (∑ r ∈ T₂, term r) = (∑ r ∈ T₂ \ T₁, term r) + ∑ r ∈ T₁ ∩ T₂, term r := by
      have h := (Finset.sum_sdiff (Finset.inter_subset_right : T₁ ∩ T₂ ⊆ T₂) (f := term)).symm
      rwa [show T₂ \ (T₁ ∩ T₂) = T₂ \ T₁ by ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto] at h
    have hrest_dvd : ∀ S : Finset (Fin (K / 2)), S ⊆ D → r_max ∉ S → (3 : ℤ) ^ (v + 1) ∣ ∑ r ∈ S, term r :=
      fun S hSD hnmem => Finset.dvd_sum fun r hrS =>
        hwc_lt_dvd r (hSD hrS) (lt_of_le_of_ne (Finset.le_max' D r (hSD hrS)) fun heq => hnmem (heq ▸ hrS))
    have hndvd_term : ¬ ((3 : ℤ) ^ (v + 1) ∣ term r_max) := by
      simpa [term, v, A, b] using three_pow_not_dvd_two_pow_mul v (2 * r_max.1) 1 (by decide)
    have hdiff_sub : (wordC K (extendWord K (applySubFlips K w₀ T₂)) : ℤ) -
        (wordC K (extendWord K (applySubFlips K w₀ T₁)) : ℤ) =
        (∑ r ∈ T₂ \ T₁, term r) - ∑ r ∈ T₁ \ T₂, term r := by
      rw [hc2.2, hc1.2, hsplit2, hsplit1]; ring
    have hndvd_wc : ¬ ((3 : ℤ) ^ (v + 1) ∣
        (wordC K (extendWord K (applySubFlips K w₀ T₂)) : ℤ) -
          (wordC K (extendWord K (applySubFlips K w₀ T₁)) : ℤ)) := by
      rw [hdiff_sub]; intro htot_dvd
      rcases Finset.mem_union.mp hr_max_mem with hm1 | hm2
      · have hd := dvd_sub (dvd_sub (hrest_dvd _ Finset.subset_union_right
            (fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hm1).1))
          (hrest_dvd _ (Finset.Subset.trans (Finset.erase_subset _ _) Finset.subset_union_left)
            (Finset.notMem_erase _ _))) htot_dvd
        exact hndvd_term (by
          rw [show ((∑ r ∈ T₂ \ T₁, term r) - ∑ r ∈ (T₁ \ T₂).erase r_max, term r) -
            ((∑ r ∈ T₂ \ T₁, term r) - ∑ r ∈ T₁ \ T₂, term r) = term r_max by
              rw [← Finset.add_sum_erase (T₁ \ T₂) term hm1]; ring] at hd; exact hd)
      · have hd := dvd_add (dvd_sub htot_dvd (hrest_dvd _ (Finset.Subset.trans
            (Finset.erase_subset _ _) Finset.subset_union_right) (Finset.notMem_erase _ _)))
          (hrest_dvd _ Finset.subset_union_left
            (fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hm2).1))
        exact hndvd_term (by
          rw [show ((∑ r ∈ T₂ \ T₁, term r) - ∑ r ∈ T₁ \ T₂, term r) -
            (∑ r ∈ (T₂ \ T₁).erase r_max, term r) + (∑ r ∈ T₁ \ T₂, term r) = term r_max by
              rw [← Finset.add_sum_erase (T₂ \ T₁) term hm2]; ring] at hd; exact hd)
    exact postExhaustionState_ne_of_wordC_mod3 (by rw [hc1.1, hc2.1])
      (by rw [hc1.1]; exact hv1_le_A) hndvd_wc heq_state
  refine ⟨hinj_on, ?_⟩
  rw [Finset.card_image_of_injOn hinj_on]
  unfold fiberFinset
  rw [Finset.card_image_of_injOn (applySubFlips_injOn_active K w₀ hw0_even hw0_odd), Finset.card_powerset]

lemma lt_of_isActiveTripleB {K r : ℕ} {w : Fin K → Bool} (h : isActiveTripleB K w r = true) :
    3 * r + 2 < K := by
  by_cases h3 : 3 * r + 2 < K
  · exact h3
  · exfalso; unfold isActiveTripleB at h; simp [h3] at h

private lemma extendWord_setTripleBits_mid {K r : ℕ} (hr : 3 * r + 2 < K) (w : Fin K → Bool)
    (b₀ b₁ b₂ : Bool) :
    extendWord K (setTripleBits K r b₀ b₁ b₂ w) (0 + 3 * r) = b₀ ∧
    extendWord K (setTripleBits K r b₀ b₁ b₂ w) (1 + 3 * r) = b₁ ∧
    extendWord K (setTripleBits K r b₀ b₁ b₂ w) (2 + 3 * r) = b₂ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [extendWord, show 3 * r < K by omega, setTripleBits]
  · rw [show 1 + 3 * r = 3 * r + 1 by omega]
    simp [extendWord, show 3 * r + 1 < K by omega, setTripleBits]
  · rw [show 2 + 3 * r = 3 * r + 2 by omega]
    simp [extendWord, show 3 * r + 2 < K by omega, setTripleBits]

private lemma onesTotal_three_block_eq {u : ℕ → Bool} {b₀ b₁ b₂ : Bool}
    (h0 : u 0 = b₀) (h1 : u 1 = b₁) (h2 : u 2 = b₂) :
    onesTotal 3 u = (if b₀ then 1 else 0) + (if b₁ then 1 else 0) + (if b₂ then 1 else 0) := by
  rw [show 3 = 0 + 1 + 1 + 1 by decide, onesTotal_succ, onesTotal_succ, onesTotal_succ]
  simp only [onesTotal, Finset.range_zero, Finset.filter_empty, Finset.card_empty, zero_add, h0, h1, h2]

private lemma extendWord_setTripleBits_out {K r j : ℕ} (w : Fin K → Bool) (b₀ b₁ b₂ : Bool)
    (hj0 : j ≠ 3 * r) (hj1 : j ≠ 3 * r + 1) (hj2 : j ≠ 3 * r + 2) :
    extendWord K (setTripleBits K r b₀ b₁ b₂ w) j = extendWord K w j := by
  by_cases hjK : j < K <;> simp [extendWord, hjK, setTripleBits, hj0, hj1, hj2]

private lemma onesTotal_setTripleBits {K r : ℕ} (hr : 3 * r + 2 < K) (w : Fin K → Bool)
    (b₀ b₁ b₂ : Bool) :
    onesTotal K (extendWord K (setTripleBits K r b₀ b₁ b₂ w)) =
      tripleOnesBefore K w r + ((if b₀ then 1 else 0) + (if b₁ then 1 else 0) + (if b₂ then 1 else 0)) +
        onesTotal (K - (3 * r + 3)) (fun j => extendWord K w (j + (3 * r + 3))) := by
  let u := setTripleBits K r b₀ b₁ b₂ w
  have h1 := onesTotal_append (3 * r + 3) (K - (3 * r + 3)) (extendWord K u)
  have h2 := onesTotal_append (3 * r) 3 (extendWord K u)
  rw [show 3 * r + 3 + (K - (3 * r + 3)) = K by omega] at h1
  have hpre : onesTotal (3 * r) (extendWord K u) = tripleOnesBefore K w r :=
    onesTotal_congr fun j hj => extendWord_setTripleBits_out w b₀ b₁ b₂ (by omega) (by omega) (by omega)
  have hsuf : onesTotal (K - (3 * r + 3)) (fun j => extendWord K u (j + (3 * r + 3))) =
      onesTotal (K - (3 * r + 3)) (fun j => extendWord K w (j + (3 * r + 3))) :=
    onesTotal_congr fun j _ => extendWord_setTripleBits_out w b₀ b₁ b₂ (by omega) (by omega) (by omega)
  rcases extendWord_setTripleBits_mid hr w b₀ b₁ b₂ with ⟨h0, h1', h2'⟩
  rw [h1, h2, hpre, hsuf, onesTotal_three_block_eq h0 h1' h2']

private lemma wordC_setTripleBits_diff {K r : ℕ} (hr : 3 * r + 2 < K) (w : Fin K → Bool)
    (b₀ b₁ b₂ c₀ c₁ c₂ : Bool)
    (hs : (if b₀ then 1 else 0) + (if b₁ then 1 else 0) + (if b₂ then 1 else 0) =
        (if c₀ then 1 else 0) + (if c₁ then 1 else 0) + (if c₂ then 1 else 0)) :
    let u := setTripleBits K r b₀ b₁ b₂ w
    let v := setTripleBits K r c₀ c₁ c₂ w
    let A_hi := onesTotal (K - (3 * r + 3)) (fun j => extendWord K w (j + (3 * r + 3)))
    (wordC K (extendWord K v) : ℤ) - (wordC K (extendWord K u) : ℤ) =
      (3 : ℤ) ^ A_hi * (2 : ℤ) ^ (3 * r) *
        ((wordC 3 (fun j => match j with | 0 => c₀ | 1 => c₁ | _ => c₂) : ℤ) -
          (wordC 3 (fun j => match j with | 0 => b₀ | 1 => b₁ | _ => b₂) : ℤ)) := by
  intro u v A_hi
  have h1v := wordC_append (3 * r + 3) (K - (3 * r + 3)) (extendWord K v)
  have h1u := wordC_append (3 * r + 3) (K - (3 * r + 3)) (extendWord K u)
  rw [show 3 * r + 3 + (K - (3 * r + 3)) = K by omega] at h1v h1u
  have hsuf_eq : ∀ d₀ d₁ d₂ : Bool,
      onesTotal (K - (3 * r + 3)) (fun j => extendWord K (setTripleBits K r d₀ d₁ d₂ w) (j + (3 * r + 3))) = A_hi :=
    fun d₀ d₁ d₂ => onesTotal_congr fun j _ => extendWord_setTripleBits_out w d₀ d₁ d₂ (by omega) (by omega) (by omega)
  have hCsuf_eq : wordC (K - (3 * r + 3)) (fun j => extendWord K v (j + (3 * r + 3))) =
      wordC (K - (3 * r + 3)) (fun j => extendWord K u (j + (3 * r + 3))) :=
    wordC_congr fun j _ => by
      rw [extendWord_setTripleBits_out w c₀ c₁ c₂ (by omega) (by omega) (by omega),
        extendWord_setTripleBits_out w b₀ b₁ b₂ (by omega) (by omega) (by omega)]
  have hCpre_eq : wordC (3 * r) (extendWord K v) = wordC (3 * r) (extendWord K u) :=
    wordC_congr fun j hj => by
      rw [extendWord_setTripleBits_out w c₀ c₁ c₂ (by omega) (by omega) (by omega),
        extendWord_setTripleBits_out w b₀ b₁ b₂ (by omega) (by omega) (by omega)]
  have hmid_congr : ∀ d₀ d₁ d₂ : Bool, ∀ j < 3,
      extendWord K (setTripleBits K r d₀ d₁ d₂ w) (j + 3 * r) =
        (match j with | 0 => d₀ | 1 => d₁ | _ => d₂) := by
    intro d₀ d₁ d₂ j hj
    rcases extendWord_setTripleBits_mid hr w d₀ d₁ d₂ with ⟨h0, h1', h2'⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> assumption
  have hAmid : onesTotal 3 (fun j => extendWord K v (j + 3 * r)) =
      onesTotal 3 (fun j => extendWord K u (j + 3 * r)) := by
    rcases extendWord_setTripleBits_mid hr w c₀ c₁ c₂ with ⟨hc0, hc1, hc2⟩
    rcases extendWord_setTripleBits_mid hr w b₀ b₁ b₂ with ⟨hb0, hb1, hb2⟩
    rw [onesTotal_three_block_eq hc0 hc1 hc2, onesTotal_three_block_eq hb0 hb1 hb2, hs]
  rw [hsuf_eq c₀ c₁ c₂, wordC_append (3 * r) 3 (extendWord K v), hAmid, hCsuf_eq, hCpre_eq,
    wordC_congr (hmid_congr c₀ c₁ c₂)] at h1v
  rw [hsuf_eq b₀ b₁ b₂, wordC_append (3 * r) 3 (extendWord K u), wordC_congr (hmid_congr b₀ b₁ b₂)] at h1u
  have h1vz : ((wordC K (extendWord K v) : ℕ) : ℤ) = _ := congrArg Nat.cast h1v
  have h1uz : ((wordC K (extendWord K u) : ℕ) : ℤ) = _ := congrArg Nat.cast h1u
  push_cast at h1vz h1uz
  linear_combination h1vz - h1uz

/-- **Active `3`-Block Local State Injection:**
on every active `3`-block `r` (`isActiveTripleB K w r = true`), all three local block permutations
produce three pairwise distinct `postExhaustionState K` values. -/
theorem active_triple_block_three_states_distinct {K r : ℕ} (w : Fin K → Bool)
    (hact : isActiveTripleB K w r = true) :
    3 * r + 2 < K ∧
    let h3 := lt_of_isActiveTripleB hact
    let u01 := setTripleBits K r true false false w
    let u02 := setTripleBits K r false true false w
    let u03 := setTripleBits K r false false true w
    let u21 := setTripleBits K r true true false w
    let u22 := setTripleBits K r true false true w
    let u23 := setTripleBits K r false true true w
    ((if w ⟨3 * r, by omega⟩ then 1 else 0) + (if w ⟨3 * r + 1, by omega⟩ then 1 else 0) +
      (if w ⟨3 * r + 2, h3⟩ then 1 else 0) = 1 →
      postExhaustionState K u01 ≠ postExhaustionState K u02 ∧
      postExhaustionState K u01 ≠ postExhaustionState K u03 ∧
      postExhaustionState K u02 ≠ postExhaustionState K u03) ∧
    ((if w ⟨3 * r, by omega⟩ then 1 else 0) + (if w ⟨3 * r + 1, by omega⟩ then 1 else 0) +
      (if w ⟨3 * r + 2, h3⟩ then 1 else 0) = 2 →
      postExhaustionState K u21 ≠ postExhaustionState K u22 ∧
      postExhaustionState K u21 ≠ postExhaustionState K u23 ∧
      postExhaustionState K u22 ≠ postExhaustionState K u23) := by
  have h3 := lt_of_isActiveTripleB hact
  unfold isActiveTripleB at hact
  simp only [h3, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hact
  refine ⟨h3, ?_⟩
  intro _ u01 u02 u03 u21 u22 u23
  set a := tripleOnesBefore K w r
  set A_hi := onesTotal (K - (3 * r + 3)) (fun j => extendWord K w (j + (3 * r + 3)))
  have hwc01 : wordC 3 (fun j => match j with | 0 => true | 1 => false | _ => false) = 1 := by decide
  have hwc02 : wordC 3 (fun j => match j with | 0 => false | 1 => true | _ => false) = 2 := by decide
  have hwc03 : wordC 3 (fun j => match j with | 0 => false | 1 => false | _ => true) = 4 := by decide
  have hwc21 : wordC 3 (fun j => match j with | 0 => true | 1 => true | _ => false) = 5 := by decide
  have hwc22 : wordC 3 (fun j => match j with | 0 => true | 1 => false | _ => true) = 7 := by decide
  have hwc23 : wordC 3 (fun j => match j with | 0 => false | 1 => true | _ => true) = 10 := by decide
  have hndvd_1 : ∀ d₁ d₂ m : ℕ, (d₂ : ℤ) - (d₁ : ℤ) = (m : ℤ) → ¬ (3 ∣ m) →
      ¬ ((3 : ℤ) ^ (A_hi + 1) ∣ (3 : ℤ) ^ A_hi * (2 : ℤ) ^ (3 * r) * ((d₂ : ℤ) - (d₁ : ℤ))) := by
    intro d₁ d₂ m hmd hm; rw [hmd, show (3 : ℤ) ^ A_hi * (2 : ℤ) ^ (3 * r) * (m : ℤ) =
      (3 : ℤ) ^ A_hi * (m : ℤ) * (2 : ℤ) ^ (3 * r) by ring]
    exact three_pow_not_dvd_two_pow_mul A_hi (3 * r) m hm
  have hndvd_3 : ∀ d₁ d₂ : ℕ, (d₂ : ℤ) - (d₁ : ℤ) = 3 →
      ¬ ((3 : ℤ) ^ (A_hi + 1 + 1) ∣ (3 : ℤ) ^ A_hi * (2 : ℤ) ^ (3 * r) * ((d₂ : ℤ) - (d₁ : ℤ))) := by
    intro d₁ d₂ hmd; rw [hmd, show (3 : ℤ) ^ A_hi * (2 : ℤ) ^ (3 * r) * (3 : ℤ) =
      (3 : ℤ) ^ (A_hi + 1) * ((1 : ℕ) : ℤ) * (2 : ℤ) ^ (3 * r) by rw [pow_succ]; push_cast; ring]
    exact three_pow_not_dvd_two_pow_mul (A_hi + 1) (3 * r) 1 (by decide)
  refine ⟨fun hs1 => ?_, fun hs2 => ?_⟩
  · have ha_ge2 : 2 ≤ a := by
      rcases hact with ⟨_, hpow⟩ | ⟨hs, _⟩
      · by_contra hlt
        have hp3 : 3 ^ a ≤ 3 := calc 3 ^ a ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 3 := by decide
        have hp2 : 4 ≤ 2 ^ (3 * r + 2) := calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (3 * r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · omega
    have hA_eq12 : onesTotal K (extendWord K u01) = onesTotal K (extendWord K u02) := by
      rw [onesTotal_setTripleBits h3, onesTotal_setTripleBits h3]; rfl
    have hA_eq13 : onesTotal K (extendWord K u01) = onesTotal K (extendWord K u03) := by
      rw [onesTotal_setTripleBits h3, onesTotal_setTripleBits h3]; rfl
    have hA_eq23 : onesTotal K (extendWord K u02) = onesTotal K (extendWord K u03) := by
      rw [onesTotal_setTripleBits h3, onesTotal_setTripleBits h3]; rfl
    have hA_ge : A_hi + 2 ≤ onesTotal K (extendWord K u01) := by
      rw [onesTotal_setTripleBits h3]; change a + (1 + 0 + 0) + A_hi ≥ A_hi + 2; omega
    have hA_ge2 : A_hi + 1 ≤ onesTotal K (extendWord K u02) := by rw [← hA_eq12]; omega
    refine ⟨?_, ?_, ?_⟩
    · refine postExhaustionState_ne_of_wordC_mod3 (v := A_hi) hA_eq12 (by omega) ?_
      rw [wordC_setTripleBits_diff h3 w true false false false true false rfl, hwc01, hwc02]
      exact hndvd_1 1 2 1 (by norm_num) (by decide)
    · refine postExhaustionState_ne_of_wordC_mod3 (v := A_hi + 1) hA_eq13 hA_ge ?_
      rw [wordC_setTripleBits_diff h3 w true false false false false true rfl, hwc01, hwc03]
      exact hndvd_3 1 4 (by norm_num)
    · refine postExhaustionState_ne_of_wordC_mod3 (v := A_hi) hA_eq23 hA_ge2 ?_
      rw [wordC_setTripleBits_diff h3 w false true false false false true rfl, hwc02, hwc03]
      exact hndvd_1 2 4 2 (by norm_num) (by decide)
  · have ha_ge1 : 1 ≤ a := by
      rcases hact with ⟨hs, _⟩ | ⟨_, hpow⟩
      · omega
      · by_contra hlt
        have ha0 : a = 0 := by omega
        have hp2 : 2 ≤ 2 ^ (3 * r + 1) := calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (3 * r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [ha0, pow_zero] at hpow; omega
    have hA_eq12 : onesTotal K (extendWord K u21) = onesTotal K (extendWord K u22) := by
      rw [onesTotal_setTripleBits h3, onesTotal_setTripleBits h3]; rfl
    have hA_eq13 : onesTotal K (extendWord K u21) = onesTotal K (extendWord K u23) := by
      rw [onesTotal_setTripleBits h3, onesTotal_setTripleBits h3]; rfl
    have hA_eq23 : onesTotal K (extendWord K u22) = onesTotal K (extendWord K u23) := by
      rw [onesTotal_setTripleBits h3, onesTotal_setTripleBits h3]; rfl
    have hA_ge : A_hi + 2 ≤ onesTotal K (extendWord K u21) := by
      rw [onesTotal_setTripleBits h3]; change a + (1 + 1 + 0) + A_hi ≥ A_hi + 2; omega
    have hA_ge2 : A_hi + 2 ≤ onesTotal K (extendWord K u22) := by rw [← hA_eq12]; exact hA_ge
    refine ⟨?_, ?_, ?_⟩
    · refine postExhaustionState_ne_of_wordC_mod3 (v := A_hi) hA_eq12 (by omega) ?_
      rw [wordC_setTripleBits_diff h3 w true true false true false true rfl, hwc21, hwc22]
      exact hndvd_1 5 7 2 (by norm_num) (by decide)
    · refine postExhaustionState_ne_of_wordC_mod3 (v := A_hi) hA_eq13 (by omega) ?_
      rw [wordC_setTripleBits_diff h3 w true true false false true true rfl, hwc21, hwc23]
      exact hndvd_1 5 10 5 (by norm_num) (by decide)
    · refine postExhaustionState_ne_of_wordC_mod3 (v := A_hi + 1) hA_eq23 hA_ge2 ?_
      rw [wordC_setTripleBits_diff h3 w true false true false true true rfl, hwc22, hwc23]
      exact hndvd_3 7 10 (by norm_num)

/-! ## 4. Moderate-Overhang Post-Exhaustion Bilinear Equation (`L_big = K + M`) -/

/-- **Moderate-Overhang Post-Exhaustion Bilinear Split (`L_big = K + M`, `1 ≤ M`):**
a dyadic-shell seed `x₀ ∈ [2 ^ K, 2 ^ (K + 1))` follows the concatenated word `concatWord K M w_pre w_suf`
if and only if `x₀ = boxSeed K w_pre` AND `2 ^ M ∣ 3 ^ A_suf * postExhaustionState K w_pre + wordC M w_suf`,
in which case `2 ^ M * iterShortcut (K + M) x₀` matches that exact suffix numerator. -/
theorem moderate_overhang_post_exhaustion_bilinear_split (K M : ℕ) (_hM : 1 ≤ M)
    (w_pre : Fin K → Bool) (w_suf : Fin M → Bool) (x₀ : ℕ) (hx₀ : x₀ ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1))) :
    let W := concatWord K M w_pre w_suf
    let A_suf := onesTotal M (extendWord M w_suf)
    (2 ^ (K + M) ∣ 3 ^ onesTotal (K + M) W * x₀ + wordC (K + M) W ↔
      x₀ = boxSeed K w_pre ∧
      2 ^ M ∣ 3 ^ A_suf * postExhaustionState K w_pre + wordC M (extendWord M w_suf)) ∧
    (x₀ = boxSeed K w_pre →
      2 ^ M ∣ 3 ^ A_suf * postExhaustionState K w_pre + wordC M (extendWord M w_suf) →
      2 ^ M * iterShortcut (K + M) x₀ =
        3 ^ A_suf * postExhaustionState K w_pre + wordC M (extendWord M w_suf)) := by
  intro W A_suf
  let A_pre := onesTotal K (extendWord K w_pre)
  have hshift : (fun k => W (k + K)) = extendWord M w_suf := by
    funext k; simp only [W, concatWord, show ¬(k + K < K) by omega, ↓reduceIte, show k + K - K = k by omega]
  have hpre_eq : ∀ k < K, W k = extendWord K w_pre k := fun k hk => by simp [W, concatWord, hk]
  have htot_W : onesTotal (K + M) W = A_pre + A_suf := by
    rw [onesTotal_append K M W, hshift, onesTotal_congr hpre_eq]
  have hwc_W : wordC (K + M) W = 3 ^ A_suf * wordC K (extendWord K w_pre) + 2 ^ K * wordC M (extendWord M w_suf) := by
    rw [wordC_append K M W, hshift, wordC_congr hpre_eq]
  have heq_fac : 3 ^ onesTotal (K + M) W * boxSeed K w_pre + wordC (K + M) W =
      2 ^ K * (3 ^ A_suf * postExhaustionState K w_pre + wordC M (extendWord M w_suf)) := by
    rw [htot_W, hwc_W]
    calc 3 ^ (A_pre + A_suf) * boxSeed K w_pre +
          (3 ^ A_suf * wordC K (extendWord K w_pre) + 2 ^ K * wordC M (extendWord M w_suf))
        = 3 ^ A_suf * (3 ^ A_pre * boxSeed K w_pre + wordC K (extendWord K w_pre)) +
            2 ^ K * wordC M (extendWord M w_suf) := by rw [pow_add]; ring
      _ = 3 ^ A_suf * (2 ^ K * postExhaustionState K w_pre) +
            2 ^ K * wordC M (extendWord M w_suf) := by rw [← two_pow_mul_postExhaustionState K w_pre]
      _ = 2 ^ K * (3 ^ A_suf * postExhaustionState K w_pre + wordC M (extendWord M w_suf)) := by ring
  have hbox_cond : 2 ^ (K + M) ∣ 3 ^ onesTotal (K + M) W * boxSeed K w_pre + wordC (K + M) W ↔
      2 ^ M ∣ 3 ^ A_suf * postExhaustionState K w_pre + wordC M (extendWord M w_suf) := by
    rw [heq_fac, pow_add]
    exact Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 2) K)
  refine ⟨?_, ?_⟩
  · constructor
    · intro hdvd
      have hdvd_k : 2 ^ K ∣ 3 ^ A_suf * (3 ^ A_pre * x₀ + wordC K (extendWord K w_pre)) := by
        rw [htot_W, hwc_W, pow_add] at hdvd
        have hdvd_tot := dvd_trans (dvd_mul_right (2 ^ K) (2 ^ M)) hdvd
        have heq_split : 3 ^ (A_pre + A_suf) * x₀ +
            (3 ^ A_suf * wordC K (extendWord K w_pre) + 2 ^ K * wordC M (extendWord M w_suf)) =
            3 ^ A_suf * (3 ^ A_pre * x₀ + wordC K (extendWord K w_pre)) +
              2 ^ K * wordC M (extendWord M w_suf) := by rw [pow_add]; ring
        rw [heq_split] at hdvd_tot
        exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp hdvd_tot
      have hcop : Nat.Coprime (2 ^ K) (3 ^ A_suf) := (by decide : Nat.Coprime 2 3).pow K A_suf
      have hdvd_pre : 2 ^ K ∣ 3 ^ A_pre * x₀ + wordC K (extendWord K w_pre) :=
        hcop.dvd_of_dvd_mul_left hdvd_k
      have hmod_eq : (wordLift K (extendWord K w_pre)).val = x₀ % 2 ^ K := by
        have hv := congrArg ZMod.val (wordLift_eq_natCast_of_two_pow_dvd (extendWord K w_pre) x₀ hdvd_pre)
        rwa [ZMod.val_natCast] at hv
      have hbounds := Finset.mem_Ico.mp hx₀
      have hdiv_eq : x₀ / 2 ^ K = 1 := by
        refine Nat.div_eq_of_lt_le (by linarith [hbounds.1]) ?_
        have hp2 : 2 ^ (K + 1) = (1 + 1) * 2 ^ K := by rw [pow_succ]; ring
        exact hp2 ▸ hbounds.2
      have hx_box : x₀ = boxSeed K w_pre := by
        unfold boxSeed; rw [hmod_eq]
        have hdm := Nat.div_add_mod x₀ (2 ^ K)
        rw [hdiv_eq, mul_one] at hdm
        exact hdm.symm
      rw [hx_box] at hdvd
      exact ⟨hx_box, hbox_cond.mp hdvd⟩
    · rintro ⟨rfl, hdvdM⟩
      exact hbox_cond.mpr hdvdM
  · intro hx_box hdvdM
    subst hx_box
    have hpre := iterShortcut_prefix_eq_of_two_pow_dvd W (boxSeed K w_pre) (hbox_cond.mpr hdvdM) (K + M) le_rfl
    rw [heq_fac, pow_add, mul_assoc] at hpre
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) K) hpre

end CollatzAnalytic.PostExhaustionFibreQuotientInjectionCore

-- APAF Bioinformatics | PostExhaustionFibreQuotientInjectionCore.lean | Approved | 2026-12-11
