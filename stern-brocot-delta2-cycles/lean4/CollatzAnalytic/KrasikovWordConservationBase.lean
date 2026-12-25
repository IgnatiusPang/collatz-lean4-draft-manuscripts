/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.KrasikovTwoMapWordExpansionBase
import CollatzAnalytic.KrasikovMultiplicativeConvolutionBase

/-!
# Exact `n`-Step Parity-Word Adjoint Identity & `k₀`-Independent Conservation (`#652` Base 1)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) theorems valid for **every odd prime `p ≥ 3`**,
every `c : ℤ` with `¬ (p ∣ c)`, every `α > 0`, every `μ > 0`, every `k₀ ≥ 1`, and every exact
projective two-map eigenmeasure `σ`:

1. `wordLiftState` and `wordShellFinset`: exact `n`-step forward lift `F_w : G_{k₀} → S_w`
   with injectivity, affine congruence `2^|w| F_w(u) ≡ p^{|w|₁} u + C_p^{(c)}(w) (mod p^{k₀+|w|₁})`,
   and exact image equality `F_w(G_{k₀}) = S_w`.
2. `wordShellMass_k_independent`: projective invariance of shell mass `σ(S_w)`.
3. `sigma_eq_wordLift_sum`: exact `n`-step pointwise word-adjoint identity.
4. `wordShell_conservation`: `k₀`-independent weighted word-shell probability conservation.
5. `sigma_wordLift_le`: single-word cylinder upper bound.
6. `twoMapCollatzIter_adjoint_eq`: exact `n`-step adjoint moment equality.
-/

namespace CollatzAnalytic.KrasikovWordConservationBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovTwoMapWordExpansionBase
open CollatzAnalytic.KrasikovMultiplicativeConvolutionBase

/-! ## 1. Forward Parity-Word Lift & Valuation Shell -/

/-- Exact forward lift `F_w : (ℤ / p^{k₀} ℤ)^× → (ℤ / p^{k₀ + |w|₁} ℤ)^×` along parity word `w`. -/
def wordLiftState (p : ℕ) (c : ℤ) (k₀ u : ℕ) : List Bool → ℕ
  | [] => u
  | false :: rest => div2ModP p (k₀ + wordOnes rest) (wordLiftState p c k₀ u rest)
  | true :: rest => oddChildModP p c (k₀ + wordOnes rest + 1) (wordLiftState p c k₀ u rest)

/-- Exact parity-word valuation shell `S_w = {r ∈ R_{k₀+|w|₁} : v_p(2^|w| r - C_p^{(c)}(w)) = |w|₁}`. -/
def wordShellFinset (p : ℕ) (c : ℤ) (k₀ : ℕ) (w : List Bool) : Finset ℕ :=
  (coprimeModP p (k₀ + wordOnes w)).filter (exactWordShell p c w)

lemma wordOnes_cons_false (rest : List Bool) :
    wordOnes (false :: rest) = wordOnes rest := by
  simp [wordOnes]

lemma wordOnes_cons_true (rest : List Bool) :
    wordOnes (true :: rest) = wordOnes rest + 1 := by
  simp [wordOnes]

lemma wordLiftState_mem {p : ℕ} {c : ℤ} {k₀ u : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk₀ : 1 ≤ k₀) (hu : u ∈ coprimeModP p k₀) :
    ∀ w : List Bool, wordLiftState p c k₀ u w ∈ coprimeModP p (k₀ + wordOnes w)
  | [] => by simpa [wordLiftState, wordOnes] using hu
  | false :: rest => by
      have ih := wordLiftState_mem hp hp_odd hc hk₀ hu rest
      rw [wordLiftState, wordOnes_cons_false, ← div2PowP_one]
      exact div2PowP_mem (j := 1) hp hp_odd (by omega) ih
  | true :: rest => by
      rw [wordLiftState, wordOnes_cons_true]
      exact oddChildModP_mem_loc (k := k₀ + wordOnes rest + 1) hp hp_odd hc (by omega)

lemma wordLiftState_injOn {p : ℕ} {c : ℤ} {k₀ : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk₀ : 1 ≤ k₀) :
    ∀ w : List Bool, Set.InjOn (fun u => wordLiftState p c k₀ u w) (coprimeModP p k₀)
  | [] => fun _ _ _ _ h => h
  | false :: rest => fun u₁ hu₁ u₂ hu₂ heq => by
      dsimp only [wordLiftState] at heq
      have h1 := wordLiftState_mem (c := c) hp hp_odd hc hk₀ hu₁ rest
      have h2 := wordLiftState_mem (c := c) hp hp_odd hc hk₀ hu₂ rest
      have hmul := congrArg (mul2PowP p (k₀ + wordOnes rest) 1) heq
      rw [← div2PowP_one, ← div2PowP_one,
          mul2PowP_div2PowP (j := 1) hp hp_odd h1,
          mul2PowP_div2PowP (j := 1) hp hp_odd h2] at hmul
      exact wordLiftState_injOn hp hp_odd hc hk₀ rest hu₁ hu₂ hmul
  | true :: rest => fun u₁ hu₁ u₂ hu₂ heq => by
      dsimp only [wordLiftState] at heq
      have h1 := wordLiftState_mem (c := c) hp hp_odd hc hk₀ hu₁ rest
      have h2 := wordLiftState_mem (c := c) hp hp_odd hc hk₀ hu₂ rest
      have hinj := oddChildModP_injOn (k := k₀ + wordOnes rest) (c := c) hp hp_odd (by omega) h1 h2 heq
      exact wordLiftState_injOn hp hp_odd hc hk₀ rest hu₁ hu₂ hinj

private lemma two_mul_div2ModP_modEq {p k x : ℕ} (hp_odd : p % 2 = 1) :
    (2 : ℤ) * (div2ModP p k x : ℤ) ≡ (x : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
  have h2m : (2 : ℤ) * (((p ^ k + 1) / 2 : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k)
  unfold div2ModP
  have h1 : (((x * ((p ^ k + 1) / 2)) % p ^ k : ℕ) : ℤ) ≡
      (x : ℤ) * (((p ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    exact_mod_cast Nat.mod_modEq (x * ((p ^ k + 1) / 2)) (p ^ k)
  have h2 := h1.mul_left 2
  rw [show (2 : ℤ) * ((x : ℤ) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) =
      (x : ℤ) * ((p ^ k : ℕ) : ℤ) + (x : ℤ) by linear_combination (x : ℤ) * h2m] at h2
  exact h2.trans (Int.modEq_iff_dvd.mpr ⟨-(x : ℤ), by ring⟩)

private lemma two_mul_oddChildModP_modEq {p k x : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (2 : ℤ) * (oddChildModP p c (k + 1) x : ℤ) ≡ (p : ℤ) * (x : ℤ) + c
      [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
  have h2m : (2 : ℤ) * (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ) = ((p ^ (k + 1) : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k + 1)
  have h1 : (oddChildModP p c (k + 1) x : ℤ) ≡
      ((p : ℤ) * (x : ℤ) + c) * (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ)
      [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
    rw [oddChildModP_cast_eq c hp x]; exact Int.mod_modEq _ _
  have h2 := h1.mul_left 2
  rw [show (2 : ℤ) * (((p : ℤ) * (x : ℤ) + c) * (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ)) =
      ((p : ℤ) * (x : ℤ) + c) * ((p ^ (k + 1) : ℕ) : ℤ) + ((p : ℤ) * (x : ℤ) + c) by
        linear_combination ((p : ℤ) * (x : ℤ) + c) * h2m] at h2
  exact h2.trans (Int.modEq_iff_dvd.mpr ⟨-((p : ℤ) * (x : ℤ) + c), by ring⟩)

/-- **Exact Parity-Word Affine Congruence:**
`2^|w| * wordLiftState(u, w) ≡ p^|w|₁ * u + wordAffineC(w) (mod p^{k₀ + |w|₁})`. -/
lemma wordLiftState_affine_modEq {p : ℕ} {c : ℤ} {k₀ u : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) :
    ∀ w : List Bool,
      (2 : ℤ) ^ w.length * (wordLiftState p c k₀ u w : ℤ) ≡
        ((p ^ wordOnes w : ℕ) : ℤ) * (u : ℤ) + wordAffineC p c w
        [ZMOD ((p ^ (k₀ + wordOnes w) : ℕ) : ℤ)]
  | [] => by simp [wordLiftState, wordOnes, wordAffineC]
  | false :: rest => by
      have ih := wordLiftState_affine_modEq (c := c) (k₀ := k₀) (u := u) hp hp_odd rest
      have hdiv := (two_mul_div2ModP_modEq (p := p) (k := k₀ + wordOnes rest)
        (x := wordLiftState p c k₀ u rest) hp_odd).mul_left ((2 : ℤ) ^ rest.length)
      simp only [wordLiftState, wordOnes_cons_false, List.length_cons, wordAffineC]
      rw [show (2 : ℤ) ^ (rest.length + 1) * (div2ModP p (k₀ + wordOnes rest) (wordLiftState p c k₀ u rest) : ℤ) =
          (2 : ℤ) ^ rest.length * ((2 : ℤ) * (div2ModP p (k₀ + wordOnes rest) (wordLiftState p c k₀ u rest) : ℤ)) by
            rw [pow_succ]; ring]
      exact hdiv.trans ih
  | true :: rest => by
      have ih := wordLiftState_affine_modEq (c := c) (k₀ := k₀) (u := u) hp hp_odd rest
      have hstep := (two_mul_oddChildModP_modEq (p := p) (k := k₀ + wordOnes rest)
        (x := wordLiftState p c k₀ u rest) (c := c) hp hp_odd).mul_left ((2 : ℤ) ^ rest.length)
      have hih_p : (2 : ℤ) ^ rest.length * ((p : ℤ) * (wordLiftState p c k₀ u rest : ℤ) + c) ≡
          ((p ^ (wordOnes rest + 1) : ℕ) : ℤ) * (u : ℤ) +
            ((p : ℤ) * wordAffineC p c rest + c * (2 : ℤ) ^ rest.length)
          [ZMOD ((p ^ (k₀ + (wordOnes rest + 1)) : ℕ) : ℤ)] := by
        rcases Int.modEq_iff_dvd.mp ih with ⟨t, ht⟩
        refine Int.modEq_iff_dvd.mpr ⟨t, ?_⟩
        have hmod_eq : ((p ^ (k₀ + (wordOnes rest + 1)) : ℕ) : ℤ) =
            (p : ℤ) * ((p ^ (k₀ + wordOnes rest) : ℕ) : ℤ) := by
          rw [show k₀ + (wordOnes rest + 1) = (k₀ + wordOnes rest) + 1 by omega, pow_succ']
          push_cast; ring
        rw [hmod_eq, pow_succ']; push_cast at ht ⊢
        linear_combination (p : ℤ) * ht
      simp only [wordLiftState, wordOnes_cons_true, List.length_cons, wordAffineC]
      rw [show (2 : ℤ) ^ (rest.length + 1) *
            (oddChildModP p c (k₀ + wordOnes rest + 1) (wordLiftState p c k₀ u rest) : ℤ) =
          (2 : ℤ) ^ rest.length *
            ((2 : ℤ) * (oddChildModP p c (k₀ + wordOnes rest + 1) (wordLiftState p c k₀ u rest) : ℤ)) by
              rw [pow_succ]; ring]
      exact (show _ ≡ _ [ZMOD ((p ^ (k₀ + (wordOnes rest + 1)) : ℕ) : ℤ)] by
        simpa [add_assoc] using hstep).trans hih_p

/-- Public helper: for `|w|₁ ≥ 1` and `p ∤ c`, `p ∤ wordAffineC p c w`. -/
lemma wordAffineC_not_dvd {p : ℕ} {c : ℤ} {w : List Bool}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hpos : 1 ≤ wordOnes w) :
    ¬ ((p : ℤ) ∣ wordAffineC p c w) := by
  induction w with
  | nil => simp [wordOnes] at hpos
  | cons b rest ih =>
      cases b with
      | false =>
          rw [wordOnes_cons_false] at hpos
          simpa [wordAffineC] using ih hpos
      | true =>
          intro hd
          have hdef : wordAffineC p c (true :: rest) =
              (p : ℤ) * wordAffineC p c rest + c * (2 : ℤ) ^ rest.length := rfl
          rw [hdef] at hd
          have hd2 : (p : ℤ) ∣ c * (2 : ℤ) ^ rest.length :=
            (dvd_add_right (dvd_mul_right _ _)).mp hd
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          rcases hpZ.dvd_or_dvd hd2 with hdc | hd2p
          · exact hc hdc
          · have hle : (p : ℤ) ≤ 2 :=
              Int.le_of_dvd (by decide : (0 : ℤ) < 2) (hpZ.dvd_of_dvd_pow hd2p)
            have := hp.two_le; omega

lemma exactWordShell_of_mod_eq {p : ℕ} {c : ℤ} {w : List Bool} {k r : ℕ}
    (hle : wordOnes w + 1 ≤ k) :
    exactWordShell p c w (r % p ^ k) ↔ exactWordShell p c w r := by
  unfold exactWordShell
  have hm_eq : ((r % p ^ k : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD ((p ^ (wordOnes w + 1) : ℕ) : ℤ)] :=
    (show ((r % p ^ k : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] by
      exact_mod_cast Nat.mod_modEq r (p ^ k)).of_dvd (by exact_mod_cast Nat.pow_dvd_pow p hle)
  have hdiff : ((p ^ (wordOnes w + 1) : ℕ) : ℤ) ∣
      (((2 : ℤ) ^ w.length * ((r % p ^ k : ℕ) : ℤ) - wordAffineC p c w) -
        ((2 : ℤ) ^ w.length * (r : ℤ) - wordAffineC p c w)) := by
    rcases Int.modEq_iff_dvd.mp hm_eq.symm with ⟨t, ht⟩
    exact ⟨(2 : ℤ) ^ w.length * t, by linear_combination (2 : ℤ) ^ w.length * ht⟩
  have hdm : ((p ^ wordOnes w : ℕ) : ℤ) ∣
      (((2 : ℤ) ^ w.length * ((r % p ^ k : ℕ) : ℤ) - wordAffineC p c w) -
        ((2 : ℤ) ^ w.length * (r : ℤ) - wordAffineC p c w)) :=
    (by exact_mod_cast Nat.pow_dvd_pow p (Nat.le_succ _) :
      ((p ^ wordOnes w : ℕ) : ℤ) ∣ ((p ^ (wordOnes w + 1) : ℕ) : ℤ)).trans hdiff
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨by have := dvd_sub ha hdm; simpa using this,
      fun hc' => hb (by have := dvd_add hdiff hc'; simpa using this)⟩
  · rintro ⟨ha, hb⟩
    exact ⟨by have := dvd_add hdm ha; simpa using this,
      fun hc' => hb (by have := dvd_sub hc' hdiff; simpa using this)⟩

/-- **Exact Image Identity `F_w(G_{k₀}) = S_w` (`0` Axioms).** -/
lemma wordLiftState_image_eq_wordShellFinset {p : ℕ} {c : ℤ} {k₀ : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hk₀ : 1 ≤ k₀) (w : List Bool) :
    (coprimeModP p k₀).image (fun u => wordLiftState p c k₀ u w) = wordShellFinset p c k₀ w := by
  set m := wordOnes w
  ext r; simp only [Finset.mem_image, wordShellFinset, Finset.mem_filter]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨wordLiftState_mem hp hp_odd hc hk₀ hu w, ?_, ?_⟩
    · have haff := wordLiftState_affine_modEq (c := c) (k₀ := k₀) (u := u) hp hp_odd w
      have hdiv_mod : ((p ^ m : ℕ) : ℤ) ∣ ((p ^ (k₀ + m) : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow p (by omega : m ≤ k₀ + m)
      rcases Int.modEq_iff_dvd.mp haff.symm with ⟨t, ht⟩
      have hd1 : ((p ^ m : ℕ) : ℤ) ∣ ((2 : ℤ) ^ w.length * (wordLiftState p c k₀ u w : ℤ) - wordAffineC p c w) := by
        have hsum := dvd_add (dvd_mul_right ((p ^ m : ℕ) : ℤ) (u : ℤ))
          (hdiv_mod.trans ⟨t, ht⟩)
        have heq : (2 : ℤ) ^ w.length * (wordLiftState p c k₀ u w : ℤ) - wordAffineC p c w =
            ((p ^ m : ℕ) : ℤ) * (u : ℤ) + ((p ^ (k₀ + m) : ℕ) : ℤ) * t := by
          linarith
        rw [heq]; exact dvd_add (dvd_mul_right _ _) (hdiv_mod.trans (dvd_mul_right _ _))
      exact hd1
    · intro hd2
      have haff := wordLiftState_affine_modEq (c := c) (k₀ := k₀) (u := u) hp hp_odd w
      have hdiv_mod : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((p ^ (k₀ + m) : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow p (by omega : m + 1 ≤ k₀ + m)
      rcases Int.modEq_iff_dvd.mp haff.symm with ⟨t, ht⟩
      have hpu : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((p ^ m : ℕ) : ℤ) * (u : ℤ) := by
        have hsub := dvd_sub hd2 (hdiv_mod.trans (dvd_mul_right _ t))
        have heq : (2 : ℤ) ^ w.length * (wordLiftState p c k₀ u w : ℤ) - wordAffineC p c w -
            ((p ^ (k₀ + m) : ℕ) : ℤ) * t = ((p ^ m : ℕ) : ℤ) * (u : ℤ) := by linarith
        rwa [heq] at hsub
      rw [show ((p ^ (m + 1) : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) * (p : ℤ) by
        rw [pow_succ]; push_cast; ring] at hpu
      have hp_dvd_u : (p : ℤ) ∣ (u : ℤ) :=
        (mul_dvd_mul_iff_left (by exact_mod_cast (pow_pos hp.pos m).ne' : ((p ^ m : ℕ) : ℤ) ≠ 0)).mp hpu
      have hp_u_nat : p ∣ u := by exact_mod_cast hp_dvd_u
      exact (coprimeModP_mem_iff.mp hu).2 (Nat.mod_eq_zero_of_dvd hp_u_nat)
  · rintro ⟨hr, hd1, hd2⟩
    rcases hd1 with ⟨q, hq⟩
    set u : ℕ := (q % ((p ^ k₀ : ℕ) : ℤ)).toNat
    have hu_cast : (u : ℤ) = q % ((p ^ k₀ : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (pow_pos hp.pos k₀).ne'))
    have hu_lt : u < p ^ k₀ := by
      have hltZ : (u : ℤ) < ((p ^ k₀ : ℕ) : ℤ) := by
        rw [hu_cast]; exact Int.emod_lt_of_pos q (by exact_mod_cast pow_pos hp.pos k₀)
      exact_mod_cast hltZ
    have hu_cop : u % p ≠ 0 := by
      intro hz
      have hpu : (p : ℤ) ∣ (u : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hz
      have hpk0 : (p : ℤ) ∣ ((p ^ k₀ : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega)
      have hpq : (p : ℤ) ∣ q := by
        have hmod : (u : ℤ) ≡ q [ZMOD ((p ^ k₀ : ℕ) : ℤ)] := by rw [hu_cast]; exact Int.mod_modEq _ _
        rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨s, hs⟩
        have hsum := dvd_add hpu (hpk0.trans (dvd_mul_right _ (-s)))
        rwa [show (u : ℤ) + ((p ^ k₀ : ℕ) : ℤ) * (-s) = q by linarith] at hsum
      rcases hpq with ⟨q', rfl⟩
      exact hd2 ⟨q', by rw [pow_succ]; push_cast at hq ⊢; linarith⟩
    have hu_mem : u ∈ coprimeModP p k₀ := coprimeModP_mem_iff.mpr ⟨hu_lt, hu_cop⟩
    refine ⟨u, hu_mem, ?_⟩
    have haff := wordLiftState_affine_modEq (c := c) (k₀ := k₀) (u := u) hp hp_odd w
    have hq_mod : ((p ^ m : ℕ) : ℤ) * (u : ℤ) ≡ ((p ^ m : ℕ) : ℤ) * q
        [ZMOD ((p ^ (k₀ + m) : ℕ) : ℤ)] := by
      have h1 : (u : ℤ) ≡ q [ZMOD ((p ^ k₀ : ℕ) : ℤ)] := by rw [hu_cast]; exact Int.mod_modEq _ _
      rcases Int.modEq_iff_dvd.mp h1 with ⟨s, hs⟩
      refine Int.modEq_iff_dvd.mpr ⟨s, ?_⟩
      rw [show ((p ^ (k₀ + m) : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) * ((p ^ k₀ : ℕ) : ℤ) by
        rw [Nat.add_comm, pow_add]; push_cast; ring]
      linear_combination ((p ^ m : ℕ) : ℤ) * hs
    have h2eq : (2 : ℤ) ^ w.length * (wordLiftState p c k₀ u w : ℤ) ≡
        (2 : ℤ) ^ w.length * (r : ℤ) [ZMOD ((p ^ (k₀ + m) : ℕ) : ℤ)] := by
      have hmid := hq_mod.add_right (wordAffineC p c w)
      have htarget : ((p ^ m : ℕ) : ℤ) * q + wordAffineC p c w = (2 : ℤ) ^ w.length * (r : ℤ) := by
        linarith
      rw [htarget] at hmid
      exact haff.trans hmid
    have hcop2 : IsCoprime ((2 : ℤ) ^ w.length) ((p ^ (k₀ + m) : ℕ) : ℤ) :=
      ((Int.isCoprime_iff_nat_coprime (a := (2 : ℤ)) (b := ((p ^ (k₀ + m) : ℕ) : ℤ))).mpr
        (by simpa using coprime_two_p_pow hp hp_odd (k₀ + m))).pow_left
    have hdvd : ((p ^ (k₀ + m) : ℕ) : ℤ) ∣
        ((r : ℤ) - (wordLiftState p c k₀ u w : ℤ)) :=
      hcop2.symm.dvd_of_dvd_mul_left (by simpa [mul_sub] using Int.modEq_iff_dvd.mp h2eq)
    have hnat : wordLiftState p c k₀ u w % p ^ (k₀ + m) = r % p ^ (k₀ + m) :=
      Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd)
    have hlt1 := (coprimeModP_mem_iff.mp (wordLiftState_mem hp hp_odd hc hk₀ hu_mem w)).1
    have hlt2 := (coprimeModP_mem_iff.mp hr).1
    rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hnat

/-! ## 2. `k₀`-Independent Word-Shell Conservation & Adjoint Identity -/

/-- **Projective `k₀`-Independence of Word-Shell Mass (`0` Axioms).** -/
theorem wordShellMass_k_independent {p : ℕ} {c : ℤ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hproj : IsProjectiveProbSystem p σ) (w : List Bool) :
    ∀ k₀ : ℕ, 1 ≤ k₀ →
      ∑ r ∈ wordShellFinset p c k₀ w, σ (k₀ + wordOnes w) r =
        ∑ r ∈ wordShellFinset p c 1 w, σ (1 + wordOnes w) r := by
  intro k₀ hk₀
  obtain ⟨d, rfl⟩ : ∃ d, k₀ = 1 + d := ⟨k₀ - 1, by omega⟩
  clear hk₀
  induction d with
  | zero => rfl
  | succ d ih =>
      set k := 1 + d + wordOnes w
      have hk1 : 1 ≤ k := by omega
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := wordShellFinset p c (1 + (d + 1)) w)
        (t := wordShellFinset p c (1 + d) w)
        (g := fun r => r % p ^ k)
        (fun r hr => by
          rw [wordShellFinset, Finset.mem_filter] at hr ⊢
          have hk_succ : 1 + (d + 1) + wordOnes w = k + 1 := by omega
          refine ⟨coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos k), by
            rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact (coprimeModP_mem_iff.mp hr.1).2⟩,
            (exactWordShell_of_mod_eq (p := p) (c := c) (w := w) (k := k) (by omega)).mpr hr.2⟩)
        (fun r => σ (1 + (d + 1) + wordOnes w) r)
      have hstep : ∑ r ∈ wordShellFinset p c (1 + (d + 1)) w, σ (1 + (d + 1) + wordOnes w) r =
          ∑ u ∈ wordShellFinset p c (1 + d) w, σ k u := by
        rw [← hfib]; refine Finset.sum_congr rfl fun u hu => ?_
        have hu_sh := (Finset.mem_filter.mp hu).2
        have hu_mem := (Finset.mem_filter.mp hu).1
        have hset : (wordShellFinset p c (1 + (d + 1)) w).filter (fun r => r % p ^ k = u) =
            (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = u) := by
          ext r; simp only [wordShellFinset, Finset.mem_filter,
            show 1 + (d + 1) + wordOnes w = k + 1 by omega]
          constructor
          · rintro ⟨⟨hr1, _⟩, hr3⟩; exact ⟨hr1, hr3⟩
          · rintro ⟨hr1, hr2⟩
            exact ⟨⟨hr1, (exactWordShell_of_mod_eq (p := p) (c := c) (w := w) (k := k) (by omega)).mp
              (hr2.symm ▸ hu_sh)⟩, hr2⟩
        rw [show 1 + (d + 1) + wordOnes w = k + 1 by omega, hset]
        exact hproj.proj k hk1 u hu_mem
      exact hstep.trans ih

/-- **Exact `n`-Step Pointwise Word-Adjoint Identity (`0` Axioms).** -/
theorem sigma_eq_wordLift_sum {p : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (heq : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u) :
    ∀ (n k₀ u : ℕ), 1 ≤ k₀ → u ∈ coprimeModP p k₀ →
      σ k₀ u = ∑ w : Fin n → Bool,
        (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) * ((p : ℝ) ^ α / μ) ^ wordOnes (List.ofFn w) *
          σ (k₀ + wordOnes (List.ofFn w)) (wordLiftState p c k₀ u (List.ofFn w))
  | 0, k₀, u, _, _ => by
      simp [wordOnes, wordLiftState]
  | n + 1, k₀, u, hk₀, hu => by
      have ih := sigma_eq_wordLift_sum (α := α) (μ := μ) hp hp_odd hc heq n k₀ u hk₀ hu
      have hbij := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => Bool)
        (fun pr : Bool × (Fin n → Bool) =>
          (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * α) *
            ((p : ℝ) ^ α / μ) ^ wordOnes (pr.1 :: List.ofFn pr.2) *
            σ (k₀ + wordOnes (pr.1 :: List.ofFn pr.2))
              (wordLiftState p c k₀ u (pr.1 :: List.ofFn pr.2)))
        (fun w => (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * α) *
          ((p : ℝ) ^ α / μ) ^ wordOnes (List.ofFn w) *
          σ (k₀ + wordOnes (List.ofFn w)) (wordLiftState p c k₀ u (List.ofFn w)))
        (fun ⟨b, v⟩ => by simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ])
      rw [← hbij, Fintype.sum_prod_type, Fintype.sum_bool, add_comm, ← Finset.sum_add_distrib, ih]
      have h2add : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * α) =
          (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
      have hp2 : ((p : ℝ) / 2) ^ α = (2 : ℝ) ^ (-α) * (p : ℝ) ^ α := by
        rw [Real.div_rpow (by exact_mod_cast hp.pos.le) (by norm_num),
            Real.rpow_neg (by norm_num), div_eq_inv_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      set w := List.ofFn v
      set m := wordOnes w
      set x := wordLiftState p c k₀ u w
      have hx : x ∈ coprimeModP p (k₀ + m) := wordLiftState_mem hp hp_odd hc hk₀ hu w
      have hst := heq (k₀ + m) (by omega) x hx
      rw [← hst, h2add]
      simp only [wordOnes_cons_false, wordOnes_cons_true, wordLiftState, hp2, pow_succ']
      rw [show k₀ + (m + 1) = k₀ + m + 1 by omega]
      ring

/-- **Exact `k₀`-Independent Word-Shell Conservation (`0` Axioms).** -/
theorem wordShell_conservation {p : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u) (n : ℕ) :
    ∑ w : Fin n → Bool,
      (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) * ((p : ℝ) ^ α / μ) ^ wordOnes (List.ofFn w) *
        (∑ r ∈ wordShellFinset p c 1 (List.ofFn w), σ (1 + wordOnes (List.ofFn w)) r) = 1 := by
  have hsum := Finset.sum_congr rfl fun u (hu : u ∈ coprimeModP p 1) =>
    sigma_eq_wordLift_sum (α := α) (μ := μ) hp hp_odd hc heq n 1 u le_rfl hu
  rw [hproj.sum_one 1 le_rfl, Finset.sum_comm] at hsum
  calc _ = ∑ w : Fin n → Bool,
            ∑ u ∈ coprimeModP p 1,
              (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) * ((p : ℝ) ^ α / μ) ^ wordOnes (List.ofFn w) *
                σ (1 + wordOnes (List.ofFn w)) (wordLiftState p c 1 u (List.ofFn w)) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.mul_sum]; congr 1
            rw [← wordLiftState_image_eq_wordShellFinset hp hp_odd hc le_rfl (List.ofFn w),
                Finset.sum_image (wordLiftState_injOn hp hp_odd hc le_rfl (List.ofFn w))]
    _ = 1 := hsum.symm

/-- **Single-Word Cylinder Upper Bound (`0` Axioms).** -/
theorem sigma_wordLift_le {p : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hμ : 0 < μ) (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u)
    {k₀ u : ℕ} (hk₀ : 1 ≤ k₀) (hu : u ∈ coprimeModP p k₀) (w : List Bool) :
    σ (k₀ + wordOnes w) (wordLiftState p c k₀ u w) ≤
      ((2 : ℝ) ^ ((w.length : ℝ) * α) * μ ^ wordOnes w / (p : ℝ) ^ ((wordOnes w : ℝ) * α)) *
        σ k₀ u := by
  set n := w.length
  set wfn : Fin n → Bool := fun i => w.get i
  have hof : List.ofFn wfn = w := List.ofFn_get w
  have hex := sigma_eq_wordLift_sum (α := α) (μ := μ) hp hp_odd hc heq n k₀ u hk₀ hu
  have hterm : (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) * ((p : ℝ) ^ α / μ) ^ wordOnes w *
        σ (k₀ + wordOnes w) (wordLiftState p c k₀ u w) ≤ σ k₀ u := by
    rw [hex]
    have hsingle := Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin n → Bool)))
      (f := fun v => (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) * ((p : ℝ) ^ α / μ) ^ wordOnes (List.ofFn v) *
        σ (k₀ + wordOnes (List.ofFn v)) (wordLiftState p c k₀ u (List.ofFn v)))
      (fun v _ => mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (pow_nonneg (div_nonneg (Real.rpow_nonneg (by exact_mod_cast hp.pos.le) _) hμ.le) _))
        (hproj.nonneg (k₀ + wordOnes (List.ofFn v)) (by omega) _
          (wordLiftState_mem hp hp_odd hc hk₀ hu _)))
      (Finset.mem_univ wfn)
    simpa only [hof] using hsingle
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpa_pos : (0 : ℝ) < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp_pos α
  have h2na_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℕ) : ℝ) * α := by positivity
  have h2neg : (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) = ((2 : ℝ) ^ (((n : ℕ) : ℝ) * α))⁻¹ := by
    rw [show -((n : ℕ) : ℝ) * α = -(((n : ℕ) : ℝ) * α) by ring, Real.rpow_neg (by norm_num)]
  have hpow_p : ((p : ℝ) ^ α) ^ wordOnes w = (p : ℝ) ^ ((wordOnes w : ℝ) * α) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ α) (wordOnes w), ← Real.rpow_mul hp_pos.le]; congr 1; ring
  have hfac_pos : 0 < (2 : ℝ) ^ (((n : ℕ) : ℝ) * α) * μ ^ wordOnes w / (p : ℝ) ^ ((wordOnes w : ℝ) * α) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_left hterm hfac_pos.le
  rw [h2neg, div_pow, hpow_p] at hmul
  have h2n_ne : (2 : ℝ) ^ (((n : ℕ) : ℝ) * α) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hpm_ne : (p : ℝ) ^ ((wordOnes w : ℝ) * α) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
  have hμm_ne : μ ^ wordOnes w ≠ 0 := (pow_pos hμ _).ne'
  have hsimp : ((2 : ℝ) ^ (((n : ℕ) : ℝ) * α) * μ ^ wordOnes w / (p : ℝ) ^ ((wordOnes w : ℝ) * α)) *
      (((2 : ℝ) ^ (((n : ℕ) : ℝ) * α))⁻¹ * ((p : ℝ) ^ ((wordOnes w : ℝ) * α) / μ ^ wordOnes w) *
        σ (k₀ + wordOnes w) (wordLiftState p c k₀ u w)) =
      σ (k₀ + wordOnes w) (wordLiftState p c k₀ u w) := by
    field_simp [h2n_ne, hpm_ne, hμm_ne]
  rwa [hsimp] at hmul

/-- **Exact `n`-Step Adjoint Moment Equality (`0` Axioms).** -/
theorem twoMapCollatzIter_adjoint_eq {p : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hproj : IsProjectiveProbSystem p σ)
    (heq : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
      ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
        (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u) :
    ∀ n : ℕ,
      ∑ r ∈ coprimeModP p (1 + n), σ (1 + n) r * twoMapCollatzIter p c α μ 1 (fun _ => 1) n r = 1
  | 0 => by simp [twoMapCollatzIter, hproj.sum_one 1 le_rfl]
  | n + 1 => by
      have ih := twoMapCollatzIter_adjoint_eq hp hp_odd hc hproj heq n
      set k := 1 + n
      set f := twoMapCollatzIter p c α μ 1 (fun _ => 1) n
      have h1 : ∑ r ∈ coprimeModP p (k + 1), σ (k + 1) r * f (mul2ModP p (k + 1) r % p ^ k) =
          ∑ u ∈ coprimeModP p k, σ k (div2ModP p k u) * f u := by
        rw [sum_filter_mod_eq (m := k + 1) (k := k) hp (by omega) (by omega)]
        have hstep : ∀ v ∈ coprimeModP p k,
            ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = v),
              σ (k + 1) r * f (mul2ModP p (k + 1) r % p ^ k) =
            σ k v * f (mul2PowP p k 1 v) := fun v hv => by
          have hcongr : ∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = v),
                σ (k + 1) r * f (mul2ModP p (k + 1) r % p ^ k) =
              (∑ r ∈ (coprimeModP p (k + 1)).filter (fun r => r % p ^ k = v), σ (k + 1) r) *
                f (mul2PowP p k 1 v) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r hr => ?_
            congr 2; unfold mul2ModP mul2PowP
            rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : k ≤ k + 1)), pow_one]
            have h := (Nat.ModEq.refl 2).mul (Nat.mod_modEq r (p ^ k))
            rw [← (Finset.mem_filter.mp hr).2]; exact h.symm
          rw [hcongr, hproj.proj k (by omega) v hv]
        rw [Finset.sum_congr rfl hstep]
        exact Finset.sum_nbij (mul2PowP p k 1)
          (fun _ hv => mul2PowP_mem hp hp_odd (by omega) hv)
          (fun _ hv₁ _ hv₂ h => by
            have := congrArg (div2PowP p k 1) h
            rwa [div2PowP_mul2PowP hp hp_odd hv₁, div2PowP_mul2PowP hp hp_odd hv₂] at this)
          (fun u hu => ⟨div2ModP p k u,
            by simpa [div2PowP_one] using div2PowP_mem (j := 1) hp hp_odd (by omega) hu,
            by simpa [div2PowP_one] using mul2PowP_div2PowP (j := 1) hp hp_odd hu⟩)
          (fun v hv => by rw [← div2PowP_one, div2PowP_mul2PowP hp hp_odd hv])
      have h2 : ∑ r ∈ coprimeModP p (k + 1), σ (k + 1) r * dualCP p c (k + 1) f r =
          ∑ u ∈ coprimeModP p k, σ (k + 1) (oddChildModP p c (k + 1) u) * f u := by
        unfold dualCP; simp only [show k + 1 - 1 = k by omega, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        have hc_mem := oddChildModP_mem_loc (k := k + 1) (u := u) hp hp_odd hc (by omega)
        rw [Finset.sum_eq_single (oddChildModP p c (k + 1) u)]
        · simp
        · intro r _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd hc_mem hnot
      change ∑ r ∈ coprimeModP p (k + 1), σ (k + 1) r * twoMapCollatzStep p c α μ (k + 1) f r = 1
      unfold twoMapCollatzStep; simp only [show k + 1 - 1 = k by omega]
      calc ∑ r ∈ coprimeModP p (k + 1), σ (k + 1) r *
              ((2 : ℝ) ^ (-α) * f (mul2ModP p (k + 1) r % p ^ k) +
                ((p : ℝ) / 2) ^ α / μ * dualCP p c (k + 1) f r)
          = (2 : ℝ) ^ (-α) * ∑ r ∈ coprimeModP p (k + 1), σ (k + 1) r * f (mul2ModP p (k + 1) r % p ^ k) +
              ((p : ℝ) / 2) ^ α / μ * ∑ r ∈ coprimeModP p (k + 1), σ (k + 1) r * dualCP p c (k + 1) f r := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ u ∈ coprimeModP p k, (((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
              (2 : ℝ) ^ (-α) * σ k (div2ModP p k u)) * f u := by
            rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ u ∈ coprimeModP p k, σ k u * f u :=
            Finset.sum_congr rfl fun u hu => by rw [heq k (by omega) u hu]
        _ = 1 := ih

end

end CollatzAnalytic.KrasikovWordConservationBase

/- APAF Bioinformatics | KrasikovWordConservationBase.lean | Approved | 2026-12-24 -/
