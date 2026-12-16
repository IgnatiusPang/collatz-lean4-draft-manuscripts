/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ModularSpectralTraceFormulaAndDE0155UnitBlindnessCore

/-!
# CRT `GL(1)` Character Transport & Coupled `{2^M, q}` Spectral Trace (`#473`)

Resolves Track 67E (`OAI/NumberTheory/DirichletL/CharacterTransport` clean-room multiplicative
character transport across ring isomorphisms, CRT factorisation on `ZMod (2^M * q)`,
`GL(1)` orthogonality, and `{2^M, q}` character-twisted periodic-orbit traces bypassing `DE-0155`):
1. **Clean-Room `OAI/NumberTheory/DirichletL/CharacterTransport` (`0` Premises):**
   Defines `mulCharPullback e χ`, proves `crt_mulCharPullback_apply`, `crt_mulCharPullback_symm`,
   `crt_mulCharPullback_mul`, and `IsPrimitiveOnIdeals` transport `crt_primitive_pullback_iff`.
2. **CRT Product Characters on `ZMod (2^M * q)` (`0` Premises):**
   Via `ZMod.chineseRemainder` for odd `q ≥ 1` (`Nat.Coprime (2^M) q`), factorises joint
   multiplicative characters cleanly across the `2`-adic and tame-odd (`q`) places.
3. **`GL(1)` Character Orthogonality & `{2^M, q}` Twist Bypassing `DE-0155` (`0` Premises):**
   Proves `∑ u : (ZMod q)ˣ, χ u = 0` for any nontrivial `χ`, and proves that twisting `#467`'s
   unweighted `2^L` periodic-orbit trace across `(ZMod q)ˣ` yields exact cancellation `0`.
-/

namespace CollatzAnalytic.CRTDirichletCharacterTransportAndCoupledTraceCore

open scoped BigOperators Classical
open CollatzAnalytic
open CollatzAnalytic.ModularSpectralTraceFormulaAndDE0155UnitBlindnessCore

private instance crtInstNeZeroTwoPow (M : ℕ) : NeZero (2 ^ M) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) M)⟩

/-! ## 1. Clean-Room `OAI/NumberTheory/DirichletL/CharacterTransport` -/

/-- Pullback of a multiplicative character `χ : MulChar S ℂ` along a ring isomorphism `e : R ≃+* S`. -/
noncomputable def mulCharPullback {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (χ : MulChar S ℂ) : MulChar R ℂ where
  toFun := fun x => χ (e x)
  map_one' := by simp
  map_mul' := by intro x y; simp
  map_nonunit' := by
    intro x hx
    apply χ.map_nonunit
    intro h
    apply hx
    simpa using h.map e.symm.toMonoidHom

@[simp] theorem crt_mulCharPullback_apply {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (χ : MulChar S ℂ) (x : R) :
    mulCharPullback e χ x = χ (e x) := rfl

@[simp] theorem crt_mulCharPullback_symm {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (χ : MulChar S ℂ) :
    mulCharPullback e.symm (mulCharPullback e χ) = χ := by
  apply MulChar.ext'
  intro x
  simp

@[simp] theorem crt_mulCharPullback_mul {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (χ ψ : MulChar S ℂ) :
    mulCharPullback e (χ * ψ) = mulCharPullback e χ * mulCharPullback e ψ := by
  apply MulChar.ext'
  intro x
  rfl

/-- Ideal-level primitivity predicate matching `OAI/NumberTheory/DirichletL/CharacterTransport`. -/
def IsPrimitiveOnIdeals {R : Type*} [CommRing R] (χ : MulChar R ℂ) : Prop :=
  ∀ I : Ideal R, I ≠ ⊥ → ∃ u : Rˣ, (u : R) - 1 ∈ I ∧ χ (u : R) ≠ 1

/-- Pullback along a ring isomorphism preserves ideal-level primitivity. -/
theorem crt_primitive_pullback {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (χ : MulChar S ℂ) (hχ : IsPrimitiveOnIdeals χ) :
    IsPrimitiveOnIdeals (mulCharPullback e χ) := by
  intro I hI
  let J : Ideal S := I.comap e.symm.toRingHom
  have hJ : J ≠ ⊥ := by
    intro hJ0
    apply hI
    apply le_antisymm _ bot_le
    intro x hx
    have he : e x ∈ J := by
      change e.symm (e x) ∈ I
      simpa using hx
    rw [hJ0] at he
    exact e.injective (by simpa using he)
  obtain ⟨u, hu, hχu⟩ := hχ J hJ
  let v : Rˣ := Units.map e.symm.toMonoidHom u
  refine ⟨v, ?_, ?_⟩
  · change e.symm (u : S) - 1 ∈ I
    change e.symm ((u : S) - 1) ∈ I at hu
    simpa only [map_sub, map_one] using hu
  · simpa [v, mulCharPullback] using hχu

/-- Exact equivalence of primitivity under ring-isomorphism character transport. -/
theorem crt_primitive_pullback_iff {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (χ : MulChar S ℂ) :
    IsPrimitiveOnIdeals (mulCharPullback e χ) ↔ IsPrimitiveOnIdeals χ := by
  constructor
  · intro h
    simpa only [crt_mulCharPullback_symm] using crt_primitive_pullback e.symm (mulCharPullback e χ) h
  · exact crt_primitive_pullback e χ

/-! ## 2. CRT Factorisation on `ZMod (2^M * q)` & `GL(1)` Orthogonality -/

/-- Product multiplicative character `(χ₁ ⊗ χ₂)(x, y) = χ₁(x) * χ₂(y)` on `R × S`. -/
noncomputable def prodMulChar {R S : Type*} [CommRing R] [CommRing S]
    (χ₁ : MulChar R ℂ) (χ₂ : MulChar S ℂ) : MulChar (R × S) ℂ where
  toFun := fun p => χ₁ p.1 * χ₂ p.2
  map_one' := by simp
  map_mul' := by
    intro p q
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    ring
  map_nonunit' := by
    intro p hp
    rw [Prod.isUnit_iff, not_and_or] at hp
    rcases hp with h1 | h2
    · rw [χ₁.map_nonunit h1, zero_mul]
    · rw [χ₂.map_nonunit h2, mul_zero]

/-- Coprimality of `2^M` and any odd modulus `q` (`q % 2 = 1`). -/
lemma crt_coprime_two_pow_odd (M q : ℕ) (hq : q % 2 = 1) : Nat.Coprime (2 ^ M) q := by
  have h2q : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  exact h2q.pow_left M

/-- CRT-coupled multiplicative character on `ZMod (2^M * q)` pulling back `χ₂ ⊗ χ_q`. -/
noncomputable def crtCoupledChar (M q : ℕ) (hq : q % 2 = 1)
    (χ₂ : MulChar (ZMod (2 ^ M)) ℂ) (χq : MulChar (ZMod q) ℂ) :
    MulChar (ZMod (2 ^ M * q)) ℂ :=
  mulCharPullback (ZMod.chineseRemainder (crt_coprime_two_pow_odd M q hq)) (prodMulChar χ₂ χq)

/-- Exact local-global product factorisation on `ZMod (2^M * q)`. -/
theorem crt_coupledChar_apply (M q : ℕ) (hq : q % 2 = 1)
    (χ₂ : MulChar (ZMod (2 ^ M)) ℂ) (χq : MulChar (ZMod q) ℂ) (x : ZMod (2 ^ M * q)) :
    crtCoupledChar M q hq χ₂ χq x =
      χ₂ (ZMod.cast x) * χq (ZMod.cast x) := by
  simp [crtCoupledChar, mulCharPullback, prodMulChar, ZMod.chineseRemainder]

/-- **`GL(1)` Orthogonality on `(ZMod q)ˣ` (`0` Premises):**
For any `q : ℕ` and any non-trivial multiplicative character `χ : MulChar (ZMod q) ℂ`
(`∃ u : (ZMod q)ˣ, χ (u : ZMod q) ≠ 1`), the character sum over `(ZMod q)ˣ` vanishes identically. -/
theorem crt_gl1_orthogonality {q : ℕ} [NeZero q] (χ : MulChar (ZMod q) ℂ)
    (hnt : ∃ u : (ZMod q)ˣ, χ (u : ZMod q) ≠ 1) :
    ∑ x : (ZMod q)ˣ, χ (x : ZMod q) = 0 := by
  rcases hnt with ⟨u, hu⟩
  let S : ℂ := ∑ x : (ZMod q)ˣ, χ (x : ZMod q)
  have hshift : χ (u : ZMod q) * S = S := by
    dsimp [S]
    rw [Finset.mul_sum]
    have hmul : ∀ x : (ZMod q)ˣ, χ (u : ZMod q) * χ (x : ZMod q) = χ (((u * x : (ZMod q)ˣ) : ZMod q)) :=
      fun x => by simp [Units.val_mul, map_mul]
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulLeft u)
      (fun x => χ (((u * x : (ZMod q)ˣ) : ZMod q)))
      (fun y => χ (y : ZMod q))
      (fun _ => rfl)
  have hfac : (χ (u : ZMod q) - 1) * S = 0 := by
    linear_combination hshift
  rcases mul_eq_zero.mp hfac with h0 | hS
  · exact (hu (sub_eq_zero.mp h0)).elim
  · exact hS

/-! ## 3. Coupled `{2^M, q}` Trace Formula Bypassing `DE-0155` -/

/-- Exact coupled `{2^M, q}` periodic-point trace twisted by `χq` across `(Fin L → Bool) × (ZMod q)ˣ`. -/
noncomputable def crtCoupledTwistedTrace (L M q : ℕ) [NeZero q]
    (χq : MulChar (ZMod q) ℂ) (c : (Fin L → Bool) → ZMod (2 ^ M))
    (uWeight : (ZMod q)ˣ → ℂ) : ℂ :=
  ∑ w : Fin L → Bool, ∑ v : (ZMod q)ˣ,
    let A := (Finset.univ.filter fun i => w i = true).card
    χq (v : ZMod q) * uWeight v *
      ((Fintype.card {x : ZMod (2 ^ M) //
        (((2 ^ L : ℕ) : ZMod (2 ^ M)) - ((3 ^ A : ℕ) : ZMod (2 ^ M))) * x = c w} : ℕ) : ℂ)

/-- **Coupled `{2^M, q}` Trace Cancellation vs `#467` `DE-0155` Blindness (`0` Premises):**
While the unweighted pure `2`-adic periodic-point trace is identically pinned at `2^L` across
every `M` (`DE-0155`), coupling each word lift across `(ZMod q)ˣ` with a constant-weight
non-trivial `GL(1)` character `χq` annihilates the coupled trace identically (`= 0`). -/
theorem crt_coupled_trace_bypass_de0155 (L M q : ℕ) [NeZero q] (hL : 1 ≤ L)
    (χq : MulChar (ZMod q) ℂ) (hnt : ∃ u : (ZMod q)ˣ, χq (u : ZMod q) ≠ 1)
    (c : (Fin L → Bool) → ZMod (2 ^ M)) :
    (∑ w : Fin L → Bool,
      let A := (Finset.univ.filter fun i => w i = true).card
      Fintype.card {x : ZMod (2 ^ M) //
        (((2 ^ L : ℕ) : ZMod (2 ^ M)) - ((3 ^ A : ℕ) : ZMod (2 ^ M))) * x = c w}) = 2 ^ L ∧
    crtCoupledTwistedTrace L M q χq c (fun _ => 1) = 0 := by
  have hde := mst_de0155_two_adic_unit_trace_blindness L M hL c
  refine ⟨hde.2, ?_⟩
  unfold crtCoupledTwistedTrace
  have hzero : ∑ v : (ZMod q)ˣ, χq (v : ZMod q) = 0 := crt_gl1_orthogonality χq hnt
  refine Finset.sum_eq_zero fun w _ => ?_
  have hsimp :
      ∑ v : (ZMod q)ˣ,
        χq (v : ZMod q) * (1 : ℂ) *
          ((Fintype.card {x : ZMod (2 ^ M) //
            (((2 ^ L : ℕ) : ZMod (2 ^ M)) -
              ((3 ^ (Finset.univ.filter fun i => w i = true).card : ℕ) : ZMod (2 ^ M))) * x =
                c w} : ℕ) : ℂ) =
        (∑ v : (ZMod q)ˣ, χq (v : ZMod q)) * 1 := by
    have hcard1 := hde.1 w
    dsimp only at hcard1
    simp only [hcard1, Nat.cast_one, mul_one]
  rw [hsimp, hzero, zero_mul]

/-- **Unified Track 67E Principal Theorem (`#473`):**
Combines (1) clean-room `OAI/NumberTheory/DirichletL/CharacterTransport` pullback and
ideal-primitivity invariance, (2) CRT product character factorisation on `ZMod (2^M * q)`,
(3) exact `GL(1)` orthogonality on `(ZMod q)ˣ`, and (4) `{2^M, q}` character-twisted trace
cancellation bypassing `DE-0155`'s pure `2`-adic `2^L` blindness. -/
theorem crt_dirichlet_character_transport_and_coupled_trace_formula :
    (∀ {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (χ : MulChar S ℂ),
      IsPrimitiveOnIdeals (mulCharPullback e χ) ↔ IsPrimitiveOnIdeals χ) ∧
    (∀ (M q : ℕ) (hq : q % 2 = 1) (χ₂ : MulChar (ZMod (2 ^ M)) ℂ) (χq : MulChar (ZMod q) ℂ)
      (x : ZMod (2 ^ M * q)),
      crtCoupledChar M q hq χ₂ χq x = χ₂ (ZMod.cast x) * χq (ZMod.cast x)) ∧
    (∀ {q : ℕ} [NeZero q] (χ : MulChar (ZMod q) ℂ),
      (∃ u : (ZMod q)ˣ, χ (u : ZMod q) ≠ 1) → ∑ x : (ZMod q)ˣ, χ (x : ZMod q) = 0) ∧
    (∀ (L M q : ℕ) [NeZero q], 1 ≤ L → ∀ (χq : MulChar (ZMod q) ℂ),
      (∃ u : (ZMod q)ˣ, χq (u : ZMod q) ≠ 1) → ∀ (c : (Fin L → Bool) → ZMod (2 ^ M)),
      (∑ w : Fin L → Bool,
        let A := (Finset.univ.filter fun i => w i = true).card
        Fintype.card {x : ZMod (2 ^ M) //
          (((2 ^ L : ℕ) : ZMod (2 ^ M)) - ((3 ^ A : ℕ) : ZMod (2 ^ M))) * x = c w}) = 2 ^ L ∧
      crtCoupledTwistedTrace L M q χq c (fun _ => 1) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S _ _ e χ
    exact crt_primitive_pullback_iff e χ
  · intro M q hq χ₂ χq x
    exact crt_coupledChar_apply M q hq χ₂ χq x
  · intro q _ χ hnt
    exact crt_gl1_orthogonality χ hnt
  · intro L M q _ hL χq hnt c
    exact crt_coupled_trace_bypass_de0155 L M q hL χq hnt c

end CollatzAnalytic.CRTDirichletCharacterTransportAndCoupledTraceCore
