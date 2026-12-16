module

public import Mathlib
import OAI.NumberTheory.ABC.Main

/-!
# Family `383` Bridge: Discharging `OpenAIClassicalABCVariantLt` from OAI `ABC.Main`

Provides a zero-axiom discharge of the clean-room `OpenAIClassicalABCVariantLt` interface
from OpenAI's formalisation of the effective *abc* conjecture (`OAI.NumberTheory.ABC.Main`).
-/

namespace CollatzOAIBridge.Family383ClassicalABC

open scoped BigOperators

@[expose] public section

/-- Verbatim clean-room `radNat` definition matching
`CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore.radNat`. -/
def radNat (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Verbatim clean-room OpenAI Family `383` `ClassicalABC` strict `<` comparator signature matching
`CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore.OpenAIClassicalABCVariantLt`. -/
def OpenAIClassicalABCVariantLt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ κ_ε : ℝ, 0 < κ_ε ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) < κ_ε * (radNat (a * b * c) : ℝ) ^ (1 + ε)

end

private theorem radNat_eq_oai_radical (n : ℕ) :
    radNat n = OAI.NumberTheory.ABC.radical n :=
  rfl

private lemma coprime_triple_of_coprime_add {a b c : ℕ}
    (hcop : Nat.Coprime a b) (habc : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : Nat.Coprime a c := by
    rw [← habc, Nat.coprime_self_add_right]
    exact hcop
  have hbc : Nat.Coprime b c := by
    rw [← habc, Nat.coprime_add_self_right]
    exact hcop.symm
  intro x hx y hy hxy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact (hxy rfl).elim
  · exact hcop
  · exact hac
  · exact hcop.symm
  · exact (hxy rfl).elim
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact (hxy rfl).elim

private lemma radical_pos_nat (n : ℕ) :
    0 < OAI.NumberTheory.ABC.radical n := by
  unfold OAI.NumberTheory.ABC.radical
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- **Family `383` Discharge Theorem (`Track 81C`):**
Unconditionally discharges `OpenAIClassicalABCVariantLt` from
`OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`. -/
public theorem oai_family383_discharges_openAIClassicalABCVariantLt :
    OpenAIClassicalABCVariantLt := by
  intro ε hε
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε
  refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right K 1), ?_⟩
  intro a b c ha hb hcop habc
  have hc : 0 < c := by omega
  have hpair := coprime_triple_of_coprime_add hcop habc
  have hbound := hK a b c ha hb hc hpair habc
  have hrad_pos : (0 : ℝ) < (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) := by
    exact_mod_cast radical_pos_nat (a * b * c)
  have hrpow_nonneg : 0 ≤ (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ (1 + ε) :=
    (Real.rpow_pos_of_pos hrad_pos (1 + ε)).le
  rw [radNat_eq_oai_radical]
  exact lt_of_lt_of_le hbound (mul_le_mul_of_nonneg_right (le_max_left K 1) hrpow_nonneg)

end CollatzOAIBridge.Family383ClassicalABC

-- APAF Bioinformatics | Family383ClassicalABC.lean | Approved | 2026-12-17
