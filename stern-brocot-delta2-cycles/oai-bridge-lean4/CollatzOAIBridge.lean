module

public import CollatzOAIBridge.Family382LogTwoDivLogThree
public import CollatzOAIBridge.Family383ClassicalABC

/-!
# Collatz–OAI Families `382` and `383` Lean `v4.34.1` Bridge

Re-exports and combines the two OpenAI Comparator discharge theorems for Campaign 80
(`ConditionalTier3AMasterTheoremCore.lean`, `#531`):
1. `CollatzOAIBridge.Family382LogTwoDivLogThree.oai_family382_discharges_openAILogTwoDivLogThreeExponentTwo`
2. `CollatzOAIBridge.Family383ClassicalABC.oai_family383_discharges_openAIClassicalABCVariantLt`
-/

@[expose] public section

namespace CollatzOAIBridge

export Family382LogTwoDivLogThree (
  OpenAILogTwoDivLogThreeExponentTwo
  irrational_log_two_div_log_three
  oai_family382_discharges_openAILogTwoDivLogThreeExponentTwo
)

export Family383ClassicalABC (
  radNat
  OpenAIClassicalABCVariantLt
  oai_family383_discharges_openAIClassicalABCVariantLt
)

/-- **Combined Campaign 81 Bridge Theorem:**
Unconditionally discharges both OpenAI Families `382` and `383` clean-room hypotheses
(`OpenAILogTwoDivLogThreeExponentTwo ∧ OpenAIClassicalABCVariantLt`) inside the separate
`leanprover/lean4:v4.34.1` Lake project importing OAI `CurvePeriods` and `ABC`. -/
theorem oai_families_382_383_discharge_collatz_tier3a_hypotheses :
    OpenAILogTwoDivLogThreeExponentTwo ∧ OpenAIClassicalABCVariantLt :=
  ⟨oai_family382_discharges_openAILogTwoDivLogThreeExponentTwo,
   oai_family383_discharges_openAIClassicalABCVariantLt⟩

end CollatzOAIBridge

-- APAF Bioinformatics | CollatzOAIBridge.lean | Approved | 2026-12-17
