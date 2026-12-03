import KrasikovLagarias.ExactTreeIdentities
import KrasikovLagarias.MellinDualLPTheorem
import KrasikovLagarias.ZModSpectralDual
import KrasikovLagarias.CertK2
import KrasikovLagarias.CertK5
import KrasikovLagarias.CertK8
import KrasikovLagarias.CertK9

/-!
# Kernel Verification & Axiom Audit (`krasikov-lagarias-reachability`)

Verifies zero `sorryAx` and zero `Lean.ofReduceBool` (`native_decide`) across all
principal Stage 4 (`D02`) & Round 2 (`R2.4`) definitions, theorems, and pure-kernel
`rfl` dual-LP certificates (`CertK2`, `CertK5`, `CertK8`, `CertK9`).
-/

section KernelAudit

-- `KrasikovLagarias.ExactTreeIdentities` (26 declarations)
#check @KrasikovLagarias.ExactTreeIdentities.collatzShortcut
#print axioms KrasikovLagarias.ExactTreeIdentities.collatzShortcut

#check @KrasikovLagarias.ExactTreeIdentities.ReachesOne
#print axioms KrasikovLagarias.ExactTreeIdentities.ReachesOne

#check @KrasikovLagarias.ExactTreeIdentities.reachesOne_one
#print axioms KrasikovLagarias.ExactTreeIdentities.reachesOne_one

#check @KrasikovLagarias.ExactTreeIdentities.reachesOne_two_mul
#print axioms KrasikovLagarias.ExactTreeIdentities.reachesOne_two_mul

#check @KrasikovLagarias.ExactTreeIdentities.reachesOne_preimage_odd
#print axioms KrasikovLagarias.ExactTreeIdentities.reachesOne_preimage_odd

#check @KrasikovLagarias.ExactTreeIdentities.inv2Mod3Pow
#print axioms KrasikovLagarias.ExactTreeIdentities.inv2Mod3Pow

#check @KrasikovLagarias.ExactTreeIdentities.coprimeClasses
#print axioms KrasikovLagarias.ExactTreeIdentities.coprimeClasses

#check @KrasikovLagarias.ExactTreeIdentities.mul2Mod
#print axioms KrasikovLagarias.ExactTreeIdentities.mul2Mod

#check @KrasikovLagarias.ExactTreeIdentities.oddChildMod
#print axioms KrasikovLagarias.ExactTreeIdentities.oddChildMod

#check @KrasikovLagarias.ExactTreeIdentities.coprimeLifts
#print axioms KrasikovLagarias.ExactTreeIdentities.coprimeLifts

#check @KrasikovLagarias.ExactTreeIdentities.mul2Mod_mem_coprimeClasses
#print axioms KrasikovLagarias.ExactTreeIdentities.mul2Mod_mem_coprimeClasses

#check @KrasikovLagarias.ExactTreeIdentities.mul2Mod_injOn
#print axioms KrasikovLagarias.ExactTreeIdentities.mul2Mod_injOn

#check @KrasikovLagarias.ExactTreeIdentities.oddChildMod_mem_and_mod3
#print axioms KrasikovLagarias.ExactTreeIdentities.oddChildMod_mem_and_mod3

#check @KrasikovLagarias.ExactTreeIdentities.oddChildMod_injOn
#print axioms KrasikovLagarias.ExactTreeIdentities.oddChildMod_injOn

#check @KrasikovLagarias.ExactTreeIdentities.lifts_mem_iff
#print axioms KrasikovLagarias.ExactTreeIdentities.lifts_mem_iff

#check @KrasikovLagarias.ExactTreeIdentities.pairwiseDisjoint_coprimeLifts
#print axioms KrasikovLagarias.ExactTreeIdentities.pairwiseDisjoint_coprimeLifts

#check @KrasikovLagarias.ExactTreeIdentities.biUnion_coprimeLifts_eq
#print axioms KrasikovLagarias.ExactTreeIdentities.biUnion_coprimeLifts_eq

#check @KrasikovLagarias.ExactTreeIdentities.reachSet
#print axioms KrasikovLagarias.ExactTreeIdentities.reachSet

#check @KrasikovLagarias.ExactTreeIdentities.reachSetOddFiber
#print axioms KrasikovLagarias.ExactTreeIdentities.reachSetOddFiber

#check @KrasikovLagarias.ExactTreeIdentities.reachCount
#print axioms KrasikovLagarias.ExactTreeIdentities.reachCount

#check @KrasikovLagarias.ExactTreeIdentities.reachSetOddFiber_eq_biUnion
#print axioms KrasikovLagarias.ExactTreeIdentities.reachSetOddFiber_eq_biUnion

#check @KrasikovLagarias.ExactTreeIdentities.even_doubling_subset_reachSet
#print axioms KrasikovLagarias.ExactTreeIdentities.even_doubling_subset_reachSet

#check @KrasikovLagarias.ExactTreeIdentities.odd_preimage_subset_reachSetOddFiber
#print axioms KrasikovLagarias.ExactTreeIdentities.odd_preimage_subset_reachSetOddFiber

#check @KrasikovLagarias.ExactTreeIdentities.preimage_odd_injOn
#print axioms KrasikovLagarias.ExactTreeIdentities.preimage_odd_injOn

#check @KrasikovLagarias.ExactTreeIdentities.preimage_odd_strict_lt
#print axioms KrasikovLagarias.ExactTreeIdentities.preimage_odd_strict_lt

#check @KrasikovLagarias.ExactTreeIdentities.reachSet_one_mem_one
#print axioms KrasikovLagarias.ExactTreeIdentities.reachSet_one_mem_one

-- `KrasikovLagarias.MellinDualLPTheorem` (15 audited declarations + BitTrie type check)
#check @KrasikovLagarias.MellinDualLPTheorem.BitTrie

#check @KrasikovLagarias.MellinDualLPTheorem.trieGetD
#print axioms KrasikovLagarias.MellinDualLPTheorem.trieGetD

#check @KrasikovLagarias.MellinDualLPTheorem.trieGet
#print axioms KrasikovLagarias.MellinDualLPTheorem.trieGet

#check @KrasikovLagarias.MellinDualLPTheorem.checkBinPow
#print axioms KrasikovLagarias.MellinDualLPTheorem.checkBinPow

#check @KrasikovLagarias.MellinDualLPTheorem.checkBinPow_sound
#print axioms KrasikovLagarias.MellinDualLPTheorem.checkBinPow_sound

#check @KrasikovLagarias.MellinDualLPTheorem.checkBinPow_lt_bound
#print axioms KrasikovLagarias.MellinDualLPTheorem.checkBinPow_lt_bound

#check @KrasikovLagarias.MellinDualLPTheorem.dualA
#print axioms KrasikovLagarias.MellinDualLPTheorem.dualA

#check @KrasikovLagarias.MellinDualLPTheorem.isOddChildClass
#print axioms KrasikovLagarias.MellinDualLPTheorem.isOddChildClass

#check @KrasikovLagarias.MellinDualLPTheorem.dualC
#print axioms KrasikovLagarias.MellinDualLPTheorem.dualC

#check @KrasikovLagarias.MellinDualLPTheorem.lpRowCheck
#print axioms KrasikovLagarias.MellinDualLPTheorem.lpRowCheck

#check @KrasikovLagarias.MellinDualLPTheorem.dirichletSum
#print axioms KrasikovLagarias.MellinDualLPTheorem.dirichletSum

#check @KrasikovLagarias.MellinDualLPTheorem.checkBinPowCap
#print axioms KrasikovLagarias.MellinDualLPTheorem.checkBinPowCap

#check @KrasikovLagarias.MellinDualLPTheorem.checkBinPowCap_sound
#print axioms KrasikovLagarias.MellinDualLPTheorem.checkBinPowCap_sound

#check @KrasikovLagarias.MellinDualLPTheorem.lpRowCheckFast
#print axioms KrasikovLagarias.MellinDualLPTheorem.lpRowCheckFast

#check @KrasikovLagarias.MellinDualLPTheorem.krasikov_lagarias_dual_lp_reachability_bound
#print axioms KrasikovLagarias.MellinDualLPTheorem.krasikov_lagarias_dual_lp_reachability_bound

#check @KrasikovLagarias.MellinDualLPTheorem.krasikov_lagarias_dual_lp_reachability_bound_sharded
#print axioms KrasikovLagarias.MellinDualLPTheorem.krasikov_lagarias_dual_lp_reachability_bound_sharded

-- Pure-kernel `rfl` certificate theorems (`CertK2`, `CertK5`, `CertK8`, `CertK9`)
#check @KrasikovLagarias.CertK2.reachesOne_count_k2_lower_bound
#print axioms KrasikovLagarias.CertK2.reachesOne_count_k2_lower_bound

#check @KrasikovLagarias.CertK5.reachesOne_count_k5_lower_bound
#print axioms KrasikovLagarias.CertK5.reachesOne_count_k5_lower_bound

#check @KrasikovLagarias.CertK8.reachesOne_count_k8_lower_bound
#print axioms KrasikovLagarias.CertK8.reachesOne_count_k8_lower_bound

#check @KrasikovLagarias.CertK9.reachesOne_count_k9_lower_bound
#print axioms KrasikovLagarias.CertK9.reachesOne_count_k9_lower_bound

-- `KrasikovLagarias.ZModSpectralDual` (`R2.4`, 13 audited declarations)
#check @KrasikovLagarias.ZModSpectralDual.stdChar
#print axioms KrasikovLagarias.ZModSpectralDual.stdChar

#check @KrasikovLagarias.ZModSpectralDual.zmodFT
#print axioms KrasikovLagarias.ZModSpectralDual.zmodFT

#check @KrasikovLagarias.ZModSpectralDual.sum_stdChar_eq
#print axioms KrasikovLagarias.ZModSpectralDual.sum_stdChar_eq

#check @KrasikovLagarias.ZModSpectralDual.parseval_zmodFT
#print axioms KrasikovLagarias.ZModSpectralDual.parseval_zmodFT

#check @KrasikovLagarias.ZModSpectralDual.dualAReal
#print axioms KrasikovLagarias.ZModSpectralDual.dualAReal

#check @KrasikovLagarias.ZModSpectralDual.dualCReal
#print axioms KrasikovLagarias.ZModSpectralDual.dualCReal

#check @KrasikovLagarias.ZModSpectralDual.kl_zeroth_mode_conservation
#print axioms KrasikovLagarias.ZModSpectralDual.kl_zeroth_mode_conservation

#check @KrasikovLagarias.ZModSpectralDual.klMeanFieldCurve
#print axioms KrasikovLagarias.ZModSpectralDual.klMeanFieldCurve

#check @KrasikovLagarias.ZModSpectralDual.kl_mean_field_pos_of_lt_one
#print axioms KrasikovLagarias.ZModSpectralDual.kl_mean_field_pos_of_lt_one

#check @KrasikovLagarias.ZModSpectralDual.kl_mean_field_le_one_on_one_two
#print axioms KrasikovLagarias.ZModSpectralDual.kl_mean_field_le_one_on_one_two

#check @KrasikovLagarias.ZModSpectralDual.kl_dual_lp_infeasible_on_one_two
#print axioms KrasikovLagarias.ZModSpectralDual.kl_dual_lp_infeasible_on_one_two

#check @KrasikovLagarias.ZModSpectralDual.kl_cert_lifts_to_all_ge
#print axioms KrasikovLagarias.ZModSpectralDual.kl_cert_lifts_to_all_ge

#check @KrasikovLagarias.ZModSpectralDual.kl_symbolic_all_k_mod9_reachability
#print axioms KrasikovLagarias.ZModSpectralDual.kl_symbolic_all_k_mod9_reachability

end KernelAudit
