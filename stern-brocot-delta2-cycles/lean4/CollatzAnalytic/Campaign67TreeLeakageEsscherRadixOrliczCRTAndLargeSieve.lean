/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.TreePotentialQuadraticLeakageAndGoursatSpineGapCore
import CollatzAnalytic.EsscherTiltedRenewalAndSupercriticalAdelicDecayCore
import CollatzAnalytic.PrefixRadixAffineDisjointnessAndFrostmanPackingCore
import CollatzAnalytic.OrliczLLogLCarryTailCompressionAndDE0156Core
import CollatzAnalytic.CRTDirichletCharacterTransportAndCoupledTraceCore
import CollatzAnalytic.IterativeLargeSieveBootstrapAndBilinearGramDualityCore

/-!
# Campaign 67 Facade: Tree Leakage, Esscher Tilt, Prefix Radix, Orlicz `L log L`, CRT `GL(1)`, & Large-Sieve Bootstrap (`#469..#474`)

Unified entry point re-exporting all six Campaign 67 principal declarations (`#469..#474`):
- `#469`: `tree_potential_quadratic_leakage_and_goursat_spine_gap`
  (clean-room `OAI/Analysis/TreePotential/Leakage` ellipse supremum & quadratic leakage-energy
  inequality, telescoping `L²` leakage ceiling, and `DE-0154` quadratic-flux Goursat inversion),
- `#470`: `esscher_tilted_renewal_and_supercritical_adelic_decay`
  (clean-room `OAI/Probability/Renewal/Tilt` Esscher exponential tilting, lower tail bound,
  characteristic perturbation, Cramér-Chernoff upper tail, and `#464` supercritical coupling),
- `#471`: `prefix_radix_affine_disjointness_and_frostman_packing`
  (clean-room `OAI/Analysis/PrefixRadix/Affine` prefix-map inversion, incompatible cylinder
  disjointness, overlapping prefix compatibility, and `#466` `0.58` Frostman packing),
- `#472`: `orlicz_llogl_carry_tail_compression_and_de0156_barrier`
  (clean-room `OAI/Analysis/FourierLLogL` Young `L log L` duality, weak-`L¹` Orlicz tail
  compression, bulk-tail `L²` split, and sharp `DE-0156` spike barrier),
- `#473`: `crt_dirichlet_character_transport_and_coupled_trace_formula`
  (clean-room `OAI/NumberTheory/DirichletL/CharacterTransport` CRT character pullback,
  ideal-primitivity invariance, `GL(1)` orthogonality, and `{2^M, q}` trace bypassing `DE-0155`),
- `#474`: `iterative_large_sieve_bootstrap_and_bilinear_gram_duality`
  (clean-room `OAI/NumberTheory/CubicGauss/LargeSieve` exponent bootstrap `4/3 + (2/3)^(n+1) → 4/3`,
  exact discrete bilinear `ZMod N` Gram duality, Schur `L¹` bound, and `#468` Van der Corput).
-/

namespace CollatzAnalytic.Campaign67TreeLeakageEsscherRadixOrliczCRTAndLargeSieve

export CollatzAnalytic.TreePotentialQuadraticLeakageAndGoursatSpineGapCore
  (tree_potential_quadratic_leakage_and_goursat_spine_gap)

export CollatzAnalytic.EsscherTiltedRenewalAndSupercriticalAdelicDecayCore
  (esscher_tilted_renewal_and_supercritical_adelic_decay)

export CollatzAnalytic.PrefixRadixAffineDisjointnessAndFrostmanPackingCore
  (prefix_radix_affine_disjointness_and_frostman_packing)

export CollatzAnalytic.OrliczLLogLCarryTailCompressionAndDE0156Core
  (orlicz_llogl_carry_tail_compression_and_de0156_barrier)

export CollatzAnalytic.CRTDirichletCharacterTransportAndCoupledTraceCore
  (crt_dirichlet_character_transport_and_coupled_trace_formula)

export CollatzAnalytic.IterativeLargeSieveBootstrapAndBilinearGramDualityCore
  (iterative_large_sieve_bootstrap_and_bilinear_gram_duality)

end CollatzAnalytic.Campaign67TreeLeakageEsscherRadixOrliczCRTAndLargeSieve
