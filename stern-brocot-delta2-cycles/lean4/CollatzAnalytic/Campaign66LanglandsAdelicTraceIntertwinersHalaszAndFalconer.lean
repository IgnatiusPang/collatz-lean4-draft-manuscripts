/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.BackwardIntertwinerGoursatTriangleAndDE0154Core
import CollatzAnalytic.AdelicProductFormulaAndMultiEpisodeHeightRigidityCore
import CollatzAnalytic.HalaszFiberEnergyAndParikhSumProductCarryCore
import CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore
import CollatzAnalytic.ModularSpectralTraceFormulaAndDE0155UnitBlindnessCore
import CollatzAnalytic.TwoThreeFejerEquidistributionAndVanDerCorputCore

/-!
# Campaign 66 Facade: Langlands-Inspired Adelic Trace, Intertwiners, Halász & Falconer (`#463..#468`)

Unified entry point re-exporting all six Campaign 66 principal declarations (`#463..#468`):
- `#463`: `backward_intertwiner_goursat_triangle_and_de0154_flux_barrier`
  (clean-room `OAI/Analysis/BackwardIntertwiners` weighted-shift cocycle, exact `0`-premise
  Goursat-triangle forward-backward spine identity, supercritical `#452` coupling, and sharp `DE-0154`),
- `#464`: `adelic_rational_product_formula_and_multivalley_height_rigidity`
  (clean-room `OAI/NumberTheory/Adeles` rational product formula on `ℚˣ`, `{∞, 2, 3}`-adic
  canonical valley evaluations, unconditional `exp(C / 3)` drift rigidity, and tame-prime
  `EffectiveABC` radical chain),
- `#465`: `halasz_fiber_energy_and_parikh_sumproduct_carry_decoupling`
  (clean-room `OAI/NumberTheory/TwoPoint/Halasz` fiber-energy partition, `ZMod N` sum-product
  Cauchy-Schwarz bounds, `3^A`-unit invariance, and Parikh-stratified `wordShortcutOut` decoupling),
- `#466`: `falconer_dyadic_riesz_energy_frostman_collision_and_avoidance`
  (clean-room `OAI/MeasureTheory/Falconer` discrete dyadic Riesz `s`-energy & Frostman
  `L²` collision decay `≤ C * 2^{-s M}`, `#460` `0.58`-threshold discharge, and `DyadicAvoidance`
  union exposure bounds),
- `#467`: `modular_spectral_trace_formula_and_de0155_unit_trace_blindness`
  (finite-space periodic-orbit operator trace, exact Selberg / Poisson convolution trace
  formula on `ZMod N`, spectral-gap rate, and sharp `DE-0155` `2`-adic unit-trace blindness `2^L`),
- `#468`: `two_three_fejer_equidistribution_and_van_der_corput_shift_bound`
  (unconditional `0`-premise `O(N^{-1/11})` and conditional `O(N^{-1/3 + ε})` Fejér-Weyl
  discrepancy on `{x + n log_3 2}`, paired with `0`-premise Van der Corput `L²` shifts).
-/

namespace CollatzAnalytic.Campaign66LanglandsAdelicTraceIntertwinersHalaszAndFalconer

export CollatzAnalytic.BackwardIntertwinerGoursatTriangleAndDE0154Core
  (backward_intertwiner_goursat_triangle_and_de0154_flux_barrier)

export CollatzAnalytic.AdelicProductFormulaAndMultiEpisodeHeightRigidityCore
  (adelic_rational_product_formula_and_multivalley_height_rigidity)

export CollatzAnalytic.HalaszFiberEnergyAndParikhSumProductCarryCore
  (halasz_fiber_energy_and_parikh_sumproduct_carry_decoupling)

export CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore
  (falconer_dyadic_riesz_energy_frostman_collision_and_avoidance)

export CollatzAnalytic.ModularSpectralTraceFormulaAndDE0155UnitBlindnessCore
  (modular_spectral_trace_formula_and_de0155_unit_trace_blindness)

export CollatzAnalytic.TwoThreeFejerEquidistributionAndVanDerCorputCore
  (two_three_fejer_equidistribution_and_van_der_corput_shift_bound)

end CollatzAnalytic.Campaign66LanglandsAdelicTraceIntertwinersHalaszAndFalconer
