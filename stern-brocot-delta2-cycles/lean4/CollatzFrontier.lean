/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.AperiodicReductionAndArbitraryKTelescopingCore
import CollatzAnalytic.SharpK00PhaseTransitionCore
import CollatzAnalytic.Sharp2DK00K000PhaseTransitionCore
import CollatzAnalytic.UnconditionalBlockCountWuFloorCore
import CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore
import CollatzAnalytic.TruncatedSubshiftKirchhoffCore
import CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffCore
import CollatzAnalytic.GeneralPrimeKakutaniCornerCore
import CollatzAnalytic.MacroChainResolventKirchhoffCore
import CollatzAnalytic.SyracuseStepAlgebraAndAltCentreChainCore
import CollatzAnalytic.PeriodicCrossPrimeAndMultiPairPillaiCore
import CollatzAnalytic.ConstantValSuperBlockWuFloorCore
import CollatzAnalytic.PeriodicPairFinitenessAndWall2BridgeCore
import CollatzAnalytic.KrasikovMod2bCollapseBase
import CollatzAnalytic.AscRunAllGlideWuFloorAndWall2Core
import CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
import CollatzAnalytic.CycleAscRunWuFloorAndSuperBlockSchlickeweiCore
import CollatzAnalytic.KrasikovStationaryMartingaleBase
import CollatzAnalytic.KrasikovFeketeSpectralCollapseCore
import CollatzAnalytic.ZeroZeroFreeAllPairCycleAndSuperlogCore
import CollatzAnalytic.CyclePeriodAscRunFloorBase
import CollatzAnalytic.CyclePeriodAscRunFloorAndOddCZeroZeroFreeCore
import CollatzAnalytic.KrasikovPowerMeanCappedEscapeAndP3MartingaleCore
import CollatzAnalytic.KrasikovBellmanStageOneReachesSeedCore
import CollatzAnalytic.OddCAscRunBallotAndCycleMedianFloorCore
import CollatzAnalytic.KrasikovProfiniteVariationalAndThreadCore
import CollatzAnalytic.OddCBackwardTreeAndTwoPincerCore
import CollatzAnalytic.KrasikovTwoMapWordBridgeAndPrimitiveRootCore
import CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
import CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
import CollatzAnalytic.KrasikovHaarMutualSingularityCore
import CollatzAnalytic.KrasikovConvolutionConductorRigidityCore
import CollatzAnalytic.KrasikovWordConservationCycleDecayAndEnergyDivergenceCore
import CollatzAnalytic.KrasikovBellmanPowerScalingCore
import CollatzAnalytic.KrasikovStrictSubadditivityDefectCore
import CollatzAnalytic.KrasikovFiniteLevelStrictGapCore
import CollatzAnalytic.KrasikovHaarLogRatioConservationAndTvDefectCore
import CollatzAnalytic.KrasikovGeneralWeightLogRatioAndSizeBiasedCore
import CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapLawAndFiberSandwichCore
import CollatzAnalytic.KrasikovBellmanMultiScaleTowerAndSpreadExponentCore
import CollatzAnalytic.KrasikovBellmanKakutaniCornerExplosionAndSyracuseRatioCore
import CollatzAnalytic.KrasikovBellmanDoobQuotientAndStepRatioMonotonicityCore
import CollatzAnalytic.KrasikovBellmanMartingaleQuotientAndL2EnergyCore
import CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
import CollatzAnalytic.KrasikovDoobRankOneMixingAndDirichletEnergyCore
import CollatzAnalytic.KrasikovDoobTowerNilpotencyAndPolicyKLCore
import CollatzAnalytic.KrasikovDoobAdjointDonskerVaradhanAndFiberSummabilityCore
import CollatzAnalytic.KrasikovDoobGeometricKernelAndThermodynamicFreeEnergyCore
import CollatzAnalytic.KrasikovUltrametricMuckenhouptAndOdometerCv0Core
import CollatzAnalytic.KrasikovRank1PullbackJensenNoGoAndKPDualityCore
import CollatzAnalytic.KrasikovSharpJensenDefectAndShellConservationCore
import CollatzAnalytic.BellmanHellmannFeynmanGreenKubo
import CollatzAnalytic.KrasikovBellmanTropicalMpgMonotonicity
import CollatzAnalytic.KrasikovFiniteAlphaDoubleShiftReduction
import CollatzAnalytic.KrasikovConductorFourierCocycleBase
import CollatzAnalytic.KrasikovMartingaleSublevelIntersection
import CollatzAnalytic.KrasikovSubexpMinToQ1Bridge
import CollatzAnalytic.KrasikovSpineTiltInvarianceAndBulkDecouplingCore
import CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Base
import CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Core
import CollatzAnalytic.KrasikovPoleConditionalEntropyFloorBase
import CollatzAnalytic.KrasikovPoleConditionalEntropyFloorCore
import CollatzAnalytic.KrasikovHalvingChainEntryBandBase
import CollatzAnalytic.KrasikovHalvingChainEntryBandCore
import CollatzAnalytic.KrasikovCoveringEntropyAndMinSumShiftBase
import CollatzAnalytic.KrasikovCoveringEntropyAndMinSumShiftCore
import CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceBase
import CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceCore
import CollatzAnalytic.KrasikovEntryBandDualMeasureAndMinmaxBase
import CollatzAnalytic.KrasikovEntryBandDualMeasureAndMinmaxCore
import CollatzAnalytic.KrasikovEntryBandSchurAndWrapStepBase
import CollatzAnalytic.KrasikovEntryBandSchurAndWrapStepCore
import CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapBase
import CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapCore
import CollatzAnalytic.KrasikovAffineCarryRotationAndPoleNoGoCore
import CollatzAnalytic.KrasikovCappedRatioAndHotPoleStepExclusionCore
import CollatzAnalytic.KrasikovFibreEntropyAndTailShiftCore
import CollatzAnalytic.KrasikovOpenStripMomentsAndSubUnitNoGoBase
import CollatzAnalytic.KrasikovOpenStripMomentsAndSubUnitNoGoCore
import CollatzAnalytic.KrasikovRelFibreMonotonicityAndModP2PrefixTaxBase
import CollatzAnalytic.KrasikovRelFibreMonotonicityAndModP2PrefixTaxCore
import CollatzAnalytic.SyracuseLocalSwapCongruenceAndMultShellIdentityBase
import CollatzAnalytic.SyracuseLocalSwapCongruenceAndMultShellIdentityCore
import CollatzAnalytic.FixedSumSuffixConvolutionAndCharSpectrumNoGoBase
import CollatzAnalytic.FixedSumSuffixConvolutionAndCharSpectrumNoGoCore
import CollatzAnalytic.KrasikovTruncationTailShiftAndSandwichBase
import CollatzAnalytic.KrasikovTruncationTailShiftAndSandwichCore
import CollatzAnalytic.KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceCore
import CollatzAnalytic.KrasikovTruncatedBellmanZeroClosureAndFixedPointCapBase
import CollatzAnalytic.KrasikovTruncatedBellmanZeroClosureAndFixedPointCapCore
import CollatzAnalytic.SumsetAvoidanceEquipartitionAndCarryWordCollapseBase
import CollatzAnalytic.SumsetAvoidanceEquipartitionAndCarryWordCollapseCore
import CollatzAnalytic.KrasikovConstantPolicyFixedPointRigidityBase
import CollatzAnalytic.KrasikovConstantPolicyFixedPointRigidityCore
import CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase
import CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumCore
import CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleBase
import CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleDlog
import CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleCore
import CollatzAnalytic.KrasikovDelayedControlPercolationAndFeynmanKacCGFBase
import CollatzAnalytic.KrasikovDelayedControlPercolationAndFeynmanKacCGFCore
import CollatzAnalytic.KrasikovUniformTwistedNilpotencyAndUntiltedJensenBase
import CollatzAnalytic.KrasikovUniformTwistedNilpotencyAndUntiltedJensenCore
import CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationBase
import CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationMeasure
import CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationCore
import CollatzAnalytic.MahlerAndCongruenceCoveringInstantiationsCore

/-!
# Active Collatz Frontier (`CollatzFrontier`)

Default Collatz-first build entrypoint for `stern-brocot-delta2-cycles/lean4/`, importing
the active `#596` Wu-horizon strict-ballot reduction, `#620`--`#622` phase transitions and
zero-axiom block-count exclusion, and `#625`--`#677` Kirchhoff, step-algebra, Pillai-finiteness,
constant-valuation super-block, Wall-2 suffix-minimum, Krasikov-Lagarias MDP lift duality /
`mod 2^b` collapse (`#634`), all-`u = 1`-glide `ascRunCount` (`#635`), multi-scale telescoping
`T_lift` Syracuse density bridge (`#636`), `FrontierCycleWitness` `ascRunCount` /
`00`-free super-block Schlickewei upgrade (`#637`), Fekete Krasikov spectral collapse &
non-Wiener `Q_B` log-Jensen escape bridge (`#638`), all-`d` `00`-free positive cycle Wu
`κ = 9` height bound / general odd-`c` elimination / conditional `#598` finiteness (`#639`),
universal cycle circuit-count floor / odd-`c` `00`-free finiteness (`#640`), power-mean /
spike-capped Fekete escape / concrete `p = 3` stationary martingale / `3`-adic anti-starvation (`#641`),
and standalone pure-Mathlib projective digit-erasure algebra, general-base `(p, b)` Kirchhoff &
rational-centre/Pillai spines, composite-radix Mahler-Cartier operators, Korec-Znám/Erdős-Selfridge
disjoint congruence coverings, and cross-modulus commutator equilibrium (`#642`),
Krasikov-Bellman-Fekete spectral equivalence & Stage-1 `ReachesSeed` bridge (`#643`),
universal odd-`c` `ascRunCount` strict-ballot exclusion & cycle-period floor (`#644`),
profinite variational continuity & realising `p`-adic unit thread (`#645`), and
universal odd-`c` backward-tree Krasikov growth, `3x + 5` basins, & two-pincer closure (`#646`), and
two-map forward-Collatz profinite transfer, `n`-step parity-word expansion, & Artin primitive-root / non-Wieferich iff (`#647`), and
level-2 cylinder mass cap, `div2`-closed support, & cyclic log-product inequality across all odd primes (`#648`), and
odd-prime sub-unit `L^q` dichotomy, exact zero-slack profinite eigenmeasure existence, `p = 3` Kirchhoff sandwich, & uniform Haar TV separation (`#649`), and
Kahane-Peyriere freezing, exact two-map KL/JS rigidity, & complete `p = 3` Haar mutual singularity (`TV → 1`, `#650`), and
multiplicative convolution factorisation, Young/entropy non-concentration, Dirichlet spectral envelope, & conductor-shift nilpotency/cascade (`#651`), and
`n`-step parity-word adjoint conservation, `p`-adic periodic-orbit decay / Kakutani suppression, Plancherel primitive-shell decomposition, & unconditional `p = 3, α = 1` KL/`L^q`/`∑ E_prim` divergence (`#652`), and
unconditional odd-prime power-scaling inequalities for `klCycleSum`, `klBellmanRadius`, and `feketeKrasikovFloor p α * kirchhoffLamP p α` with non-strict `p = 3` endpoint transfer (`#653`), and
exact Euler-theorem two-map `klCycleSum` recurrence, zero-loss `rpow` subadditivity defect conservation law & telescoping product, two-root `kirchhoffLamP p s = 1` / `α_KP(p)` bracketing, non-pointwise strict power-scaling criterion bypassing `DE-0380`, and unconditional `p = 3` Haar Cesàro defect limit `-log (kirchhoffLamP 3 α₁) < 0` (`#654`), and
exact finite-level policy + subadditivity defect conservation identity & Farkas sub-eigenmeasure inequality, unconditional strict finite-`B` Bellman power scaling `(klBellmanRadius p c B α₂) ^ (α₁ / α₂) < klBellmanRadius p c B α₁` for `orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`, and exact `B → ∞` Fekete strict-scaling transfer criterion (`#655`), and
exact universal `v`- and `B`-independent Haar log-ratio conservation law `mean log(1 + R(u)⁻¹) = p * α * log 2` (plus unconditional active-cycle bound `≤ p * α * log 2` covering dead-coset primes), Jensen mean & Markov tail lower bounds, explicit TV-to-defect floor bridging TV-non-singular eigenmeasures to `#655` strict Bellman gaps, exact derivative sign flip `-(log λ_p)'(1) = log(4 / p)`, and unconditional `α = 81 / 100` prime cutoff (`p = 3` vs. `p ≥ 5`, `#656`), and
exact general-weight log-ratio master identity (for any `ν` and `v > 0`, recovering `#656` at constant `ν`), exact Bellman slack cancellation of `log μ₂` in `nuLogShiftDefect`, zero-TV eigenmeasure Jensen-mean and Markov-to-defect floor under any log-shift cap, and unconditional size-biased `π₁` log-Jensen lower bound `log λ_p(α) + KL(π₁ || μ_Haar)` (`#657`), and
exact nonlinear Bellman eigenvector two-map law (`v u = 2^{-α} v(2u)` off-shell, `×2`-equivariant optimal adversary lifts explaining `DE-0378`, shell two-map min/max sandwich), universal all-odd-prime Haar shell log-ratio conservation without `orderOf`, exact shell reduction of `bellmanPotentialLogShift`, global 1-digit fiber-oscillation eigenvalue sandwich, and `Q1` limit criterion (`#658`), and
multi-scale cylinder extrema two-map hierarchy (`cylMin`, `cylMax`, `cylSpan`), exact pointwise Green's function sandwich & super/sub-eigenvector descent, `K`-step `klLiftIter` & `normalizedSyracuseDensity` eigenvector sandwich, `L¹` span recurrence, global `(min v / mean v)^{1/(B-1)} ≤ μ / λ_p(α) ≤ feketeKrasikovFloor p α` quantifying `DE-0377`, and sub-exponential spread `Q1` criterion (`#659`), and
profinite Kakutani corner fixed-point lift (`oddChildModP_kakutaniCornerModP_eq`), linear Syracuse density corner growth & exact `log_2(p / (p - 1))` threshold, unconditional proof of `DE-0377` (`(3/2)^{B-1} ≤ max v / min v` at `p = 3, α = 1` and exponential divergence for all `α > s_sing(p)`), extremal pinch between `v` and `h_{B-1}`, `v / h_{B-1}` quotient-spread sandwich, and sharpness equivalence (`#660`), and
division-free multi-scale Syracuse density step-ratio Markov monotonicity, Fekete boost & Kakutani upper floor, exact Doob `h`-transform Markov Bellman equation for `q_B = v_B / h_{B-1}`, off-shell `×2`-invariance & on-shell convex-combination sandwich, fiber-step-ratio eigenvalue pinch, and supremum-root Fekete convergence (`#661`), and
universal rank-1 stationary `p`-adic martingale conservation, exact `L²` two-map energy identity & `p = 3` vs. `p ≥ 5` Foil-2 dichotomy at `α = 1`, exact martingale Doob `h`-transform Bellman equation with strict sub-unit fiber pinch, zero-LP strict `ρ_B < 1` criterion, and supremum-root Fekete convergence (`#662`), and
square-root-free two-sided `L²` operator sandwich for `klCycleSum` (`[3/5, 5/3]` at `p = 3, α = 1` vs. `≥ 7p/27 ≥ 35/27` signed expansion for `p ≥ 5`), stationary `π`-measure-preserving dead-coset-safe Doob Markov operator `L²` contraction, exact `KL(π || μ_Haar)` increment & `fiberMin` quadratic lower bound, exact `p = 3` bridge `statSyracuseDensity 3 1 = kirchhoffWeight` with `L²`/`L^p`/Orlicz & `fiberMin → 1` Haar-fraction convergence, and `p = 3` vs. `p ≥ 5` Foil-2 subquadratic `L^{9/5}` / increment dichotomy (`#663`), and
exact `B`-step rank-1 fiber-average mixing of `klLiftIter / λ_p(α)^K` to `statSyracuseDensity · E_Haar[f]`, pointwise Bellman quotient ceiling `q_B ≤ ρ_B^{-B} E_π[q_B]` & dead-coset `klBellmanRadius = 0` corollary, exact `L²(π)` conditional-variance Dirichlet identity, `L¹(π)` slack & `L^s(π)` harmonic contraction (`s ≥ 1`), `L²(π)` Dirichlet-plus-harmonic eigenpair decomposition, sharp Pinsker/KL bound `2 TV_π(q_B, 1)² ≤ KL(q_B || π_{B-1}) ≤ B log(ρ_B⁻¹)` with sublinear-gap `TV → 0` corollary, unconditional `p = 3, α = 1` eigenvector `L^q` (`1 < q < 2`) / `L²` domination by `ρ_B^{-B}`, and `p = 3` vs. `p ≥ 5` Foil-2 ceiling dichotomy (`#664`), and
exact Doob tower conditional-expectation intertwining (`Π_{B+1} ∘ P_{B+1} = P_B ∘ Π_B`), `L²(π)` Pythagoras & singular-value contraction, `B`-step rank-1 nilpotency of `A_B = Π_B ∘ P_B` off dead cosets, pointwise `K`-step harmonic Renyi Bellman quotient ceiling `ρ^{K s} q(u)^s H_{B, K, s}(u) ≤ E_π[q^s]` (`s ≥ 1`), exact optimal-policy log-Laplace identity, exact parameter-free time-reversed kernel `Q_B` KL chain rule & section-mass lower bound, and `p = 3` vs. `p ≥ 5` Foil-2 reversed-KL dichotomy at `α = 1` (`#665`), and
parameter-free adjoint reverse-projection Markov chain `M_B^{rev}` (`L²(π_{B-1})` adjointness to `A_B`, stationarity, universal `B`-step rank-1 nilpotency including dead cosets), policy-section conservation (`E_π[p Z_σ] = E_Haar[h_B(σ)]`, `E_Haar[p Z_σ] = 1` for `B ≥ 2`, exact `D_π` similarity), zero-Jensen-gap Donsker-Varadhan principle at the Doob-twisted bi-eigenpair chain `(tmu, tQ)`, exact section-mass Pythagorean & `M_B^{rev}` + lift-share `θ_σ` KL splits, `B`-step data-processing ceiling `(1 / B) KL(tmu || π_{B-1}) + E[-log θ_σ] ≤ log(p / ρ)`, all-policy Pinsker `L²(π)`-summability with `E_{π_B}[3 Z_{σ_{B+1}}] → 1` at `p = 3, α = 1`, and sharp `p = 3` vs. `∀ p ≥ 5` Foil-2 dichotomy (`#666`), and
exact truncated-geometric kernel formulas for `Q_B`, `M_B^{rev}`, and `θ_σ` (including dead cosets and Wieferich primes), closed-form row entropy `H(M_B^{rev}) < H_∞(α)`, exact KL-to-thermodynamic-free-energy identity, zero-gap variational pressure principle at `(tmu, tQ)`, finite-`d_{B+1}` geometric entropy ceiling, algebraic binary-KL Pinsker floor on `φ_α(v)`, exact two-term non-negative split, wrapped-lift Markov decay, and sharp `p = 3` vs. `∀ p ≥ 5` Foil-2 dichotomy at `α = 1` (`#667`), and
exact `[2/7, 11/7]` Tree-Doubling monotonicity, universal all-odd-prime ultrametric ball convex domination (uniform `RH_{3/2}`), pure-`Finset` Ultrametric Coifman-Fefferman (small-ball decay, uniform `A_{1+1/q₀}`, unconditional `hbase`, power-law Laplace decay, uniform Log-BMO), concrete `2`-branch cover and `(CV₀) ⇒ Q1`, sub-quadratic `C = 1` anchor-band `(WD_ε) ⇒ Q1`, and exact odometer coarse-annihilation (`#669`), and
bijective rank-1 odometer pullback coordinates, exact mod-`p^{M-1}` top-digit shear, exact `d₀`-to-`1` fibre cardinality, global rank-1 factorisation & Haar moment pushforward (`W3-C1`), pure-Jensen no-go (`W3-C2a`), Kahane-Peyrière convexity/duality/exact roots (`W3-B1`), and negative-intercept frozen phase separator (`W3-A3`, `#670`), and
all-`α ∈ (0, 1]` uniform `[2/7, 11/7]` and all-`α > 0` Tree-Doubling sandwiches (`p = 3`, all `3 ∤ c`) with concrete `2`-branch cover (`3 (2^α - 1) 2^{-6 α}`), sharp Hölder parametric pure-`Finset` Coifman-Fefferman suite (`cfAlphaSharp`, layer-cake `q₀ < -log(1 - α₀) / log(2 / c_lo)`), strict convexity `g_t''(z) > 0` with sharp `θ = 1` Haar and eigenmeasure defect floors, and exact zero-constant `#657 + #658` telescoping shell conservation law with shell mass normalisation (`#671`), and
policy-fixed Hellmann-Feynman first derivatives of `log R_σ(α)` and `log ρ_σ(α)`, second-order Green-Kubo & Kipnis-Varadhan Poisson-martingale variance identity, exact Haar conservation of the rank-1 odometer transfer operator, exact `ord_p(2)`-periodic residue decomposition of 1-step Doob mass, and mod-`p^k` finite wrapping identity (`#672`), and
active doubling-subgroup `V_B` Bellman restriction, integer-scaled tropical Max-Min MPG certificate exactness, unconditional monotonicity `k_trop(p, B+1) ≤ k_trop(p, B)` with real limit existence and `k_trop(3, 2) = 2` witness, plus mod-`p` lift-digit bijection, exact finite-`α` double-shift reduction, exact `1/p` core cardinality ratios, and eigenfunction/tropical-limit lifting (`#673`), and
exact non-abelian `Aff(ℤ/p^k ℤ)` conductor-raising additive DFT Fourier cocycle, `p`-term `LTE` phase-cancellation identity, and `L^s` branching-factor derivative `d/ds|_{s=1} log c_F(p, q, s) = kp(p, q)` with `s = 2` `L^2` divergence threshold & `p = 5` twin witness (`#674`), and
exact `r`-step simultaneous sublevel-set inclusion, `(p - 1)^r` branch-sum martingale invariance, `c_min`-slack covering bounds, and certified `p = 3, 5` primitive-root branch instances on `statMart p α` (`#675`, `collatz_conjecture_closed = false`; no `β_r ≥ 1 + ε` claim), and
unconditional universal `SubexpMin ⇒ Q1` / `PolyMin ⇒ Q1` bridge atop `#668`--`#671` primitives with exact `iff` converse, `p = 7` dead-coset falsifier, and `p = 3, α = 1` seed sandwich (`#676`, `collatz_conjecture_closed = false`), and
exact `M`-invariant `#670 W3-C1` spine-tilt renewal identity, `0 < Θ_q ≤ 1` weighted-Jensen defect bounds, and universal bulk-vs-negative-moment decoupling counterexamples (`detPosUnitMeanH` and `L^2`-bounded `p = 3` Mandelbrot cascade, `#677`, `collatz_conjecture_closed = false`), and
unconditional Way 1 additive-block convolution Fourier factorisation, `r = 2` Parseval pigeonhole obstruction (`DE-0485`) with `p = 3` equality witness, multi-factor minor-arc `ℓ¹` / shell-gap reduction into `SB #676`, and `p = 7` dead-coset falsifier (`#678`, `collatz_conjecture_closed = false`), and
unconditional Cramer-Kakutani pole-conditional digit-entropy floor (`α > log_2(p / (p - 1))`), exact `poleHalfModP` off-shell `×2`-invariance, certified `p = 3` (`α = 1`, exact `M = 0` `11/21` witness), `p = 5` (`α = s_*(5)`), and dead-coset `p = 7` witnesses, and non-circular contrast with `SB #676` (`#679`, `collatz_conjecture_closed = false`), and
unconditional halving-chain `2`-power scaling, universal off-shell conditional-entropy invariance, `entryBand ↔ exitBand` bijection and non-Wieferich shell sandwich, primitive-root global minimum confinement to `c mod p` (`p = 3, 5` instantiated), `p = 7` dead-coset sharpness, abstract `k_max(M)` band-excursion lower bound, and direct reduction into `SB #676` (`#680`, `collatz_conjecture_closed = false`), and
unconditional exact `S_min_X` halving-shift identity, entry-band global-maximum confinement, non-Wieferich `mod p^2` `x_last` witness anatomy (`p = 3` at `7 mod 9`, `p = 5` at `11 mod 25`) plugged into `SB #680`, exact and cumulative binomial covering pigeonhole lower bounds, exact binary-entropy root `gammaBinom p`, certified rational brackets `(1.64, 1.70)` (`p = 3`) and `(2.36, 2.40)` (`p = 5`), pure-`Nat` power certificates, and eventual sharpness witnesses (`#681`, `collatz_conjecture_closed = false`), and
unconditional Side-A `2^{+j α}` halving-chain cone invariance of `klBellmanOp`, exact intertwining `L_B(E(h)) = E(L_{entry, B}(h))` on `activeTwoCoset`, exact `(p - 1)×` cardinality and spectral compression `klEntryBellmanRadius p c B α = klBellmanRadius p c B α` for primitive-root odd primes (`p = 3, 5`), exact level-`1` (`w17b`/`w18c` `B = 2`) witnesses (`2 / 7` at `p = 3`, `2206 / 13981` at `p = 5`), `B = 2` bounds, and `p = 7` dead-coset sharpness (`orderOf (2 : ZMod 7) = 3 < 6`, `klBellmanRadius 7 1 B 1 = 0 < klEntryBellmanRadius 7 1 B 1`, `#682`, `collatz_conjecture_closed = false`), and
unconditional Side-A entry-band Collatz-Wielandt weak duality and dual-measure minmax sandwich (same-level and parent-projected, plus policy-dual upper bound), exact `m`-step intertwining `L_B^[m] (E h) = E (L_entry^[m] h)` on `coprimeModP`, supermultiplicativity/submultiplicativity and non-circular `m`-step cone sandwich `entryCWMin v ≤ (entryCWMinIter m v)^{1/m} ≤ ρ_entry(B) ≤ (entryCWMaxIter m v)^{1/m} ≤ entryCWMax v`, exact `α`-bit halving-chain cancellation in `bellmanSyracuseQuotient` and `statDoobQuotient` isolating residual `log2 q_B` oscillation strictly to lift-branch mismatches on `E_B`, level-`1` tightness witnesses (`p = 3, 5, 7`), and `p = 3, B = 2` non-vacuity witness (`#683`, `collatz_conjecture_closed = false`), and
unconditional Side-A finite-set Schur-complement reduction (`min lam (schurBulkMin P vR vP) ≤ ρ_entry(B) ≤ max lam (schurBulkMax P vR vP)` without a guessed pointwise cap on `v_P`, monotone Picard pole iteration, and zero-slack eigenpair recovery), closed-form single-pole affine elimination (`singlePoleOpt` maximising feasible `t` and improving `schurBulkMin`), exact wrap-step odd-branch share identity at `u ∈ E_{B-1}` (`h_{B-1}(w) = 2^{d α} h_{B-1}(w') (1 - syracuseOddShare s)`, exact `log2` Doob-quotient decomposition, off-shell collapse, and parent-fibre Lipschitz bound), certified `p = 3, c = 1, α = 1, B = 2` single-pole Schur witness sharpening `2 / 7` to `1 / 2 ≤ klEntryBellmanRadius 3 1 2 1 = klBellmanRadius 3 1 2 1` (`singlePoleOpt = 5636 / 18119`, `schurBulkMin = 9739 / 18119`), and exact wrap-step witness on `liftFiber 3 1 1 = {1, 4, 7}` (`#684`, `collatz_conjecture_closed = false`), and
unconditional Side-A odometer-predecessor density decomposition at level `M + 1` on `coprimeModP p (1 + M + 1)` (unconditional `⇐` and parent-positivity `iff` for `statSyracuseDensity` and `normalizedSyracuseDensity`), non-Wieferich dead-`p^2`-shell anti-adjacency, `entryBand \ deadP2Shell` non-emptiness, and `c + p^2 Z` global-minimiser exclusion with certified `p = 3` (`α = 1`: `1/4`, `α = 2`: `1/16`) and `p = 5` (`α = 1`: `1/16`) witnesses via `2^d * argmin mod p^{M+2}`, exact `S_min_X` odometer-step Lipschitz bound (`2 ≤ M`, `c = 1`), exact `2^S X_M ≡ F_{p, M}(a) (mod p^M)` typical-slice bijection, Hensel `d`-shift identity, non-Wieferich last-digit anti-collision (`orderOf (2 : ZMod (p^2)) = p * d`), and exact `p`-adic upper local dimension equivalence `dMaxDensity p hp α = 1 - log(ρ_*(p, α)) / log p` (`dMaxDensity = 1 ↔ feketeKrasikovFloor = 1`) under `orderOf (2 : ZMod (p^2)) = p * (p - 1)` (`#685`, `collatz_conjecture_closed = false`), and
unconditional Side-A exact affine carry-rotation disintegration of `H_{L+d}(u₀ + p^L y)` on `X_{L+d} = X_L + p^L 2^{-S_L} X'_d (mod p^{L+d})`, exact `1^L` Kakutani pole carry identity `X_L(1^L) ≡ -(p - 2)^{-1} + p^L ((p - 2)^{-1} 2^{-L}) (mod p^{L+d})` with canonical `u_L^* + p^L c_L^*` shift and rotation cancellation, discrete atom unit-survival upper bound `P(unit) ≤ 1 - w` and exponential `E_2(Z | unit) ≥ w^2 φ(p^d)` lower bound instantiated at the `1^L` pole conditional law, `p(1 - q) > 1` pole density growth, and certified `p = 3` (`poleRes 3 2 = 8, poleCarry 3 2 1 = 0`) and `p = 5` (`poleRes 5 4 = 208, poleCarry 5 4 2 = 20`) witnesses (`#686`, `collatz_conjecture_closed = false`), and
unconditional Side-A capped step-ratio `Γ_{L,d}(τ₀)` antitonicity and full-domain step inequality `Γ_{L,d}(τ₀) * min(min H_L, τ₀) ≤ min H_{L+d}`, hot-pole uncapped step-ratio upper bound `Γ_{L,1}(∞) ≤ H_{L+1}(u_L^* + p^L (c_L^* mod p)) / H_L(u_L^*) ≤ (p / (p - 1)) * (1 - w_pole) * max H_1` via `SB #686` with certified `p = 3, q = 1/2, L = 2` witness (`≤ 3 / 2`), and `O(log M)` telescoping reduction of sub-exponential `Γ_{L, ⌊θ L⌋}(τ₀) ≥ p^{-o(L)}` to `feketeKrasikovFloor p α = 1` (`SB #676`) and `dMaxDensity p hp α = 1` (`SB #685`, `#687`, `collatz_conjecture_closed = false`), and
unconditional Side-A fibre word-entropy identity, `w_max(u)` attainment, short-sum floor `S_min(u) ≥ L σ_*(p, q) + log((p - 1) / (p H_L(u))) / log(1 / q)`, phase equivalence `1 / (1 - q) > σ_*(p, q) ↔ s_sim(p, q) > 1`, and non-Wieferich (`v_p(2^o - 1) = 1`, `ρ = q^o`) tail-shift carry bounds (`w_max ≤ 1 - ρ`, `max_c P(c_L = c | u) ≤ (1 - ρ) / (1 - ρ^p)`, `min_y P(p ∤ (y - c_L) | u) ≥ ρ (1 - ρ^(p - 1)) / (1 - ρ^p) > 0`, `E_2 ≤ p ∑ π_j^2`, `H(c_L mod p | u) ≥ H(π(p, ρ)) > 0`) with certified `p = 3` and `p = 5` witnesses (`#688`, `collatz_conjecture_closed = false`), and
unconditional Side-A `SB #650`–`SB #670` free-energy identity `λ_p(α s) / λ_p(α)^s = exp(f_{p, α}(s)) = (1 / (p (1 - q_odo^s))) ∑ c_{r₀}(p, α)^s`, exact open-strip `r_crit` bifurcation (`f > 0` on `(0, 1)` for `α < α_KP`, `f < 0` on `(1, ∞)` for `α ≤ s_sing(p)`, unique `r_crit > 1` on `(s_sing(p), α_KP(p))` with `r_crit < 2 ↔ s_f2(p) < α`, plus `p = 3, 5` witnesses), weighted Hölder `L^q` lower bound with unconditional `p = 3, α = 1` `L^q` no-go via `SB #624` and `SB #649`, and fixed-`k` rank-1 odometer column `q`-sum asymptotic disjointness via `2`-adic path-endpoint injectivity (`liminf_{m_in → ∞} max_w p^{-k} ∑_u K_k(u, w)^q ≥ exp(k f_{p, α}(q))`, `#689`, `collatz_conjecture_closed = false`), and
unconditional Side-A relative-fibre ratio monotonicity `r_d(m) ≤ r_d(m + 1)` and antitonicity `R_d(m + 1) ≤ R_d(m)` on `activeTwoCoset p 1 (1 + m)` with finite-period convex-combination identity, telescoping lower bound `r_d(m₀)^{1/d} ≤ feketeKrasikovFloor p α` and `dMaxDensity` upper bound under `orderOf (2 : ZMod (p^2)) = p * (p - 1)`, certified exact rational witnesses (`p = 3, α = 1`: `2/7 < 5240/15257`; `p = 3, α = 2`: `4/91 < 53493568/1146723055`; `p = 5, α = 1`: `2206/13981`), general-`p` `mod p^2` prefix-tax `k₁ ≥ 2 ord_p(2)` (`p = 3`: `7 mod 9`, `5 mod 9`, `25 mod 27` double tax; `p = 5`: `11 mod 25`), dead-class hole reduction, and `REQ-06` `mod 9` consecutive-level disjointness (`#690`, `collatz_conjecture_closed = false`), and
unconditional pure-Mathlib universal backward Syracuse local-swap linear congruence `(2^{S'} - 2^S) n ≡ C' - C (mod p^{L + r})`, exact Hamming-2 `S`-preserving swap criterion `orderOf (2 : ZMod (p^{M - i})) ∣ d` (`h2_s0 = 0` emptiness for `d < ord` and `p = 3, 5` sharpness witnesses), exact random-residue shell mean, tilted free-energy bound `T(s, α) ≤ 0` with unique maximum at `sStar α = 2^α / (2^α - 1)` and `α_binom(p)` bridge, non-Wieferich `v_0` step law, and certified `p = 3, 5` reconvergence & contrast witnesses (`#691`, `collatz_conjecture_closed = false`), and
unconditional exact negative-hypergeometric suffix-convolution identity for fixed-sum bulk-saddle ratios and Dirichlet characters of conductor dividing `p^k` (`w_{M,k,S}(T)` summing to `1`), negative-binomial scaling limit as `M → ∞`, `S_M / M → s > 1`, exact multiplicative Parseval identity, `ℓ¹` lower-bound obstruction, `L²` criticality factor (`= 1` at `(3, 1)`, `5/3` at `(5, 1)`, `> 1` for `2^α > 3/2` at `p = 5`), random-bin `ℓ¹` divergence threshold (`p = 3, s = 2`; `p = 5, s = 2, 3`), and universal `SB #677` uniform-character `L²`-blindness witness `detPosUnitRatio` (`‖Ñ_M(χ)‖ = (1 - c^M) / (φ(p^M) - 1)`, `L² → 0`, `ℓ¹ → 1`, `min R = c^M → 0`, `#692`, `collatz_conjecture_closed = false`), and
unconditional exact truncation-tail shift identity `Δ_B^{(d M)} v u = q^{d M} (L_∞ v)(2^{d M} u)`, closed finite geometric-sum identity for `fullEntryOp`, exact `ord_{p^2}(2)` row-sum invariance and periodicity (`raw_frac / q^K = 1` at `K = m · ord_{p^2}(2)` for all odd primes `p ≥ 3` with `orderOf (2 : ZMod p) = p - 1`, certified at `p = 3`, `K = 6, 12` and `p = 5`, `K = 20`), exact two-sided non-perturbative Bellman truncation sandwich and upper ratio bound `ρ_B^{(K)} ≤ ρ_B^{(∞)} / (1 - q^K)`, exact Hellmann-Feynman `HasDerivAt` formula under strict unique policy margin `δ > 0`, and `SB #677` zero-truncation-tax witness (`p_bad = 1/100`, `w_hi = 101/100`, `m_HF / q^K = 1`, `#693`, `collatz_conjecture_closed = false`), and
unconditional pure-Mathlib closed-form additive and multiplicative energy of `U_M = (ℤ/p^Mℤ)ˣ` for all odd primes `p ≥ 3` and `M ≥ 1` (`E_2^+ = p^{3M - 3} (p - 1) (p^2 - 3p + 3)`, `E_rand^+ = p(p^2 - 3p + 3)/(p - 1)^3 = 1 + 1/(p - 1)^3`: `9/8`, `65/64`, `217/216`; `E_rand^× = 1`), exact simultaneous additive/multiplicative `p`-adic ball coincidence `u₀ + p^k ℤ/p^Mℤ = u₀ (1 + p^k ℤ/p^Mℤ)` (`1 ≤ k ≤ M`, `E_2^+ = E_2^× = |B|^3`, `|B + B| = |B · B| = |B|`, ratio `p / (p - 1)`), linearised non-empty subset equality (`2k ≥ M`), lifting scaling across `π⁻¹(S)` (`p^{3(M - r)}`), and sharp `k = 0` (`{1, -1}` mod odd `N ≥ 3`: `6 < 8`, `3 > 2`), `2k < M` (`{7, 70, 214} mod 243`: `15 < 19`), and non-singleton `mod p^2` lift (`9/8`, `15/16`) counterexample witnesses (`#694`, `collatz_conjecture_closed = false`), and
unconditional Wave L9 (`DE-0524`) normalised truncated entry-band operator `L_B^{(K)} = (fullEntryOp - truncTailOp) / (1 - q^K)` (`∑_{k=1}^K w_k = p`), `α`-independent Knaster-Tarski `zeroClosure` / `aliveSet` soundness, universal all-`B ≥ 2` 1-branch rational fixed-point spectral cap `ρ_B^{(K)} ≤ w_{k_*}` (certified at `p = 3, K = 4`: `u_* = 13⁻¹`, `1/5` at `α = 1`, `3/85` at `α = 2`, `alive = 0` for `B = 3..6` in `2, 5, 7, 11` steps; `p = 5, K ∈ {8, 10}`: `u_* = 216⁻¹`, `8/51`, `160/1023`, `alive = 0` at `B = 3` in `2` steps), and exact `SB #682` `p = 3, K = 5` return-step folding (`9/31`) vs. `DE-0523` pre-halving (`6/31`) dichotomy on `7 mod 9` (plus `K = 6`: `2/7` vs. `5/21`; `5 mod 9`: `15/31`; `p = 5, K = 12`: `43/273`), keeping `orderOf (2 : ZMod p) = p - 1` (`#695`, `collatz_conjecture_closed = false`), and
unconditional Wall 1C (`DE-0509` / `DE-0511`) pure-Mathlib general `p`-adic sumset-avoidance `#615` Re/Im Parseval equipartition (`∀ p prime, 1 ≤ k < M, f : ZMod (p^M) → ℂ`), exact non-covariant LSB carry identities (`x ^^^ c ^^^ (x + c) ≡ 2 T_L`, `T_L(x; 1) = (2^{v_2(x+1)} - 1) % 2^L`, `T_L, Q_L ≡ 3 mod 4`), refined `S_L^{add}` avoidance (`c ≡ 1 mod 8 → {6}`, `c ≡ 5 mod 16 → {10, 14}`, sharpness `c = 13 → {2, 6, 10, 14}`), universal delayed `k = 7` `u_y1` odd-frequency equipartition (`∀ L ≥ 8, ∀ odd c`) via the exact `19`-element length-8 ballot prefix set `S_7` avoiding `0` in `S_7 + S_7 mod 128`, and `S = {1, 3}` sharpness witness (`8 > 0`; `#696`, `collatz_conjecture_closed = false`), and
unconditional Side-A constant-digit lift policy operator (`entryConstPolicyOp` built from `SB #668` `klPolicyStep` and `SB #682` `entryLift`), universal odd-prime `k = 1` fixed-point lift compatibility (`D_p = 2^{d-1}(p - 2) ≡ -1 mod p`, `u_{**, B} = (-D_p^{-1}) mod p^B`, diagonal lower bound `≥ p (1 - 2^{-α})`, cyclic-scan geometric boost, certified `p = 3, 5, 7` periods `1, 2, 4` across all `B ≥ 2`), universal Fermat-prime (`p = 2^m + 1`, `ord_p(2) = 2m`) all-`1` constant-policy rigidity (`≥ p (1 - 2^{-α}) 2^{-(m-1) α}`, `1 + 1/2^m > 1` at `α = 1`, `p = 3` `α > log_2(3/2)` and `p = 5` quadratic region), `SB #668` sharpness at `p = 3, c = 1, α = 1, B = 2` (`{8/7, 11/7, 2/7}`, mean `1`, min `2/7`), and certified `p = 3, B = 6, j₀ = 2` rational `3`-cycle `{10, 76, 175} ⊂ E_5` (`μ ≥ 3 (1 - 2^{-α}) 2^{-α/3}`; `#697`, `collatz_conjecture_closed = false`), and
unconditional Side-A finite-state Doob Gibbs/DV/KS/EP identities (`doob_gibbs_ks_identity`, `doob_dv_rowsum_identity`, `doob_dv_variational_le`, `ksEntropy_time_reversal_eq`, coboundary-free `doob_entropy_production_coboundary_free`, `ksEntropy_le_shannonEntropy`, `3 × 3` twisted cyclic witness `EP = (1/3) log 3 > 0`), uniform Haar left eigenvector (`L_unif^T 1 = 1`), universal `B ≥ 3` policy-independent `mod p^2` entry-band row sums (`orderOf_two_pow_pred_mod_pow`, `entryBand_dst_mod_p2_depends_only_on_j`, `entryBand_rowSum_policy_indep_mod_p2`, universal mean `1`, exact `(3, 1/2)`, `(3, 1/4)`, `(5, 1/2)` evaluations, `log ρ_B ≤ E[log S_{p, w_e}]`, `KL ≤ log p - log ρ_B`; `#698`, `collatz_conjecture_closed = false`), and
unconditional Side-A finite-state log-sum inequality & KL data-processing (`log_sum_ineq_finset`, `klDiv_coarse_le`, `edgeKLGen_coarse_le_of_factor`), exact 2-substep coarse-to-fine chain rule (`coarse_kl_two_substep_chain_rule`: `Delta_coarse^{sym}(k) ≤ Delta_coarse^{asym}(k) ≤ Delta_coarse^{sym}(k + 1) ≤ -log ρ`) with `SB #677` zero-increment witness (`sb677_raw_zero_increment_witness`, `sb677_const_rowsum_witness`), exact `mod p^k` discrete-log bijection (`gPowMod_mod_pk_iff`, `dlog_mod_pk_bij`), exact `mod p^2` preimage marginal (`entryBand_unif_left_mod_p2_marginal`), exact double stochasticity of `P_{unif, row}` (`entryBand_unif_row_doubly_stochastic`: `h_row = Haar`), exact uniform-lift Perron-Frobenius `mod p^2` marginal (`entryBand_unif_pf_mod_p2_marginal`, certified `(3, 1)` `[8/21, 11/21, 2/21]`), and exact rectangular coarse kernel `P_raw^{(k+1 → k)}` policy-independence and `B`-invariance (`entryBand_coarse_rect_kernel_policy_indep_and_B_inv`; `#699`, `collatz_conjecture_closed = false`), and
unconditional Side-A `(B - 2)`-step delayed-control percolation shift (`delay_path_exact_shift`, `delay_path_mod_p2_invariance_and_shift`: `u_m^{(t_0)} ≡ u_m^{(0)} (mod p^2)` for `0 ≤ m ≤ B - 3`, `u_{B-2}^{(t_0)} ≡ u_{B-2}^{(0)} + t_0 p 2^{-∑ j_ℓ} ≡ u_{B-2}^{(0)} + t_0 p 2^{S_net} (mod p^2)` under arbitrary intermediate lifts), exact coarseness promotion (`coarse_step_lift_indep_and_promote`), intermediate-policy independence of `C_B` (`delayedChannelCB_policy_indep`), Bellman tower child degeneracy for `1 ≤ k ≤ B - 2` (`bellmanTower_child_degeneracy`), `Z_{B-2}(u_0, t_0)` `t_0`-invariance (`partitionFn_Bm2_t0_invariant`), exact uniform-lift Feynman-Kac left eigenvector (`tiltedUnifOp_left_eigenvector`: `1^T (diag(S^β) P_{unif, row}) = E_Haar[S^β] 1^T`, `ρ_unif(0) = ρ_unif(1) = 1`, `ρ_unif(2) = 9/7` for `(3, 1)`, `13/7` for `(3, 2)`), universal Collatz-Wielandt / Bellman upper bound (`bellman_subeig_le_haar`, `exists_policy_cw_le_haar_of_unif_eig`), strict convexity of `β ↦ log E_Haar[S^β]` (`haarCGF_strictConvexOn`), and unconditional `Λ_B(β) < 0` on `(0, 1)`, `Λ_B(1) ≤ 0`, and `β_*(B) ≥ 1` (`cgf_neg_and_root_ge_one`; `#700`, `collatz_conjecture_closed = false`), and
unconditional Side-A universal `(B - 2)`-step rank-`1` nilpotency, exact adjoint coarsening (`M_w^T : C_{k+1} → C_k` for `1 ≤ k ≤ B - 2`), left eigenvector `1^T M_w = μ_w 1^T`, minimal-polynomial annihilation `(M_w - μ_w I) M_w^{B-2} = 0`, exact real and complex eigenvalues `λ ∈ {0, μ_w}`, characteristic polynomial `(X - C μ_w) X^{N - 1}`, all-`m ≥ 1` trace `tr(M_w^m) = μ_w^m`, and Fredholm determinant `det(I - z M_w) = 1 - μ_w z` over `ℝ` and `ℂ` for all positive `mod p^2`-measurable weights `w` (instantiating to `P_{unif, row}`, `L_unif`, and `SB #700` `tiltedUnifOp`), zero-KL untilted-policy stationary DV/Jensen lower bound `∑ μ log S ≤ log ρ` (general and for every policy `σ`), and certified `SB #677` lift-dependent `p = 3, B = 4` non-nilpotent contrast (`c = 1/100`, exact `2 × 2` minor `-11 / 60000 ≠ 0`; `#701`, `collatz_conjecture_closed = false`), and
unconditional Side-A finite-abelian self-convolution projection commutation (`π_* (μ * ν) = (π_* μ) * (π_* ν)` for additive `modProj` and multiplicative `unitModProj`), exact `p`-adic Syracuse geometric measure `syracuseNu` projectivity and `M`-independent mod-`p` additive self-convolution law (with exact `p = 3` closed form `(2q, 1, q^2) / (1 + q)^2` summing to `1`, `q = 1/2` `(4/9, 4/9, 1/9)` and `q = 1/4` `(8/25, 16/25, 1/25)`), exact additive and multiplicative autocorrelation-energy and cyclic Parseval identities (reusing `SB #678` `parseval_probAddFT`), extremal monotonicity (`min μ ≤ min (μ * ν)`, `max (μ * ν) ≤ max μ`), unit additive lower bound `(p - 2) p^(M-1) m^2 ≤ (μ *_{add} μ)(s)` (reusing `SB #694` `addRepCount_unitGroupFinset`), exact multiplicative Fourier character factorisation `ν̂_{M+2}(χ) = ((1 - q) χ(2)⁻¹ / (1 - q χ(2)⁻¹)) E[χ(1 + p X_{M+1})]`, fixed-point pole `x_* = (2 - p)⁻¹` lower bounds at `2 x_*`, `x_*`, and `x_*^2`, and Garsia geometric-step entropy identity `H(Geom(1 - q)) = (-(1 - q) log(1 - q) - q log q) / (1 - q)` with `s_sim(p, α)` bridge (`#702`, `collatz_conjecture_closed = false`) theorems.
-/

/- APAF Bioinformatics | CollatzFrontier.lean | Approved | 2026-12-27 -/
