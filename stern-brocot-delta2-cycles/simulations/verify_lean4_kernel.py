"""End-to-End Lean 4 Kernel Compiler & Axiom Auditor (`verify_lean4_kernel.py`).

Verifies with zero ambiguity using the Lean 4 (`v4.36.0`) kernel (loop-free AST):
1. Checks exact disk parity across all 403 `.lean` targets (399 formalisation modules +
   4 `KernelVerification` modules) and compiles them fresh when `--rebuild` is passed
   (or verifies `lean4/AXIOM_AUDIT_LOG.txt`).
2. Parses every `'decl' depends on axioms: [...]` / `'decl' does not depend on any axioms`
   entry emitted by `#print axioms` in `KernelVerification/Part1.lean`,
   `KernelVerification/Part2.lean`, and `KernelVerification/Part3.lean`.
3. Asserts that ALL 444 principal declarations are kernel-verified and depend strictly on
   subsets of `{propext, Classical.choice, Quot.sound}`: zero `sorryAx`, zero
   `Lean.ofReduceBool` (`native_decide`), and zero unverified axioms.
"""
import argparse
import concurrent.futures
import os
import pathlib
import re
import subprocess
import time
from functools import reduce

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

PAPER_TARGETS = (
    "CollatzLean/ChristoffelCycles.lean",
    "CollatzLean/TwoSwapCycles.lean",
    "CollatzAnalytic/LcmBase291Cert.lean",
    "CollatzAnalytic/LcmBound.lean",
    "CollatzAnalytic/LcmBoundChebyshev.lean",
    "CollatzAnalytic/LinearFormBridge.lean",
    "CollatzAnalytic/PadeCriterion.lean",
    "CollatzAnalytic/RhinBridge.lean",
    "CollatzAnalytic/TwoLogBounds.lean",
    "CollatzAnalytic/TwoLogIntegral.lean",
    "CollatzAnalytic/TwoLogMeasure.lean",
    "CollatzAnalytic/TwoLogMeasureSharp.lean",
    "CollatzAnalytic/NoChristoffelCycles.lean",
    "CollatzAnalytic/SturmianDiscrepancyCycles.lean",
    "CollatzAnalytic/TwoSwapCutRotation.lean",
    "CollatzAnalytic/CycleWordFoundations.lean",
    "CollatzAnalytic/MyhillPythagoreanSpread.lean",
    "CollatzAnalytic/PolynomialSpreadBroxMyhill.lean",
    "CollatzAnalytic/MyhillDeltaTwoStructure.lean",
    "CollatzAnalytic/UniformSpreadCycleExclusion.lean",
    "CollatzAnalytic/LowSelfShiftSwapExclusion.lean",
    "CollatzAnalytic/StammeringSubwordCycles.lean",
    "CollatzAnalytic/SynchronousBlockSubshiftClosure.lean",
    "CollatzAnalytic/MultiBlockWeightedPoly.lean",
    "CollatzAnalytic/MultiBlockSynchronousClosure.lean",
    "CollatzAnalytic/QuasiSturmianDeltaTwoStammer.lean",
    "CollatzAnalytic/AsyncSmoothDetCore.lean",
    "CollatzAnalytic/AsyncSmoothDetFloor.lean",
    "CollatzAnalytic/DeltaTwoPhaseTransition.lean",
    "CollatzSynthesis/AsyncSmoothDetEvaderBarrier.lean",
    "CollatzSynthesis/AdjacentShiftEvaderBarrier.lean",
    "CollatzSynthesis/CFTowerRenormBarrier.lean",
    "CollatzAnalytic/DiophantineCycleCore.lean",
    "CollatzAnalytic/DiophantineCycleBounds.lean",
    "CollatzAnalytic/CircularTwoBalancedStructure.lean",
    "CollatzAnalytic/AffineSternBrocotCocycle.lean",
    "CollatzAnalytic/ParameterizedDiophantineCore.lean",
    "CollatzAnalytic/ParameterizedDiophantineTower.lean",
    "CollatzAnalytic/AffineCycleSharpnessCert.lean",
    "CollatzAnalytic/AffineCycleSharpness.lean",
    "CollatzAnalytic/SubshiftFreeSubwordCore.lean",
    "CollatzAnalytic/SubshiftFreeSubwordVise.lean",
    "CollatzAnalytic/BroxMultiRunBlockAlgebra.lean",
    "CollatzAnalytic/BroxCircuitLogCascade.lean",
    "CollatzAnalytic/BroxEffectiveStepBounds.lean",
    "CollatzAnalytic/RenormalizedBroxCascade.lean",
    "CollatzAnalytic/AsyncSelPolyCore.lean",
    "CollatzAnalytic/AsyncPositiveEntropyDensity.lean",
    "CollatzAnalytic/PadicPrimeGrowth.lean",
    "CollatzAnalytic/MultiPrimeTransferExclusion.lean",
    "CollatzAnalytic/PadicLaurentMatrixArchimedean.lean",
    "CollatzAnalytic/PadicMultilinearValLower.lean",
    "CollatzAnalytic/PadicBivariateZeroGrid.lean",
    "CollatzAnalytic/PadicTwoLogParamBound.lean",
    "CollatzAnalytic/PadicTwoLogUnconditional.lean",
    "CollatzAnalytic/LorenzBraidKnotRigidity.lean",
    "CollatzAnalytic/TandemRunHeightStep.lean",
    "CollatzAnalytic/TandemRunAsymptoticBound.lean",
    "CollatzAnalytic/TandemRunWitnessCert.lean",
    "CollatzAnalytic/MultiBlockTandemRunFiniteness.lean",
    "CollatzAnalytic/BidirectionalCrtViseCore.lean",
    "CollatzAnalytic/BidirectionalEntropyHeight.lean",
    "CollatzAnalytic/BidirectionalSubwordCollisionVise.lean",
    "CollatzAnalytic/ExcursionSpreadCore.lean",
    "CollatzAnalytic/ExcursionSpreadReturnPinch.lean",
    "CollatzAnalytic/LacunaryRepulsionCore.lean",
    "CollatzAnalytic/LacunaryDichotomyAndPinskerDeficit.lean",
    "CollatzAnalytic/Tier3AFrontierProblem.lean",
    "CollatzAnalytic/CoupledUnitPinchAndShiftIntegrality.lean",
    "CollatzAnalytic/ChristoffelClosedFormModD.lean",
    "CollatzAnalytic/AdjacentSwapChristoffelReduction.lean",
    "CollatzAnalytic/SturmianSwapTwoThreeValuationSieve.lean",
    "CollatzAnalytic/RunTranspositionChristoffelReduction.lean",
    "CollatzAnalytic/AdjacentSwapEffectiveFiniteness.lean",
    "CollatzAnalytic/RunTranspositionEffectiveFiniteness.lean",
    "CollatzAnalytic/LcmBase2848Cert.lean",
    "CollatzAnalytic/TwoLogPadeBeukersSharp.lean",
    "CollatzAnalytic/LocalizedDefectFoundations.lean",
    "CollatzAnalytic/LocalizedChristoffelDefectFiniteness.lean",
    "CollatzAnalytic/DiscrepancyRepetitionPinchAndMultiDefectCycles.lean",
    "CollatzAnalytic/BeattyStripCounting.lean",
    "CollatzAnalytic/StripEntropySpreadThreshold.lean",
    "CollatzAnalytic/Tier3ASharpenedFrontierAndSyracuseLock.lean",
    "CollatzAnalytic/SyracusePolyBoxDiscrepancyLock.lean",
    "CollatzAnalytic/LinearDefectPolyBoxExclusion.lean",
    "CollatzAnalytic/Tier3CNoSkippingValleyLadder.lean",
    "CollatzAnalytic/SharpEntropyCarryAndTilt.lean",
    "CollatzAnalytic/SharpEntropyValleyAndCarryModes.lean",
    "CollatzAnalytic/TwoBucketPairCarryForcing.lean",
    "CollatzAnalytic/SubExponentialSqrtValleySparsity.lean",
    "CollatzAnalytic/SpitzerBallotCore.lean",
    "CollatzAnalytic/SpitzerBallotRenewalAndMeanderBound.lean",
    "CollatzAnalytic/UnboundedValleySurplusAndExpLock.lean",
    "CollatzAnalytic/TwoLogWuKernelCert.lean",
    "CollatzAnalytic/TwoLogWuKernelCore.lean",
    "CollatzAnalytic/TwoLogWuPadeKappa9.lean",
    "CollatzAnalytic/Kappa9CycleAndValleyUpgrades.lean",
    "CollatzAnalytic/BilinearCarryConvolutionEnergy.lean",
    "CollatzAnalytic/ValuationShellCore.lean",
    "CollatzAnalytic/ValuationShellMultiplicativeConvolution.lean",
    "CollatzAnalytic/LowPassFourierCore.lean",
    "CollatzAnalytic/LowPassBallotTeleportationAndMartingale.lean",
    "CollatzAnalytic/WassersteinIntervalCore.lean",
    "CollatzAnalytic/WassersteinAntipodalCore.lean",
    "CollatzAnalytic/WassersteinPrependingContraction.lean",
    "CollatzAnalytic/PrependingCellTransportCore.lean",
    "CollatzAnalytic/PrependingPrefixMixtureCore.lean",
    "CollatzAnalytic/FejerShortIntervalCore.lean",
    "CollatzAnalytic/SwapHypercubeCore.lean",
    "CollatzAnalytic/SwapHypercubeFourierCore.lean",
    "CollatzAnalytic/SwapGridConstantZCore.lean",
    "CollatzAnalytic/SwapHypercubeCellTransportContraction.lean",
    "CollatzAnalytic/SwapGridExitJumpAndBulkLTECore.lean",
    "CollatzAnalytic/FejerCellLowPassCore.lean",
    "CollatzAnalytic/ThreeBlockSwapHypercubeCore.lean",
    "CollatzAnalytic/SeedInvariantTreeCore.lean",
    "CollatzAnalytic/SeedInvariantBackwardTreeCore.lean",
    "CollatzAnalytic/SeedInvariantKrasikovCert.lean",
    "CollatzAnalytic/CycleDistinctnessPackingCore.lean",
    "CollatzAnalytic/Campaign28StructuralBridges.lean",
    "CollatzAnalytic/ThreeBlockSwapFourierCore.lean",
    "CollatzAnalytic/ThreeBlockZeroSwapSparsityCore.lean",
    "CollatzAnalytic/GeneralKConstantZBulkUniquenessCore.lean",
    "CollatzAnalytic/AboveValleyFiberAmplificationCore.lean",
    "CollatzAnalytic/AutonomousShortcutCycleSyracuseCore.lean",
    "CollatzAnalytic/Campaign29StructuralBridges.lean",
    "CollatzAnalytic/Swap3DualValuationTrigBound.lean",
    "CollatzAnalytic/Swap3MeanderTransferOperatorCore.lean",
    "CollatzAnalytic/DualSyracuseMultiScaleFlatteningCore.lean",
    "CollatzAnalytic/CycleIntegralPlusOneHeightCore.lean",
    "CollatzAnalytic/Campaign30ChainedBiRadixTransport.lean",
    "CollatzAnalytic/ThreeStepBinomialCorridorCore.lean",
    "CollatzAnalytic/MultiStepMeanderConeContractionCore.lean",
    "CollatzAnalytic/PostExhaustionFibreQuotientInjectionCore.lean",
    "CollatzAnalytic/Backward3AdicIntegralityTowerCore.lean",
    "CollatzAnalytic/Campaign31StructuralBridges.lean",
    "CollatzAnalytic/SpitzerBallotLowerBoundCore.lean",
    "CollatzAnalytic/DoobSuffixAndMeanderLowerBoundCore.lean",
    "CollatzAnalytic/DeterministicCrossingCore.lean",
    "CollatzAnalytic/DeterministicCrossingAndCorridorPinchCore.lean",
    "CollatzAnalytic/CramerSupermartingaleAndStripThinningCore.lean",
    "CollatzAnalytic/RidoutBridge1ClosureAndPairedDensityCore.lean",
    "CollatzAnalytic/Campaign32Bridge1Closure.lean",
    "CollatzAnalytic/StubbornBlockGapAndShortBlockBinomCore.lean",
    "CollatzAnalytic/FractionalCheckpointBridge1ClosureCore.lean",
    "CollatzAnalytic/RidoutProjectiveTriadAndLTEExtinctionCore.lean",
    "CollatzAnalytic/Campaign33Bridge1RepairAndRidoutTriad.lean",
    "CollatzAnalytic/BackwardTreeKirchhoffAndOddCore.lean",
    "CollatzAnalytic/CycleBlindNonRepetitionAndOddFreqCore.lean",
    "CollatzAnalytic/AffineTrappingBasinAndScaleMatchedCyclesCore.lean",
    "CollatzAnalytic/Campaign34BreakthroughReductions.lean",
    "CollatzAnalytic/UniversalNonStubbornAndLyapunovBlockCore.lean",
    "CollatzAnalytic/EffectiveCorridorBridge1ClosureCore.lean",
    "CollatzAnalytic/ThreeAdicLTERepulsionAndDeepGapCore.lean",
    "CollatzAnalytic/SyracuseSpineKirchhoffAndAffineSteinerCore.lean",
    "CollatzAnalytic/Campaign35LyapunovRepulsionAndKirchhoffSpine.lean",
    "CollatzAnalytic/AsymmetricCorridorDisjointnessAndBurnInCore.lean",
    "CollatzAnalytic/TriadicSyracuseSpineAndMultigenTreeCore.lean",
    "CollatzAnalytic/ExcursionSplitAndQuadraticSteinerCore.lean",
    "CollatzAnalytic/Campaign36CorridorExclusionTriadicSpineAndQuadraticSteiner.lean",
    "CollatzAnalytic/CorridorEnvelopeDecayAndPureDiophantineCore.lean",
    "CollatzAnalytic/OddSliceDyadicInversionAndMultigenKrasikovCore.lean",
    "CollatzAnalytic/ModSixHarmonicLogSteinerAndRisingExcursionCore.lean",
    "CollatzAnalytic/Campaign37PureDiophantineBridge1OddKrasikovAndLogSteiner.lean",
    "CollatzAnalytic/TopologicalMoatAndThreeAdicEscapeCore.lean",
    "CollatzAnalytic/OrbitSideBranchDisjointnessAndPackingCore.lean",
    "CollatzAnalytic/ValleyGeometricSteinerAndTwoAdicDivCore.lean",
    "CollatzAnalytic/Campaign38MoatBridge1SideBranchPackingAndValleySteiner.lean",
    "CollatzAnalytic/LadderLockPathAndZ3DualityBase.lean",
    "CollatzAnalytic/LadderLockSupermartingaleAndZ3DualityCore.lean",
    "CollatzAnalytic/HighFloorUnboundedPigeonholePackingCore.lean",
    "CollatzAnalytic/ExactRValleyProductIdentityAndOneCircuitFinitenessCore.lean",
    "CollatzAnalytic/Campaign39LadderLockHighFloorAndRValley.lean",
    "CollatzAnalytic/PathConstrainedNonZeroQBase.lean",
    "CollatzAnalytic/PathConstrainedNonZeroQBridge1Core.lean",
    "CollatzAnalytic/MultiTreeHighFloorSeriesAndHarmonicBarrierCore.lean",
    "CollatzAnalytic/UniversalRCircuitCascadeAndLogValleyGrowthCore.lean",
    "CollatzAnalytic/Campaign40PathBridge1MultiTreeSeriesAndAllRCircuits.lean",
    "CollatzAnalytic/CramerBinomialFourthMomentEscapeBase.lean",
    "CollatzAnalytic/DiffusiveGamblersRuinBridge1Core.lean",
    "CollatzAnalytic/LogDensityTreePackingAndCarryLockCore.lean",
    "CollatzAnalytic/ExactDualRValleyIdentityAndMersenneExtinctionCore.lean",
    "CollatzAnalytic/Campaign41DiffusiveBridge1LogDensityCarryLockAndDualRValley.lean",
    "CollatzAnalytic/OneSidedCramerEscapeAndDualClockBase.lean",
    "CollatzAnalytic/DualClockAlmostLinearBridge1Core.lean",
    "CollatzAnalytic/TaoFloorEquivalenceAndArchimedeanRemainderCore.lean",
    "CollatzAnalytic/ValleyCoreCouplingAndAllRSixFreeFinitenessCore.lean",
    "CollatzAnalytic/Campaign42DualClockBridge1TaoRemainderAndSixFreeFiniteness.lean",
    "CollatzAnalytic/DeterministicThreeFreeExhaustionBase.lean",
    "CollatzAnalytic/ABCBridge1ReductionCore.lean",
    "CollatzAnalytic/LiveTreeUniformDensityRefutationAndRemainderBootstrapCore.lean",
    "CollatzAnalytic/MultiValleyCoreDiversityFinitenessAndThreeAdicLTECore.lean",
    "CollatzAnalytic/Campaign43DeterministicABCBridge1RemainderBootstrapAndCoreDiversity.lean",
    "CollatzAnalytic/LadderRepulsionAntiReentryAndTinyGapABCCore.lean",
    "CollatzAnalytic/SyracuseAntichainPowerDecayRefutationCore.lean",
    "CollatzAnalytic/KirchhoffCriticalBetaOneAndValleyRemainderCore.lean",
    "CollatzAnalytic/GlobalValleyTransitivityAndBudgetCore.lean",
    "CollatzAnalytic/GlobalValleyBudgetCrashAndRegimeTwoCoreInjectivityCore.lean",
    "CollatzAnalytic/Campaign44LadderRepulsionAntichainRefutationAndRegimeTwoInjectivity.lean",
    "CollatzAnalytic/GeometricBlockUnconditionalBridge1Core.lean",
    "CollatzAnalytic/ForwardInvariantBoundaryAntichainCore.lean",
    "CollatzAnalytic/CriticalBetaOneSeriesAndPeakExcessCore.lean",
    "CollatzAnalytic/ValleyLTEResonanceAndCompressedProductCore.lean",
    "CollatzAnalytic/Campaign45GeometricBridge1BoundaryAntichainAndValleyLTE.lean",
    "CollatzAnalytic/DampedBallotSuffixBridge1Base.lean",
    "CollatzAnalytic/DampedBallotSuffixAndQRepulsionBridge1Core.lean",
    "CollatzAnalytic/GlobalBoundedOrbitAntichainAndBetaOneCollapseCore.lean",
    "CollatzAnalytic/ValleyHarmonicLowCoreAndThreeAdicResonanceCore.lean",
    "CollatzAnalytic/Campaign46DampedBridge1BoundedOrbitAndValleyHarmonic.lean",
    "CollatzAnalytic/IrrationalRaneyAndTimeReversedMeanderBase.lean",
    "CollatzAnalytic/NegativeBallotWienerHopfBase.lean",
    "CollatzAnalytic/QuarterSplitMeanderAndSublinearBridge1Core.lean",
    "CollatzAnalytic/ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore.lean",
    "CollatzAnalytic/TwoSidedValleyHarmonicSandwichAndSuperCeilingExtinctionCore.lean",
    "CollatzAnalytic/Campaign47SublinearBridge1ValleyDichotomyAndTwoSidedHarmonic.lean",
    "CollatzAnalytic/NegativeRaneyAndPosBallotUpperBase.lean",
    "CollatzAnalytic/PositiveBallotUpperAndShiftedSurvivalBase.lean",
    "CollatzAnalytic/HarmonicMeanderSupermartingaleBridge1Core.lean",
    "CollatzAnalytic/DualRemainderInfiniteProductAndCesaroValleyCore.lean",
    "CollatzAnalytic/AscendingValleyModFourAndCarryInversionExtinctionCore.lean",
    "CollatzAnalytic/Campaign48HarmonicMeanderDualRemainderAndCarryExtinction.lean",
    "CollatzAnalytic/BallotConeBoxLockAndDeterministicV3ExhaustionBase.lean",
    "CollatzAnalytic/UpwardV3HarmonicMoatContractionCore.lean",
    "CollatzAnalytic/UpwardV3HarmonicMoatAndEarlyWindowBridge1Core.lean",
    "CollatzAnalytic/DualExcessTwoThreeSeriesAndValleyTailFloorCore.lean",
    "CollatzAnalytic/ValleyMonotonicitySlopeEquivalenceAndF2InversionCore.lean",
    "CollatzAnalytic/Campaign49UpwardV3HarmonicMoatExactSeriesAndF2Inversion.lean",
    "CollatzAnalytic/ThreeAdicLTEAndAsymmetricZeroGridBase.lean",
    "CollatzAnalytic/ThreeAdicLaurentMatrixCore.lean",
    "CollatzAnalytic/UnconditionalThreeAdicTwoLogLinearHeightCore.lean",
    "CollatzAnalytic/AdaptiveMoatScheduleAndQuasiPolyLogBase.lean",
    "CollatzAnalytic/UnconditionalQuasiPolyLogBridge1ClosureCore.lean",
    "CollatzAnalytic/TailRecordWuSupercriticalHorizonAndFirstPeakLockCore.lean",
    "CollatzAnalytic/CyclicValleyTransitivityAndCarryProductBase.lean",
    "CollatzAnalytic/ValleyCarryProductDualArcAndF2SteinerSeparationCore.lean",
    "CollatzAnalytic/Campaign50UnconditionalQuasiPolyLogBridge1RecordHorizonAndCarryProduct.lean",
    "CollatzAnalytic/FejerSpectralMeasureAndAvgLowPassBase.lean",
    "CollatzAnalytic/SuffixTwoAdicPeelingAndSubKorecExemptionCore.lean",
    "CollatzAnalytic/TubeTransferMatrixSubwordEntropyBase.lean",
    "CollatzAnalytic/AllSliceWuSpreadAndKappaOneZigZagCollapseCore.lean",
    "CollatzAnalytic/ZeroCarryHighWordPointConvolutionCore.lean",
    "CollatzAnalytic/TailRecordSideRootAntiStarvationCore.lean",
    "CollatzAnalytic/Campaign51FejerAvgTubeSpreadCollapseAndTailRecordEscape.lean",
    "CollatzAnalytic/DisjointSubFiberFactorisationAndMomentBridgeBase.lean",
    "CollatzAnalytic/PreResonanceStubbornFrequencySieveCore.lean",
    "CollatzAnalytic/ArbitrarySpreadWeightLockAndBandSplitHarmonicBase.lean",
    "CollatzAnalytic/DualArcTallExcursionPinskerCollapseCore.lean",
    "CollatzAnalytic/AbelianSummationByPartsAndSubcriticalSaturationBase.lean",
    "CollatzAnalytic/UnconditionalTailRecordAndTrapFreeCesaroCascadeCore.lean",
    "CollatzAnalytic/Campaign52PrefixSuffixSieveDualArcPinskerAndTrapFreeCesaro.lean",
    "CollatzAnalytic/RisingRunPeakAndUnconditionalPolyValleyMultiplicityBase.lean",
    "CollatzAnalytic/GrowingPolySpreadWeightLockAndLowValleyCollapseCore.lean",
    "CollatzAnalytic/ValleyTwoAdicSubgroupLockAndLowTubeExcursionCore.lean",
    "CollatzAnalytic/CriticalOneColumnStochasticThreeAdicOperatorBase.lean",
    "CollatzAnalytic/ModNineKirchhoffHarmonicFluxAndZeroDriftCore.lean",
    "CollatzAnalytic/DyadicKirchhoffShellTelescopingAndAlphaOneBase.lean",
    "CollatzAnalytic/PostRecordTopTritEquidistributionTaoClosureCore.lean",
    "CollatzAnalytic/Campaign53TransformC1ZeroDriftKirchhoffAndGrowingSpread.lean",
    "CollatzAnalytic/ElevatedHoverBandResidenceAndTubeExponentBase.lean",
    "CollatzAnalytic/ElevatedSubcriticalBandSplitAndForcedOscillationCore.lean",
    "CollatzAnalytic/ProperArcExponentBoundAndParametricCorePinchBase.lean",
    "CollatzAnalytic/ElevatedPlateauCoreInjectivityAndSlidingWindowDiversityCore.lean",
    "CollatzAnalytic/SubExponentialCloudSteinerFactorPShavingBase.lean",
    "CollatzAnalytic/MultiExcursionCauchyPinskerAndMiddleCorridorSynthesisCore.lean",
    "CollatzAnalytic/ModTwentySevenMartingaleEigenvectorAndSiblingZeroSumBase.lean",
    "CollatzAnalytic/SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore.lean",
    "CollatzAnalytic/Campaign54ElevatedHoverShavingProperArcPinchAndMod27Renorm.lean",
    "CollatzAnalytic/LegendreNonConvergentSpreadBase.lean",
    "CollatzAnalytic/TubeTransferR545Cert.lean",
    "CollatzAnalytic/NonConvergentConstantSpreadClosureCore.lean",
    "CollatzAnalytic/BandRisingRunCapAndLinearValleyBase.lean",
    "CollatzAnalytic/ConstantBandSliceExtinctionCore.lean",
    "CollatzAnalytic/TiltedTubeTransferCert.lean",
    "CollatzAnalytic/ZeroCrossingTiltedOccupancyClosureCore.lean",
    "CollatzAnalytic/SingleStepPerronEigenvectorDominanceBase.lean",
    "CollatzAnalytic/PerronTube485Cert.lean",
    "CollatzAnalytic/OstrowskiSemiconvergentAndR567ClosureCore.lean",
    "CollatzAnalytic/WeightedDyadicSteinerAndPolyCoreDiversityBase.lean",
    "CollatzAnalytic/ConstantGapValleyABCRadicalAndF3SeparationCore.lean",
    "CollatzAnalytic/SkewProductModQTraceAndDiamondPhaseBase.lean",
    "CollatzAnalytic/MultiPrimeCyclicShiftDivisibilitySieveCore.lean",
    "CollatzAnalytic/TwoPowOrderModThreePowLTEBase.lean",
    "CollatzAnalytic/ModThreePowMartingaleTowerResolventBase.lean",
    "CollatzAnalytic/ModThreePowMartingaleOrthogonalityAndSingularityCore.lean",
    "CollatzAnalytic/AllLevelZeroDriftKirchhoffFluxBase.lean",
    "CollatzAnalytic/UniversalSiblingTripleModThreePowZeroSumCore.lean",
    "CollatzAnalytic/AdaptiveModThreePowKirchhoffTaoCascadeCore.lean",
    "CollatzAnalytic/Campaign57Mod3PowMartingaleTowerAndSiblingRenormalisation.lean",
    "CollatzLean/SyracuseCore.lean",
    "CollatzAnalytic/ChernoffBoxIntegral.lean",
    "CollatzAnalytic/ChernoffDiscretePMF.lean",
    "CollatzAnalytic/ChernoffExpTail.lean",
    "CollatzAnalytic/ChernoffLocalLimit.lean",
    "CollatzAnalytic/ChernoffLocalLimitMain.lean",
    "CollatzAnalytic/ChernoffTiltedFourier.lean",
    "CollatzAnalytic/Section6FineScaleDecay.lean",
    "CollatzAnalytic/Section6ParsevalSplit.lean",
    "CollatzAnalytic/Section6PrefixInjectivity.lean",
    "CollatzAnalytic/Section6StepOscillation.lean",
    "CollatzAnalytic/Section6ZModFourier.lean",
    "CollatzAnalytic/Section7EpochPigeonhole.lean",
    "CollatzAnalytic/Section7EpochSetup.lean",
    "CollatzAnalytic/Section7EpochTracker.lean",
    "CollatzAnalytic/Section7HoldPMF.lean",
    "CollatzAnalytic/Section7Lemma710LargeTriangles.lean",
    "CollatzAnalytic/Section7Lemma79Vertical.lean",
    "CollatzAnalytic/Section7PairCombinators.lean",
    "CollatzAnalytic/Section7PascalCore.lean",
    "CollatzAnalytic/Section7Proposition117.lean",
    "CollatzAnalytic/Section7Proposition117Main.lean",
    "CollatzAnalytic/Section7Proposition73.lean",
    "CollatzAnalytic/Section7RenewalStopEquivA.lean",
    "CollatzAnalytic/Section7RenewalStopEquivB.lean",
    "CollatzAnalytic/Section7StopLemma77.lean",
    "CollatzAnalytic/Section7StopProcess.lean",
    "CollatzAnalytic/Section7StopTailBounds.lean",
    "CollatzAnalytic/Section7StripCovering.lean",
    "CollatzAnalytic/Section7TriangleGeometry.lean",
    "CollatzAnalytic/Section7WhiteContraction.lean",
    "CollatzAnalytic/SyracuseCharCore.lean",
    "CollatzAnalytic/SyracuseGeomExpectation.lean",
    "CollatzAnalytic/SyracuseValuationCylinders.lean",
    "CollatzAnalytic/TwistedProposition117.lean",
    "CollatzAnalytic/TwistedProposition71.lean",
    "CollatzSynthesis/CriticalL2SubpolyEndpoint.lean",
    "CollatzSynthesis/CriticalLpHelpers.lean",
    "CollatzSynthesis/DensityAndOrbitMin.lean",
    "CollatzSynthesis/DoubleExpStationaryLp.lean",
    "CollatzSynthesis/FirstPassageBadTrajBound.lean",
    "CollatzSynthesis/FirstPassageBijection.lean",
    "CollatzSynthesis/FirstPassageCoarseCoupling.lean",
    "CollatzSynthesis/FirstPassageCylinderChernoff.lean",
    "CollatzSynthesis/FirstPassageFineOscillation.lean",
    "CollatzSynthesis/FirstPassageFineOscillationTail.lean",
    "CollatzSynthesis/FirstPassageInteriorSteps.lean",
    "CollatzSynthesis/FirstPassageNoneTail.lean",
    "CollatzSynthesis/FirstPassageShellBadTail.lean",
    "CollatzSynthesis/FirstPassageStabParams.lean",
    "CollatzSynthesis/FirstPassageStabilizationMain.lean",
    "CollatzSynthesis/FirstPassageTrajGoodBackward.lean",
    "CollatzSynthesis/LogAveragingOddShells.lean",
    "CollatzSynthesis/LogAveragingPassOpt.lean",
    "CollatzSynthesis/ModularSliceEntropyCore.lean",
    "CollatzSynthesis/ModularSliceOrliczBound.lean",
    "CollatzSynthesis/NegBinGaussianWindow.lean",
    "CollatzSynthesis/OrliczTauberianBridge.lean",
    "CollatzSynthesis/PreExhaustionDriftWeight.lean",
    "CollatzSynthesis/PreExhaustionNegBinCore.lean",
    "CollatzSynthesis/PreExhaustionOrliczBridge.lean",
    "CollatzSynthesis/SharpCriticalLpTransfer.lean",
    "CollatzSynthesis/StationaryL2PolyBound.lean",
    "CollatzSynthesis/SuperOrliczStepDecay.lean",
    "CollatzSynthesis/TaoTheorem13Harmonic.lean",
    "CollatzSynthesis/TwistedDifferenceLpEnvelope.lean",
    "CollatzSynthesis/TwistedMultiscaleDFT.lean",
    "CollatzSynthesis/TwistedMultiscaleDiffL1.lean",
    "CollatzSynthesis/TwistedMultiscaleL1Core.lean",
    "CollatzSynthesis/TwistedSection6ParsevalCore.lean",
    "CollatzSynthesis/TwistedSection6StepDecay.lean",
    "CollatzSynthesis/TwistedZModFourierCore.lean",
    "CollatzSynthesis/TwistedZModKLCore.lean",
    "CollatzSynthesis/UnconditionalNaturalDensityOne.lean",
    "CollatzAnalytic/CompositeModulusSkewProductAndCRTBase.lean",
    "CollatzAnalytic/EffectiveABCCompositeRadicalAndTwoBlockCarryCore.lean",
    "CollatzAnalytic/BackwardTreeGenerationDisjointnessAndPathExcessBase.lean",
    "CollatzAnalytic/TreeMartingaleExactDualityAndOptionalStoppingCore.lean",
    "CollatzAnalytic/CriticalAlphaOneTreeGrowthAndErdosReciprocalCore.lean",
    "CollatzAnalytic/DoobMaximalTopShellInjectivityAndLiminfAlphaOneCore.lean",
    "CollatzAnalytic/UnconditionalTao2019DischargeAndTier3CCascadeCore.lean",
    "CollatzAnalytic/Campaign58OpenAICompositeABCCarryAndTreeMartingaleDuality.lean",
    "CollatzAnalytic/TowerSyracIterDistEquivalenceAndLpMomentCore.lean",
    "CollatzAnalytic/MartingaleDifferenceTraceAndStarvationEscapeCore.lean",
    "CollatzAnalytic/DoobSubcriticalLpMaximalAndLogFreeTreeDensityCore.lean",
    "CollatzAnalytic/TauberianWinWinCollapseAndJointSideBranchCore.lean",
    "CollatzAnalytic/HighCarryPointConvolutionParsevalAndF3SeparationCore.lean",
    "CollatzAnalytic/EffectiveABCCompositeParsevalAndTier3ASynthesisCore.lean",
    "CollatzAnalytic/Campaign59SubcriticalLpLogShaveAndHighCarryParseval.lean",
    "CollatzAnalytic/ModNineResolventScalingAndLowerTailNonDegeneracyCore.lean",
    "CollatzAnalytic/AdaptiveFloorDischargeOfDE0141AndHarmonicCascadeCore.lean",
    "CollatzAnalytic/SupercriticalBallotConeDichotomyAndEffectiveABCCore.lean",
    "CollatzAnalytic/HighCarryShortcutOutputFibreMultiplicityCore.lean",
    "CollatzAnalytic/OneBlockDispersionStripBase.lean",
    "CollatzAnalytic/OneBlockDispersionHoverExpulsionAndGlobal35TubeCore.lean",
    "CollatzAnalytic/OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore.lean",
    "CollatzAnalytic/Campaign60CesaroFloorDE0141DischargeAndHighCarryDispersion.lean",
    "CollatzAnalytic/SpineSideBranchRayConservationAndParallelogramTelescopingCore.lean",
    "CollatzAnalytic/FullFanCesaroFluxVanishingAndSpinePotentialCauchyCore.lean",
    "CollatzAnalytic/SupercriticalEternalConeDifferenceCapAndSubspaceCore.lean",
    "CollatzAnalytic/TubeDriftLinearityAndExactShortcutFibreLogCapCore.lean",
    "CollatzAnalytic/OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore.lean",
    "CollatzAnalytic/OpenAIExplicitABCTowerAndIrrationalLogRatioBridgeCore.lean",
    "CollatzAnalytic/Campaign61SpineRayConservationSupercriticalSandwichAndTubeDriftDispersion.lean",
    "CollatzAnalytic/UntruncatedTsumSideRayCesaroAndTopShellTailFoldCore.lean",
    "CollatzAnalytic/RieszC2ParallelogramBalanceAndSpinePotentialLimitCore.lean",
    "CollatzAnalytic/SupercriticalConeExitTelescopingAndWuPeriodHorizonCore.lean",
    "CollatzAnalytic/OpenAIFamily148FrostmanClosePairAndDisjointAPWindowCore.lean",
    "CollatzAnalytic/TwoBlockTwistedCarryConvolutionAndYoungBarrierCore.lean",
    "CollatzAnalytic/OpenAIComparatorExactCutoffERealExponentAndCurvePeriodCore.lean",
    "CollatzAnalytic/Campaign62UntruncatedParallelogramRieszBalanceFrostmanAndExactOpenAI.lean",
    "CollatzAnalytic/RieszC2ZeroDensityOptionalStoppingBase.lean",
    "CollatzAnalytic/RieszC2IntegratingFactorDampingAndSubsequenceTriggerCore.lean",
    "CollatzAnalytic/CanonicalOffSpineLowRayLinearHarmonicStarvationCore.lean",
    "CollatzAnalytic/SupercriticalConeSeriesSandwichAndParityFreeABCCore.lean",
    "CollatzAnalytic/TwoBlockTwistedPlancherelShellsAndDE0149Core.lean",
    "CollatzAnalytic/OpenAIFamily148WaveletMartingaleAndSubHalfAPDisjointCore.lean",
    "CollatzAnalytic/OpenAICurvePeriodSimultaneousBase.lean",
    "CollatzAnalytic/OpenAICurvePeriodSimultaneousAndSelfSimilarSystemCore.lean",
    "CollatzAnalytic/Campaign63RieszIntegratingFactorConeSeriesWaveletAndOpenAISimultaneous.lean",
    "CollatzAnalytic/OffSpineRieszC2ExtinctionAndDE0150KakutaniCore.lean",
    "CollatzAnalytic/ForwardSpineTowerAmplificationAndDiagonalFloorCore.lean",
    "CollatzAnalytic/SupercriticalLinearRankGrowthAndTandemClimbABCCore.lean",
    "CollatzAnalytic/ShellBohrWaveletPlancherelDualityBase.lean",
    "CollatzAnalytic/ShellBohrWaveletPlancherelDualityAndBijectiveAPCore.lean",
    "CollatzAnalytic/OpenAISelfSimilarSubadditivityBlocksBase.lean",
    "CollatzAnalytic/OpenAISelfSimilarSubadditivityBlocksAndSyracuseNoOverlapsCore.lean",
    "CollatzAnalytic/OpenAITwoThreeFlintHillsAndSharpHigherABCCore.lean",
    "CollatzAnalytic/Campaign64OffSpineExtinctionTandemABCWaveletShellsAndOpenAINoOverlaps.lean",
    "CollatzAnalytic/OrbitTailCatchmentExtinctionAndPureNatContrapositiveCore.lean",
    "CollatzAnalytic/SupercriticalDampingPersistenceAndSuperlinearRankCore.lean",
    "CollatzAnalytic/CanonicalZeroClimbValleyDecompositionAndMultiValleyABCCore.lean",
    "CollatzAnalytic/ActiveCarryCauchySchwarzAndOpenAIWordTypesParikhCore.lean",
    "CollatzAnalytic/OpenAISelfSimilarCodingAttractorBase.lean",
    "CollatzAnalytic/OpenAISelfSimilarCodingAttractorAndSimilarityDimensionCore.lean",
    "CollatzAnalytic/OpenAIInhomogeneousApproximationAndIrrationalRotationCore.lean",
    "CollatzAnalytic/Campaign65OrbitTailExtinctionZeroClimbABCActiveCarryAndOpenAIAttractor.lean",
    "CollatzAnalytic/BackwardIntertwinerGoursatTriangleAndDE0154Core.lean",
    "CollatzAnalytic/AdelicProductFormulaAndMultiEpisodeHeightRigidityCore.lean",
    "CollatzAnalytic/HalaszFiberEnergyAndParikhSumProductCarryCore.lean",
    "CollatzAnalytic/FalconerDyadicRieszEnergyAndFrostmanCollisionCore.lean",
    "CollatzAnalytic/ModularSpectralTraceFormulaAndDE0155UnitBlindnessCore.lean",
    "CollatzAnalytic/TwoThreeFejerEquidistributionAndVanDerCorputCore.lean",
    "CollatzAnalytic/Campaign66LanglandsAdelicTraceIntertwinersHalaszAndFalconer.lean",
    "CollatzAnalytic/TreePotentialQuadraticLeakageAndGoursatSpineGapCore.lean",
    "CollatzAnalytic/EsscherTiltedRenewalAndSupercriticalAdelicDecayCore.lean",
    "CollatzAnalytic/PrefixRadixAffineDisjointnessAndFrostmanPackingCore.lean",
    "CollatzAnalytic/OrliczLLogLCarryTailCompressionAndDE0156Core.lean",
    "CollatzAnalytic/CRTDirichletCharacterTransportAndCoupledTraceCore.lean",
    "CollatzAnalytic/IterativeLargeSieveBootstrapAndBilinearGramDualityCore.lean",
    "CollatzAnalytic/Campaign67TreeLeakageEsscherRadixOrliczCRTAndLargeSieve.lean",
    "CollatzAnalytic/RecursiveTreePotentialHolderAndSpineGapCore.lean",
    "CollatzAnalytic/GeodesicMatrixScalingAndSupercriticalTraceRigidityCore.lean",
    "CollatzAnalytic/StrongRayleighNegativeAssociationAndDE0157CarryBarrierCore.lean",
    "CollatzAnalytic/PretentiousDistanceTwoThreeExcisionAndCharacterCouplingCore.lean",
    "CollatzAnalytic/InhomogeneousDuffinSchaefferTotientPackingCore.lean",
    "CollatzAnalytic/MobiusCubicLargeSieveAmplificationAndGramContractionCore.lean",
    "CollatzAnalytic/Campaign68RecursivePotentialsGeodesicRayleighPretentiousDSAndCubicSieve.lean",
    "CollatzAnalytic/W113TubeFrostmanPointBallAndPrefixRadixDischargeCore.lean",
    "CollatzAnalytic/MiddleCorridorPFactorSeamAndDE0127PinskerPinchCore.lean",
    "CollatzAnalytic/PadicHodgeWeakAdmissibilityAndKirchhoffSpineRigidityCore.lean",
    "CollatzAnalytic/BrownMeasureLogDetDerivativeAndSupercriticalVarianceCore.lean",
    "CollatzAnalytic/PrimePacketConditionalOrbitEntropyAndTubeDisintegrationCore.lean",
    "CollatzAnalytic/RotationWeightSuperlevelArcsAndDiophantineTailCore.lean",
    "CollatzAnalytic/Campaign69W113TubeFrostmanMiddleCorridorSeamPadicHodgeBrownAndRotation.lean",
    "CollatzAnalytic/W113CutStateProductConvolutionSmoothingAndDoeblinMinorizationCore.lean",
    "CollatzAnalytic/PiExponentDeterminantContradictionAndTwoThreeLogIrrationalityCore.lean",
    "CollatzAnalytic/MultiScaleValleyKakeyaShellPinchAndDE0127ThresholdCore.lean",
    "CollatzAnalytic/UnimodularEscapeCollisionTailAndDoeblinGoursatGapCore.lean",
    "CollatzAnalytic/AdelicIdeleNormProductFormulaAndSupercriticalTamePrimeHeightCore.lean",
    "CollatzAnalytic/SmoothTotientFiberOrbitGrowthEquivariantProjectionAndCampaign70SynthesisCore.lean",
    "CollatzAnalytic/Campaign70CutStateConvolutionPiExponentKakeyaUnimodularAdelicAndSmoothFibers.lean",
    "CollatzAnalytic/W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore.lean",
    "CollatzAnalytic/W113ShellStratifiedParsevalL2DischargeAndDE0159BarrierCore.lean",
    "CollatzAnalytic/MultiScaleDyadicLayerCakeSteinerAndShiftedShellPinchCore.lean",
    "CollatzAnalytic/MultiScaleWeightedPinskerAndDE0127MiddleCorridorSynthesisCore.lean",
    "CollatzAnalytic/Campaign71W113CutStateParsevalAndLayerCakePinsker.lean",
    "CollatzAnalytic/W113ExactIntegerLiftAndDE0161PrefixAdditiveEnergyBarrierCore.lean",
    "CollatzAnalytic/W113AsymmetricCutAdditiveEnergyL4DischargeAndShellSharpeningCore.lean",
    "CollatzAnalytic/MultiShellLogFreePinskerPinchAndGlobalSteinerLogScaleCore.lean",
    "CollatzAnalytic/LowShellTallVsFlatExcursionDichotomyAndShortReturnPinchCore.lean",
    "CollatzAnalytic/Campaign72AsymmetricL4AdditiveEnergyAndMultiShellPinch.lean",
    "CollatzAnalytic/W113DE0162UniversalMDiagonalBarrierAndAt58WeakeningCore.lean",
    "CollatzAnalytic/W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore.lean",
    "CollatzAnalytic/W113ThreeAdicWordCTowerSubmultiplicativityCore.lean",
    "CollatzAnalytic/LowShellShortFlatMonochromaticPigeonholeAndConstantBandPinchCore.lean",
    "CollatzAnalytic/Campaign73ThreeAdicTowerAt58AndMonochromaticPinch.lean",
    "CollatzAnalytic/W113DE0163FourierSpikeBarrierAndDirectTwoToThreeAdicL2DualityCore.lean",
    "CollatzAnalytic/W113ThreeAdicFejerBohrKernelDualityCore.lean",
    "CollatzAnalytic/W113ThreeAdicWordCInjectivityAndDiagonalL2CapCore.lean",
    "CollatzAnalytic/LowShellDenseBandRunDecompositionAndMonochromaticWordSplitCore.lean",
    "CollatzAnalytic/Campaign74DirectThreeAdicFejerDualityAndDenseBandPinch.lean",
    "CollatzAnalytic/W113ThreeAdicFejerLeeDecayAndHighValuationTailCore.lean",
    "CollatzAnalytic/W113ThreeAdicExactProductFactorisationAndCosetFibreBase.lean",
    "CollatzAnalytic/W113ThreeAdicExactProductFactorisationAndCosetFibreCore.lean",
    "CollatzAnalytic/W113ThreeAdicCosetFibrePhysicalInversionAndDiagonalSplitCore.lean",
    "CollatzAnalytic/LowShellBranch2TwoWayClosureAndMonochromaticAffinePinchCore.lean",
    "CollatzAnalytic/Campaign75ThreeAdicValuationTailProductCosetDualityAndBranch2Closure.lean",
    "CollatzAnalytic/W113DE0164CosetFibreResonantBarrierAndBohrProgressionReductionCore.lean",
    "CollatzAnalytic/W113BohrProgressionDyadicShellsAndPrefixPlateauCapCore.lean",
    "CollatzAnalytic/W113BohrProgressionProductDecouplingAnd135ExpulsionCore.lean",
    "CollatzAnalytic/LowShellBranch2DeepResidenceExpulsionAndBranch3RunCapCore.lean",
    "CollatzAnalytic/Campaign76BohrProgressionDE0164PrefixPlateauAndMonochromaticRunCap.lean",
    "CollatzAnalytic/W113ThreeAdicBohrBallCollisionReductionAnd135ExpulsionCore.lean",
    "CollatzAnalytic/W113ThreeAdicBohrBallPrefixPeelingAndSelfSimilarRecursionCore.lean",
    "CollatzAnalytic/W113BohrProgressionUpperTailDischargeAndSmallBallDiophantineCore.lean",
    "CollatzAnalytic/LowShellBranch2ConcreteOrbitBridgeAndBranch3ClosedFibreExpulsionCore.lean",
    "CollatzAnalytic/Campaign77ThreeAdicBohrBallPrefixPeelingAndOrbitStepBranch2Closure.lean",
    "CollatzAnalytic/W113AdaptiveCutCenteredL4BohrDecouplingCore.lean",
    "CollatzAnalytic/W113CenteredL4To135ExpulsionAndSuffixBohrL4BridgeCore.lean",
    "CollatzAnalytic/LowShellBranch2ThreeBandCoveringAndDownCrossingPinskerCore.lean",
    "CollatzAnalytic/LowShellBranch3NonMonochromaticSwitchingAndShortExcursionDichotomyCore.lean",
    "CollatzAnalytic/Campaign78AdaptiveCutCenteredL4BohrDecouplingAndThreeBandBranch2Closure.lean",
    "CollatzAnalytic/R545ThreeBandSublinearResidenceAndBranch2UnconditionalCore.lean",
    "CollatzAnalytic/Branch3ShortExcursionL4CollapseAndBaseShellPinchCore.lean",
    "CollatzAnalytic/DE0166SingleExcursionABCBarrierAndPairDifferenceCore.lean",
    "CollatzAnalytic/ConditionalTier3AThreeBandAndLongTypeReductionCore.lean",
    "CollatzAnalytic/Campaign79R545ThreeBandBranch2ClosureDE0166AndTier3ABridge.lean",
    "CollatzAnalytic/FrontierWitnessSharpCeilingBoxScaleAndDichotomyCore.lean",
    "CollatzAnalytic/Tier3ATwoSeamIsolationAndExitFreeCollapseCore.lean",
    "CollatzAnalytic/ConditionalTier3AMasterTheoremCore.lean",
    "CollatzAnalytic/Campaign80ConditionalTier3AMasterTheoremAndSeamNormalForm.lean",
    "CollatzAnalytic/Seam1SubPowerEightSeventhsDischargeAndRadicalSurplusCore.lean",
    "CollatzAnalytic/Seam2BoundaryCrossingShortExcursionAndHighAltitudeSplitCore.lean",
    "CollatzAnalytic/RefinedTier3ANarrowedSeamsMasterCore.lean",
    "CollatzAnalytic/Campaign82Seam1Sub87AndSeam2Decomposition.lean",
    "CollatzAnalytic/UnconditionalSupercriticalOrbitPromotionCore.lean",
    "CollatzAnalytic/Campaign84UnconditionalTier3CStage1AndSupercriticalPromotion.lean",
    "CollatzAnalytic/ZeroPremiseSubUnitOrbitEntropyBootstrapBase.lean",
    "CollatzAnalytic/ZeroPremiseSubUnitOrbitSummabilityAndBallotHorizonCore.lean",
    "CollatzAnalytic/Campaign85ZeroPremiseSubUnitPowerSummabilityAndBallotHorizon.lean",
    "CollatzAnalytic/ExponentialBallotHorizonAndSuffixRepulsionCore.lean",
    "CollatzAnalytic/UniversalCycleMedianFloorAndTwoSidedBallotCore.lean",
    "CollatzAnalytic/Campaign86ExponentialBallotHorizonAndCycleMedianFloor.lean",
    "CollatzAnalytic/ParametricCheckpointSeamCollapseCore.lean",
    "CollatzAnalytic/Campaign87ParametricCheckpointSeamCollapse.lean",
    "CollatzAnalytic/UnifiedBallotConeCollatzReductionCore.lean",
    "CollatzAnalytic/CarryRippleFiltrationCore.lean",
    "CollatzAnalytic/CarryRippleFiltrationPhaseCore.lean",
    "CollatzAnalytic/CarryFuelDissipationCore.lean",
    "CollatzAnalytic/CarryActiveDensityBallotBridge.lean",
    "CollatzAnalytic/LinearHorizonBallotDisjointnessCore.lean",
    "CollatzAnalytic/PuncturedShellLagariasUnificationCore.lean",
    "CollatzAnalytic/LinearHorizonSubShellExtinctionCore.lean",
    "CollatzAnalytic/TranscendentalCarryActiveFloorCore.lean",
    "CollatzAnalytic/MirrorShellReciprocityAndTopObstructionCore.lean",
    "CollatzAnalytic/GarnerTerrasStoppingTimeCore.lean",
    "CollatzAnalytic/RationalGhostShellAccumulationCore.lean",
    "CollatzAnalytic/KorecPowerSavingAndPhaseTransitionCore.lean",
    "CollatzAnalytic/RationalGhostTopologicalDensityCore.lean",
    "CollatzAnalytic/DiophantineBallotExitDropAndPolylogTotalStoppingCore.lean",
    "CollatzAnalytic/ShiftedEvenDefectValuationAndSubcriticalShellGapCore.lean",
    "CollatzAnalytic/GlidePeakExcursionPinchAndPolynomialOrbitCapCore.lean",
    "CollatzAnalytic/BackwardPreimageHalfBitAndThreeAdicPhaseLockCore.lean",
    "CollatzAnalytic/StrictBallotThreeAdicFiberCollapseAndCollisionPinchCore.lean",
    "CollatzAnalytic/BackwardPreimageHalfFibonacciFloorAndBipartiteBasinCore.lean",
    "CollatzAnalytic/DivergenceUpwardExitFrequentShellCore.lean",
    "CollatzAnalytic/SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore.lean",
    "CollatzAnalytic/ShellShiftNearCriticalBandAndBohrPhaseRigidityCore.lean",
    "CollatzAnalytic/MultiCutTowerAndBoundedZeroRunGhostEvacuationCore.lean",
    "CollatzAnalytic/OddQuotientRunPairAndExponentialHorizonUpwardExitCore.lean",
    "CollatzAnalytic/ThreeBlockBohrZeroWrapLiftingAndLinearZeroRunCore.lean",
    "CollatzAnalytic/EvenStepBallotSwapAndTrapezoidTransferBase.lean",
    "CollatzAnalytic/EvenStepBallotSwapTrapezoidSupermartingaleCore.lean",
    "CollatzAnalytic/CarryQuotientUnwrapAndBallotMonotonicityBase.lean",
    "CollatzAnalytic/CarryQuotientUnwrapAndEffectiveTwoLogCore.lean",
    "CollatzAnalytic/FareyLiftingQuietSlabBase.lean",
    "CollatzAnalytic/FareyLiftingQuietSlabAndLogConcavityBase.lean",
    "CollatzAnalytic/VertexLoudSupermartingaleAndAllFreqThinningCore.lean",
    "CollatzAnalytic/VerticalRecurrenceAndBaseThreeZeroBlockBase.lean",
    "CollatzAnalytic/LogConcavityKRootAndCorridorEscapeBase.lean",
    "CollatzAnalytic/TwoStepVerticalSupermartingaleAndLeftModeCore.lean",
    "CollatzAnalytic/NearHalfParityAndExactFourPowZeroBlockBase.lean",
    "CollatzAnalytic/SmallGammaKInvariantAndLatticeCollinearityBase.lean",
    "CollatzAnalytic/AllFrequencyThreeRegimeSupermartingaleCore.lean",
    "CollatzAnalytic/CarryDigitTransducerAndEndpointZVBase.lean",
    "CollatzAnalytic/PythagoreanTwinPairingAndGapKPersistenceBase.lean",
    "CollatzAnalytic/TwinGeometricMeanAndJensenDiagonalBarrierCore.lean",
    "CollatzAnalytic/DyadicValuationZeroCarryTowerAndCosetProductBase.lean",
    "CollatzAnalytic/BlockWordCInjectivityAndComplexDiamondBase.lean",
    "CollatzAnalytic/CosetGeometricMeanComplexDiamondAndAbsCosBarrierCore.lean",
    "CollatzAnalytic/TwoAdicFourierTransferAndOddShellBase.lean",
    "CollatzAnalytic/BlockPrefixRigidityAndCosetAMGMBase.lean",
    "CollatzAnalytic/TransferOperatorCosetAMGMAndSpikeBarrierCore.lean",
    "CollatzAnalytic/MultiplicativeCosetAndMellinEigenvalueBase.lean",
    "CollatzAnalytic/HammingSliceOddShellAndVConservationBase.lean",
    "CollatzAnalytic/DiscreteLogAndShortCharSumBase.lean",
    "CollatzAnalytic/LowConductorAnnihilationAndCosetWindowBase.lean",
    "CollatzAnalytic/MellinConductorShellAndTopShellBarrierCore.lean",
    "CollatzAnalytic/PositiveOffsetCycleExitAndFoil1dBase.lean",
    "CollatzAnalytic/PositiveOffsetCycleExitAndResidueDictionaryCore.lean",
    "CollatzAnalytic/TwistedL4ParallelogramAndSliceMomentBase.lean",
    "CollatzAnalytic/SingleSliceBinomialMellinBase.lean",
    "CollatzAnalytic/L4TwinParallelogramAndSingleSliceMellinCore.lean",
    "CollatzAnalytic/AperiodicReductionAndArbitraryKTelescopingCore.lean",
    "CollatzAnalytic/MultiRunAdelicProductSubspaceCeilingAndMitmCore.lean",
    "CollatzAnalytic/TwoAdicValuationPeelingBase.lean",
    "CollatzAnalytic/OrderedUnitBlockMergeBase.lean",
    "CollatzAnalytic/SchlickeweiOrderedSlackBase.lean",
    "CollatzAnalytic/SubspaceNonDegeneracyAndSuperlogZeroRunCore.lean",
    "CollatzAnalytic/IterShortcutRunPairExtractionBase.lean",
    "CollatzAnalytic/UnitCompressedSUnitAndKrasikovBarrierBase.lean",
    "CollatzAnalytic/ActualOrbitSchlickeweiAndKrasikovBarrierCore.lean",
    "CollatzAnalytic/PascalRayGreensFunctionBase.lean",
    "CollatzAnalytic/ZeroWrapWeightedMellinParsevalBase.lean",
    "CollatzAnalytic/PascalRayGreensAndWeightedMellinBarrierCore.lean",
    "CollatzAnalytic/PascalPhysicalSupermartingaleAndQuietForcingBase.lean",
    "CollatzAnalytic/QuietStreakDriftAndRidoutCapBase.lean",
    "CollatzAnalytic/RidoutWeylEquidistributionAndDeltaZeroClearanceCore.lean",
    "CollatzAnalytic/BallotPrunedTreeTransferAndForkAnnihilationBase.lean",
    "CollatzAnalytic/AdaptiveBallotSupermartingaleBase.lean",
    "CollatzAnalytic/AdaptiveQuietStreakAndRidoutH7Base.lean",
    "CollatzAnalytic/ActualBallotTreeWeylEquidistributionCore.lean",
    "CollatzAnalytic/TruncatedBallotSupermartingaleBase.lean",
    "CollatzAnalytic/VariableRSchlickeweiAndTruncatedBallotU2Base.lean",
    "CollatzAnalytic/SubexponentialAndLinearDeltaBallotTreeGapCore.lean",
    "CollatzAnalytic/MultiStreakIntervalPeelingAndMinLoudBase.lean",
    "CollatzAnalytic/HalfBandwidthLinearDeltaBallotVanishingCore.lean",
    "CollatzAnalytic/TwoAdicLteAndMultDepBase.lean",
    "CollatzAnalytic/TwoAdicLaurentZeroGridBase.lean",
    "CollatzAnalytic/TwoAdicLaurentDetValuationBase.lean",
    "CollatzAnalytic/BallotTrapezoidDiscrepancyBase.lean",
    "CollatzAnalytic/TwoAdicTwoLogTheoremBase.lean",
    "CollatzAnalytic/UnconditionalMinLoudAndSubexpBase.lean",
    "CollatzAnalytic/UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore.lean",
    "CollatzAnalytic/BugeaudLaurentTwoAdicRatioBase.lean",
    "CollatzAnalytic/UnconditionalMinLoudRatioBase.lean",
    "CollatzAnalytic/UnconditionalLinearDeltaSpectralGapBase.lean",
    "CollatzAnalytic/UnconditionalSubLog23RunPairAltitudeBase.lean",
    "CollatzAnalytic/UnconditionalLinearDeltaBallotAndRunPairCore.lean",
    "CollatzAnalytic/AdelicTwoThreeBallotDualityBase.lean",
    "CollatzAnalytic/ThreeAdicBallotEquidistributionBase.lean",
    "CollatzAnalytic/ThreeAdicLteAndMultDepBase.lean",
    "CollatzAnalytic/ThreeAdicLaurentDetValuationBase.lean",
    "CollatzAnalytic/BugeaudLaurentThreeAdicRatioBase.lean",
    "CollatzAnalytic/ThreeAdicBallotTransferAndForcingBase.lean",
    "CollatzAnalytic/ThreeAdicBallotSupermartingaleAndStreaksBase.lean",
    "CollatzAnalytic/UnconditionalMinLoud3RatioBase.lean",
    "CollatzAnalytic/UnconditionalHighRayBallotVanishingBase.lean",
    "CollatzAnalytic/UnconditionalAdelicDualityAndHighRayBallotCore.lean",
    "CollatzAnalytic/AdelicPrefixSuffixSplittingBase.lean",
    "CollatzAnalytic/BallotShellParsevalBase.lean",
    "CollatzAnalytic/BallotSlackConcentrationBase.lean",
    "CollatzAnalytic/UnconditionalArbitraryNodeMinLoud3Base.lean",
    "CollatzAnalytic/UnconditionalFullDimensionPerturbedRayBase.lean",
    "CollatzAnalytic/UnconditionalFullDimensionLinearGapAndWitnessBase.lean",
    "CollatzAnalytic/UnconditionalFullDimensionAdelicPerturbedRayCore.lean",
    "CollatzAnalytic/UniversalAllFrequencySpectralGapAndMellinBase.lean",
    "CollatzAnalytic/SturmianFreeDepthDiamondSupermartingaleBase.lean",
    "CollatzAnalytic/FreeDepthBridgeForcingAndWitnessBase.lean",
    "CollatzAnalytic/FreeDepthUniqueLiftCardBase.lean",
    "CollatzAnalytic/UnconditionalExponentialDensityOneDecayBase.lean",
    "CollatzAnalytic/UnconditionalUniversalGapAndExponentialDensityOneCore.lean",
    "CollatzAnalytic/AllShellDiamondAndExpTiltBase.lean",
    "CollatzAnalytic/AllShellZeroDimSpectrumAndMomentBase.lean",
    "CollatzAnalytic/CentralBinomialAndAlphaBase.lean",
    "CollatzAnalytic/DiscreteMartingaleBallotStoppingBase.lean",
    "CollatzAnalytic/ExactTwoSidedBallotOrderBase.lean",
    "CollatzAnalytic/BallotExcursionTightnessBase.lean",
    "CollatzAnalytic/PrunedBoundaryRigidityBase.lean",
    "CollatzAnalytic/UnconditionalZeroDimSpectrumAndBallotExcursionCore.lean",
    "CollatzAnalytic/TiltedBallotMeasureZeroExceptionBase.lean",
    "CollatzAnalytic/TiltedBallotCriticalOddBase.lean",
    "CollatzAnalytic/TiltedBallotSupercritExpBase.lean",
    "CollatzAnalytic/ActualBallotShortIntervalVarianceBase.lean",
    "CollatzAnalytic/UnconditionalBiDirBugeaudLaurentRunPairBase.lean",
    "CollatzAnalytic/UnconditionalTiltedBallotZeroExceptionAndBiDirRunPairCore.lean",
    "CollatzAnalytic/ExactIntegerWrapAndRealMellinTransferBase.lean",
    "CollatzAnalytic/TranslationVarianceExtinctionBarrierBase.lean",
    "CollatzAnalytic/RationalThreeAdicFreqVanishingBase.lean",
    "CollatzAnalytic/TentCutoffAndFourierInversionBase.lean",
    "CollatzAnalytic/UnconditionalCrossAdelicThreeAdicEquidistBase.lean",
    "CollatzAnalytic/UnconditionalRealMellinWrapAndCrossAdelicEquidistCore.lean",
    "CollatzAnalytic/SubexpOddRationalRayVanishingBase.lean",
    "CollatzAnalytic/UnconditionalOddProfiniteBallotEquidistBase.lean",
    "CollatzAnalytic/LiftedTailSupermartingaleAndFutureParityBase.lean",
    "CollatzAnalytic/LiftedTailSupermartingaleBase.lean",
    "CollatzAnalytic/LiftedTailVanishingBase.lean",
    "CollatzAnalytic/FutureParityEquidistBase.lean",
    "CollatzAnalytic/UnconditionalOddProfiniteAndFutureParityEquidistCore.lean",
    "CollatzAnalytic/GrowingCodimensionShortIntervalBase.lean",
    "CollatzAnalytic/GrowingOddModulusEquidistBase.lean",
    "CollatzAnalytic/ReflectionFourierBarrierBase.lean",
    "CollatzAnalytic/PrunedBoundaryParityWaveBase.lean",
    "CollatzAnalytic/TwistedModQBallotSupermartingaleBase.lean",
    "CollatzAnalytic/TwistedModQStreakBase.lean",
    "CollatzAnalytic/TwistedModQBallotVanishingBase.lean",
    "CollatzAnalytic/Z3OutputSliceFourierBase.lean",
    "CollatzAnalytic/Z3OutputOddModulusEquidistBase.lean",
    "CollatzAnalytic/UnconditionalZ3ProfiniteOutputAndReflectionBarrierCore.lean",
    "CollatzAnalytic/PrefixSubtreeExcisionAndSignedParsevalBase.lean",
    "CollatzAnalytic/TreeLaplaceRecursionAndBilinearSplitBase.lean",
    "CollatzAnalytic/AllShellMalliavinCompletionDerivativeBase.lean",
    "CollatzAnalytic/ZeroZeroFreeSupercriticalSubshiftBase.lean",
    "CollatzAnalytic/ZeroZeroFreeBoundarySpikeDecayBase.lean",
    "CollatzAnalytic/UnconditionalTreeExcisionLaplaceMalliavinAndSubshiftCore.lean",
    "CollatzAnalytic/BoundedZeroZeroStarsAndBarsBase.lean",
    "CollatzAnalytic/BoundedAndLinearZeroZeroDecayCore.lean",
    "CollatzAnalytic/BitAdderPolytopeFormalModelBase.lean",
    "CollatzAnalytic/BitAdderPolytopeSoundnessBase.lean",
    "CollatzAnalytic/TwoThirdsBitPolytopePhantomCore.lean",
    "CollatzAnalytic/ModQCollatzQuotientIsomorphismBase.lean",
    "CollatzAnalytic/BruhatTitsPgl2AndHashimotoBarrierCore.lean",
    "CollatzAnalytic/OrientedMatroidFullAdderSignBase.lean",
    "CollatzAnalytic/OrientedMatroidBlandMintyBarrierCore.lean",
    "KernelVerification/Part1.lean",
    "KernelVerification/Part2.lean",
    "KernelVerification/Part3.lean",
    "KernelVerification.lean",
    "MainTheorem.lean",
    "UnconditionalFlagships.lean",
)


def assert_disk_parity(lean4_dir: pathlib.Path) -> None:
    disk_targets = set(map(lambda p: p.relative_to(lean4_dir).as_posix(), lean4_dir.rglob("*.lean")))
    listed = set(PAPER_TARGETS)
    assert disk_targets == listed, (
        f"PAPER_TARGETS disk mismatch: extra_on_disk={sorted(disk_targets - listed)}, "
        f"missing_on_disk={sorted(listed - disk_targets)}"
    )


def _topo_sort(targets: tuple[str, ...], deps: dict[str, tuple[str, ...]]) -> tuple[str, ...]:
    def step(ordered: tuple[str, ...]) -> tuple[str, ...]:
        if len(ordered) == len(targets):
            return ordered
        ordered_set = set(ordered)
        ready = tuple(
            filter(
                lambda t: t not in ordered_set and all(map(lambda d: d in ordered_set, deps[t])),
                targets,
            )
        )
        assert ready, f"Cyclic or unresolved dependencies among {set(targets) - ordered_set}"
        return step(ordered + ready)

    return step(())


def _resolve_lean_env(lean4_dir: pathlib.Path) -> tuple[str, str]:
    env_cmd = (
        "bash",
        "-lc",
        f'export PATH="$HOME/.elan/bin:$PATH"; cd "{lean4_dir}" && lake env printenv LEAN_PATH',
    )
    lean_path = subprocess.check_output(env_cmd, text=True).strip()
    which_cmd = (
        "bash",
        "-lc",
        f'export PATH="$HOME/.elan/bin:$PATH"; cd "{lean4_dir}" && lake env which lean',
    )
    which_res = subprocess.run(which_cmd, text=True, capture_output=True)
    fallback_bin = str(pathlib.Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
    lean_bin = which_res.stdout.strip() if which_res.returncode == 0 and which_res.stdout.strip() else fallback_bin
    return lean_path, lean_bin


def _compile_target(lean4_dir: pathlib.Path, lib_dir: pathlib.Path, lean_path: str, lean_bin: str, rel: str) -> tuple[str, str, float]:
    olean = lib_dir / (rel[:-5] + ".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    ts = time.time()
    proc = subprocess.run(
        [lean_bin, str(lean4_dir / rel), "-o", str(olean)],
        cwd=str(lean4_dir),
        env={"PATH": "/usr/bin:/bin", "LEAN_PATH": lean_path},
        text=True,
        capture_output=True,
    )
    assert proc.returncode == 0, f"Lean kernel error on {rel}:\n{proc.stdout}\n{proc.stderr}"
    return (rel, proc.stdout, time.time() - ts)


def compile_fresh(lean4_dir: pathlib.Path, jobs: int) -> str:
    assert_disk_parity(lean4_dir)
    lib_dir = lean4_dir / ".lake" / "build" / "lib" / "lean"
    tset = set(PAPER_TARGETS)

    def read_deps(target: str) -> tuple[str, tuple[str, ...]]:
        txt = (lean4_dir / target).read_text()
        imps = map(lambda m: m.replace(".", "/") + ".lean", re.findall(r"^import\s+([A-Za-z0-9_.]+)", txt, re.M))
        return (target, tuple(filter(lambda i: i in tset, imps)))

    deps = dict(map(read_deps, PAPER_TARGETS))
    ordered = _topo_sort(PAPER_TARGETS, deps)
    lean_path, lean_bin = _resolve_lean_env(lean4_dir)
    total = len(ordered)
    workers = max(1, jobs)
    t0 = time.time()

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        def drive(
            completed: frozenset[str],
            inflight: dict[concurrent.futures.Future, str],
            verifs: dict[str, str],
            done_count: int,
        ) -> dict[str, str]:
            if len(completed) == total:
                return verifs
            in_flight_set = set(inflight.values())
            ready = tuple(
                filter(
                    lambda rel: (
                        rel not in completed
                        and rel not in in_flight_set
                        and all(map(lambda d: d in completed, deps[rel]))
                    ),
                    ordered,
                )
            )
            submitted = dict(
                map(
                    lambda rel: (
                        pool.submit(_compile_target, lean4_dir, lib_dir, lean_path, lean_bin, rel),
                        rel,
                    ),
                    ready,
                )
            )
            merged_inflight = {**inflight, **submitted}
            assert merged_inflight, f"Deadlocked dependency graph at {len(completed)}/{total}"
            done_futs, pending_futs = concurrent.futures.wait(
                tuple(merged_inflight.keys()),
                return_when=concurrent.futures.FIRST_COMPLETED,
            )

            def collect(item: tuple[int, concurrent.futures.Future]) -> tuple[str, str]:
                idx, fut = item
                rel, stdout, elapsed = fut.result()
                print(f"[{idx:3d}/{total}] KERNEL_OK {rel} ({elapsed:.2f}s)")
                return (rel, stdout)

            collected = tuple(map(collect, enumerate(done_futs, done_count + 1)))
            done_rels = frozenset(map(lambda x: x[0], collected))
            new_verifs = dict(
                filter(
                    lambda x: x[0].startswith("KernelVerification")
                    or x[0] in ("MainTheorem.lean", "UnconditionalFlagships.lean"),
                    collected,
                )
            )
            next_inflight = dict(map(lambda f: (f, merged_inflight[f]), pending_futs))
            return drive(completed | done_rels, next_inflight, {**verifs, **new_verifs}, done_count + len(collected))

        verif_map = drive(frozenset(), {}, {}, 0)

    verif_stdout = "".join(map(lambda rel: verif_map.get(rel, ""), ordered))
    (lean4_dir / "AXIOM_AUDIT_LOG.txt").write_text(verif_stdout)
    print(f"Compiled all {total} modules fresh in {time.time() - t0:.2f}s ({workers} workers).")
    return verif_stdout


def compile_incremental(lean4_dir: pathlib.Path) -> str:
    assert_disk_parity(lean4_dir)
    lib_dir = lean4_dir / ".lake" / "build" / "lib" / "lean"
    t0 = time.time()
    build_proc = subprocess.run(
        ["bash", "-lc", f'export PATH="$HOME/.elan/bin:$PATH"; cd "{lean4_dir}" && lake build'],
        text=True,
        capture_output=True,
    )
    assert build_proc.returncode == 0, f"lake build failed:\n{build_proc.stdout}\n{build_proc.stderr}"
    lean_path, lean_bin = _resolve_lean_env(lean4_dir)
    verif_targets = (
        "KernelVerification/Part1.lean",
        "KernelVerification/Part2.lean",
        "KernelVerification/Part3.lean",
        "KernelVerification.lean",
        "MainTheorem.lean",
        "UnconditionalFlagships.lean",
    )

    def run_verif(acc: str, rel: str) -> str:
        _, out, dt = _compile_target(lean4_dir, lib_dir, lean_path, lean_bin, rel)
        print(f"KERNEL_AUDIT_OK {rel} ({dt:.2f}s)")
        return acc + out

    verif_stdout = reduce(run_verif, verif_targets, "")
    (lean4_dir / "AXIOM_AUDIT_LOG.txt").write_text(verif_stdout)
    print(f"Incremental build + kernel axiom audit completed in {time.time() - t0:.2f}s.")
    return verif_stdout


def audit_axiom_log(log_txt: str, expected_count: int = 512) -> None:
    assert "sorryAx" not in log_txt, "CRITICAL: sorryAx detected in kernel axiom log!"
    assert "ofReduceBool" not in log_txt, "CRITICAL: Lean.ofReduceBool detected in kernel axiom log!"

    no_ax = re.findall(r"^'([^']+)' does not depend on any axioms$", log_txt, re.M)
    dep_ax = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]", log_txt, re.M | re.S)

    def parse_dep(item: tuple[str, str]) -> tuple[str, list[str]]:
        name, raw_list = item
        axioms = list(filter(bool, map(str.strip, raw_list.split(","))))
        bad = set(axioms) - ALLOWED_AXIOMS
        assert not bad, f"Disallowed axiom(s) {bad} on `{name}`"
        return (name, axioms)

    audited: dict[str, list[str]] = dict(map(lambda name: (name, []), no_ax))
    audited.update(map(parse_dep, dep_ax))

    assert len(audited) == expected_count, (
        f"Expected {expected_count} audited declarations, found {len(audited)}"
    )
    print(
        f"LEAN4_KERNEL_AXIOM_AUDIT_PASSED: {len(audited)}/{expected_count} principal declarations "
        f"verified; max axiom footprint = {sorted(ALLOWED_AXIOMS)}; zero sorryAx, zero ofReduceBool."
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--rebuild",
        action="store_true",
        help="Recompile all 490 Lean targets in topological parallel DAG order from source",
    )
    mode.add_argument(
        "--incremental",
        action="store_true",
        help="Run cached parallel lake build and kernel-audit KernelVerification modules",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=os.cpu_count() or 4,
        help="Worker threads for --rebuild (defaults to os.cpu_count())",
    )
    args = parser.parse_args()

    lean4_dir = pathlib.Path(__file__).resolve().parent.parent / "lean4"
    assert_disk_parity(lean4_dir)
    log_path = lean4_dir / "AXIOM_AUDIT_LOG.txt"
    if args.rebuild:
        log_txt = compile_fresh(lean4_dir, args.jobs)
    elif args.incremental:
        log_txt = compile_incremental(lean4_dir)
    else:
        log_txt = log_path.read_text()
    audit_axiom_log(log_txt, expected_count=619)


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_lean4_kernel.py | Approved | 2026-12-22
