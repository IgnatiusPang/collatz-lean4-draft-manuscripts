"""End-to-End Lean 4 Kernel Compiler & Axiom Auditor (`post-tao-density-bridge`).

Verifies with zero ambiguity using the Lean 4 (`v4.36.0`) kernel (loop-free AST):
1. Checks exact disk parity across all 319 `.lean` targets (312 library modules +
   `PostTaoCore.lean`, `OddCFrontier.lean`, `KernelVerification/Part1..Part3.lean`,
   `KernelVerification.lean`, and `Solution.lean`).
2. Supports three fast modes:
   - `--incremental`: runs cached parallel `lake build` and audits `Part1..Part3` (`342/342`),
     updating `lean4/AXIOM_AUDIT_LOG.txt`.
   - `--active-only`: runs `lake build OddCFrontier KernelVerification.Part3` and audits only
     the active frontier (`Part3.lean`, `119` declarations) for rapid iteration.
   - `--rebuild --jobs N`: compiles all targets from source in parallel topological DAG order
     writing `.olean`s, updating `lean4/AXIOM_AUDIT_LOG.txt`.
3. Asserts that every audited declaration depends strictly on subsets of
   `{propext, Classical.choice, Quot.sound}`: zero `sorryAx`, zero `Lean.ofReduceBool`.
"""
from __future__ import annotations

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
    "CollatzAnalytic/LcmBase291Cert.lean",
    "CollatzAnalytic/LcmBound.lean",
    "CollatzAnalytic/LcmBoundChebyshevBase.lean",
    "CollatzAnalytic/LcmBoundChebyshev.lean",
    "CollatzAnalytic/LinearFormBridge.lean",
    "CollatzAnalytic/PadeCriterion.lean",
    "CollatzAnalytic/RhinBridge.lean",
    "CollatzAnalytic/TwoLogBounds.lean",
    "CollatzAnalytic/TwoLogIntegral.lean",
    "CollatzAnalytic/TwoLogMeasure.lean",
    "CollatzAnalytic/TwoLogMeasureSharp.lean",
    "CollatzAnalytic/TwoLogPadeBeukersCert.lean",
    "CollatzAnalytic/TwoLogPadeBeukersSharp.lean",
    "CollatzAnalytic/TwoLogWuKernelCert.lean",
    "CollatzAnalytic/TwoLogWuKernelCore.lean",
    "CollatzAnalytic/TwoLogWuPadeKappa9.lean",
    "PostTaoBridge/DyadicShellNaturalDensity.lean",
    "PostTaoBridge/GeomCycleParameterExplosion.lean",
    "PostTaoBridge/CondEntropyCarryFlattening.lean",
    "PostTaoBridge/CycleWordEntropyAnnihilation.lean",
    "PostTaoBridge/ConditionalCycleFiniteness.lean",
    "PostTaoBridge/SubQuinticNecklaceCollapse.lean",
    "PostTaoBridge/SyracuseShellFoundations.lean",
    "PostTaoBridge/DirichletOrbitMultiPrimeProbe.lean",
    "PostTaoBridge/TaoSyracuseMemoryErasure.lean",
    "PostTaoBridge/TaoSyracuseRenewalCore.lean",
    "PostTaoBridge/ShortIntervalBranchReturnSieve.lean",
    "PostTaoBridge/TwoThreeAdicCosetCore.lean",
    "PostTaoBridge/TwoThreeAdicRenewalL1.lean",
    "PostTaoBridge/TwoThreeAdicResonanceDecoupling.lean",
    "PostTaoBridge/SmoothBiRadixCrtCore.lean",
    "PostTaoBridge/SmoothBiRadixCrtTailPinch.lean",
    "PostTaoBridge/ThreeAdicClimbingCore.lean",
    "PostTaoBridge/ThreeAdicClimbingCantorPinch.lean",
    "PostTaoBridge/PostExhaustionPlancherelCore.lean",
    "PostTaoBridge/PostExhaustionCarryTransferMixing.lean",
    "PostTaoBridge/PeriodFreeValleyConeBase.lean",
    "PostTaoBridge/PeriodFreeValleySparsity.lean",
    "PostTaoBridge/SyracuseSameKCollisionCore.lean",
    "PostTaoBridge/SyracusePreExhaustionCoalescence.lean",
    "PostTaoBridge/MultiLegKorecPreExhaustionRelay.lean",
    "PostTaoBridge/SyrOrbitChernoffConcentration.lean",
    "PostTaoBridge/EvenToOddShellAndBaseRelay.lean",
    "PostTaoBridge/MultiLegRelayExponentialHierarchy.lean",
    "PostTaoBridge/SubpolynomialNaturalDensityRelay.lean",
    "PostTaoBridge/SuffixMomentAndPointwiseFiber.lean",
    "PostTaoBridge/SingleExpRelayHierarchy.lean",
    "PostTaoBridge/LogPowerSubexpNaturalDensityRelay.lean",
    "PostTaoBridge/WindowedSuffixCheckpoint.lean",
    "PostTaoBridge/FixedFloorCheckpointHierarchy.lean",
    "PostTaoBridge/QuasiPolylogCheckpointRelay.lean",
    "PostTaoBridge/DynamicalTauberianWindowCore.lean",
    "PostTaoBridge/DynamicalTauberianWeightAbsorption.lean",
    "PostTaoBridge/LinearStoppingTimeQuasiPolylog.lean",
    "PostTaoBridge/ErgodicStoppingWindowCore.lean",
    "PostTaoBridge/ExactErgodicStoppingTimeLaw.lean",
    "PostTaoBridge/TimeBoundedTauberianAndLogWeight.lean",
    "PostTaoBridge/SubcriticalLpGreenTauberianBridge.lean",
    "PostTaoBridge/Tao2022InterfaceBridge.lean",
    "PostTaoBridge/SyracuseKLRegularity.lean",
    "PostTaoBridge/OrliczGreenTauberianBridge.lean",
    "PostTaoBridge/SyracuseMutualInfoCriteria.lean",
    "PostTaoBridge/UnifiedSyracuseFrontierBridge.lean",
    "PostTaoBridge/TwistedSyracuseCharacteristic.lean",
    "PostTaoBridge/TwistedPrefixGoodInjectivity.lean",
    "PostTaoBridge/TwistedComplexZModFourier.lean",
    "PostTaoBridge/TwistedRealGeomChernoff.lean",
    "PostTaoBridge/TwistedSection6ParsevalCore.lean",
    "PostTaoBridge/TwistedSection6StepDecay.lean",
    "PostTaoBridge/TwistedMultiscaleL1Decay.lean",
    "PostTaoBridge/Track31WeightedDFTCore.lean",
    "PostTaoBridge/PreExhaustionNegBinCore.lean",
    "PostTaoBridge/PreExhaustionCosetDriftWeight.lean",
    "PostTaoBridge/PreExhaustionOrliczShellBridge.lean",
    "PostTaoBridge/Tier3BTwistedTaoClosure.lean",
    "PostTaoBridge/QuantitativeOrliczNaturalDensity.lean",
    "PostTaoBridge/SliceLpRatioCancellation.lean",
    "PostTaoBridge/GreenLpPolynomialBridge.lean",
    "PostTaoBridge/SuperOrliczStepDecay.lean",
    "PostTaoBridge/SuperOrliczStationaryBound.lean",
    "PostTaoBridge/SuperOrliczNaturalDensity.lean",
    "PostTaoBridge/StationaryLpBucketBound.lean",
    "PostTaoBridge/UnconditionalPolynomialNaturalDensity.lean",
    "PostTaoBridge/TwistedMultiscaleDiffL1.lean",
    "PostTaoBridge/TwistedDifferenceLpEnvelope.lean",
    "PostTaoBridge/NegBinGaussianWindow.lean",
    "PostTaoBridge/SharpCriticalLpTransfer.lean",
    "PostTaoBridge/StationaryL2PolyBound.lean",
    "PostTaoBridge/DoubleExpStationaryLp.lean",
    "PostTaoBridge/CriticalL2SubpolyEndpoint.lean",
    "PostTaoBridge/ThreeAdicEntropyCalculusBase.lean",
    "PostTaoBridge/ThreeAdicSimplexPinskerCore.lean",
    "PostTaoBridge/FiniteCondEntropyCore.lean",
    "PostTaoBridge/ThreeAdicIndepStepCore.lean",
    "PostTaoBridge/ThreeAdicEntropyPairCalculus.lean",
    "PostTaoBridge/SyracuseFixedSliceCombinatoricsBase.lean",
    "PostTaoBridge/SyracuseFixedSliceAdditiveWindowCore.lean",
    "PostTaoBridge/ProjectiveTopTritBase.lean",
    "PostTaoBridge/ProjectiveTopTritPairGainBase.lean",
    "PostTaoBridge/ProjectiveRenewalMixtureBase.lean",
    "PostTaoBridge/ProjectiveLiftMultiScaleDecayBridge.lean",
    "PostTaoBridge/WittSimplexDualWeightCore.lean",
    "PostTaoBridge/StrictValleyDriftBase.lean",
    "PostTaoBridge/StrictValleyPairwiseABCRepulsion.lean",
    "PostTaoBridge/KappaOnePlusEpsCycleCompression.lean",
    "PostTaoBridge/UnconditionalNonperiodicOrbitHarmonicConvergenceBase.lean",
    "PostTaoBridge/UnconditionalNonperiodicOrbitHarmonicConvergenceCore.lean",
    "PostTaoBridge/QuantitativeErgodicNaturalDensityRateCore.lean",
    "PostTaoBridge/OddCModularTwistedTransferCore.lean",
    "PostTaoBridge/OddCHalvingTupleTransferBase.lean",
    "PostTaoBridge/OddCMultiLegCoalescenceCore.lean",
    "PostTaoBridge/OddCRenewalAndClimbingCore.lean",
    "PostTaoBridge/OddCSuffixMomentAndWindowCore.lean",
    "PostTaoBridge/OddCWindowedSuffixCheckpointCore.lean",
    "PostTaoBridge/OddCFixedFloorCheckpointCore.lean",
    "PostTaoBridge/OddCQuasiPolylogAndLinearStoppingCore.lean",
    "PostTaoBridge/OddCErgodicStoppingLawCore.lean",
    "PostTaoBridge/OddCNonperiodicHarmonicConvergenceCore.lean",
    "PostTaoBridge/OddCUnifiedFiniteNRateFamilyCore.lean",
    "PostTaoBridge/OddCArchimedeanRemainderBase.lean",
    "PostTaoBridge/OddCUnconditionalArchimedeanRemainderCore.lean",
    "PostTaoBridge/OddCSuffixMinRepulsionBase.lean",
    "PostTaoBridge/OddCSuffixMinRepulsionAndMinBoundCore.lean",
    "PostTaoBridge/OddCAscRunSuffixMinBase.lean",
    "PostTaoBridge/OddCSuffixMinAscRunAndRemainderOscillationCore.lean",
    "PostTaoBridge/OddCSubUnitEntropyBootstrapBase.lean",
    "PostTaoBridge/OddCSubUnitSummabilityAndMahlerTailCore.lean",
    "PostTaoBridge/OddCValleyExcessAndHighAltitudeExpulsionCore.lean",
    "PostTaoBridge/OddCInfiniteBallotRayAndExactTailCore.lean",
    "PostTaoBridge/OddCHarmonicPotentialAndValuationRunCore.lean",
    "PostTaoBridge/OddCHarmonicMomentsExcursionAndCongruenceCore.lean",
    "PostTaoBridge/OddCKorecPowerDensityAndGlobalMinBase.lean",
    "PostTaoBridge/OddCKorecExcursionDensityAndHazardEntropyCore.lean",
    "PostTaoBridge/OddCLogAveragingPassOptBase.lean",
    "PostTaoBridge/OddCLogAveragingOddShellsAndBijectionCore.lean",
    "PostTaoBridge/OddCFirstPassageChernoffAndParamsBase.lean",
    "PostTaoBridge/OddCFirstPassageShellBadTailCore.lean",
    "PostTaoBridge/OddCFirstPassageNoneTailCore.lean",
    "PostTaoBridge/OddCFirstPassageCoarseCouplingCore.lean",
    "PostTaoBridge/OddCFirstPassageBadTrajAndInteriorCore.lean",
    "PostTaoBridge/OddCFirstPassageTrajGoodBackwardCore.lean",
    "PostTaoBridge/OddCFirstPassageFineOscillationCore.lean",
    "PostTaoBridge/OddCFirstPassageFineOscTailCore.lean",
    "PostTaoBridge/OddCFirstPassageStabilizationMainCore.lean",
    "PostTaoBridge/OddCPreExhaustionGreenBase.lean",
    "PostTaoBridge/OddCGreenSuperOrliczBoundBase.lean",
    "PostTaoBridge/OddCSuperOrliczNaturalDensityCore.lean",
    "PostTaoBridge/OddCSharpCriticalLpBase.lean",
    "PostTaoBridge/OddCSharpCriticalLpTransferCore.lean",
    "PostTaoBridge/OddCPeriodicSeedFrontierCore.lean",
    "PostTaoBridge/OddCExplicitQuantNatDensityRateCore.lean",
    "PostTaoBridge/OddCStationaryMomentsAndCheckpointCore.lean",
    "PostTaoBridge/OddCBohmValleyDriftBase.lean",
    "PostTaoBridge/OddCValleySparsityAndCycleCollapseCore.lean",
    "PostTaoBridge/OddCShortIntervalBranchReturnCore.lean",
    "PostTaoBridge/OddCDirichletMultiPrimeAndCrtCore.lean",
    "PostTaoBridge/OddCSmoothBiRadixCrtCore.lean",
    "PostTaoBridge/OddCStrictValleyPairwiseABCRepulsion.lean",
    "PostTaoBridge/OddCTwoThreeAdicResonanceDecouplingBase.lean",
    "PostTaoBridge/OddCTwoThreeAdicResonanceDecouplingCore.lean",
    "PostTaoBridge/OddCWittSimplexDualWeightCore.lean",
    "PostTaoBridge/OddCPostExhaustionPlancherelCore.lean",
    "PostTaoBridge/OddCProjectiveRenewalDecayCore.lean",
    "PostTaoBridge/OddCThreeAdicSimplexPinskerCore.lean",
    "PostTaoBridge/OddCSyracuseEulerAndCubicCore.lean",
    "PostTaoBridge/OddCSyracusePreExhaustionCoalescenceCore.lean",
    "PostTaoBridge/OddCPostExhaustionCarryMixingCore.lean",
    "PostTaoBridge/OddCSyracuseFixedSliceAdditiveWindowCore.lean",
    "PostTaoBridge/OddCTao2022InterfaceAndProjectiveCore.lean",
    "PostTaoBridge/OddCCarryAsymmetryAndModThreeFloorCore.lean",
    "PostTaoBridge/OddCCycleEntropyAndFoilCore.lean",
    "PostTaoBridge/OddCSubcriticalLpGreenTauberianCore.lean",
    "PostTaoBridge/OddCErgodicDriftLowerConcentrationCore.lean",
    "PostTaoBridge/OddCTimeBoundedTauberianBase.lean",
    "PostTaoBridge/OddCTimeBoundedTauberianCore.lean",
    "PostTaoBridge/OddCOrliczGreenTauberianCore.lean",
    "PostTaoBridge/OddCSyracuseKLRegularityCore.lean",
    "PostTaoBridge/OddCDynamicalTauberianWeightAbsorptionCore.lean",
    "PostTaoBridge/OddCSyracuseMutualInfoCriteriaCore.lean",
    "PostTaoBridge/OddCTwistedSyracuseCharacteristicCore.lean",
    "PostTaoBridge/OddCSyracuseValuationCylindersCore.lean",
    "PostTaoBridge/OddCSection7TriangleGeometryBase.lean",
    "PostTaoBridge/OddCSection7PairExpectationBase.lean",
    "PostTaoBridge/OddCSection7WhiteContractionCore.lean",
    "PostTaoBridge/OddCSection7PairCombinatorsBase.lean",
    "PostTaoBridge/OddCSection7PairCombinatorsCore.lean",
    "PostTaoBridge/OddCSection7WallCoordinatesBase.lean",
    "PostTaoBridge/OddCSection7LargeTrianglesCore.lean",
    "PostTaoBridge/OddCSection7EpochPigeonholeCore.lean",
    "PostTaoBridge/OddCSection7Proposition117Core.lean",
    "PostTaoBridge/OddCSection7NegBinPMFBase.lean",
    "PostTaoBridge/OddCSection7LocalLimitBase.lean",
    "PostTaoBridge/OddCSection7Lemma79Base.lean",
    "PostTaoBridge/OddCSection7EpochTrackerBase.lean",
    "PostTaoBridge/OddCSection7StagePigeonholeBase.lean",
    "PostTaoBridge/OddCSection7StageTailCore.lean",
    "PostTaoBridge/OddCTwistedProposition71Base.lean",
    "PostTaoBridge/OddCTwistedProposition117Core.lean",
    "PostTaoBridge/OddCDoubleExpAndCriticalL2EndpointCore.lean",
    "PostTaoBridge/OddCQuantPolyLogSubexpNatDensityRateCore.lean",
    "PostTaoBridge/OddCSlowGrowthQuantNatDensityRateCore.lean",
    "PostTaoBridge/OddCAllTauStretchedExpNatDensityRateCore.lean",
    "PostTaoBridge/OddCQuantCesaroAndMomentMinimaBase.lean",
    "PostTaoBridge/OddCQuantCesaroAndMomentMinimaCore.lean",
    "PostTaoBridge/OddCQuantShortIntervalAndArithProgBase.lean",
    "PostTaoBridge/OddCQuantShortIntervalAndArithProgCore.lean",
    "PostTaoBridge/OddCQuantDyadicShellAndDirichletDensityBase.lean",
    "PostTaoBridge/OddCQuantDyadicShellAndDirichletDensityCore.lean",
    "PostTaoBridge/OddCLocalDescentAndCriticalExponentBase.lean",
    "PostTaoBridge/OddCLocalDescentAndCriticalExponentCore.lean",
    "PostTaoBridge/OddCCeilingAndEscapeBridgeBase.lean",
    "PostTaoBridge/OddCCeilingAndEscapeBridgeCore.lean",
    "PostTaoBridge/OddCAboveMinBackwardTreeBase.lean",
    "PostTaoBridge/OddCEntryAtomPowAndDirichletCeilingCore.lean",
    "PostTaoBridge/OddCMacroOneTailBackwardTreeCert.lean",
    "PostTaoBridge/OddCMacroOneTailBackwardTreeAndHalfPlusEscapeCore.lean",
    "PostTaoBridge/OddCFiveNinthsDirichletAndEscapeBridgeCore.lean",
    "PostTaoBridge/OddCIncTreeSlopeSeparationCert.lean",
    "PostTaoBridge/OddCIncTreeSlopeSeparationCore.lean",
    "PostTaoBridge/OddCForwardLargeDeviationBase.lean",
    "PostTaoBridge/OddCForwardLargeDeviationSlopeDichotomyCore.lean",
    "PostTaoBridge/OddCUniversalPAndLogDensityBase.lean",
    "PostTaoBridge/OddCUniversalPAndLogDensityCore.lean",
    "PostTaoBridge/OddCKorecOptimalScalingBase.lean",
    "PostTaoBridge/OddCKorecOptimalScalingUniversal.lean",
    "PostTaoBridge/OddCKorecOptimalScalingCore.lean",
    "PostTaoBridge/OddCTrajectoryTubeAndTerrasBase.lean",
    "PostTaoBridge/OddCTrajectoryTubeAndTerrasTube.lean",
    "PostTaoBridge/OddCTrajectoryTubeAndTerrasCore.lean",
    "PostTaoBridge/OddCStopTimeRateAndConcentrationBase.lean",
    "PostTaoBridge/OddCStopTimeShellAndStoppingDefs.lean",
    "PostTaoBridge/OddCStopTimeDropLD.lean",
    "PostTaoBridge/OddCStopTimeEscapeLD.lean",
    "PostTaoBridge/OddCStopTimeDropConcentration.lean",
    "PostTaoBridge/OddCStopTimeConcentrationAndEscapeCore.lean",
    "PostTaoBridge/OddCLundbergRuinBase.lean",
    "PostTaoBridge/OddCLundbergRuinSharpness.lean",
    "PostTaoBridge/OddCLundbergRuinAndExcursionDualityCore.lean",
    "PostTaoBridge/OddCTwoBarrierOvershootBase.lean",
    "PostTaoBridge/OddCTwoBarrierIterBase.lean",
    "PostTaoBridge/OddCTwoBarrierRuinAndWald.lean",
    "PostTaoBridge/OddCTwoBarrierRuinWaldAndOccupationCore.lean",
    "PostTaoBridge/OddCWienerHopfBase.lean",
    "PostTaoBridge/OddCWienerHopfCramerSharpening.lean",
    "PostTaoBridge/OddCWienerHopfDownwardSharpening.lean",
    "PostTaoBridge/OddCWienerHopfP3Renewal.lean",
    "PostTaoBridge/OddCWienerHopfPge5Renewal.lean",
    "PostTaoBridge/OddCWienerHopfRecordRenewalCore.lean",
    "PostTaoBridge/OddCWienerHopfSpitzerBase.lean",
    "PostTaoBridge/OddCWienerHopfSpitzerMoments.lean",
    "PostTaoBridge/OddCWienerHopfSpitzerWald.lean",
    "PostTaoBridge/OddCWienerHopfSpitzerCouplingCore.lean",
    "PostTaoBridge/OddCWienerHopfMultiLadderBase.lean",
    "PostTaoBridge/OddCWienerHopfMultiLadderP3GF.lean",
    "PostTaoBridge/OddCWienerHopfMultiLadderPge5GF.lean",
    "PostTaoBridge/OddCWienerHopfMultiLadderConc.lean",
    "PostTaoBridge/OddCWienerHopfMultiLadderOvershoot.lean",
    "PostTaoBridge/OddCWienerHopfMultiLadderDescentCore.lean",
    "PostTaoBridge/OddCDrawupChernoffBase.lean",
    "PostTaoBridge/OddCMartingaleTruncBase.lean",
    "PostTaoBridge/OddCDrawupDichotomy.lean",
    "PostTaoBridge/OddCOccupationLastVisitMoments.lean",
    "PostTaoBridge/OddCTwoSidedTubeEnvelope.lean",
    "PostTaoBridge/OddCCycleNonreturnAndDualCore.lean",
    "PostTaoBridge/OddCBasinDensityAndLundbergTwoPincerCore.lean",
    "PostTaoBridge/OddCFixedBarrierPowerSavingCore.lean",
    "PostTaoBridge/OddCShaikParityAndAffineBase.lean",
    "PostTaoBridge/OddCShaikEntropyBarrierBase.lean",
    "PostTaoBridge/OddCShaikEnvelopeBase.lean",
    "PostTaoBridge/OddCShaikLossTransportBase.lean",
    "PostTaoBridge/OddCShaikRecertificationBase.lean",
    "PostTaoBridge/OddCShaikFixedBarrierCore.lean",
    "PostTaoBridge/OddCShaikMazurTwoPieceStitchCore.lean",
    "PostTaoBridge/OddCSharpCramerFixedBarrierCore.lean",
    "PostTaoBridge/OddCUnconditionalOneStepRecursionCore.lean",
    "PostTaoBridge/OddCTwistedFixedSumDFTBase.lean",
    "PostTaoBridge/OddCUnconditionalTopTransferBase.lean",
    "PostTaoBridge/OddCUnconditionalTopTransferShellBase.lean",
    "PostTaoBridge/OddCUnconditionalTopTransferCore.lean",
    "PostTaoBridge/OddCTier1FixedBarrierHeadlineCore.lean",
    "PostTaoBridge/OddCTightHalfExponentRecursionBase.lean",
    "PostTaoBridge/OddCTier2FixedBarrierHeadlineCore.lean",
    "PostTaoBridge/OddCTwoLogWuKappa9Adapter.lean",
    "PostTaoBridge/OddCBSplineCharFuncBase.lean",
    "PostTaoBridge/OddCWidenedTopTransferBase.lean",
    "PostTaoBridge/OddCWidenedTopTransferCore.lean",
    "PostTaoBridge/OddCTier3CramerRationalBoundsBase.lean",
    "PostTaoBridge/OddCBSplineFourierFejerBase.lean",
    "PostTaoBridge/OddCBSplineRenewalInversionBase.lean",
    "PostTaoBridge/OddCBSplineAbelRemainderBase.lean",
    "PostTaoBridge/OddCBSplineAbelRenewalCore.lean",
    "PostTaoBridge/OddCBSplineScaledChernoffAndCoverBase.lean",
    "PostTaoBridge/OddCBSplineScaledTailCore.lean",
    "PostTaoBridge/OddCBSplineCoarseBackwardBase.lean",
    "PostTaoBridge/OddCBSplineTwistedOscSwapBase.lean",
    "PostTaoBridge/OddCBSplineFourierDecouplingBase.lean",
    "PostTaoBridge/OddCBSplineSmoothedStabStepsBase.lean",
    "PostTaoBridge/OddCBSplineSmoothedStabBase.lean",
    "PostTaoBridge/OddCBSplineSmoothedRecursionBase.lean",
    "PostTaoBridge/OddCTier3SharpCramerHeadlineCore.lean",
    "PostTaoBridge/OddCTwoWindowFixedSliceFourierBase.lean",
    "PostTaoBridge/OddCTwoWindowParametricStitchBase.lean",
    "PostTaoBridge/OddCTwoWindowParametricStitchCore.lean",
    "PostTaoBridge/OddCMultiWindowQuarticAndCosetBarrierBase.lean",
    "PostTaoBridge/OddCArchimedeanLiftAndZeroDispersionBase.lean",
    "PostTaoBridge/OddCMultiWindowQuarticAndCosetBarrierCore.lean",
    "PostTaoBridge/OddCIntervalCompressionBase.lean",
    "PostTaoBridge/OddCIntervalCompressionCore.lean",
    "PostTaoBridge/OddCIntervalCompressionCarryBase.lean",
    "PostTaoBridge/OddCIntervalCompressionSuperCramerCore.lean",
    "PostTaoBridge/OddCIntervalCompressionNonAlignedBase.lean",
    "PostTaoBridge/OddCIntervalCompressionNonAlignedCore.lean",
    "PostTaoCore.lean",
    "OddCFrontier.lean",
    "KernelVerification/Part1.lean",
    "KernelVerification/Part2.lean",
    "KernelVerification/Part3.lean",
    "KernelVerification.lean",
    "Solution.lean",
    "CompressionSolution.lean",
)

COMPARATOR_CHALLENGE_TARGETS = (
    "Challenge.lean",
    "CompressionChallenge.lean",
)

VERIF_TARGETS = (
    "KernelVerification/Part1.lean",
    "KernelVerification/Part2.lean",
    "KernelVerification/Part3.lean",
    "KernelVerification.lean",
)


def _strip_lean_comments(text: str) -> str:
    no_lines = re.sub(r"--[^\n]*", "", text)

    def peel(current: str) -> str:
        updated = re.sub(r"/-(?:(?!/-|-/).)*?-/", "", current, flags=re.S)
        return updated if updated == current else peel(updated)

    return peel(no_lines)


def assert_solution_clean(lean4_dir: pathlib.Path) -> None:
    def check_one(fname: str) -> None:
        sol_path = lean4_dir / fname
        if not sol_path.exists():
            return
        cleaned = _strip_lean_comments(sol_path.read_text(encoding="utf-8"))
        assert re.search(r"\bsorry\b", cleaned) is None, f"CRITICAL: `sorry` detected in {fname}!"
        assert re.search(r"\bnative_decide\b", cleaned) is None, f"CRITICAL: `native_decide` detected in {fname}!"

    tuple(map(check_one, ("Solution.lean", "CompressionSolution.lean")))


def assert_disk_parity(lean4_dir: pathlib.Path) -> None:
    disk_targets = set(filter(lambda r: not r.startswith((".lake/", ".git/")), map(lambda p: p.relative_to(lean4_dir).as_posix(), lean4_dir.rglob("*.lean"))))
    listed = set(PAPER_TARGETS) | set(COMPARATOR_CHALLENGE_TARGETS)
    assert disk_targets == listed, (
        f"PAPER_TARGETS disk mismatch: extra_on_disk={sorted(disk_targets - listed)}, "
        f"missing_on_disk={sorted(listed - disk_targets)}"
    )
    assert_solution_clean(lean4_dir)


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


def _compile_target(
    lean4_dir: pathlib.Path, lib_dir: pathlib.Path, lean_path: str, lean_bin: str, rel: str
) -> tuple[str, str, float]:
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
    lib_dir = lean4_dir / ".lake" / "build" / "lib" / "lean"
    tset = set(PAPER_TARGETS)

    def read_deps(target: str) -> tuple[str, tuple[str, ...]]:
        txt = (lean4_dir / target).read_text(encoding="utf-8")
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
            new_verifs = dict(filter(lambda x: x[0] in VERIF_TARGETS, collected))
            next_inflight = dict(map(lambda f: (f, merged_inflight[f]), pending_futs))
            return drive(completed | done_rels, next_inflight, {**verifs, **new_verifs}, done_count + len(collected))

        verif_map = drive(frozenset(), {}, {}, 0)

    verif_stdout = "".join(map(lambda rel: verif_map.get(rel, ""), VERIF_TARGETS))
    (lean4_dir / "AXIOM_AUDIT_LOG.txt").write_text(verif_stdout, encoding="utf-8")
    print(f"Compiled all {total} modules fresh in {time.time() - t0:.2f}s ({workers} workers).")
    return verif_stdout


def compile_incremental(lean4_dir: pathlib.Path) -> str:
    lib_dir = lean4_dir / ".lake" / "build" / "lib" / "lean"
    t0 = time.time()
    build_proc = subprocess.run(
        [
            "bash",
            "-lc",
            f'export PATH="$HOME/.elan/bin:$PATH"; cd "{lean4_dir}" && lake build KernelVerification PostTaoCore OddCFrontier',
        ],
        text=True,
        capture_output=True,
    )
    assert build_proc.returncode == 0, f"lake build failed:\n{build_proc.stdout}\n{build_proc.stderr}"
    lean_path, lean_bin = _resolve_lean_env(lean4_dir)

    def run_verif(acc: str, rel: str) -> str:
        _, out, dt = _compile_target(lean4_dir, lib_dir, lean_path, lean_bin, rel)
        print(f"KERNEL_AUDIT_OK {rel} ({dt:.2f}s)")
        return acc + out

    verif_stdout = reduce(run_verif, VERIF_TARGETS, "")
    (lean4_dir / "AXIOM_AUDIT_LOG.txt").write_text(verif_stdout, encoding="utf-8")
    print(f"Incremental build + kernel axiom audit completed in {time.time() - t0:.2f}s.")
    return verif_stdout


def compile_active_only(lean4_dir: pathlib.Path) -> str:
    lib_dir = lean4_dir / ".lake" / "build" / "lib" / "lean"
    t0 = time.time()
    build_proc = subprocess.run(
        [
            "bash",
            "-lc",
            f'export PATH="$HOME/.elan/bin:$PATH"; cd "{lean4_dir}" && lake build OddCFrontier KernelVerification.Part3',
        ],
        text=True,
        capture_output=True,
    )
    assert build_proc.returncode == 0, f"lake build failed:\n{build_proc.stdout}\n{build_proc.stderr}"
    lean_path, lean_bin = _resolve_lean_env(lean4_dir)
    _, out, dt = _compile_target(lean4_dir, lib_dir, lean_path, lean_bin, "KernelVerification/Part3.lean")
    print(f"KERNEL_AUDIT_OK KernelVerification/Part3.lean ({dt:.2f}s; total {time.time() - t0:.2f}s)")
    return out


def audit_axiom_log(log_txt: str, expected_count: int = 342) -> None:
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
        help="Recompile all Lean targets in parallel topological DAG order from source",
    )
    mode.add_argument(
        "--incremental",
        action="store_true",
        help="Run cached parallel lake build and kernel-audit KernelVerification/Part1..Part3",
    )
    mode.add_argument(
        "--active-only",
        action="store_true",
        help="Build and audit only the active odd-c/rates frontier (KernelVerification/Part3)",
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
        audit_axiom_log(log_txt, expected_count=342)
    elif args.incremental:
        log_txt = compile_incremental(lean4_dir)
        audit_axiom_log(log_txt, expected_count=342)
    elif args.active_only:
        part3_txt = (lean4_dir / "KernelVerification" / "Part3.lean").read_text(encoding="utf-8")
        expected_p3 = len(re.findall(r"^#print axioms\s+", part3_txt, re.M))
        log_txt = compile_active_only(lean4_dir)
        audit_axiom_log(log_txt, expected_count=expected_p3)
    else:
        log_txt = log_path.read_text(encoding="utf-8")
        audit_axiom_log(log_txt, expected_count=342)


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_lean4_kernel.py | Approved | 2026-12-31
