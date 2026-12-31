/* Collatz Wall Observatory: Repository-Verified Data Atlas
 * Attaches to window.CollatzObservatory.DATA (classic non-module script, zero CDN).
 * Grounded in v1.87.0: 1,101 = 762 SB + 339 PT zero-axiom Lean v4.36.0 declarations,
 * DE-0001..DE-0681 (15 traps + 661 DEs) + AF-0001..0007, 32 Challenge.lean contracts,
 * plus 516 r/collatz papers & 236 forum posts audited read-only (2026-12-31).
 */
(function () {
  "use strict";

  var root = window.CollatzObservatory = window.CollatzObservatory || {};

  var ALPHA_BALLOT = Math.log(2) / Math.log(3);
  var RHO_620 = (Math.sqrt(ALPHA_BALLOT * (1 - ALPHA_BALLOT)) - (2 * ALPHA_BALLOT - 1)) /
    (1 + Math.sqrt(ALPHA_BALLOT / (1 - ALPHA_BALLOT)));

  var FRONTIER = {
    leanDeclTotal: 1101,
    leanDeclLocal: 1101,
    leanSbDecls: 762,
    leanPtDecls: 339,
    leanPtLocal: 339,
    leanPtRemotePending: 0,
    comparatorTheorems: 32,
    comparatorSbTheorems: 20,
    comparatorAtlasTheorems: 6,
    comparatorPtTheorems: 6,
    comparatorKernels: 6,
    leanFilesTotal: 1420,
    leanSbFiles: 1106,
    leanPtFiles: 314,
    leanLinesTotal: 724160,
    deTotal: 681,
    deLoggedUnique: 661,
    trapsTotal: 15,
    loggedHeadingsTotal: 676,
    antiTreadmillPatterns: 13,
    irreducibleWallsCount: 12,
    sbRefsDistinct: 68,
    ptRefsDistinct: 25,
    afTotal: 7,
    rstationPapersAudited: 516,
    rstationPostsAudited: 236,
    w3FamiliesTotal: 168,
    w3FamiliesRetired: 79,
    w3FamiliesActive: 89,
    w3FamiliesOneKill: 87,
    w3FamiliesZeroKill: 2,
    oopModelsCount: 10,
    labCmdsCount: 133,
    mellinMuPct: 96.322,
    mellinBestPct: 96.374,
    mellinPrevPct: 93.179,
    mellinCsCapPct: 96.693,
    parsevalCeilCoeff: 0.47498,
    alphaBallot: ALPHA_BALLOT,
    h2AlphaBallot: -ALPHA_BALLOT * Math.log2(ALPHA_BALLOT) - (1 - ALPHA_BALLOT) * Math.log2(1 - ALPHA_BALLOT),
    rho620: RHO_620,
    rhoNo000: 0.0877002406,
    rhoNo0000: 0.0932365254,
    rhoPeak2: 0.09723041,
    rhoPeak3: 0.02976446,
    rhoPeakBits: 0.92835308,
    rhoClumpMax: 0.1280765251,
    releaseTag: "v1.87.0",
    collatzClosed: false,
    wall3ClassicalExtClosed: true,
    wall3ClosedOurs: false,
    p5TwinClosedOurs: false,
    wall3ExtAttribution: "El Jaouhari (Oct/Nov 2026, doi:10.5281/zenodo.23377671 & 24143728, kernel-audited clean)",
    auditDate: "2026-12-31",
    leanVersion: "v4.36.0"
  };

  var WALL_MAP_NODES = [
    /* Row 0: Solved Unconditional Pillars */
    {
      id: "pillar-wu",
      kind: "pillar",
      col: 0,
      row: 0,
      title: "Wu kappa = 9 Two-Log",
      subtitle: "|L log 2 - m log 3| >= 1 / (C_9 L^9)",
      tag: "Unconditional",
      leanAnchors: ["TwoLogWuPadeKappa9.lean (L507)", "LcmBoundChebyshev.lean"],
      summary: "Effective unconditional linear-form measure bounding how closely 2^L and 3^m can approach each other, using Beukers-Rhin/Wu simultaneous Pade approximants."
    },
    {
      id: "pillar-ent",
      kind: "pillar",
      col: 1,
      row: 0,
      title: "Entropy & Sub-Unit Sum",
      subtitle: "H_2(log_3 2) = 0.949956 < 19/20",
      tag: "#539 Solved",
      leanAnchors: ["ZeroPremiseSubUnitOrbitEntropyBootstrapBase.lean (L184, L666)"],
      summary: "Proves every non-periodic shortcut orbit obeys sum T^t(x_0)^(-19/20) < infinity, yielding the universal S^(20/19) half-cycle altitude floor (#542)."
    },
    {
      id: "pillar-sturm",
      kind: "pillar",
      col: 2,
      row: 0,
      title: "Sturmian & p-Adic Rigidity",
      subtitle: "Christoffel, Lorenz unknot, gpf -> inf",
      tag: "Solved",
      leanAnchors: ["ChristoffelClosedFormModD.lean", "LorenzBraidKnotRigidity.lean", "PadicTwoLogUnconditional.lean"],
      summary: "Closes all h = 0 and linear-defect poly-box cycles unconditionally, plus proves the greatest prime factor of 2^S - 3^A tends to infinity."
    },
    {
      id: "pillar-tao",
      kind: "pillar",
      col: 3,
      row: 0,
      title: "Tao Remark 1.16 (ND = 1)",
      subtitle: "Odd-c ND=1 & fixed-barrier (14,273x)",
      tag: "PT #220-#337",
      leanAnchors: ["UnconditionalNaturalDensityOne.lean", "OddCErgodicStoppingLawCore.lean", "OddCDynamicalTauberianWeightAbsorptionCore.lean", "OddCQuantShortIntervalAndArithProgCore.lean", "OddCQuantDyadicShellAndDirichletDensityCore.lean", "OddCUnconditionalTopTransferCore.lean", "OddCTier1FixedBarrierHeadlineCore.lean", "OddCTier2FixedBarrierHeadlineCore.lean", "OddCBSplineCharFuncBase.lean", "Remote W108: PT #335-#337 (1-win Cramer ceiling)"],
      summary: "Upgrades Tao (2022) logarithmic density to natural density 1 and completes the universal odd-c (3 !| c) lift tower (local PT #220-#334 + remote Wave 108 PT #335-#337): Tier 1 #331 (0.00529 > 1,508x Nashida r8), Tier 2 #332 (0.01668149 - eps ~ 4,757.8x), and Tier 3 Wave 108 PT #335-#337 (first end-to-end 0-axiom Lean 4 proof reaching the exact 1-window Terras/Cramer ceiling c' = 0.05004447 - eps, 14,273.38x Nashida)."
    },

    /* Row 1: Exact Machine-Checked Reductions & Partial Frontier Theorems */
    {
      id: "red-ballot",
      kind: "reduction",
      col: 0,
      row: 1,
      title: "Unified Ballot-Cone Target",
      subtitle: "3 z_L^(+1)(w) > C_9 (L + 1)^10 on C_L^aper",
      tag: "#550 / #596",
      leanAnchors: ["UnifiedBallotConeCollatzReductionCore.lean", "AperiodicReductionAndArbitraryKTelescopingCore.lean"],
      summary: "Unconditionally merges cycles and divergence into a single statement on aperiodic strict-ballot words with zero abc or external hypotheses."
    },
    {
      id: "red-mellin",
      kind: "reduction",
      col: 1,
      row: 1,
      title: "Mellin & Profinite Equidist.",
      subtitle: "96.37% cleared; dim(E_L^free) = 0",
      tag: "#595 / #605-#615",
      leanAnchors: ["L4TwinParallelogramAndSingleSliceMellinCore.lean", "UnconditionalZ3ProfiniteOutputAndReflectionBarrierCore.lean"],
      summary: "Clears 96.374% of conductor bits at delta = 0.06, drives exceptional odd frequencies to 2^(o(L)), and proves 00-free exponential spike decay (#615)."
    },
    {
      id: "red-phase",
      kind: "reduction",
      col: 2,
      row: 1,
      title: "1D/2D Phase & Block-Count",
      subtitle: "Gamma* = 0; 0-axiom #742-#751 & #761 locks",
      tag: "#620-#622, #742-#751, #761",
      leanAnchors: ["SharpK00PhaseTransitionCore.lean", "Sharp2DK00K000PhaseTransitionCore.lean", "UnconditionalBlockCountWuFloorCore.lean", "ClosedCycleEndpointDropAndW88Core.lean", "TwoSidedABFreeChernoffAndSB748Core.lean", "FloorAlphaRotMinTwoCutCramerAndSB751Core.lean", "H2GlideWuFloorAndChristoffelBiRadixCore.lean"],
      summary: "Establishes the exact closed-form (k_00, k_000) phase boundary (#620-#622) plus zero-axiom Wall 1C cycle-exclusion upgrades (#742-#751 & #761): removes Schlickewei from all-d 00-free cycle finiteness (#742), proves dynamical slope pinching (#743), classifies all (1^A, 0^B)-free Chernoff exponents h_{A,B}(1/alpha) < 1/2 <-> A = 2 or (A = 3 and B >= 2) (#746-#748), formalises R_alt = 1, 2 automata (#749-#751), and adds SB #761 h_min = 2 (110)^M glide-epoch Wu floor, exact all-(S, m) Christoffel minimax carry supremum, and Regime-II-free midpoint bi-radix lock."
    },
    {
      id: "red-kirch",
      kind: "reduction",
      col: 3,
      row: 1,
      title: "Odd-Prime Kirchhoff Theory",
      subtitle: "Doob, free energy, cocycle, T0 & Q1 (#623-#741)",
      tag: "#623-#741",
      leanAnchors: ["KirchhoffOperatorNilpotencyCore.lean", "KrasikovKahanePeyriereFreezingCore.lean", "KrasikovDoobGeometricKernelAndThermodynamicFreeEnergyCore.lean", "KrasikovSubexpMinToQ1Bridge.lean", "KrasikovSpineTiltInvarianceAndBulkDecouplingCore.lean", "KrasikovFullPeriodOdometerColdRunEscapeCore.lean", "KrasikovPoleCappedOdometerFejerDiscrepancyCore.lean", "KrasikovBridgedPathEntropyAndGibbsDualCore.lean", "KrasikovReversibleStationaryChainCheegerCore.lean", "KrasikovSubBudgetMprefLqCore.lean", "OddPrimeLqCollisionTrichotomyCore.lean", "KrasikovSharpThetaQPhaseBoundaryCore.lean", "PadicMellinAndSaddleSharpnessCore.lean", "P3Term12SelfSimilarityRemainderDoublingAndDE0647BarriersCore.lean"],
      summary: "Unified p-adic Kirchhoff and Q1 bridge tower (#623-#741): r-step nilpotency and Kahane-Peyriere freezing (#623-#652), power scaling, Doob quotient, and free-energy split (#653-#667), SubexpMin <=> Q1 and spine-tilt decoupling (#668-#677), odometer escape, Fejer discrepancy, bridged-path Gibbs dual, and reversible Cheeger symmetry (#707-#710), carry-shell/single-speed Holder/reverse-depth (#711-#721), sub-doubly-exponential twisted Prop 1.17 and arbitrary-sublinear T0-prefix flattening (#723-#728), p = 5 p5_twin mixing (#729), exact 3 + 2 sqrt(2) proof that p = 5 is the unique odd prime with q_*(p) < 2 (#731), sharp theta_q boundary (#732), p-adic Mellin flat isometry (#733), and Amenable Aff(Z_p) / finite-level chi-squared barriers (#734-#741)."
    },

    /* Row 2: Five Clickable Open Walls */
    {
      id: "wall-1a",
      kind: "wall",
      col: 0,
      row: 2,
      wallTag: "Wall 1A",
      targetTab: "wall1",
      presetAction: { tab: "wall1", L: 10, filterMode: "all", cOffset: 1, exciseAllOnes: false },
      title: "Exact Emptiness vs. Averaging",
      subtitle: "mu(1 - mu) <= winVar (#612 floor)",
      tag: "OPEN",
      equation: "K(L) ~ c_1 log L / log log L  <<  L - O(log L),   mu(1 - mu) <= winVar",
      leanAnchors: ["#612 UnconditionalRealMellinWrapAndCrossAdelicEquidistCore", "#614 UnconditionalZ3ProfiniteOutputAndReflectionBarrierCore"],
      deIds: ["DE-0183", "DE-0219", "DE-0324", "DE-0336"],
      whyStalled: "Statistical equidistribution saturates at codimension K(L) ~ log L / log log L (shrinking slower than any power of L). Closing Collatz needs exact zero count at K(L) = L - O(log L) where expected count mu << 1. By #612, any L^2 translation-variance bound satisfies mu(1 - mu) <= winVar (equality iff winCount <= 1 everywhere), so averaging cannot separate 0 from 1.",
      clueSummary: "Abandon L^2 typical-translate averages. Any winning argument must target the single box t = 0 directly (breaking shift invariance) or prove an exact arithmetic obstruction forcing count = 0 rather than small variance."
    },
    {
      id: "wall-1b",
      kind: "wall",
      col: 1,
      row: 2,
      wallTag: "Wall 1B",
      targetTab: "wall1",
      presetAction: { tab: "wall1", L: 10, filterMode: "no000", cOffset: 1, exciseAllOnes: false },
      title: "Signed Reflection & Mellin Halo",
      subtitle: "50/50 Re/Im; 96.69% CS cap; DE-0267/0563",
      tag: "OPEN",
      equation: "-sum_{r!=0} Im(W_hat(r)) Im(mu_hat(r)) >= mu(1^L) / 2 > 0",
      leanAnchors: ["#595 L4TwinParallelogramAndSingleSliceMellinCore", "#614 / #615 UnconditionalTreeExcisionLaplaceMalliavinAndSubshiftCore", "#733 PadicMellinAndSaddleSharpnessCore"],
      deIds: ["DE-0218", "DE-0219", "DE-0251", "DE-0266", "DE-0267", "DE-0274", "DE-0282", "DE-0289", "DE-0418", "DE-0419", "DE-0424", "DE-0425", "DE-0465", "DE-0514", "DE-0563"],
      whyStalled: "Because Z_L^(+1) lies in 3 + 4Z and Z_L^(-1) lies in 1 + 4Z while 1^L anchors z_L^(-1)(1^L) = 1 inside [1, W), every strictly positive probability weight on C_L obeys exact 50/50 Re/Im Parseval equipartition. Unsigned CS stalls at 96.693% (top 3.63% composite a * 3^v rays) and 000-free words keep permanent DE-0267 boundary spikes. Audits through DE-0563 also retired W1C-B5A (DE-0418..0419), W1C-N1A (DE-0424..0425), W1C-R24B (DE-0465), Graph 4 phase-lock r_* (DE-0514), and Wave 8 excised 1^L shifted +c composite-ray covariance (DE-0563).",
      clueSummary: "Inspect signed imaginary pairing on composite a * 3^v rays without taking absolute values, Parseval norms, or odd-c covariant quotients first. Compare 00-free (decaying spikes) against 000-free (persistent spikes) using genuinely non-covariant Archimedean cancellation outside DE-0418..0563."
    },
    {
      id: "wall-1c",
      kind: "wall",
      col: 2,
      row: 2,
      wallTag: "Wall 1C",
      targetTab: "phase",
      presetAction: { tab: "phase", preset: "3x+1@703", landmark: "collatz-bulk", showSoliton: true },
      title: "Regime-B Chains & Soliton Wave",
      subtitle: "h_min = 2 (~0.241 L); #742-#751/#761 vs DE-0652..0663",
      tag: "OPEN",
      equation: "h_{A,B}(1/alpha) < 1/2 <-> A=2 or (A=3, B>=2) (#748); |E_{S,m}| ~ 2^{0.949956 S}",
      leanAnchors: ["#617-#619", "#742 ClosedCycleEndpointDropAndW88Core", "#748 TwoSidedABFreeChernoffAndSB748Core", "#751 FloorAlphaRotMinTwoCutCramerAndSB751Core", "#761 H2GlideWuFloorAndChristoffelBiRadixCore"],
      deIds: ["DE-0247", "DE-0254", "DE-0301", "DE-0304", "DE-0318", "DE-0326", "DE-0420", "DE-0421", "DE-0427", "DE-0447", "DE-0448", "DE-0652", "DE-0655", "DE-0657", "DE-0662", "DE-0663", "EXT-POST235", "EXT-COLLATZ445"],
      whyStalled: "SB #742-#751 and #761 deliver major unconditional 0-axiom gains (Schlickewei-free all-d 00-free finiteness, full (1^A, 0^B)-free Chernoff sub-half classification, R_alt = 1, 2 automata, and SB #761 (110)^M glide-epoch Wu floor + Christoffel minimax carry supremum + Regime-II-free midpoint bi-radix lock). External 2026 milestones add Barina (2^71), Bonam (m <= 136), Tauber post/236 (Lean m <= 89/132), El Jaouhari collatz_445 (disproves Lagarias 4.2), and cassian_mahler post/235 (Gowers U^inf ceiling 0.81906 D(B), B_crit = 3.8992 < 4). Caution: exclude Lai's Mahler11.pdf (fatal Lemma 3/Thm 4 errors).",
      clueSummary: "Couple all ~0.241 L carries globally past #617's 2/3 wave, post/235's 4-for-4 affine identity, and DE-0652..DE-0663 Side-B obstructions. Build directly on SB #748's sub-half (1^A, 0^B)-free grid and SB #761's Regime-II-free midpoint bi-radix lock."
    },
    {
      id: "wall-2",
      kind: "wall",
      col: 3,
      row: 2,
      wallTag: "Wall 2",
      targetTab: "wall3",
      presetAction: { tab: "wall3", cycleWord: "11010", subFocus: "seam2b" },
      title: "Variable-Arity Integrality (Seam2B)",
      subtitle: "(2^S-3^m)|C(w); PT #337 (0.05004) vs c'=1",
      tag: "OPEN",
      equation: "x_0 = C(w) / (2^S - 3^m) in Z_{>0},  PT #337 c' = 0.05004447 - eps (14,273x Nashida)",
      leanAnchors: ["#543 ParametricCheckpointSeamCollapseCore", "#742 ClosedCycleEndpointDropAndW88Core", "PT #331-#332 OddCTier{1,2}FixedBarrierHeadlineCore", "Remote W108: PT #335-#337 (1-win Cramer ceiling)"],
      deIds: ["DE-0041", "DE-0168", "DE-0327", "DE-0335", "DE-0342", "DE-0422", "DE-0423", "DE-0559", "DE-0670", "DE-0673", "DE-0676", "DE-0677", "EXT-COLLATZ452"],
      whyStalled: "Every binary word w yields a valid rational periodic orbit C(w)/(2^S - 3^m) in Z[1/D]_+. Positive-density bounds exploded in 2026 (Lau 1/2^{2^{2^163}}, Banthia 1/2^{414,806}, Shoukat 1/2^{2^360}, El Jaouhari c_0 X / a), and fixed-barrier power saving jumped from Nashida (3.51e-6) to our Wave 108 PT #335-#337 (0.05004447, 14,273x in Lean 4) and rStation collatz_498 (0.07014 prose, 6-win + Gowers U^3 + Subspace). Yet DE-0670..0677 block naive beyond-Cramer quartic/excision/2-window lifts, collatz_452 kills large ternary excess, and crossing c' = 1.000 (Lundberg theta_* = 1 cliff) remains open.",
      clueSummary: "Compare log vs. linear scale in the Wall 2 Fixed-Barrier Race card to see the true c' = 0.070 -> 1.000 cliff, and test exact BigInt pseudo-cycles in Seam2B for global non-covariant divisibility."
    },
    {
      id: "wall-3",
      kind: "wall",
      col: 4,
      row: 2,
      wallTag: "Wall 3",
      targetTab: "wall3",
      presetAction: { tab: "wall3", p: 3, r: 4, s: 1.0, A: "inf", c: 1, subFocus: "kirchhoff" },
      title: "Stage 1 Kirchhoff & Two-Map Singularity",
      subtitle: "El Jaouhari '26 CLOSED p=3; p=5 & a<1 OPEN",
      tag: "CLOSED (p=3,a=1) | Sequels OPEN",
      equation: "p=3,a=1 Q1: CLOSED (El Jaouhari 23377671/24143728) | Open: p=3 a<1, p=5 twin, Lundberg c'>1",
      leanAnchors: ["#389, #421", "#623-#677", "#682-#741", "External: neljaouh/uniform-syracuse-atoms-lean (doi:10.5281/zenodo.23377671 & 24143728, ELJAOUHARI_KERNEL_AUDIT.json)"],
      deIds: ["DE-0136", "DE-0334", "DE-0344", "DE-0385", "DE-0473", "DE-0508", "DE-0536", "DE-0541", "DE-0542", "DE-0543", "DE-0544", "DE-0552", "DE-0562", "DE-0645", "DE-0647", "DE-0649", "DE-0650", "DE-0651", "DE-0664", "DE-0665", "DE-0669"],
      whyStalled: "(1) Externally Closed (p = 3, alpha = 1, c = 1): Naoufal El Jaouhari (doi:10.5281/zenodo.23377671 & 24143728; ELJAOUHARI_KERNEL_AUDIT.json: VERIFIED_KERNEL_CLEAN) proved min_r H_n -> (2/3) l > 0 (alpha_max = 1) and linear predecessor density c_0 X / a. (2) Circuit-breakers keep Collatz open: OffsetLawsStatement holds for 3x - 1 and 3x + 5, and pairing c_0 / (2 N_0) with PT #337 / collatz_498 hits the Lundberg c' = 1 cliff. (3) Un-scooped open sequels (wall3_q1_closed_ours = false): DE-0664 shows Appendix D blows up as 1.11017^d at alpha != 1; SB #677 & #729 have 0 hits on r/collatz; SB #731 proves q_*(5) = 1.536 < 2 uniquely; Wave 113 p5_twin M = 13 (976.56M units) hits min H_13 = 2.205e-3 with step rebound 0.814 -> 0.864 -> 0.936.",
      clueSummary: "Stop p = 3, c = 1 Q1 sweeps. Focus on un-scooped Flagship 2 (subcritical p = 3, alpha < 1 and p = 5 p5_twin at s_*(5) = 0.650919) or cross the Lundberg c' = 1 cliff with +1-specific Wall 1C arithmetic (collatz_conjecture_closed = false)."
    }
  ];

  var WALL_MAP_EDGES = [
    ["pillar-wu", "red-ballot"],
    ["pillar-ent", "red-ballot"],
    ["pillar-ent", "red-mellin"],
    ["pillar-sturm", "red-phase"],
    ["pillar-tao", "red-kirch"],
    ["red-ballot", "wall-1a"],
    ["red-mellin", "wall-1a"],
    ["red-mellin", "wall-1b"],
    ["red-phase", "wall-1b"],
    ["red-phase", "wall-1c"],
    ["pillar-sturm", "wall-2"],
    ["red-ballot", "wall-2"],
    ["red-kirch", "wall-3"],
    ["red-phase", "wall-3"]
  ];

  /* Exact taxonomy summing to 676 sequential DE IDs (662 logged unique + 14 early gaps DE-0002..0015) */
  var BARRIER_FAMILIES = [
    { name: "Wall 3 Q1 Rounds & Waves (R1-W130)", count: 224, color: "#0EA5E9", group: "DE-0386..0680" },
    { name: "Fourier, Mellin & Spectral", count: 84, color: "#0072B2", group: "DE-0001..0247" },
    { name: "Wall 1-3 Paper & Disjoint Audits", count: 67, color: "#56B4E9", group: "DE-0319..0385" },
    { name: "Wall 1B/1C, 2 & Odd-c Audits", count: 61, color: "#F97316", group: "DE-0418..0663" },
    { name: "Horizon & Meta-Treadmill", count: 45, color: "#64748B", group: "DE-0001..0247" },
    { name: "Post-#615 Rapid Triage (R1-R11)", count: 42, color: "#D55E00", group: "DE-0248..0289" },
    { name: "p-Adic, Carry & CRT", count: 39, color: "#009E73", group: "DE-0001..0247" },
    { name: "Outside Paradigms & Solvers", count: 29, color: "#CC79A7", group: "DE-0290..0318" },
    { name: "Two-Log, abc & S-Units", count: 25, color: "#E69F00", group: "DE-0001..0247" },
    { name: "Lattices, Pade & Mahler", count: 15, color: "#0284C7", group: "DE-0001..0247" },
    { name: "Convex LP/SDP & Moments", count: 14, color: "#B45309", group: "DE-0001..0247" },
    { name: "Pseudorandomness & Entropy", count: 10, color: "#0F766E", group: "DE-0001..0247" },
    { name: "Ballot, Peeling & Transport", count: 9, color: "#9333EA", group: "DE-0001..0247" },
    { name: "Beyond-Cramer & Wall 2/1C Falsifiers", count: 11, color: "#CC79A7", group: "DE-0670..0681" },
    { name: "Sturmian & Word Combinatorics", count: 6, color: "#475569", group: "DE-0001..0247" }
  ];

  /* Landmark searchable entries across DE-0024..DE-0379 + AF-0001..AF-0007 */
  var BARRIER_ENTRIES = [
    { id: "DE-0024", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Unweighted L^2 3-adic renewal operator norm -> 5/3", killSummary: "||T_{m+1}||_2^2 hits 1.6654 (approaching 5/3 > 1); Cramer ceiling (0.9465)^m / sqrt(m+1) too slow.", ruleOut: "Single-wave low-band contraction & unweighted L^2 transfer norms", leanRef: "TwistedSection6StepDecay.lean" },
    { id: "DE-0025", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Blind-spot pruned L^2 cap L^inf renewal", killSummary: "Restricted gain reaches 2.9989 at m = 6 via flat DFT mode g_1(x).", ruleOut: "Zeroing [0, m] blind spots to force contraction", leanRef: "TwistedComplexZModFourier.lean" },
    { id: "DE-0026", wall: "Wall 3", mechanism: "p-Adic / Carry", title: "White-moat l^1 convergence vs mod-3 bias floor", killSummary: "Intrinsic mod-3 parity congruence pins 3^1 ||p||_2^2 = 5/3 = 1.6667 > 1.500.", ruleOut: "Convergence to unweighted uniform units mod 3^t", leanRef: "SyracuseKLRegularity.lean" },
    { id: "DE-0032", wall: "Wall 3", mechanism: "p-Adic / Carry", title: "Post-exhaustion active-conditioned TV circularity", killSummary: "Active dispersion separation from 3x-1/3x+5 relies on finite cycle absence (circular).", ruleOut: "Post-exhaustion active conditioning before cycle exclusion", leanRef: "PreExhaustionNegBinCore.lean" },
    { id: "DE-0036", wall: "Wall 3", mechanism: "Convex LP/SDP", title: "Central-slice Comp(s, 2s) mod 3^s L^inf clumping", killSummary: "Sticky 1 -> 1 prefixes push max/avg from 3.86 to 7.04 (~sqrt(s)).", ruleOut: "Pointwise L^inf preimage uniformity over arbitrary subsets", leanRef: "OrliczGreenTauberianBridge.lean" },
    { id: "DE-0037", wall: "Wall 3", mechanism: "Convex LP/SDP", title: "Two-leg pre-exhaustion outlier-branch clumping", killSummary: "Conditional multiplicity hits 256 (m = 14) and 1024 (m = 16).", ruleOut: "Fixed-sum two-leg L^inf smoothing", leanRef: "PreExhaustionCosetDriftWeight.lean" },
    { id: "DE-0038", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Fixed-slice Comp(s, 2s) second-moment linear drift", killSummary: "C_2 climbs linearly 2.68452 -> 3.40190 (+0.092/step) over s = 6..14.", ruleOut: "Unweighted Paley-Zygmund L^2 slice bounds", leanRef: "Track31WeightedDFTCore.lean" },
    { id: "DE-0040", wall: "Wall 1A", mechanism: "Entropy / Combinatorics", title: "Entropy chasm inside polynomial box [1/d, 0.94996]", killSummary: "Subword pigeonhole stops at 1/d while 2^(0.94996 S) Raney words fill the box.", ruleOut: "Naive subword counting and subset-sum LLL (0.9500 > 0.9408)", leanRef: "LinearDefectPolyBoxExclusion.lean" },
    { id: "DE-0041", wall: "Wall 2", mechanism: "Two-Log / Diophantine", title: "Super-polynomial excursion return gap (Regime II)", killSummary: "Return-glide bounds fail to close [1/d, 0.94996] words with x_max >> S^14.", ruleOut: "Unconditioned excursion-spread bounds alone", leanRef: "ExcursionSpreadReturnPinch.lean" },
    { id: "DE-0042", wall: "Wall 2", mechanism: "Entropy / Combinatorics", title: "Low-entropy excursion regime gap", killSummary: "Positive-entropy defect words with x_max >> poly(S) evade poly-box pigeonhole.", ruleOut: "Direct transfer of poly-box theorems to Regime II", leanRef: "ExcursionSpreadReturnPinch.lean" },
    { id: "DE-0043", wall: "Wall 1A", mechanism: "Entropy / Combinatorics", title: "Tier-3A six-toolkit obstruction matrix", killSummary: "0/18 positive-entropy probes survived 5-Foil testing against 3x-1 and Z_(6) ghosts.", ruleOut: "Unpaired local carry, Fourier, and LLL cycle exclusions", leanRef: "ENTROPY_BOUNDARY_AND_DEAD_ENDS_TIER3A.md" },
    { id: "DE-0136", wall: "Wall 3", mechanism: "p-Adic / Carry", title: "Kakutani corner exponential singularity in h_r", killSummary: "h_r(3^r - 1) >= (44/21)(3/2)^(r-2) diverges unconditionally as r -> inf.", ruleOut: "Uniform L^inf boundedness of 3-adic stationary weights h_r", leanRef: "#389, #623, #628" },
    { id: "DE-0141", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Truncated Doob L^(3/2) Holder loss (delta^(1/3))", killSummary: "Optimising finite-cutoff truncation gives 13.9248 * delta^(1/3), losing to delta^(1/2).", ruleOut: "Naive finite-cutoff Doob L^(3/2) truncation", leanRef: "DE-0337 audit" },
    { id: "DE-0168", wall: "Wall 2", mechanism: "Two-Log / Diophantine", title: "Variable-arity m-term integrality barrier (Seam2B)", killSummary: "Rational pseudo-cycles C(w)/(2^S - 3^m) mimic local congruences while m ~ S -> inf.", ruleOut: "Fixed-dimension abc, Vojta, and p-adic Schanuel bounds", leanRef: "Tier3ASharpenedFrontierAndSyracuseLock.lean" },
    { id: "DE-0183", wall: "Wall 1A", mechanism: "Fourier / Spectral", title: "Shift-invariance and sqrt(N) Parseval floor", killSummary: "Shifted boxes t * 2^B + [0, 2^B) genuinely hold solutions; |hat| hits 2^(0.475 L).", ruleOut: "Shift-symmetric Fourier, Walsh, and L^q bounds", leanRef: "#612, #614, #615" },
    { id: "DE-0218", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "Top-shell r = 3^m Archimedean spike cloning", killSummary: "3^(m_0 + t * 2^(n-2)) == 3^(m_0) (mod 2^n) clones physical peaks down dyadic scales.", ruleOut: "Blind top-shell Cauchy-Schwarz across Mellin conductors", leanRef: "#593 MellinConductorShellAndTopShellBarrierCore.lean" },
    { id: "DE-0219", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "Unsigned Parseval ceiling at 0.47498 L", killSummary: "Unsigned Fourier/Parseval cannot pass alpha = 0.475 L toward 100/201 or 1.", ruleOut: "All unsigned |cos| / |mu_hat| Parseval bounds", leanRef: "#591, #595" },
    { id: "DE-0235", wall: "Wall 1B", mechanism: "Ballot / Transport", title: "1-branch v_3(r)-stratified peeling ratio 1.285", killSummary: "Peeling cuts top-shell ratio 8.66x (11.131 -> 1.285 at B = 14) yet stays > 1.0.", ruleOut: "Peeling alone without phase cancellation", leanRef: "cbr.py lab peeling-mellin" },
    { id: "DE-0236", wall: "Wall 1B", mechanism: "Ballot / Transport", title: "Physical window atom peaks > 1 (1.807 / 2.265)", killSummary: "Cramer (1.807) and strict-ballot (2.265) window atoms survive v_3-renormalisation.", ruleOut: "Unsigned dyadic Erdos-Turan discrepancy", leanRef: "cbr.py lab renorm-discrepancy" },
    { id: "DE-0241", wall: "Wall 1C", mechanism: "p-Adic / Carry", title: "Ternary zero-carry Kummer conservation (Side A)", killSummary: "Exact Side A law separates 3x+1 from foils, yet fails to close 21B bulk.", ruleOut: "Kummer carries alone as a full closure", leanRef: "cbr.py lab burgess-kummer-complexity" },
    { id: "DE-0242", wall: "Wall 1C", mechanism: "p-Adic / Carry", title: "Syracuse quadratic reciprocity (x_t / x_{t+1}) = (-1)^v_t", killSummary: "Exact 100% on 3x+1 vs 10.6%-55.2% on foils; does not prevent linear chains.", ruleOut: "Reciprocity alone without global height coupling", leanRef: "cbr.py lab odd-jacobi-newton" },
    { id: "DE-0244", wall: "Wall 1C", mechanism: "Lattices / Pade", title: "2-adic Pade coalescence vs Foil 3 ghosts", killSummary: "Separates rational ghosts by t = B + 4; cannot eliminate genuine 3x+1 prefixes.", ruleOut: "Local Pade coalescence at L = 2B", leanRef: "cbr.py lab chang-pade-coalescence" },
    { id: "DE-0245", wall: "Wall 1A", mechanism: "Lattices / Pade", title: "21B Poisson match (obs/exp = 0.99943)", killSummary: "At B = 14, L = 2B, 215 real prefixes vs 215.13 Poisson expected.", ruleOut: "Any statistical test at L = B or L = 2B", leanRef: "cbr.py lab haar-lattice-entropy" },
    { id: "DE-0247", wall: "Wall 1C", mechanism: "Two-Log / Diophantine", title: "Wu-horizon Foil 1c extinction & Regime-B core", killSummary: "Kills 3x+5 (<= 484) and 3x+13 (<= 240); exposes h_min = 2 linear chains.", ruleOut: "Short fixed-horizon L = 21B framing when Wu horizon suffices", leanRef: "#594, #596" },
    { id: "DE-0251", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "Top-3.63% composite a * 3^v halo wall", killSummary: "Excising pure 3^v backbone still leaves cs_off = 9.583 at B = 16.", ruleOut: "Pure 3^v-only excision with unsigned CS", leanRef: "#595" },
    { id: "DE-0254", wall: "Wall 1C", mechanism: "Two-Log / Diophantine", title: "Regime-B h_min = 2 linear-arity barrier", killSummary: "Real champions 27..35655 have log2_coll = +6.08..+17.80 at k ~ 0.241 L.", ruleOut: "Fixed-arity adjacent run-pair collapse", leanRef: "#598 SubspaceNonDegeneracyAndSuperlogZeroRunCore.lean" },
    { id: "DE-0257", wall: "Wall 1B", mechanism: "Ballot / Transport", title: "Pascal physical supermartingale re-entry leak", killSummary: "D-step U_B^(D) decays empirically (0.7580^B) but fixed-K Ridout caps leak.", ruleOut: "Single-streak quiet-streak caps and top-D/#595 hybrids", leanRef: "post598_pascal_supermartingale.py" },
    { id: "DE-0266", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "Actual-C_L unsigned Mellin CS divergence", killSummary: "CS ratio diverges 1.64 -> 13.84 by L = 16 directly on actual C_L.", ruleOut: "Unsigned Mellin CS on unweighted strict-ballot tree", leanRef: "#615" },
    { id: "DE-0267", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "Permanent boundary spikes 3^(m_0 - 4)", killSummary: "|ballotNu(3^(m_0 - 4))| ~ 0.010 persists up to L = 801 on pruned depths.", ruleOut: "Boundary-slice excision or naive smoothing", leanRef: "#615, #620" },
    { id: "DE-0274", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "000-free persistent spikes & 50/50 signed Parseval", killSummary: "00-free decays (39/40)^L, yet 000-free stays subcritical with persistent spikes; Gaussian 3-pole CS blows 6.82 -> 61.39.", ruleOut: "Arbitrary-signed-real Parseval & naive 000-free extrapolation", leanRef: "#615, #621" },
    { id: "DE-0275", wall: "Wall 1C", mechanism: "Fourier / Spectral", title: "Post-#615 four-track rapid triage", killSummary: "Real Laplace lacks +1 drift deficit; excised rays full rank (nullity = 0).", ruleOut: "Real-axis Laplace and single-ray rank checks", leanRef: "post615_rapid_triage_tracks.py" },
    { id: "DE-0276", wall: "Wall 1B", mechanism: "p-Adic / Carry", title: "(1+i)-adic C_4 x C_{q_0} ratios (openai/math 179)", killSummary: "Overlaps 3x-1 at q_0 = 15, 21 (0.351 vs 0.356); collapses at q_0 = 3.", ruleOut: "Mod-4 * q_0 character ratios", leanRef: "external_mines_engines.py" },
    { id: "DE-0279", wall: "Wall 1C", mechanism: "Lattices / Pade", title: "R01: Inhomogeneous CVP cone & Babai lattice", killSummary: "Champions (0.48..1.33) span foils (0.58..1.03); cone-sibling flips sign at L = 13..16.", ruleOut: "Small-dimension inhomogeneous CVP cones", leanRef: "round01_inhomog_cvp_cone.py" },
    { id: "DE-0280", wall: "Wall 1C", mechanism: "p-Adic / Carry", title: "R02: Mealy Rauzy carry automata (k = 4..8)", killSummary: "DAGs at k = 7, 8; CRT eject = 0/256; k2_excess tracks pop2(|c|).", ruleOut: "Bounded-height local Mealy carry transducers", leanRef: "round02_carry_automaton_hmin2.py" },
    { id: "DE-0281", wall: "Wall 1B", mechanism: "Lattices / Pade", title: "R03: 2-adic Mahler, Amice-Iwasawa & van der Put", killSummary: "M_top(f_L^aper) -> 2.000 random; gap collapses under c^(-1) Z_L^(c).", ruleOut: "Pole-excised 2-adic Mahler/van der Put bases", leanRef: "round03_mahler_vanderput_2adic.py" },
    { id: "DE-0282", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "R04: Quadratic Gauss, bilinear & z_L y_L phases", killSummary: "Complex-chirped s-Parseval stays 50/50; 10x |B| collapses under c = -1.", ruleOut: "Mod-2^L quadratic/bilinear Gauss sums", leanRef: "round04_nonlinear_gauss_bilinear.py" },
    { id: "DE-0283", wall: "Wall 1C", mechanism: "Lattices / Pade", title: "R05: Ostrowski convergent-block carry lock", killSummary: "uniform_q1 scales as par/c = +0.260; +1.00 * L offset is 2^L y_L == 0 triviality.", ruleOut: "Uncentred Ostrowski carry sums", leanRef: "round05_ostrowski_carry_lock.py" },
    { id: "DE-0284", wall: "Wall 1C", mechanism: "Convex LP/SDP", title: "R06: Multi-split MITM Grobner, SNF & Veronese", killSummary: "Linear SNF universally diag(1, 2^L, ...); resultant volume ~3.00 L; Veronese drop is w_0 = w_1 = 1.", ruleOut: "Unconstrained multi-split SNF / elimination ideals", leanRef: "round06_mitm_groebner_snf.py" },
    { id: "DE-0285", wall: "Wall 1B", mechanism: "Ballot / Transport", title: "R07: 4-state run-length tilts & adaptive U_3", killSummary: "p_typ(no000) = 0.61842 < log_3 2; pile-up relocates to h = H_0 + 2; I_W tautology.", ruleOut: "Pure r >= 3 penalties on 0000-free words", leanRef: "round07_runlength_transfer_supermartingale.py" },
    { id: "DE-0286", wall: "Wall 1C", mechanism: "p-Adic / Carry", title: "R08: Multi-prime LTE v_p & Legendre (p = 5..19)", killSummary: "Foil 3 (c = 9) clones raw Legendre 1.0; C_L^aper matches exact Haar-Z_p.", ruleOut: "Single-prime LTE/Legendre run-pair statistics", leanRef: "round08_padic_lte_runpairs.py" },
    { id: "DE-0287", wall: "Wall 1C", mechanism: "Convex LP/SDP", title: "R09: Pillar 4 local-time signed-flow LPs", killSummary: "Hybrid tubes stay PhantomFeasible (~0.71) as cap_r climbs 0.28 -> 6.04.", ruleOut: "Time-free compressed local-time flow LPs", leanRef: "round09_localtime_signed_flow_lp.py" },
    { id: "DE-0288", wall: "Wall 1C", mechanism: "Entropy / Combinatorics", title: "R10: Bi-radix GF(2)/GF(3) Hankel & carry MI", killSummary: "sheet2 = sheet3 = 1.0000; g3blk = 0 on 7/9 champions; neg_ap > pos_ap.", ruleOut: "2D bit-sliced Hankel ranks & cross-radix MI", leanRef: "round10_biradix_cobham_hankel.py" },
    { id: "DE-0289", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "R11: Complex steepest-descent Tree Laplace", killSummary: "Saves < 0.001 vs vertical line; pruned steps anti-contract (q_c = 1.017..1.067).", ruleOut: "Complex contour deformation of Tree Laplace", leanRef: "round11_complex_laplace_saddle.py" },
    { id: "DE-0290", wall: "Wall 1C", mechanism: "Two-Log / Diophantine", title: "Set-level sum-product & Bombieri-Pila on A", killSummary: "Degree-1 incidence holds on 5x+1 & 3x-1; sparse tube saturates |A+A| ~ |A|^2.", ruleOut: "Generic sum-product bounds on Pillar 4 set A", leanRef: "Paper-first kill" },
    { id: "DE-0291", wall: "Wall 2", mechanism: "Two-Log / Diophantine", title: "Frey-Hellegouarch elliptic curves & Szpiro", killSummary: "Quadratic twist gives E_t^(9) ~= E_t^(+1) over Q; 4-power slack persists.", ruleOut: "Variable-arity Frey/Szpiro chains", leanRef: "Paper-first kill" },
    { id: "DE-0294", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "Unwrapped Z[q]/(q^(2^L) - 1) Adams rings", killSummary: "Exact covariance F_L^(c)(q) = F_L^(+1)(q^c) and reciprocal symmetry.", ruleOut: "Unwrapped cyclic-group polynomial rings", leanRef: "Paper-first kill" },
    { id: "DE-0297", wall: "Wall 1A", mechanism: "Entropy / Combinatorics", title: "Sticky discretised dual Furstenberg estimates", killSummary: "Symmetric in +1/-1; dimension drop s < 1 leaves 2^(sL) >> (L+1)^10.", ruleOut: "Dimension-only Furstenberg bounds behind #612", leanRef: "Paper-first kill" },
    { id: "DE-0301", wall: "Wall 1C", mechanism: "Convex LP/SDP", title: "ANF/ROBDD, full-adder SA-1 & deg-2 F_2 PC", killSummary: "Truncated -1 soliton-notch phantom heals in O(2^-B); deg-2 F_2 PC stalls at B = 4.", ruleOut: "Low-degree Boolean proof systems on full adders", leanRef: "#617" },
    { id: "DE-0304", wall: "Wall 1C", mechanism: "Convex LP/SDP", title: "Rank-<=2 CG/Balas & SA-2/N_+ bit-polytope lifts", killSummary: "SA-2 shifts -1 deficit to O(2^-(B-k)); duals amplify to 2.89e24 at L = 59.", ruleOut: "Fixed-multiplier cutting planes & Lasserre lifts", leanRef: "#617, #619" },
    { id: "DE-0305", wall: "Wall 1C", mechanism: "Convex LP/SDP", title: "1-UIP CDCL resolution DAG width & Group-MUS", killSummary: "Tree-like ratio <= 1.0012; proof width ~1.1..1.4 L; 99.2%-100% of 3L groups critical.", ruleOut: "CDCL/RoundingSat/MUS anatomy separation", leanRef: "sat-proof-anatomy" },
    { id: "DE-0307", wall: "Wall 1C", mechanism: "p-Adic / Carry", title: "Signed-digit NAF_2 & balanced-ternary BT_3 LPs", killSummary: "c mod 9 t_1 artefact; hold-out margin -0.129; LPs Farkas-infeasible.", ruleOut: "Linear signed-digit transfer potentials", leanRef: "signed-digit-bt" },
    { id: "DE-0308", wall: "Wall 1C", mechanism: "Lattices / Pade", title: "Schneider 2-adic / Ruban / Browkin 3-adic CFs", killSummary: "z_L mod 16 in {7,11,15} attractor mirage collapses vs rnd_mod16 & c = 257.", ruleOut: "p-adic continued-fraction valuation spectra", leanRef: "padic-cf" },
    { id: "DE-0309", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "MacWilliams/Krawtchouk, Delsarte LP & RM(2)", killSummary: "Raw ~q syndrome mirage (0.714); Delsarte bounds 10x-293x slack at L = 72.", ruleOut: "Unwrapped binary coding-theory LP bounds", leanRef: "coding-delsarte" },
    { id: "DE-0312", wall: "Wall 1C", mechanism: "Convex LP/SDP", title: "Oriented-matroid chirotopes & Bland-Minty", killSummary: "D+ = False on 34/35 L >= 5 rows; min_sign_backdoor == n_free - 1 through B = 8.", ruleOut: "LP oriented-matroid sign elimination", leanRef: "#619 OrientedMatroidBlandMintyBarrierCore.lean" },
    { id: "DE-0314", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "Mod-2^L Kloosterman, Salie & hyperbolic sums", killSummary: "Exact 50/50 Re/Im Parseval on a/b/a=b slices; overlaps Null_Haar_Syr.", ruleOut: "Additive/hyperbolic Kloosterman twists", leanRef: "kloosterman-hyperbolic" },
    { id: "DE-0316", wall: "Wall 1C", mechanism: "p-Adic / Carry", title: "Bruhat-Tits PGL_2(Q_2) x PGL_2(Q_3) & Ihara zeta", killSummary: "phi_c(x) = cx mod Q digraph isomorphism; mod-2^a is universal dB(2, a).", ruleOut: "Finite quotient Hashimoto/Ihara spectra", leanRef: "#618 BruhatTitsPgl2AndHashimotoBarrierCore.lean" },
    { id: "DE-0317", wall: "Wall 1C", mechanism: "p-Adic / Carry", title: "Witt vectors, Dwork exponentials & formal groups", killSummary: "W_k(F_2) odd-c automorphism; Iwasawa L_p hits Haar 3.0 / 1.5 / 1.25.", ruleOut: "Witt/Dwork/formal-group curvature invariants", leanRef: "witt-dwork-formal-group" },
    { id: "DE-0318", wall: "Wall 1C", mechanism: "Convex LP/SDP", title: "Octagon DBM, Karr Howell & hybrid Cut-SAT", killSummary: "Karr collapses at r(a) = v_2(a-1)+1; McCormick fixes leak (4.66e-10) but keeps w_sum = 55.0.", ruleOut: "Static-analysis abstract domains on bit polytopes", leanRef: "abstract-interp-hybrid" },
    { id: "DE-0319", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "Asymmetric sparse Beurling-Selberg majorants", killSummary: "Non-negativity forces |S| >= 2^(0.949956 L); DE-0267 spikes persist.", ruleOut: "Non-negative Fourier majorants on Z/2^L Z", leanRef: "Paper-first kill (0/6)" },
    { id: "DE-0323", wall: "Wall 1B", mechanism: "Entropy / Combinatorics", title: "00-free two-map IFS carry-cascade sketch", killSummary: "00-free contains 3x-1@1, 3x-1@5, and #617's -1 soliton wave.", ruleOut: "Unsigned two-map IFS on 00-free", leanRef: "Paper-first kill (1/6)" },
    { id: "DE-0324", wall: "Wall 1A", mechanism: "Fourier / Spectral", title: "Local compression of #610 freeExceptionalSet", killSummary: "(L/K)^(2CK) >> 2^(3K) collapses codimension back to O(log L / log log L).", ruleOut: "Local small-|r| squeezing of #610", leanRef: "Paper-first kill (1/6)" },
    { id: "DE-0325", wall: "Wall 1C", mechanism: "Convex LP/SDP", title: "Extended Frege passive carry/bit-cliff variables", killSummary: "0/23 UNSAT coarse bit-cliff buckets on 3x+1; universal dB(2, B) totals.", ruleOut: "Passive Tseitin extension variables", leanRef: "Paper-first kill (2/6)" },
    { id: "DE-0326", wall: "Wall 1C", mechanism: "Convex LP/SDP", title: "W02: Sliding-window integer convex hulls (K >= B)", killSummary: "B = 8, 10 hit 100% escape at t = 3 via bit-swap recombination; O(W_t * 4^K) cost.", ruleOut: "Finite-cliff K_crit(B) <= B simplex extrapolation", leanRef: "sliding-window-int-hull" },
    { id: "DE-0332", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Q_{B-1} Hamming cuts & Cordoba-Kakeya L^2 packing", killSummary: "At B = 16, 3x+1 (cut/rnd = 0.9500) overlaps 3x-1 (0.9517) and cb/rnd = 1.0021.", ruleOut: "Stage 3 inter-basin Hamming/Kakeya L^2 packing", leanRef: "disjoint-set-audit" },
    { id: "DE-0333", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Stage 1 #423 negative moments & Wiener L^1 DFT", killSummary: "Strict Jensen submartingale (1.3975 at k = 11->12); Wiener L^1 grows 1.68x/level.", ruleOut: "1-step negative-moment contraction & Wiener L^1 bounds", leanRef: "disjoint-stage1-vbar-probe" },
    { id: "DE-0334", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Nonlinear min-over-lifts Perron T_min^(m) (m = 2..9)", killSummary: "rho_min rises 0.57589 -> 0.88719; m * (1 - rho_min) plateaus near 1.00 (min_y = 79 mod 243).", ruleOut: "Finite-m Perron bumps without universal all-m proof", leanRef: "disjoint-min-envelope-probe" },
    { id: "DE-0335", wall: "Wall 2", mechanism: "Two-Log / Diophantine", title: "Disjoint deviation-cone packing on 3R - 1 shadow", killSummary: "Dominated by #539 sum u(t)^(-sigma) < inf; fast divergence evades via O(1/u(N)).", ruleOut: "Wall 2 deviation-cone packing", leanRef: "CAND-0335" },
    { id: "DE-0336", wall: "Wall 1A", mechanism: "Fourier / Spectral", title: "Two-Pincer fixed-|c|=1 Tao o(1/M) upgrade", killSummary: "Needs (log M)^(-c log log log M) -> o(M^(-2-eps)) and hits c*N_{>0} trap floor.", ruleOut: "Direct Tao Remark 1.16 density upgrade to Wall 1", leanRef: "CAND-0336" },
    { id: "DE-0337", wall: "Wall 3", mechanism: "p-Adic / Carry", title: "Dual-weighted finite-cutoff truncation (3^r > 2^B)", killSummary: "Kakutani corner spike h_r(3^r - 1) hits 56.1180 (38.03x top mean); DE-0141 Doob delta^(1/3) loss.", ruleOut: "Finite-cutoff dual-weighted Kirchhoff truncation", leanRef: "#626, #628" },
    { id: "DE-0338", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Universal all-m h_m^theta / max(h_m, eps) vectors", killSummary: "Side-A power/floor test vectors and single-residue greedy policies fail on T_min^(m).", ruleOut: "Power/floor test functions on T_min^(m)", leanRef: "disjoint-min-envelope-probe" },
    { id: "DE-0339", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Macro-chain collapsed T_{min,macro}^(m) starvation", killSummary: "0.488809..0.768882 strictly below T_min^(m) (gap ratios 1.1835..1.2607x).", ruleOut: "Ascending-chain collapse to amplify T_min^(m)", leanRef: "#629 MacroChainResolventKirchhoffCore.lean" },
    { id: "DE-0340", wall: "Wall 3", mechanism: "Entropy / Combinatorics", title: "0^A-free multi-threshold starvation & 00-free dispersion", killSummary: "Switching dispersion overlaps across 3x+1, excised 3x-1, and 3x+5 (spread 0.0029 at B = 16).", ruleOut: "0^A-free starvation amplification for A = 1, 2, 3", leanRef: "#630 SyracuseStepAlgebraCore.lean" },
    { id: "DE-0341", wall: "Wall 1C", mechanism: "Two-Log / Diophantine", title: "2-pair / k-pair 00-free block-Horner rigidity (C1)", killSummary: "#622 r_j = 1 steady-state adversary embeds verbatim; 3x-1@5 and 3x+5@23 satisfy identical equation.", ruleOut: "Linear-k 00-free block-Horner on L_j, M_j in {1, 2}", leanRef: "Paper-first kill (2/6)" },
    { id: "DE-0342", wall: "Wall 2", mechanism: "Two-Log / Diophantine", title: "Coupled R x Z_2 obstruction on 3R - 1 shadow (C2)", killSummary: "5x+1 obeys identical dual convergence with full-measure divergence; reduces to Mahler Z-number (DE-0328).", ruleOut: "Dual R x Z_2 Phi_N series + #539 entropy alone", leanRef: "Paper-first kill (1/6)" },
    { id: "DE-0343", wall: "Wall 1C", mechanism: "Convex LP/SDP", title: "Single-bit binary 00-free elimination 2^(1+b_t) x_{t+1}", killSummary: "#617 2/3 wave, 3x-1@5, and 3x+5@23 satisfy recurrence; degree-2^L resultant hits DE-0305 tree width.", ruleOut: "Linear relaxations / degree-2^L resultants of 00-free", leanRef: "Paper-first kill (2/6)" },
    { id: "DE-0344", wall: "Wall 3", mechanism: "Convex LP/SDP", title: "Asymptotic lift-conserving Krasikov-Lagarias LP (k = 2..8)", killSummary: "Matches T_min^(k-1) to 6 decimals (0.611262 -> 0.803196); 5x+1 capped at 0.380909 < s_*(5); dual ratio 2.48 -> 21.45.", ruleOut: "Finite-k bumps of 2-vector (lambda, mu) KL LP", leanRef: "disjoint-krasikov-lp-limit" },
    { id: "DE-0345", wall: "Wall 3", mechanism: "Convex LP/SDP", title: "Joint (mod 2^b, mod p^k) KL LP invariance (CAND-0345)", killSummary: "Uniform proportional splitting lifts every b = 1 barrier verbatim to all b >= 1; alpha_KL(b, k) = alpha_KL(1, k).", ruleOut: "Adding mod 2^b congruence splits to KL difference LP", leanRef: "#634 KrasikovMod2bCollapseBase" },
    { id: "DE-0347", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Wiener L^1 DFT minorisation on spike-excised h_tilde_M", killSummary: "Mod-3^(M+1) Wiener L^1 grows geometrically (5.10 -> 16.33) even after 1^4-free excision.", ruleOut: "Naive Wiener L^1 Fourier inversion on h_tilde_M", leanRef: "disjoint-telescoping-min-h" },
    { id: "DE-0349", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Q_B / spike-truncated Q_tilde_B L^2 mixing blow-up", killSummary: "L^2 density norm squared triples every step (3.95 -> 95.92); 74.9% mass trapped in {h_B < 0.1}.", ruleOut: "L^2 / Renyi-2 mixing bounds on Q_B(r_worst, .)", leanRef: "disjoint-fekete-jensen-escape" },
    { id: "DE-0352", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Spike-capped min(h_B, C) stall below 1/lambda_3(0.84)", killSummary: "Max capped escape hits 0.861943 < 0.941877 (B = 5, C = 2.0); r_min(M) branches off 55/13 at M = 8.", ruleOut: "Small-depth B <= 5 min(h_B, C) capping alone", leanRef: "#641, disjoint-starvation-dynamics" },
    { id: "DE-0357", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Greedy h_B policy & diffuse fractal adversary measure nu_B", killSummary: "Optimal adversary diffuses (H = 0.6283, D_2 = 0.5413 at B = 8, top atom r = 745); greedy tracks Bellman.", ruleOut: "Local greedy policies or single-atom 3-adic bounds", leanRef: "#645, disjoint-profinite-thread-microscope" },
    { id: "DE-0358", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "Single-character Dirichlet gap on two-map T_0(x) = x/2", killSummary: "T_0 gap is covariant in odd c and identical for p = 3, 5, 11, 13; +c/2 mixes all characters.", ruleOut: "Single-character multiplicative gaps on T_0 alone", leanRef: "Paper-first kill (1/6)" },
    { id: "DE-0359", wall: "Wall 1C", mechanism: "Two-Log / Diophantine", title: "0-axiom two-log removal of Schlickewei on d = 2 00-free", killSummary: "Four independent {2, 3}-unit terms exceed two-log peeling; d = 1 (#632) is the exact boundary.", ruleOut: "Two-log bounds alone for d >= 2 00-free cycles", leanRef: "Paper-first kill (2/6)" },
    { id: "DE-0360", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "LP-free L_{1,alpha}^n 1 shadow lock & low-level char mode", killSummary: "Never crosses 1 for n <= 12 (locked at r_min = 79, ones_frac = 0.15); Dirichlet modes 0.2939 (p=3), 0.3679 (p=5).", ruleOut: "Small-n uniform positivity & single-character bounds", leanRef: "#647, disjoint-two-map-collatz-ifs" },
    { id: "DE-0361", wall: "Wall 1C", mechanism: "Lattices / Pade", title: "Strict-ballot 00-free midpoint Bi-Radix Tent collision", killSummary: "Odd-c covariant across 3x+5/17/73; exact midpoint count is Pattern #8 tautology; energies hit DE-0330.", ruleOut: "Midpoint collision + positive-carry floor alone on C_L^no00", leanRef: "Paper-first kill (2/6)" },
    { id: "DE-0362", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Heuristic sigma_B residual inflation & level-2 cap collapse", killSummary: "oddChild cap is a single level-2 scalar; mirror-descent sigma_B violates residuals (0.0295..0.4620, mu_cert > 64k); h_cond/log 3 = 0.9133 at B = 6.", ruleOut: "Uncertified heuristic sigma_B entropy inference & log 4/log p", leanRef: "#648, disjoint-cyclic-kl-hochman" },
    { id: "DE-0363", wall: "Wall 2", mechanism: "Two-Log / Diophantine", title: "Direct Seam2B/Tier3C coupling via #244 + #543 + #647", killSummary: "Blocked 2/6 at paper-gate (passed G3, G5; failed G1, G2, G4, G6); still odd-c covariant and fails on 3x-1 and #617.", ruleOut: "Direct Seam2B/Tier3C coupling from #244/#543/#647 alone", leanRef: "Paper-first kill (2/6)" },
    { id: "DE-0364", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Naive single-step L^2(Haar) energy balance E_{k+1} <= p mu^2 E_k", killSummary: "Violated across p = 3, 5, 11 under exact Bellman-optimal primal nu_B (eq_err <= 2.78e-16 for p = 3, 5); p = 3 converges to 1.0 while p = 5 explodes.", ruleOut: "Single-step L^2(Haar) energy contraction on exact eigenmeasure", leanRef: "#649, disjoint-two-map-eigenmeasure" },
    { id: "DE-0365", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "Isolated 000-free signed boundary-spike cancellation on [1, W) (C1)", killSummary: "Blocked 2/6 at paper-gate: 3x-1@5 and 3x+5@23 lie in 000-free, odd-c covariance persists, and DE-0274 composite rays stay intact.", ruleOut: "Single-spike r = 3^(m_0-4) cancellation on 000-free alone", leanRef: "Paper-first kill (2/6)" },
    { id: "DE-0366", wall: "Wall 1C", mechanism: "Ballot / Transport", title: "Multi-block h_min = 2 carry rigidity on constant-x_0 ballot rays (C2)", killSummary: "Blocked 2/6 at paper-gate: holds verbatim for odd c >= 1 and 5x+1, and admits #617 2/3-stationary soliton phantom globally.", ruleOut: "Local h_min = 2 rigidity on infinite strict-ballot rays alone", leanRef: "Paper-first kill (2/6)" },
    { id: "DE-0367", wall: "Wall 3", mechanism: "Ballot / Transport", title: "4-step T_0^{-j}(S_1) full-covering L^2 ratio at p = 3, alpha = 1 (D1)", killSummary: "Covers 100% of (Z/9Z)^x yet non-contracting on B = 2..7 (ratio climbs 0.8319 -> 2.3847 at B = 7, tv_k -> 0.6605).", ruleOut: "Fixed-depth 4-step T_0^{-j}(S_1) L^2 covering contraction", leanRef: "#650, disjoint-kahane-peyriere-rigidity" },
    { id: "DE-0368", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "Transfer #651 convolution & conductor-shift nilpotency to [1, W) (C1)", killSummary: "Blocked 2/6 at paper-gate: odd-c covariant across c = +1, -1, +5 and norm-level on stationary p-adic eigenmeasures.", ruleOut: "Direct transfer of #651 convolution/nilpotency to Wall 1 [1, W)", leanRef: "Paper-first kill (2/6)" },
    { id: "DE-0369", wall: "Wall 1C", mechanism: "Ballot / Transport", title: "Kill #617 2/3-soliton via #247 harmonic potential & v_2 run floor (C2)", killSummary: "Blocked 2/6 at paper-gate: (u_t, R_t, c) scaling covariant; #617 already satisfies > 41.5% ascent density.", ruleOut: "#247 harmonic potential / v_2 run lock alone against #617 soliton", leanRef: "Paper-first kill (2/6)" },
    { id: "DE-0370", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Weighted primitive-shell Sobolev energy theta^k E_prim(k) (D2a)", killSummary: "Non-contracting across all 4 regimes (p = 3, 5) and theta in {1/2, 1/3, 1/4, 1/6, 1/9}; E_prim grows ~3x/level.", ruleOut: "Fixed Sobolev weighting theta >= 1/9 on primitive shells", leanRef: "#651, disjoint-convolution-conductor-rigidity" },
    { id: "DE-0371", wall: "Wall 3", mechanism: "Pseudorandomness & Entropy", title: "S_1^c support-complement entropy gap sign flip (+ -> -) (D2b)", killSummary: "Delta H(S_1^c) flips from positive to strictly negative with increasing k in all 4 regimes (incl. p = 3, alpha = 1).", ruleOut: "Small-k positivity of Delta H(S_1^c) as Haar separator", leanRef: "#651, disjoint-convolution-conductor-rigidity" },
    { id: "DE-0372", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "Transfer #652 word conservation, cycle decay & energy div. to [1, W) (C1)", killSummary: "Blocked 2/6 at paper-gate: odd-c covariant across c = +1, -1, +5 and norm-level on stationary p-adic eigenmeasures.", ruleOut: "Direct transfer of #652 conservation/decay/divergence to Wall 1 [1, W)", leanRef: "Paper-first kill (2/6)" },
    { id: "DE-0373", wall: "Wall 1C", mechanism: "Ballot / Transport", title: "Kill #617 2/3-soliton via #248 harmonic moments & mod-4/8 densities (C2)", killSummary: "Blocked 2/6 at paper-gate: (u_t, R_t, P_t, c) scaling covariant; #617 already clears > 41.5% / > 70.7% / > 70.9% floors.", ruleOut: "#248 harmonic moments/excursion locks/congruence densities alone vs #617", leanRef: "Paper-first kill (2/6)" },
    { id: "DE-0374", wall: "Wall 3", mechanism: "Pseudorandomness & Entropy", title: "Fixed-k Renyi dimensions D_2 / D_inf non-monotone in B (D3a)", killSummary: "At p = 3, alpha = 1.0, both k = 3 and k = 4 dip from B = 5 to B = 6 (0.91880 -> 0.89284) before rising at B = 7, 8.", ruleOut: "Strict monotonicity in B of fixed-k D_2 / D_inf for Bellman eigenmeasures", leanRef: "#652, disjoint-word-cycle-energy-divergence" },
    { id: "DE-0375", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Uniform word-shell Haar cap p^m sigma(S_w) <= 1 fails for n >= 2 (D3b)", killSummary: "At p = 3, alpha = 1.0, B = 8, max p^m sigma(S_w) hits [1.0, 1.004775, 1.052886, 1.094529] for n = 1..4.", ruleOut: "Uniform Haar cap sigma(S_w) <= p^(-|w|_1) for word length n >= 2", leanRef: "#652, disjoint-word-cycle-energy-divergence" },
    { id: "DE-0376", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Pointwise alpha-antitonicity of normalizedSyracuseDensity fails", killSummary: "At p = 3 (0.9 vs 1.0), 14%-33% of residues have h_0.9(r) < h_1.0(r) (min diff -23.16 at M = 9); p = 5: 4.6%-25%.", ruleOut: "Pointwise alpha-antitonicity proof on normalizedSyracuseDensity", leanRef: "#653, disjoint-linear-kirchhoff-floor" },
    { id: "DE-0377", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Bellman eigenvector spread kappa_B collapses exponentially (B2)", killSummary: "At p = 3, B = 4..10, kappa_B decays 0.0303 -> 0.00168 (rate 0.621468, R^2 = 0.997759); p = 5 rate 0.160777.", ruleOut: "Polynomial dynamic-range eigenvector ansatze for klBellmanRadius", leanRef: "disjoint-bellman-radius-ladder" },
    { id: "DE-0378", wall: "Wall 3", mechanism: "Pseudorandomness & Entropy", title: "Top-w base-p Bellman policy locality collapses toward 1/p (B2)", killSummary: "Top-3 digit majority accuracy drops 0.796 -> 0.352 (p = 3, B = 4..10) and 1.0 -> 0.254 (p = 5, B = 2..6).", ruleOut: "Fixed top-w (w <= 3) base-p prefix policy approximations", leanRef: "disjoint-bellman-radius-ladder" },
    { id: "DE-0379", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Naive 1-step telescoping ratio saturates near 0.54 (B5)", killSummary: "At p = 3, M = 1..13, min_r h_M/h_{M-1} flattens at 0.539815 (+0.000140 step); p = 5 flattens at 0.056360.", ruleOut: "1-step h_M/h_{M-1} telescoping ratio alone to reach 1", leanRef: "disjoint-bellman-radius-ladder" },
    { id: "DE-0380", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Uniform pointwise two-shift dominance in klCycleSum_rpow_le (N2)", killSummary: "At p = 3, B = 4..10 (0.90, 1.00), eta_min_opt drops 0.0179 -> 0.000617 and pt_min_lift_max hits 0.998501 (p = 5: 0.999858).", ruleOut: "Pointwise two-shift dominance on v_B^t for strict #653 scaling", leanRef: "#654, disjoint-bellman-radius-ladder" },
    { id: "DE-0381", wall: "Wall 3", mechanism: "Convex LP/SDP", title: "Additive digit-pair + pos/B test-vector potentials fail (N3)", killSummary: "F1/F2 cert_min drops 0.3229 -> 0.0875 / 0.1196 at p = 3, B = 4..10 (vs 0.625 -> 0.850 target); argmax_u tracks -1/(p - 2).", ruleOut: "Additive adjacent digit-pair potentials for klBellmanRadius 3 1 B 1", leanRef: "disjoint-bellman-radius-ladder" },
    { id: "DE-0382", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Naive N5 unique ergodicity + #649 [3/4, 3/2] sandwich", killSummary: "M_0/M_1 preserve M_ac + M_sing independently; Foil-2 left root s_*(5) = 0.650919 shows flat B(1 - mu_B) ~ 1.76..1.87.", ruleOut: "Unique ergodicity of M_0 + L^q(Haar) bounds alone for Q1", leanRef: "CAND-0382" },
    { id: "DE-0383", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Eigenmeasure defect Phi_B_opt > 0 is universal across odd primes", killSummary: "Stays positive at p = 3 (0.0644 -> 0.0543) and Foil-2 p = 5 right (0.0458) & left root s_*(5) (0.0407..0.0558).", ruleOut: "Phi_B_opt > 0 alone to separate p = 3 from p = 5 left root s_*(5)", leanRef: "#655, disjoint-strict-subadditivity-defect" },
    { id: "DE-0384", wall: "Wall 3", mechanism: "Convex LP/SDP", title: "Factor-free Holder interpolation & log-convexity of klBellmanRadius", killSummary: "Corner grows like (p(1 - 2^-s))^M (ratio 1.9704 at p = 3, s = 1.5); concave kink +2.19e-5 at B = 5, s = 1.525.", ruleOut: "Factor-free Holder via klLiftIter_le_p_mul_lam_pow or log-convexity", leanRef: "#656" },
    { id: "DE-0385", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Finite-B optimal eigenmeasures concentrate singularly (TV -> 1)", killSummary: "Even below alpha = 1, TV(nu_B) climbs 0.7233 -> 0.8462 (a = 0.90) and 0.7435 -> 0.8701 (a = 1.00) at p = 3, B = 4..10.", ruleOut: "Uniform TV(sigma_B, Haar) <= 1 - delta hypothesis for #656", leanRef: "#657" },
    { id: "DE-0386", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Fixed-marginal Sinkhorn chains on Q_{sigma_B^*} collapse to zero", killSummary: "Imposing Haar or pi marginals collapses the balanced chain exponentially toward zero; retires W3-Q1-Sinkhorn-BottomLifting.", ruleOut: "Fixed-marginal Sinkhorn test chains on Q_{sigma_B^*}", leanRef: "W3-Q1-Sinkhorn (RETIRED)" },
    { id: "DE-0387", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Bottom-digit quotient lifting loses mass to top digits", killSummary: "95% of Var_pi(q_8) sits in top digits (48.7% in digit 8 alone); lifting q_{B_0}(u mod 3^{B_0}) stalls near 0.36-0.38.", ruleOut: "Bottom-digit quotient lifting ansatze for Q1", leanRef: "W3-Q1-Sinkhorn (RETIRED)" },
    { id: "DE-0389", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Standalone sub-exponential q_spread is circular for Q1 (#660 Thm 6)", killSummary: "Bounding q_spread alone presupposes the very Bellman eigenvalue growth required to close rho_B -> 1 (Pattern #8).", ruleOut: "Standalone q_spread = e^{o(B)} routes without independent proof", leanRef: "#660 Thm 6 (RETIRED)" },
    { id: "DE-0400", wall: "Wall 3", mechanism: "p-Adic / Carry", title: "Exact Cramer-Kakutani obstruction on bulk-truncated density h_A^(eta)", killSummary: "Bulk-truncating h_A preserves Kakutani corner growth g(eta) inside the truncated domain; retires Track M2.", ruleOut: "Bulk-truncated L^inf Dirichlet spectral bounds", leanRef: "W3-Q1-TrackM2 (RETIRED)" },
    { id: "DE-0411", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Three (WD_eps) transfer routes (M-1, M-2, M-3) hit quantitative barriers", killSummary: "Coupled 1-step kernel, F_t Tao Fourier blow-up, and pointwise min_max decay fail to establish (WD_eps).", ruleOut: "Internal (WD_eps) transfer routes M-1..M-3", leanRef: "#668, MolchanLiu (RETIRED)" },
    { id: "DE-0412", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Three q_0 -> inf elevation routes (E-1, E-2, E-3) fail K-K1b", killSummary: "Unscaled 2-branch ratio > 1, phase-blind Maurer excess (p5_twin G_8 = 33), and 2..3x deep-cylinder spikes block elevation.", ruleOut: "Direct q_0 -> inf elevation transfers E-1..E-3", leanRef: "#669, OdometerCv0 (RETIRED)" },
    { id: "DE-0413", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Outside-machinery trio (curved shear, Renyi-2 IFS, windowed energy)", killSummary: "C1-S1 curved-shear rho_k, C2-H1 backward-IFS Renyi-2 entropy, and C3-P1 windowed-energy path proliferation all fail K-L1a/b.", ruleOut: "Curved-shear, backward-IFS Renyi-2, and windowed-energy paths", leanRef: "#669 (RETIRED)" },
    { id: "DE-0414", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Multi-step pullback AM-GM, Holder, Gram & K-packet elevation (W3-A2)", killSummary: "Even with sharp prefactor eta^q (1 - eta)^delta, multi-step pullback additive elevation fails K-B2b across regimes.", ruleOut: "Asymmetric (q, delta) pullback elevation ansatze", leanRef: "#670, Pullback (RETIRED)" },
    { id: "DE-0417", wall: "Wall 3", mechanism: "Entropy / Combinatorics", title: "Strictness-defect shell log-shift cap & #669+#664 Doob-KL coupling", killSummary: "Shell log-shift grows linearly, TV -> 1 (DE-0385), KL(w_B || Haar) > 2x #664 cap, and E[log(1 + R_B^-1)] stays flat.", ruleOut: "S2-B cap, S2-C1 v_2^t tilt, and S2-C2 Doob-KL coupling", leanRef: "#671, ShellDefect (RETIRED)" },
    { id: "DE-0418", wall: "Wall 1B", mechanism: "Lattices / Pade", title: "Bivariate (2-adic, 3-adic) cyclotomic & resultant on 000-free spikes", killSummary: "Exact odd-c covariance and Galois conjugation B^(-1)(X, Y) === B^(+1)(X^-1, Y^-1) block c = +1 isolation (2/6).", ruleOut: "Bivariate cyclotomic/resultant elimination on DE-0267 spikes", leanRef: "W1C-B5A (RETIRED)" },
    { id: "DE-0419", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "27x27 000-free mod 9 coupled transfer matrix over Q(t, omega)", killSummary: "Matrices conjugate via P_c M^(+1) P_c^-1 = M^(c) with real Tribonacci degeneracy at c = 9; fails to cross Gamma* = 0.", ruleOut: "Mod 3^j lifted 000-free automata over Q(t, omega)", leanRef: "W1C-B5A (RETIRED)" },
    { id: "DE-0420", wall: "Wall 1C", mechanism: "Convex LP/SDP", title: "Exact Q-polynomial carry-Booleanity ideal vs padded #617 solitons", killSummary: "Degree-2 QQ Booleanity defects are bypassed by (1/3) delta_0 + (2/3) delta_3 and vertex 2^B - 1.", ruleOut: "Low-degree QQ carry-Booleanity ideals on Regime-B blocks", leanRef: "W1C-B5B (RETIRED)" },
    { id: "DE-0421", wall: "Wall 1C", mechanism: "Convex LP/SDP", title: "Zero-extra-unknown multi-block carry elimination ideal (k = 3..6)", killSummary: "DomainMatrix(QQ) linear elimination has rank k on k + 1 unknowns, admitting infinite odd-c progressions (#622).", ruleOut: "Unconstrained k-block linear carry elimination ideals", leanRef: "W1C-B5B (RETIRED)" },
    { id: "DE-0422", wall: "Wall 2", mechanism: "Two-Log / Diophantine", title: "Parametric (delta, theta, M) Seam2B trade-off & global EffectiveABC", killSummary: "L_max / W_box = 2 theta / (1 - delta - theta) blows up Seam2A; global radical surplus 81/2020 is 34.8% of strip 93/808.", ruleOut: "Seam2B trade-off envelopes & global EffectiveABC surplus", leanRef: "W2-B6A (RETIRED)" },
    { id: "DE-0423", wall: "Wall 2", mechanism: "Two-Log / Diophantine", title: "#640 ascRunCount & r-circuit Bohm-Sontacchi radical-surplus coupling", killSummary: "Fails on bulk 0.146917 S, growing S-unit arity 2r -> inf, log 3 width, and odd-c covariance across 11 foil cycles.", ruleOut: "Coupling #640 ascRunCount / r-circuit products to #533 abc", leanRef: "W2-B6A (RETIRED)" },
    { id: "DE-0424", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "Excised small-lift signed sawtooth & trig sums on 1^L-excised C_L", killSummary: "Sawtooth/trig sums on 1^L- and Per_{3x-1}-excised cones retain odd-c covariance and fail K-N1A1.", ruleOut: "Excised small-lift signed sawtooth sums on C_L", leanRef: "W1C-N1A (RETIRED)" },
    { id: "DE-0425", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "Restricted small-lift signed Mellin inner product on R_L(15)", killSummary: "Cannot pass #595's 0.96693 unsigned ceiling on restricted small-lift rays R_L(15); retires W1C-N1A.", ruleOut: "Restricted small-lift signed Mellin pairing on R_L(15)", leanRef: "W1C-N1A (RETIRED)" },
    { id: "DE-0427", wall: "Wall 1C", mechanism: "Ballot / Transport", title: "Unit-spacing + Pillar-4 screen vs odd-c & padded #617 solitons", killSummary: "High-bit-padded #617 soliton mixtures and odd-c controls bypass unit-spacing + Pillar-4 screens; retires W1C-N1B.", ruleOut: "Uncoupled unit-spacing packing + Pillar-4 conservation", leanRef: "W1C-N1B (RETIRED)" },
    { id: "DE-0431", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Perturbative Hellmann-Feynman derivative at alpha = 1^-", killSummary: "First derivative d/d(alpha)|_{1^-} log(rho_B lambda_p) along (w_B, nu_B) is circular for Q1; retires W3-EXT-B.", ruleOut: "Hellmann-Feynman / W_1 Kantorovich-Rubinstein bounds alone", leanRef: "#672, W3-EXT-B (RETIRED)" },
    { id: "DE-0433", wall: "Wall 1C", mechanism: "Entropy / Combinatorics", title: "2-/3-kernel Hankel ranks & Cobham cross-radix digit correlations", killSummary: "Hankel ranks and cross-radix digit-sum correlations overlap aperiodic foils verbatim; retires W1C-EXT-A.", ruleOut: "Word-complexity, Ostrowski, Hankel & Cobham invariants", leanRef: "W1C-EXT-A (RETIRED)" },
    { id: "DE-0435", wall: "Wall 1C", mechanism: "Entropy / Combinatorics", title: "Multiplicative energy E_x(Z) & window-truncated doubling on Z_L", killSummary: "Exact affine-involution symmetry (DE-0434) and Syracuse odd-image intersections fail to separate +1 from -1.", ruleOut: "Additive/multiplicative energy & Freiman doubling on Z_L", leanRef: "W1C-EXT-B (RETIRED)" },
    { id: "DE-0441", wall: "Wall 3", mechanism: "Convex LP/SDP", title: "Tropical alpha -> +inf max-min MPG limit k_trop(p, B)", killSummary: "Exact integer-scaled k_trop(p, B) decreases monotonically (#673) but does not bound finite-alpha Q1.", ruleOut: "Tropical max-min MPG limit alone to force rho_*(3, 1) = 1", leanRef: "#673, W3-R11 (1 kill)" },
    { id: "DE-0447", wall: "Wall 1C", mechanism: "p-Adic / Carry", title: "Exact integer-tube survival & collision spectra on C_L^aper (L = 26)", killSummary: "Across |C_26| = 1,037,374, coll = 0 on both c = +1 and +17, identical h_min = 2 fraction (0.534547), overlapping foils.", ruleOut: "Tube-survival collision spectra & short carry-block counts", leanRef: "W1C-R15C (1 kill)" },
    { id: "DE-0448", wall: "Wall 1C", mechanism: "Lattices / Pade", title: "SL_2(Z) Dedekind sums & cross-radix s(z_L^(c), 3^{m_L})", killSummary: "Exact mod-2^L reflection (err = 0.0), v_2 = 1 identically, and cross-radix bias matches null_mod16 (+25.19 vs +26.85).", ruleOut: "Modular Dedekind sums & Rademacher reciprocity on C_L^aper", leanRef: "W1C-R16A (1 kill)" },
    { id: "DE-0453", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Non-abelian Aff(Z/p^k Z) conductor-raising Fourier op norm ||T_{1..r}||", killSummary: "Exact cocycle algebra proved (#674), yet ||T_{1..r}||_op and l^inf bounds fail to close Q1 across regimes.", ruleOut: "Direct operator-norm / l^inf bounds on conductor cocycle", leanRef: "#674, W3-R17C (1 kill)" },
    { id: "DE-0458", wall: "Wall 3", mechanism: "Entropy / Combinatorics", title: "(p - 1)^r-way simultaneous sublevel-set intersection beta_r on H_M", killSummary: "Exact inclusion and c_min covering proved (#675), but no beta_r >= 1 + eps phase separation emerges on H_M.", ruleOut: "Simultaneous sublevel-set intersection exponent beta_r for Q1", leanRef: "#675, W3-R20A (1 kill)" },
    { id: "DE-0459", wall: "Wall 3", mechanism: "p-Adic / Carry", title: "Rank-1 q-series E_min lower bounds & pure power-law R^2 phase test", killSummary: "Nested corner residues pin E_min; pure PL vs EXP R^2 fits mislead without exact telescoping checks on subcritical controls.", ruleOut: "Pure power-law R^2 discrimination & r-step argmin_r induction", leanRef: "W3-R21 (1 kill)" },
    { id: "DE-0462", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Power-mean Jensen defect Theta_q(u) & -q-tilted spine measure Q_{M,q}", killSummary: "Exact M-invariant renewal factorisation proved (#677), yet Theta_q / spine-tilt bounds fail to beat spineTiltRatio^-1.", ruleOut: "Unpaired power-mean Jensen defect & -q-tilted spine measure", leanRef: "#677, W3-R23A (1 kill)" },
    { id: "DE-0465", wall: "Wall 1B", mechanism: "Lattices / Pade", title: "Bi-radix (2^L, 3^k) Minkowski lattice height on 000-free DE-0267 spikes", killSummary: "Exact (a, t) -> (-a, t) reflection isometry, linear odd-c H_+ scaling, padded-soliton bypass, and 0 sieve survivors (2/6).", ruleOut: "Bi-radix Minkowski lattice height on DE-0267 boundary spikes", leanRef: "W1C-R24B (1 kill)" },
    { id: "DE-0466", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Ultrametric Holder C^gamma & Besov B^gamma_{q,inf} Lasota-Yorke / RPF", killSummary: "L^1 dipole gap collapses double-exponentially (1.85e-2 -> 3.83e-6 -> 0); RPF adjoint L* is alpha-blind on C^gamma (p^-gamma).", ruleOut: "Quasi-compactness / RPF essential spectral gap on C^gamma / Besov", leanRef: "W3-R25A (1 kill)" },
    { id: "DE-0470", wall: "Wall 3", mechanism: "p-Adic / Carry", title: "Exact r-conditioned block-type carry convolution & telescoping L_CS", killSummary: "Fixed-sum microcanonical starvation and constant-theta telescoping L_CS collapse fail Q1 audit across 4 regimes.", ruleOut: "Block-type carry convolution & constant-theta L_CS telescoping", leanRef: "W3-R27 (1 kill)" },
    { id: "DE-0473", wall: "Wall 3", mechanism: "Entropy / Combinatorics", title: "One-sided lower-cut semigroup S_{>= gamma_-} & Paley-Zygmund E_2", killSummary: "Exponential q^s weighting pins cold corners to isolated N=1 fibres: sup E_2 hits 66%-89% of 3^d and 94%-98% of 5^d; T1 inverts on p=5.", ruleOut: "Worst-case / cold-bucket Jensen-averaged E_2 < p for Paley-Zygmund", leanRef: "W3-R27B (1 kill)" },
    { id: "DE-0479", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Pole-excised odd-step resolvent T_{B,exc} & CW lower bounds (W12-A)", killSummary: "Excising the unstable pole loop inside K before (I - q S)^-1 keeps flatline ceiling 0.5397 / 0.7869 without closing Q1.", ruleOut: "Operator-level single-pole excision CW test vectors", leanRef: "W3-R29A (1 kill)" },
    { id: "DE-0480", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Top-conductor sibling-defect bound on explicit test vectors (W12-B)", killSummary: "Global power-damping q = h_{B-1}^(-0.20) and explicit non-v_B vectors fail to close sibling dispersion across regimes.", ruleOut: "Power-damped scalar Doob test quotients", leanRef: "W3-R29B (1 kill)" },
    { id: "DE-0497", wall: "Wall 3", mechanism: "p-Adic / Carry", title: "Large-horizon striped-bitset covering gap beyond S = 2M", killSummary: "S = 2M + 3 holes drop 183 -> 43 -> 12 at M = 20..22 (REQ-06 extends M = 19: 430); non-circularity kill against S_ent(p).", ruleOut: "Finite-M striped-bitset hole counts alone as all-M proof", leanRef: "W3-R35A (1 kill)" },
    { id: "DE-0508", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Multi-step entry-band iterated min-convolution CW saturation", killSummary: "Power iteration of finite-m and O(log B) entry-band iterates saturates on the -2 -> -1/2 L^inf corner; sawtooth cancels on E_{B-1}.", ruleOut: "Finite-m / O(log B) entry-band CW test vectors", leanRef: "#682-#683, W3-R40A" },
    { id: "DE-0510", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Exact Schur-complement pole elimination on entry band E_{B-1}", killSummary: "Eliminating -1/2 shifts the worst ratio to its alternating top-digit 3^{B-2} sibling at the DE-0479 A1_raw ceiling; zero lift on p = 5.", ruleOut: "1-pole Schur elimination on E_{B-1}", leanRef: "#684, W3-R41A" },
    { id: "DE-0514", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "Graph 4 Panel B2 phase-lock cluster at r_* = 3^{m_0 - 4}", killSummary: "Delta_phi = 2 arg f_+1 projects the DE-0267 boundary slice (m_L = m_0) onto the first quadrant with max_cov_err = 0 (resolves REQ-07).", ruleOut: "Single-ray r_* phase-lock cluster as signed +1 separator", leanRef: "W1C-R42 (1 kill)" },
    { id: "DE-0518", wall: "Wall 3", mechanism: "Entropy / Combinatorics", title: "REQ-09 log(M)/M OLS intercept zero-crossing at alpha_KP(p)", killSummary: "Zero-crossing at alpha_KP(3) = 1.3551 is a finite-M window and prefactor-normalisation artefact (+0.0728 log C shift).", ruleOut: "Raw log(M)/M OLS intercept crossings on M <= 16", leanRef: "W3-L5b (1 kill)" },
    { id: "DE-0524", wall: "Wall 3", mechanism: "Ballot / Transport", title: "REQ-12 K = 4 B = 11->12 jump traced to f64 subnormal underflow", killSummary: "Linear if v[i] > 0.0 drops Z(B) at log_dyn_range = 1,679..3,228; log-space REQ-13 keeps global rho_lo flat at 0.2000 / 0.0353.", ruleOut: "Linear-space truncated-IFS Bellman iteration without -inf tracking", leanRef: "W3-L9 / REQ-13" },
    { id: "DE-0526", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "REQ-13 Panel C truncation tax & ord_{p^2}(2) sawtooth", killSummary: "Exact ord_{p^2}(2) period sawtooth (raw_frac/q^K = 1.0000 at K = 6, 12, 20) and eff_beta/alpha ~ 1 across all 4 regimes (resolves REQ-14).", ruleOut: "Fixed-K truncation slope as 4-regime separator", leanRef: "#693, W3-L11" },
    { id: "DE-0530", wall: "Wall 3", mechanism: "Entropy / Combinatorics", title: "Winning-policy Doob h-transform KS entropy & DV KL", killSummary: "h_KS plateaus at ~0.51 (p3_a1) and ~0.60 (p5_twin) vs SB #677 = 0; REQ-16 reveals E_pi[log S_{3,1}] flips positive (+0.0396 at B = 13).", ruleOut: "KS entropy rate alone as 4-regime Q1 proof", leanRef: "#698, W3-L15" },
    { id: "DE-0532", wall: "Wall 3", mechanism: "Ballot / Transport", title: "1-parameter Feynman-Kac Lambda_B(beta) & (B-2)-step percolation", killSummary: "beta_*(B) drops on all regimes (p3_a1: 7.92 -> 1.86; p3_a2: 18.50 -> 4.78 at B = 13); exact CGF bound Lambda_B <= log E[S^beta] forces beta_* >= 1.", ruleOut: "beta_*(B) drop alone without proving beta_*(inf) = 1", leanRef: "W3-L17 / REQ-17" },
    { id: "DE-0533", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Additive/multiplicative self-convolution flattening & porosity", killSummary: "SB #677 collapses d_max(nu_M^{*2}) harder than unfrozen Syracuse; Delta H_add / Delta H_mul are phase-inverted across the 4 regimes.", ruleOut: "Hochman/Garsia self-convolution flattening directly on nu_M", leanRef: "W3-L18 (1 kill)" },
    { id: "DE-0534", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Doubly-stochastic P_{unif,row} nilpotency & Fredholm determinant", killSummary: "Disproved non-nilpotency of P_{unif,row}: exact (B-2)-step rank-1 collapse and det(I - z M_w) = 1 - mu_w z for positive mod p^2 weights.", ruleOut: "Non-normal uniform-policy spectra & untilted Jensen bounds", leanRef: "#701, W3-L20" },
    { id: "DE-0535", wall: "Wall 3", mechanism: "p-Adic / Carry", title: "Typical-slice Kneser pigeonhole & Fermat-atom carry support", killSummary: "Mode 1 collapses < 1.0 as L_2 grows; Fermat Kakutani carry atom pins 69.2%/67.6% mass; Mode 2 min_c_frac = 0.0000 on all 108 rows.", ruleOut: "Pure-cardinality pigeonhole / Kneser carry-support covering", leanRef: "#703, W3-L21" },
    { id: "DE-0536", wall: "Wall 3", mechanism: "Entropy / Combinatorics", title: "Cold-sublevel spectrum f_M(gamma) & Galton-Watson branching", killSummary: "REQ-18 pushes p3_a1 M=16 (gamma=1.20 extinct at M=14; gamma=1.15 b_cond=0.9845, p_dead=51.3%); extinction restates d_max(M) < gamma (Pattern #8).", ruleOut: "Cold-sublevel extinction, b_cond < 1, or Legendre gap alone", leanRef: "#704, REQ-18" },
    { id: "DE-0537", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Exact r-step rank-1 uniform-PF & pure-Haar DV lower bounds", killSummary: "All-r >= B-2 rank-1 product collapse yields non-circular DV bounds, but does not beat the mod p^2 row-sum deficit for Q1 closure.", ruleOut: "r-step uniform-PF / pure-Haar DV bounds alone for Q1", leanRef: "#705, W3-L24" },
    { id: "DE-0538", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Multi-branch AM-GM negative-moment decorrelation kappa_{M,2}(q)", killSummary: "Non-Wieferich mod p^2 shift A_Delta gives 10^4x-10^13x gap vs SB #677 det1, yet frozen p3_a2 has strictly smaller kappa than p3_a1.", ruleOut: "Bulk kappa_{M,2}(q) < 1 alone without alpha separation", leanRef: "#706, REQ-19" },
    { id: "DE-0539", wall: "Wall 3", mechanism: "p-Adic / Carry", title: "Full-period T_d odometer cold-run lengths & escape", killSummary: "Bulk J_max = Theta(M) matches Erdos-Renyi; clumping ratio Xi_u = O(1) fails separation across all 6 Syracuse regimes and SB #677.", ruleOut: "Full-period T_d odometer cold-run escape alone", leanRef: "#707, W3-L28" },
    { id: "DE-0540", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Pole-capped T_d odometer Fejer discrepancy (Rayleigh sqrt(pi)/2)", killSummary: "1-step capping cuts W_M 32x, yet D_M and W_M diverge p^{beta M} (beta >= +0.215); residual top shell saturates sqrt(pi)/2 ~ 0.8862.", ruleOut: "1-step pole-capped Fejer discrepancy bounds", leanRef: "W3-L29 (1 kill)" },
    { id: "DE-0541", wall: "Wall 3", mechanism: "Ballot / Transport", title: "REQ-19 deep kappa_fine decomposition (RETIRED 2/2)", killSummary: "REQ-19 proved flat log kappa_{M,2}(q) through M=16, q=32 (-19.69), yet kappa_fine -> 1 fails (p3_a2 -46.80, A_6 SB#677 -29.07); family RETIRED.", ruleOut: "W3-Q1-MultiBranch-NegMoment-Decorrelation (RETIRED)", leanRef: "W3-L28b (RETIRED)" },
    { id: "DE-0542", wall: "Wall 3", mechanism: "Entropy / Combinatorics", title: "Bridged-path Gibbs dual d_M = E_M - h_path", killSummary: "Exact Sion minimax dual identity verified (#709), yet finite-memory adversary policies fail to close Q1.", ruleOut: "W3-Q1-BridgedPathEntropy-GibbsBackwardPolicy", leanRef: "#709, W3-L30" },
    { id: "DE-0543", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Reversible stationary chain & Cheeger conductance (REQ-20)", killSummary: "Exact Cheeger symmetry Phi^* = Phi and SB #677 disjoint-fibre gap_K = 0 proved (#710), yet conductance bounds fall short of Q1.", ruleOut: "W3-Q1-ReversibleStationaryChain-CheegerConductance", leanRef: "#710, REQ-20" },
    { id: "DE-0544", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Multi-step forward kernel Doeblin reverse hypercontractivity", killSummary: "REQ-20 verifies delta(15) = 0.149965, sigma2(15) = 0.258126 on p3_a1 vs 0.00531 / 0.8172 on p3_a2; reverse hypercontractivity insufficient alone.", ruleOut: "W3-Q1-MultiStepForwardKernel-DoeblinReverseHypercontractivity", leanRef: "#711, REQ-20" },
    { id: "DE-0552", wall: "Wall 3", mechanism: "Ballot / Transport", title: "Wave 1 fixed c = 0.50 worst-parent single-speed Holder kill", killSummary: "Mandatory decisive kill K-F1-ASPECT retired fixed c = 0.50 worst-parent single-speed Holder in Hour 1.", ruleOut: "W3-Q1-FixedC050WorstParentSingleSpeedHolder (RETIRED)", leanRef: "Flight Wave 1" },
    { id: "DE-0559", wall: "Wall 2", mechanism: "Entropy / Combinatorics", title: "PT #310 KL above-bottom & macro-one tail ceiling", killSummary: "Direct above-bottom KL and macro-one tail arguments hit ceiling before closing universal odd-c density.", ruleOut: "PT-KL-AboveBottom-And-MacroOneTailCeiling", leanRef: "PT #310, Wave 6" },
    { id: "DE-0562", wall: "Wall 3", mechanism: "Convex LP/SDP", title: "PT #311 uniform-B Krasikov-Lagarias & C13 worst-lift ceiling", killSummary: "Uniform-B Krasikov-Lagarias and worst-lift ceiling fail to surpass finite-m bottlenecks.", ruleOut: "PT311-UniformBKrasikovLagariasAndC13WorstLiftCeiling", leanRef: "PT #311, Wave 8" },
    { id: "DE-0563", wall: "Wall 1B", mechanism: "Fourier / Spectral", title: "Wave 8 excised 1^L shifted +c composite-ray covariance", killSummary: "Composite-ray shifts on 1^L-excised cones retain odd-c covariance across +1/+c foils.", ruleOut: "W1C-W8-Excised1L-ShiftedPlusC-CompositeRay", leanRef: "Flight Wave 8" },
    { id: "DE-0645", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Wave 78 E1-b full-tail off-diagonal coset CS ceiling", killSummary: "Off-diagonal coset Cauchy-Schwarz sum bound falls below mu_margin(p) across regimes.", ruleOut: "E1-b full-tail off-diagonal coset CS bound", leanRef: "Flight Wave 78" },
    { id: "DE-0647", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Waves 80-81 E1-b M-uniform subspace op-norm saturation", killSummary: "M-uniform subspace operator norm of Q_{M,1}^{(2)}|_{V_{M-2}} saturates; captured as SB #741 barrier.", ruleOut: "E1-b M-uniform subspace operator-norm saturation", leanRef: "#741, Wave 80-81" },
    { id: "DE-0649", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Waves 84-85 E1-b additive-Fourier rough-complement truncation", killSummary: "+d_1-rough complement truncation fails to beat diagonal annihilation Toeplitz bounds (#740).", ruleOut: "E1-b additive-Fourier rough-complement truncation", leanRef: "#740, Wave 84-85" },
    { id: "DE-0650", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Wave 86 p = 3 additive-Fourier band separation refutation", killSummary: "p = 3 additive-Fourier band separation fails Priority 2(iii) universality check.", ruleOut: "H_FOURIER_PHASE_SEPARATION", leanRef: "Flight Wave 86" },
    { id: "DE-0651", wall: "Wall 3", mechanism: "p-Adic / Carry", title: "Wave 87 p5_twin 0.75^M / 11 mod 125 disproof refutation", killSummary: "Constitution v10 macro falsification refuted the 0.75^M / fixed-point x == 11 mod 125 disproof hypothesis on p5_twin.", ruleOut: "p5_twin 0.75^M disproof hypothesis", leanRef: "Flight Wave 87" },
    { id: "DE-0652", wall: "Wall 1C", mechanism: "Two-Log / Diophantine", title: "Wave 88 Flagship 3 closed-cycle return, product & Wu ceiling", killSummary: "Side-B obstructions on closed-cycle global return and product conservation paired with #742 zero-axiom upgrade.", ruleOut: "W88-C4b closed-cycle global return heuristics", leanRef: "#742, Wave 88" },
    { id: "DE-0655", wall: "Wall 1C", mechanism: "p-Adic / Carry", title: "Wave 92 Zsigmondy/LTE Gate 3 counting deficit & Q_g cut", killSummary: "Side-B Zsigmondy/LTE counting deficit prevents closing Wall 1C directly despite #745 prime-power LTE core.", ruleOut: "W92-C3b Zsigmondy/LTE Gate 3 counting deficit", leanRef: "#745, Wave 92" },
    { id: "DE-0657", wall: "Wall 1C", mechanism: "Entropy / Combinatorics", title: "Wave 95 exp(alpha^k) growth & balanced 3-block deficit", killSummary: "Fixed-k exponential alpha^k growth fails to close unrestricted Wall 1C; paired with #748 (1^A, 0^B)-free Chernoff classification.", ruleOut: "W95-A1b fixed-k growth heuristics", leanRef: "#748, Wave 95" },
    { id: "DE-0662", wall: "Wall 1C", mechanism: "Ballot / Transport", title: "Wave 101 Flagship 3 Side-B obstructions (cooldown 102-104)", killSummary: "Sparing Carbon synthesis logged Side-B obstructions flanking SB #751 floor-alpha rotation-minimal bounds.", ruleOut: "W101 Flagship 3 Side-B heuristics", leanRef: "#751, Wave 101" },
    { id: "DE-0663", wall: "Wall 1C", mechanism: "Entropy / Combinatorics", title: "Wave 102 Constitution v11 Single-Flagship 1 M1-B false trails", killSummary: "Certified false trails on unconditional classical/odd-c M1-B extensions flanking PT #327-#334 fixed-barrier records.", ruleOut: "Wave 102 M1-B certified false trails", leanRef: "PT #331-#332, Wave 102" },
    { id: "DE-0664", wall: "Wall 3", mechanism: "p-Adic / Carry", title: "El Jaouhari Appendix D box-packing blow-up at alpha != 1", killSummary: "Exact algebraic proof that ConcreteKernel picks up exp(d * D_KL(alpha)) = ((2^a - 1) 2^{(1-a)mu})^d > 1 for every alpha != 1 (1.11017^d on p5_twin).", ruleOut: "Direct copy of El Jaouhari box-packing to alpha != 1", leanRef: "Wave 107 (DE-0664)" },
    { id: "DE-0665", wall: "Wall 3", mechanism: "p-Adic / Carry", title: "Exact 3-adic Postnikov phase & Porter-Thomas kurtosis (alpha < 1)", killSummary: "Measured G_M phase across 354,288 pairs and kurtosis kappa_2 -> 2.000 at M = 15 (9.57M units), blocking naive variance floors.", ruleOut: "F2-A naive variance/phase bounds at p = 3, alpha < 1", leanRef: "Waves 109-112 (DE-0665)" },
    { id: "DE-0669", wall: "Wall 3", mechanism: "p-Adic / Carry", title: "Two-sided p = 5 p5_twin obstructions at M = 13 (976.56M units)", killSummary: "Streamed exact H_13 across phi(5^13) = 976,562,500 units: min H_13 = 2.205e-3, step rebound 0.8136 -> 0.8644 -> 0.9359; blocks naive <1 and =1 shortcuts.", ruleOut: "F2-B trapped-subshift disproofs & L^1.50 bulk escapes", leanRef: "Wave 113 (DE-0669)" },
    { id: "DE-0670", wall: "Wall 2", mechanism: "Fourier / Spectral", title: "Un-excised quartic moment beyond-Cramer ceiling (Fallback 2A)", killSummary: "Optimal un-excised quartic exponent c_eff = 0.04853 < c'_0 = 0.050044; just 26 pure powers +-3^r carry 73.99% of M_20^(4).", ruleOut: "Un-excised quartic moment lifts past 0.050044", leanRef: "Wave 114 (DE-0670)" },
    { id: "DE-0673", wall: "Wall 2", mechanism: "Fourier / Spectral", title: "Sub-exponential coset-Parseval satellite excision obstruction", killSummary: "Fallback 2A coset-Parseval satellite excision fails to clear c'_0 = 0.050044 without ineffective Subspace axioms.", ruleOut: "Sub-exponential coset-Parseval satellite excision", leanRef: "Wave 117 (DE-0673)" },
    { id: "DE-0676", wall: "Wall 2", mechanism: "Fourier / Spectral", title: "Partial-t Dirichlet low-pass tube & bilinear carry-quotient collapse", killSummary: "Fallback 2A Waves 119-120 certified obstructions on partial-t low-pass tubes and bilinear carry quotients past 1-window Cramer.", ruleOut: "Partial-t Dirichlet tubes & bilinear carry quotients", leanRef: "Waves 119-120 (DE-0676)" },
    { id: "DE-0677", wall: "Wall 2", mechanism: "Fourier / Spectral", title: "Wave 121 Carbon: wraparound carry cocycle, 3-step coalescence & Plancherel off-ridge floor", killSummary: "Global top-bit wraparound carry defect in {-a^k,0,+a^k}, universal 3-step coalescence T_c^3(4u)=T_c^3(4u+c), and 99.65%-99.93% off-ridge Parseval share block 2-window lifts past c'_0 = 0.050044.", ruleOut: "Fixed-k adjacent switchings & sparse-ridge Plancherel splits past 1-window Cramer", leanRef: "Wave 121 (DE-0677), PT #338-#339" },
    { id: "DE-0678", wall: "Wall 2", mechanism: "Fourier / Spectral", title: "Wave 129 Carbon B4 Shot 1: Escape E1 Gowers U^2 & E2 pairing obstructions", killSummary: "Milestone B4 Carbon audit certified obstructions on second-order intra-fibre Van der Corput carry-cocycle differencing (E1) and sign-preserving +c negative-correlation covariance (E2) past PT #337.", ruleOut: "Escape E1 Gowers U^2 carry-cocycle & E2 pairing lifts past 0.050044", leanRef: "Wave 129 (DE-0678), PT #338" },
    { id: "DE-0679", wall: "Wall 2", mechanism: "Fourier / Spectral", title: "Wave 130 B4 Shot 2: stratified rho > 1 crossovers & band Fourier recoupling", killSummary: "Pervasive rho_strat > 1 & rho_active > 1 crossovers (34/70 3x+1 cells, e.g. (22,12)=1.0042), exponential integer-shell sparsity (0.01271 at q=24), and band Fourier recoupling 1.2910 > 0.9075 block Shot 2.", ruleOut: "Stratified band Abel/Fourier lifts past 1-window Cramer ceiling", leanRef: "Wave 130 (DE-0679)" },
    { id: "DE-0680", wall: "Wall 3", mechanism: "Fourier / Spectral", title: "Phase-0 refutation: prime-power Eberhard-Varju / BGK / Riesz & x2/x3 flattening", killSummary: "Paper-first kill retiring W3-ShellDoeblin-EberhardVarjuTwoBlockLinf: prime-power {3^k},{5^k} skipped by Eberhard-Varju, BGK prime-field only (s=O(log q) << q^delta), Riesz broken by PT #339, x2/x3 qualitative.", ruleOut: "Off-the-shelf Eberhard-Varju / BGK / Maynard Riesz / Shmerkin-Wu flattening", leanRef: "Phase-0 Audit (DE-0680)" },
    { id: "DE-0681", wall: "Wall 2", mechanism: "Fourier / Spectral", title: "Post-v1.86.0 triad: 2-win Subspace gap, Maynard l1 / Shmerkin-Wu Lq falsified, & SB #761 L^eps gate", killSummary: "Phase 2A confirms all elementary 2-win lifts need Subspace/abc; Phase 2B T=6..16 exact DP kills Maynard l1 (pm_c=5.55e-17, L1/CS=0.911, carry/Riesz=0.011) & Shmerkin-Wu Lq (q=2 drop +0.0473 < 0.050044); Phase 3A blocks SB #761 c log L -> L^eps (2/6).", ruleOut: "Elementary 2-win lifts, Maynard l1 Riesz, Shmerkin-Wu Lq flattening, & naive SB #761 L^eps cuts", leanRef: "Phase 2A/2B/3A (DE-0681)" },
    { id: "EXT-POST235", wall: "Wall 1C", mechanism: "Fourier / Spectral", title: "cassian_mahler post/235: B = 4 & Gowers U^inf ceiling", killSummary: "Exact 4-for-4 affine identity 4 T_0110 = 3 T_1001 + T_1010, Holder floor 0.8602 D(B), and iterated Gowers U^inf ceiling 0.81906 D(B) (B_crit = 3.8992 < 4).", ruleOut: "Multi-window Gowers U^s extensions past B = 4", leanRef: "rStation post/235" },
    { id: "EXT-COLLATZ445", wall: "Wall 1C", mechanism: "Entropy / Combinatorics", title: "El Jaouhari collatz_445: Lagarias 4.2 disproof (Lean 4)", killSummary: "Disproved both clauses of Lagarias's 1990 Equidistribution Conjecture 4.2 for cycle numerators in Lean 4.", ruleOut: "Lagarias 1990 cycle-numerator equidistribution routes", leanRef: "rStation collatz_445" },
    { id: "EXT-COLLATZ452", wall: "Wall 2", mechanism: "Entropy / Combinatorics", title: "rStation collatz_452: large ternary excess route disproof", killSummary: "Refuted the claim that large ternary excess forces positive density growth in Wall 2.", ruleOut: "Large ternary-excess density growth heuristics", leanRef: "rStation collatz_452" },
    { id: "EXT-LAI-ERR", wall: "Wall 1C", mechanism: "Lattices / Pade", title: "Caution: C. W. Lai Mahler11.pdf fatal Lemma 3 / Thm 4 errors", killSummary: "Lemma 3 falsely claims X_11 has linear complexity <= 2n (actual: Fibonacci F_{n+2}); Thm 4 mislabels 11-free series as Mahler. Exclude from citations (Allikvere 21543841 appendix remains valid).", ruleOut: "Citing Lai Mahler11.pdf for algebraic Z-number exclusion", leanRef: "Deep PDF Audit (2026-12-30)" },
    { id: "AF-0001", wall: "Wall 2", mechanism: "Rust-Sieve AF", title: "w3b_refuted_vu2_floor_ge_5121", killSummary: "Certified counterexample on F-Gate (F3).", ruleOut: "Vu2 floor >= 5121", leanRef: "AGENT_FAILED_INVARIANT_LEDGER.md" },
    { id: "AF-0002", wall: "Wall 3", mechanism: "Rust-Sieve AF", title: "w3a_refuted_weighted_carry_3c_sub_2v2_ge_2", killSummary: "Certified counterexample on F-Gate (F4, F5).", ruleOut: "Weighted carry 3c - 2v_2 >= 2", leanRef: "AGENT_FAILED_INVARIANT_LEDGER.md" },
    { id: "AF-0003", wall: "Wall 3", mechanism: "Rust-Sieve AF", title: "w3a_refuted_hybrid_bitlen_ternary_carry", killSummary: "Certified counterexample on F-Gate (F4, F5).", ruleOut: "Hybrid bitlen ternary carry potential", leanRef: "AGENT_FAILED_INVARIANT_LEDGER.md" },
    { id: "AF-0004", wall: "Wall 3", mechanism: "Rust-Sieve AF", title: "w3c_refuted_5bit_debruijn_pair_gauge", killSummary: "Certified counterexample on L-Gate (F1, F2, F3).", ruleOut: "5-bit de Bruijn pair gauge", leanRef: "AGENT_FAILED_INVARIANT_LEDGER.md" },
    { id: "AF-0005", wall: "Wall 1C", mechanism: "Rust-Sieve AF", title: "s5_m3_convex_newman_f8_phantom", killSummary: "Certified F8 convex Newman phantom model.", ruleOut: "Convex Newman relaxation", leanRef: "AGENT_FAILED_INVARIANT_LEDGER.md" },
    { id: "AF-0006", wall: "Wall 3", mechanism: "Rust-Sieve AF", title: "open_orbit_convex_mixture_moment_stationarity", killSummary: "Certified OpenMixtureMomentGate failure.", ruleOut: "Open-orbit convex moment stationarity", leanRef: "AGENT_FAILED_INVARIANT_LEDGER.md" },
    { id: "AF-0007", wall: "Wall 3", mechanism: "Rust-Sieve AF", title: "single_wave_lowfreq_pi_over_3_unweighted_l2", killSummary: "Certified ThreeAdicFourierGate failure.", ruleOut: "Single-wave low-freq unweighted L^2 renewal", leanRef: "AGENT_FAILED_INVARIANT_LEDGER.md" }
  ];

  var ORBIT_PRESETS = [
    { id: "3x+1@27", label: "3x + 1 @ 27", seed: "27", a: 3, c: 1, role: "Champion", note: "Classic long hailstone orbit (70 shortcut steps to 1); shows Regime-B short runs." },
    { id: "3x+1@703", label: "3x + 1 @ 703", seed: "703", a: 3, c: 1, role: "Champion", note: "Famous L = 80 aperiodic corridor champion sitting below 3x-23, 3x-1, and 3x+5." },
    { id: "3x+1@9663", label: "3x + 1 @ 9663", seed: "9663", a: 3, c: 1, role: "Champion", note: "Deep aperiodic champion with sustained h_min = 2 carry-coupled runs." },
    { id: "3x+1@270271", label: "3x + 1 @ 270271", seed: "270271", a: 3, c: 1, role: "Champion", note: "Very deep champion demonstrating persistent linear Regime-B short steps." },
    { id: "3x-1@5", label: "3x - 1 @ 5", seed: "5", a: 3, c: -1, role: "Foil 1a Cycle", note: "Period-3 shortcut cycle (5 -> 7 -> 10 -> 5); sharp 1/3 carry-active floor (#563)." },
    { id: "3x-1@17", label: "3x - 1 @ 17", seed: "17", a: 3, c: -1, role: "Foil 1a Cycle", note: "Period-11 shortcut cycle for 3x - 1; must be excised in 2-adic Mahler tests." },
    { id: "3x-1@11025", label: "3x - 1 @ 11025", seed: "11025", a: 3, c: -1, role: "Foil 1a Aper.", note: "Aperiodic 3x - 1 foil overlapping 3x + 1 across local and single-cut statistics." },
    { id: "3x+5@19", label: "3x + 5 @ 19", seed: "19", a: 3, c: 5, role: "Foil 1c Cycle", note: "Positive-offset cycle under 3x + 5; exits strict ballot in finite time (#594)." },
    { id: "3x+5@213", label: "3x + 5 @ 213", seed: "213", a: 3, c: 5, role: "Foil 1c Exit", note: "Exits the strict-ballot cone before L = 484 under the Wu horizon (DE-0247)." }
  ];

  /* Exact published T_min^(m) vs T_{min,macro}^(m) vs DE-0344 KL LP alpha_KL(k = m + 1) */
  var TMIN_TABLE = [
    { m: 2, tMin: 0.575890, tMacro: 0.488809, ratio: 1.1835, klExp: 0.611262 },
    { m: 3, tMin: 0.677681, tMacro: 0.594492, ratio: 1.2577, klExp: 0.689109 },
    { m: 4, tMin: 0.752491, tMacro: 0.692140, ratio: 1.2421, klExp: 0.733580 },
    { m: 5, tMin: 0.807270, tMacro: 0.768882, ratio: 1.2607, klExp: 0.760819 },
    { m: 6, tMin: 0.841520, tMacro: null, ratio: null, klExp: 0.782568 },
    { m: 7, tMin: 0.863210, tMacro: null, ratio: null, klExp: 0.803196 },
    { m: 8, tMin: 0.877430, tMacro: null, ratio: null, klExp: null },
    { m: 9, tMin: 0.887194, tMacro: null, ratio: null, klExp: null }
  ];

  var PHASE_LANDMARKS = [
    { id: "no00", label: "#615: 00-free", rho2: 0.0, rho3: 0.0, note: "Subcritical exponential decay <= C (39/40)^L. Zero double-zero pairs (Gamma* > 0)." },
    { id: "no000", label: "000-free crit", rho2: 0.0877002406, rho3: 0.0, note: "Exact #621 saddle point for 000-free words (converse c / (L+1)^5, Gamma* = 0)." },
    { id: "no0000", label: "0000-free crit", rho2: 0.0932365254, rho3: 0.0172557858, note: "Critical threshold on 0000-free slices (sits on Gamma* = 0 between 000-free and #620)." },
    { id: "k620", label: "#620: k_00 crit", rho2: RHO_620, rho3: 0.0247852373, note: "Sharp closed-form 1D phase transition rho* = 0.0956425305 on C_L (unconstrained k_000)." },
    { id: "peak", label: "Entropy Peak", rho2: 0.09723041, rho3: 0.02976446, note: "Maximal 2D critical slice entropy: 0.92835308 bits/L (Gamma* = 0)." },
    { id: "wedge", label: "#621 Wedge (0.11, 0.09)", rho2: 0.11, rho3: 0.09, note: "Clumped 2D witness with exponential decay strictly past #620's rho* (Gamma* > 0)!" },
    { id: "clump", label: "Clumped Ceiling", rho2: 0.1280765251, rho3: 0.1280765251, note: "Maximum clumped diagonal threshold: +33.91% above #620 (Gamma* = 0)." },
    { id: "collatz-bulk", label: "Collatz Bulk (Cramer)", rho2: 0.13621, rho3: 0.05027, note: "Typical strict-ballot word (p = log_3 2): deeply supercritical (Gamma* < 0)." }
  ];

  var SOLVER_CLUES = [
    {
      id: "clue-1",
      title: "Clue 1: Isolate the Exact Algebraic Jump From 00-Free to 000-Free",
      wall: "Wall 1B",
      status: "Highest-signal micro-problem",
      why: "Theorem #615 proves exponential (39/40)^L boundary-spike decay on 00-free words, yet 000-free words immediately re-ignite persistent DE-0267 boundary spikes at r = 3^(m_0 - 4). Note that W1C-B5A (cyclotomic/resultant & 27x27 mod 9 matrices, DE-0418..0419), W1C-N1A (DE-0424..0425), and W1C-R24B (Minkowski lattice height, DE-0465) are already retired.",
      experiment: "In the Wall 1 tab, hold L = 10 fixed and toggle 00-free vs 000-free vs Unrestricted. Watch the 3^(m_0 - 4) boundary spike amplitude and signed imaginary pairing change immediately.",
      deepLink: { tab: "wall1", L: 10, filterMode: "no00", cOffset: 1, exciseAllOnes: false },
      buttonLabel: "Open 00-free vs 000-free Lab"
    },
    {
      id: "clue-2",
      title: "Clue 2: Cross Gamma* = 0 Inside the 2D Clumped Wedge",
      wall: "Wall 1B / 1C",
      status: "Sharp proven boundary",
      why: "Zero-clumping buys +33.91% more k_00 budget than #620 (0.12808 vs 0.09564). The gap between the critical entropy peak (0.92835 bits/L) and the full ballot tree (0.94996 bits/L) is only 0.02160 bits/L, yet holds every real Collatz champion.",
      experiment: "Click the #621 Wedge (0.11, 0.09) landmark vs the Collatz Bulk point in the Phase & Carries tab to inspect the exact sign flip of Gamma*(rho_2, rho_3).",
      deepLink: { tab: "phase", landmark: "wedge", preset: "3x+1@703", showSoliton: false },
      buttonLabel: "Inspect 2D Gamma* = 0 Boundary"
    },
    {
      id: "clue-3",
      title: "Clue 3: Break Odd-c Scaling Covariance Before Any Computation",
      wall: "Wall 1A / 1C",
      status: "Mandatory anti-mirage filter",
      why: "Every purely mod-2^L or mod-p (p !| c) statistic obeys z_L^(c)(w) == c * z_L^(+1)(w) (mod 2^L). That single identity killed Rounds 2, 3, 4, and 8 (DE-0280..0286) and explains #618's mod-Q digraph isomorphism. Any winning mechanism must couple to fixed +1 positivity and the Archimedean shell x_0 in [2^B, 2^(B+1)).",
      experiment: "In the Wall 1 tab, compare c = +1 (blue, 3 + 4Z) against c = -1 (orange, 1 + 4Z) and c = +5 (Foil 1c). Notice how 1^L anchors z^(-1)(1^L) = 1 inside the zero box t = 0 while z^(+1)(1^L) = 2^L - 1 sits at the opposite pole.",
      deepLink: { tab: "wall1", L: 10, filterMode: "all", cOffset: -1, exciseAllOnes: false },
      buttonLabel: "Compare c = +1 vs c = -1 Mirror"
    },
    {
      id: "clue-4",
      title: "Clue 4: Build Past SB #742-#752 & Kill the 2/3 Soliton Globally",
      wall: "Wall 1C",
      status: "Zero-axiom SB #742-#752",
      why: "SB #742-#752 remove Schlickewei from all-d 00-free cycle finiteness, classify all (1^A, 0^B)-free Chernoff exponents (h_{A,B} < 1/2 <-> A = 2 or (A = 3 and B >= 2)), and prove SB #752's h_min = 2 (110)^M glide-epoch Wu floor, exact all-(S, m) Christoffel minimax carry supremum (303 < 357 at (7, 4)), and Regime-II-free midpoint bi-radix lock. Remaining cliff (DE-0652..DE-0663): short-interval intersection of sparse 2-adic survivors (~2^{0.949956 S}) with [1, O(m S^9)] at c = +1.",
      experiment: "Enable the #617 Soliton-Notch overlay beside a real champion orbit (3x+1@703) in Phase & Carries, and inspect the SB #748 Chernoff bar chart in the v1.82.0 + SB #752 Frontier Explorer.",
      deepLink: { tab: "phase", landmark: "collatz-bulk", preset: "3x+1@703", showSoliton: true },
      buttonLabel: "Visualise #617 Soliton Notch"
    },
    {
      id: "clue-5",
      title: "Clue 5: Classical p=3 Q1 Closed Externally; Flagship 2 & Lundberg c'>1 Open",
      wall: "Wall 2 & Wall 3",
      status: "p=3 Ext. Closed | F2 Open",
      why: "Naoufal El Jaouhari (Oct/Nov 2026, doi:10.5281/zenodo.23377671 & 24143728; ELJAOUHARI_KERNEL_AUDIT.json: VERIFIED_KERNEL_CLEAN) externally closed classical p = 3, alpha = 1, c = 1 Q1 (min_r H_n -> (2/3) l > 0) and linear predecessor density c_0 X / a. That cannot close Collatz because OffsetLawsStatement holds for 3x - 1 and 3x + 5, and pairing c_0 / (2 N_0) with PT #337 (0.05004447, 14,273x Nashida) or collatz_498 (0.07014 prose) hits the Lundberg c' = 1 cliff. Active Flagship 2 targets p = 3, alpha < 1 and p = 5 p5_twin (SB #731: q_*(5) = 1.536 < 2; DE-0664..0677).",
      experiment: "In Wall 2 & 3, open the v1.82.0 + SB #752 Frontier Explorer to inspect PT #332 / SB #748 (v182), REQ-20 Doeblin/sigma_2, SB #707/#708 Rayleigh saturation, and REQ-06..19.",
      deepLink: { tab: "wall3", p: 3, r: 3, s: 1.0, A: "inf", c: 1, subFocus: "kirchhoff" },
      buttonLabel: "Inspect v1.82.0 + #752 Lab"
    }
  ];

  var PAPER_GATE_QUESTIONS = [
    {
      id: "pg-foil1a",
      label: "Provably fails on 3x - 1 (breaks +1 vs -1 Foil 1a symmetry)",
      explain: "Because 3x - 1 has real positive cycles (5 and 17), any proof that treats +1 and -1 alike cannot prove Collatz.",
      failRef: "DE-0219, DE-0294, DE-0327, #614 (Foil 1a barrier)",
      failMsg: "Fails at minute 1: 3x - 1 has nontrivial positive cycles (5 and 17). Any argument valid for both +1 and -1 is false or vacuous."
    },
    {
      id: "pg-phase",
      label: "Preserves complex/signed phase (never applies |.|, CS, or Parseval before +1)",
      explain: "Taking absolute values or squaring Fourier coefficients erases the sign of +1 before it can cancel anything.",
      failRef: "DE-0219 (0.475 L), #595 (96.693% cap), #615 (50/50 Parseval)",
      failMsg: "Trapped behind unsigned Parseval (96.693% ceiling) and arbitrary-signed-real 50/50 Re/Im equipartition."
    },
    {
      id: "pg-exactzero",
      label: "Targets exact count = 0 at K(L) = L - O(log L) (not L^2 variance or small density)",
      explain: "Showing 'almost all' orbits shrink does not rule out a single rare counterexample in a box of tiny expected count mu << 1.",
      failRef: "#612 Poisson variance floor mu(1-mu) <= winVar, DE-0324, DE-0336",
      failMsg: "Blocked by #612: L^2 translation variance cannot distinguish 0 survivors from 1 survivor when mu << 1."
    },
    {
      id: "pg-horizon",
      label: "Operates across phase transition L in [6B, 21B] or full Wu horizon (not L = B, 2B)",
      explain: "At short horizons L <= 2B, real Collatz prefixes genuinely survive and look statistically identical to uniform random numbers.",
      failRef: "DE-0245 (215 vs 215.13 Poisson match), DE-0247",
      failMsg: "At L = B or L = 2B genuine 3x+1 strict-ballot survivors exist and match uniform Poisson statistics to 4 digits."
    },
    {
      id: "pg-oddc",
      label: "Breaks odd-c scaling covariance (Open Problem I vs raw 3x-1, 5x+1, & #617; Open Problem II vs 3x+5)",
      explain: "Multiplying x by odd c keeps modular arithmetic identical. Open Problem I (aperiodic strict-ballot extinction via #596) only needs to beat raw 3x-1, 5x+1, and #617; separating 3x+1 from 3x+5 is Open Problem II.",
      failRef: "DE-0280, DE-0281, DE-0282, DE-0286, #618",
      failMsg: "Purely mod-2^L or mod-p (p !| c) features transform covariantly under x -> c x and cannot isolate fixed +1 positivity."
    },
    {
      id: "pg-soliton",
      label: "Rules out #617's 2/3-stationary rational soliton-notch phantom globally",
      explain: "Any local LP, SDP, bit-polytope, QQ Booleanity ideal, or fixed-window K <= B relaxation lets high-bit-padded 2/3 waves sneak through.",
      failRef: "#617, #619, DE-0301..0304, DE-0318, DE-0326, DE-0420..0421, DE-0427",
      failMsg: "Local bit-polytopes, fixed-rank CG/Balas, SA-2, QQ Booleanity ideals, and K <= B sliding windows all admit padded 2/3 phantoms."
    },
    {
      id: "pg-arity",
      label: "Handles variable arity m ~ 0.63093 S / h_min = 2 and clears 4-regime Wall 3 gate (DE-0677)",
      explain: "Classic Baker/abc/Schanuel and B=4 Gowers U^s (post/235) fail past variable arity, and Wall 3 Q1 ideas must separate unfrozen (3, 1) & (5, s_*(5)) from frozen (3, 2) & (5, 1) while avoiding DE-0664 alpha != 1 blow-ups.",
      failRef: "DE-0168, DE-0254, DE-0334, DE-0386..0677, EXT-POST235, #622, #676..#752, PT #305..#337",
      failMsg: "Stalls against linear-arity carry chains (~0.241 L), Seam2B trade-offs, post/235 Gowers U^inf ceiling, DE-0664..0681, or Pattern #18 retired Q1 families (79/168)."
    }
  ];

  /* Verified #647/#648 two-map transfer diagnostics & #625 critical slopes s_*(p) (no contracting IFS dim) */
  var TWO_MAP_TRANSFER_DATA = {
    criticalSlopes625: { 3: 1.0, 5: 0.650919, 7: 0.373501 },
    diagnostics: [
      { p: 3, alpha: 0.84, maxB: 6, rhoNl: 0.949543, maxResidHeur: 0.029541, muCertGlobal: 104228.11, hCondOverLogP: 0.919312, shellMass: 0.343853 },
      { p: 3, alpha: 1.00, maxB: 6, rhoNl: 0.830458, maxResidHeur: 0.072608, muCertGlobal: 64699.12, hCondOverLogP: 0.913290, shellMass: 0.343459 },
      { p: 5, alpha: 0.650919, maxB: 4, rhoNl: 0.545742, maxResidHeur: 0.131880, muCertGlobal: 292988.30, hCondOverLogP: 0.897426, shellMass: 0.245829 },
      { p: 5, alpha: 1.00, maxB: 4, rhoNl: 0.278869, maxResidHeur: 0.462035, muCertGlobal: 336619.14, hCondOverLogP: 0.891085, shellMass: 0.246663 }
    ]
  };

  /* Verified #638-#653 Wall 3 frontier tables (prime dichotomy, Bellman ladder, power scaling, linear floor, convolution) */
  var WALL3_FRONTIER_DATA = {
    primeDichotomy: [
      { p: 3, sStar: 1.0, alphaKP: 1.355091, psiAt1: -0.287682, lam34Pow43: 1.155464, lt3940: false, lamHalfSq: 1.942809 },
      { p: 5, sStar: 0.650919, alphaKP: 0.794222, psiAt1: 0.223144, lam34Pow43: 0.974556, lt3940: true, lamHalfSq: 1.165685 },
      { p: 7, sStar: 0.373501, alphaKP: 0.563799, psiAt1: 0.559616, lam34Pow43: 0.871159, lt3940: true, lamHalfSq: 0.832632 },
      { p: 11, sStar: 0.195852, alphaKP: 0.357425, psiAt1: 1.011601, lam34Pow43: 0.749317, lt3940: true, lamHalfSq: 0.529857 },
      { p: 13, sStar: 0.157208, alphaKP: 0.302217, psiAt1: 1.178655, lam34Pow43: 0.708732, lt3940: true, lamHalfSq: 0.448341 },
      { p: 17, sStar: 0.112126, alphaKP: 0.230932, psiAt1: 1.446919, lam34Pow43: 0.648108, lt3940: true, lamHalfSq: 0.342849 }
    ],
    singularityTrajectories: {
      p3: {
        levelsB: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
        rhoNL: [0.575890, 0.713280, 0.771501, 0.807270, 0.830458, 0.859508, 0.874878, 0.887195, 0.898670, 0.908822, 0.917079],
        sStarB8: 0.816831,
        fractalH: 0.6283,
        fractalD2: 0.5413,
        fixedK: [1, 2, 3, 4, 5],
        l2: [1.00266, 1.01655, 1.09568, 1.31085, 1.75858],
        tv: [0.07732, 0.09945, 0.21584, 0.32185, 0.43247],
        d1Cover4RatioStart: 0.831928,
        d1Cover4RatioB7: 2.384746,
        d1TvB7: 0.660546
      },
      p5: {
        levelsB: [2, 3, 4, 5, 6, 7],
        rhoNL: [0.162401, 0.186410, 0.278869, 0.385953, 0.434370, 0.468324],
        fixedK: [1, 2, 3, 4, 5],
        l2: [1.00979, 2.11487, 5.58398, 18.29010, 67.99927],
        tv: [0.14593, 0.52152, 0.67825, 0.85202, 0.94574]
      }
    },
    bellmanLadder653: {
      p3: {
        levelsB: [4, 5, 6, 7, 8, 9, 10, 11, 12],
        muB: [0.771501, 0.807270, 0.830458, 0.859508, 0.874878, 0.887195, 0.898670, 0.908822, 0.917079],
        bOneMinusMu: [0.913997, 0.963651, 1.017251, 0.983443, 1.000977, 1.015249, 1.013297, 1.002953, 0.995056],
        kappaB: [0.030343, 0.017884, 0.010012, 0.006737, 0.004257, 0.002704, 0.001678, 0.001136, 0.000730],
        top3Acc: [0.796296, 0.518519, 0.446502, 0.400549, 0.370370, 0.361378, 0.351547, 0.342995, 0.338425],
        oneOverBC: 1.084089,
        oneOverBD: -0.638266,
        oneOverBR2: 0.996507,
        powGamma: -0.931929,
        powR2: 0.995557,
        plateauMuInf: 0.986819,
        plateauR2: 0.992533,
        kappaRate: 0.630604,
        oneStepSatM13: 0.539815
      },
      p5: {
        levelsB: [2, 3, 4, 5, 6, 7],
        muB: [0.162401, 0.186410, 0.278869, 0.385953, 0.434370, 0.468324],
        bOneMinusMu: [1.675198, 2.440770, 2.884523, 3.070237, 3.393781, 3.721735],
        top3Acc: [1.0, 1.0, 0.486, 0.314, 0.25408, 0.223328],
        powGamma: -0.395282,
        plateauMuInf: 0.555801,
        kappaRate: 0.191478,
        oneStepSatM7: 0.056360
      },
      powerScalingB3: {
        alphas: [0.6, 0.7, 0.8, 0.9, 1.0],
        p3B8R: [1.221468, 1.104940, 1.013580, 0.938686, 0.874878],
        p3B8RInvA: [1.395737, 1.153221, 1.017004, 0.932109, 0.874878],
        p5B4R: [0.606379, 0.494131, 0.405974, 0.335526, 0.278869],
        p5B4RInvA: [0.434417, 0.365285, 0.324058, 0.297187, 0.278869],
        b4ChecksPassed: 1600,
        b4MaxRatio: 0.999708
      },
      benchmarks: { kl2003: 0.84, sharpe: 0.8676 }
    },
    doobDvFrontier666: {
      doob664: {
        p3: {
          levelsB: [2, 3, 4, 5, 6],
          qMax: [1.3172, 1.4309, 1.4122, 1.3870, 1.3901],
          rhoInvPowB: [3.0152, 2.7556, 2.8226, 2.9168, 3.0486],
          klQPi: [0.04600, 0.03712, 0.02936, 0.02189, 0.01764],
          tvQPi: [0.15106, 0.10555, 0.08438, 0.06861, 0.07161],
          bLogInvRho: [1.10368, 1.01364, 1.03767, 1.07049, 1.11467],
          dirE: [0.00660, 0.00508, 0.00488, 0.00388, 0.00442],
          harmE: [0.25148, 0.15617, 0.10896, 0.08396, 0.06655]
        },
        p5: {
          levelsB: [2, 3, 4],
          qMax: [2.9674, 3.9436, 4.3362],
          klQPi: [0.11659, 0.39350, 0.45485],
          tvQPi: [0.15468, 0.35409, 0.39670]
        }
      },
      dv666: {
        p3: {
          levelsB: [2, 3, 4, 5],
          rho: [0.575890, 0.713280, 0.771501, 0.807270],
          klFull: [1.650451, 1.436494, 1.358030, 1.312710],
          klMrev: [1.536520, 1.436434, 1.358030, 1.312710],
          eLogTheta: [0.113932, 0.000060, 2.92e-15, 0.0],
          klTmuPiOverB: [0.660544, 0.666440, 0.519068, 0.502459],
          pinskLhs: [0.017299, 0.012008, 0.008567, 0.006634],
          klInc: [0.111996, 0.081571, 0.061884, 0.049190],
          logP: Math.log(3)
        },
        p5: {
          levelsB: [2, 3],
          rho: [0.162401, 0.186410],
          klFull: [3.427125, 3.289244],
          klMrev: [3.426999, 3.289244],
          eLogTheta: [0.000126, 0.0],
          klTmuPiOverB: [1.926705, 1.543896],
          pinskLhs: [0.012985, 0.013255],
          klInc: [0.317538, 0.301206],
          logP: Math.log(5)
        }
      },
      freeEnergy667: {
        p3: {
          levelsB: [2, 3, 4, 5],
          vBar: [3.4517, 2.9818, 2.8872, 2.790],
          hRate: [0.7421, 0.6303, 0.6432, 0.631],
          nonGeomExcess: [0.237, 0.173, 0.121, 0.103],
          phi1: [0.3150, 0.1647, 0.1385, 0.111],
          pinskerFloor: [0.3053, 0.1616, 0.1363, 0.109],
          wrappedProb: [2.33e-2, 4.51e-6, 7.80e-17, 0.0],
          wrappedCap: [0.397, 0.115, 0.0363, 0.011]
        },
        p5: {
          levelsB: [2, 3],
          vBar: [5.2066, 5.4393],
          hRate: [0.1818, 0.4810],
          nonGeomExcess: [0.7559, 0.5051],
          phi1: [1.0618, 1.1747],
          pinskerFloor: [0.9874, 1.0874],
          wrappedProb: [9.01e-6, 9.88e-30]
        },
        p7: {
          B: 2,
          vBar: 8.2170,
          hRate: 0.2170,
          nonGeomGap: 2.8257,
          phi1: 2.6529,
          pinskerFloor: 2.3519
        },
        hInfAt1: 2 * Math.LN2,
        headroomP3: Math.log(4 / 3)
      },
      l2Sandwich663: {
        p3Bounds: "[3/5, 5/3]",
        p3FminB1: 0.285714,
        p3FminB6: 0.716973,
        p3MaxFminB6: 0.963143,
        p5Lower: "35/27",
        alphaCutoff656: "81/100"
      }
    },
    linearFloorTrack1: {
      p3M13Tail: [0.728964, 0.490162, 0.263380, 0.101478, 0.017133, 0.0, 0.0, 0.0, 0.0],
      p3MinH13: 0.032617,
      p3ExactM1Min: "5/21 (r=7)",
      p3ExpThreads: 0,
      p3WorstVisits: 2,
      p5M7Tail: [0.860026, 0.774323, 0.661584, 0.528464, 0.388752, 0.260102, 0.156717, 0.084474, 0.041043],
      p5MinH7: 0.0000494,
      p5ExpThreads: 24
    },
    convolutionRegimes651: [
      { id: "p3_alpha1", label: "p=3, a=1.0", kTop: 8, mu: 0.87487788, m1: 0.29162596, maxSig: 0.018262, maxGam: 0.500000, c2Sig: 0.003349, c2Gam: 0.333333, hSig: 6.494027, hGam: 1.386294, envRatio: 0.264831, paritySig: 0.051550, parityGam: 0.333333 },
      { id: "p3_alpha15", label: "p=3, a=1.5", kTop: 6, mu: 0.57387262, m1: 0.20193485, maxSig: 0.234367, maxGam: 0.646447, c2Sig: 0.092993, c2Gam: 0.477592, hSig: 3.101605, hGam: 1.004907, envRatio: 0.852030, paritySig: 0.158584, parityGam: 0.477592 },
      { id: "p5_alpha1", label: "p=5, a=1.0", kTop: 4, mu: 0.27886928, m1: 0.05577386, maxSig: 0.355455, maxGam: 0.500000, c2Sig: 0.184595, c2Gam: 0.333333, hSig: 2.377791, hGam: 1.386294, envRatio: 0.916584, paritySig: 0.158561, parityGam: 0.333333 },
      { id: "p5_sstar", label: "p=5, s*(5)", kTop: 4, mu: 0.54574207, m1: 0.10914842, maxSig: 0.188461, maxGam: 0.363126, c2Sig: 0.073849, c2Gam: 0.221841, hSig: 3.578702, hGam: 1.804322, envRatio: 0.773144, paritySig: 0.068774, parityGam: 0.221841 }
    ],
    q1Tower668To677: {
      fourRegimeGate: [
        { id: "p3_a1", label: "p3_a1", p: 3, alpha: 1.0, phase: "Unfrozen", role: "Target (Q1 open)" },
        { id: "p5_twin", label: "p5_twin", p: 5, alpha: 0.65091864, phase: "Unfrozen", role: "Positive control" },
        { id: "p3_a2", label: "p3_a2", p: 3, alpha: 2.0, phase: "Frozen", role: "Negative control" },
        { id: "p5_a1", label: "p5_a1", p: 5, alpha: 1.0, phase: "Frozen", role: "Negative control" }
      ],
      sunsetLedger: {
        total: 166,
        retired: 78,
        active: 88,
        oneKill: 87,
        zeroKill: 1,
        retiredDeRange: "DE-0386..DE-0651",
        latestDe: "DE-0663",
        oopModels: 10,
        stageBreakdown: [
          { label: "Retired (Pattern #18)", count: 78, color: "#D55E00" },
          { label: "Active (1 kill, paused)", count: 87, color: "#E69F00" },
          { label: "Active (0 kills)", count: 1, color: "#56B4E9" }
        ]
      },
      milestones668To677: [
        { id: "#668", title: "Odometer Isometry & Negative-Moment Elevation", keyFormula: "O(log(q/q_0)) elevation => Q1; full-wrap k <= B-1 policy independence", status: "Unconditional non-closing" },
        { id: "#669", title: "Ultrametric Coifman-Fefferman & (CV_0)/(WD_eps)", keyFormula: "(CV_0)/(WD_eps) => Q1; C=1 anchor-band; LTE coarse annihilation", status: "Unconditional non-closing" },
        { id: "#670", title: "Rank-1 Odometer Pullback & KP Duality", keyFormula: "Pure-Jensen no-go; Hensel shear; tau gap lower bounds", status: "Unconditional non-closing" },
        { id: "#671", title: "All-alpha Tree-Doubling & Sharp Jensen Defect", keyFormula: "[2/7, 11/7] all alpha in (0,1]; c_min = 3(2^a-1)2^(-6a) (= 3/64 at a=1)", status: "Unconditional non-closing" },
        { id: "#672", title: "Bellman Hellmann-Feynman & Green-Kubo", keyFormula: "d^2/da^2 log R_sigma(a) Poisson-martingale variance identity", status: "Unconditional non-closing" },
        { id: "#673", title: "Tropical Max-Min MPG & Double-Shift Reduction", keyFormula: "k_trop(p, B+1) <= k_trop(p, B); k_trop(3, 2) = 2; 1/p core ratio", status: "Unconditional non-closing" },
        { id: "#674", title: "Aff(Z/p^k Z) Conductor-Raising Fourier Cocycle", keyFormula: "d/ds log c_F(p,q,s)|_{s=1} = kp(p,q); p5_twin c_F(2) > 1 (L^2 div.)", status: "Unconditional non-closing" },
        { id: "#675", title: "Simultaneous Sublevel-Set Intersection (R20-A)", keyFormula: "d^r branch-sum invariance; c_min-slack covering (no beta_r >= 1+eps)", status: "Unconditional non-closing" },
        { id: "#676", title: "Exact SubexpMin <=> Q1 Equivalence Bridge", keyFormula: "fekete_floor_one_iff_eventually_subexp_min_stat; p=7 falsifier", status: "Unconditional non-closing" },
        { id: "#677", title: "Spine-Tilt Invariance & Bulk Decoupling", keyFormula: "M_{M+1}/M_M = M_tilde_1 E_{Q_{M,q}}[Theta_q]; L^2 cascade tau(-q) > 0", status: "Unconditional non-closing" }
      ],
      decoupling677: {
        pBad: 0.01,
        cVal: 0.01,
        wHi: 1.01,
        eW2: 10099 / 10000,
        z2Cap: 20198 / 19901,
        tauSlope: Math.log(100)
      }
    },
    dualEigenmeasureCurves: {
      note: "Exact O(d_cyc) primal/dual Bellman solver in Node.js (eqErr <= 1.85e-11 across all rows; p3 B=4..13, p5 B=2..8; SB #677 exact Dirac-min analytical baseline with p_bad=0.01, c=0.01).",
      p3_a1: [
        { B: 4, rhoB: 0.771501, eqErr: 1.46e-13, tvHaar: 0.743471, hDim: 0.510645, d2Dim: 0.409976, maxAtom: 0.329498 },
        { B: 5, rhoB: 0.807270, eqErr: 1.24e-13, tvHaar: 0.788461, hDim: 0.558535, d2Dim: 0.476564, maxAtom: 0.181271 },
        { B: 6, rhoB: 0.830458, eqErr: 1.29e-13, tvHaar: 0.845390, hDim: 0.477627, d2Dim: 0.357564, maxAtom: 0.244124 },
        { B: 7, rhoB: 0.859508, eqErr: 1.69e-13, tvHaar: 0.814107, hDim: 0.633815, d2Dim: 0.554784, maxAtom: 0.043596 },
        { B: 8, rhoB: 0.874878, eqErr: 1.78e-13, tvHaar: 0.845311, hDim: 0.628316, d2Dim: 0.541259, maxAtom: 0.036522 },
        { B: 9, rhoB: 0.887195, eqErr: 1.82e-13, tvHaar: 0.863040, hDim: 0.640114, d2Dim: 0.550015, maxAtom: 0.021630 },
        { B: 10, rhoB: 0.898670, eqErr: 1.57e-13, tvHaar: 0.870093, hDim: 0.653855, d2Dim: 0.563773, maxAtom: 0.010003 },
        { B: 11, rhoB: 0.908822, eqErr: 1.73e-13, tvHaar: 0.880849, hDim: 0.655847, d2Dim: 0.556278, maxAtom: 0.006999 },
        { B: 12, rhoB: 0.917079, eqErr: 1.61e-13, tvHaar: 0.891143, hDim: 0.655030, d2Dim: 0.537477, maxAtom: 0.006890 },
        { B: 13, rhoB: 0.924924, eqErr: 1.70e-11, tvHaar: 0.896062, hDim: 0.668277, d2Dim: 0.550867, maxAtom: 0.004209 }
      ],
      p3_a150: [
        { B: 4, rhoB: 0.536448, eqErr: 5.51e-14, tvHaar: 0.810123, hDim: 0.410465, d2Dim: 0.309752, maxAtom: 0.448636 },
        { B: 5, rhoB: 0.583159, eqErr: 1.18e-13, tvHaar: 0.857538, hDim: 0.466341, d2Dim: 0.384719, maxAtom: 0.273894 },
        { B: 6, rhoB: 0.605805, eqErr: 1.34e-13, tvHaar: 0.924972, hDim: 0.364368, d2Dim: 0.271419, maxAtom: 0.355685 },
        { B: 7, rhoB: 0.656781, eqErr: 1.68e-13, tvHaar: 0.890141, hDim: 0.532725, d2Dim: 0.453243, maxAtom: 0.093884 },
        { B: 8, rhoB: 0.682592, eqErr: 1.67e-13, tvHaar: 0.921874, hDim: 0.520171, d2Dim: 0.447718, maxAtom: 0.052763 },
        { B: 9, rhoB: 0.701837, eqErr: 1.80e-13, tvHaar: 0.925431, hDim: 0.561066, d2Dim: 0.488694, maxAtom: 0.025720 },
        { B: 10, rhoB: 0.717754, eqErr: 1.58e-13, tvHaar: 0.938747, hDim: 0.548711, d2Dim: 0.465768, maxAtom: 0.029236 },
        { B: 11, rhoB: 0.732170, eqErr: 1.42e-13, tvHaar: 0.948127, hDim: 0.542592, d2Dim: 0.454822, maxAtom: 0.022677 },
        { B: 12, rhoB: 0.744430, eqErr: 1.84e-13, tvHaar: 0.956374, hDim: 0.540765, d2Dim: 0.443322, maxAtom: 0.019242 },
        { B: 13, rhoB: 0.756874, eqErr: 1.85e-11, tvHaar: 0.960721, hDim: 0.550893, d2Dim: 0.455178, maxAtom: 0.010390 }
      ],
      p5_twin: [
        { B: 2, rhoB: 0.344530, eqErr: 9.31e-14, tvHaar: 0.865401, hDim: 0.179162, d2Dim: 0.108249, maxAtom: 0.828537 },
        { B: 3, rhoB: 0.412580, eqErr: 1.22e-13, tvHaar: 0.866135, hDim: 0.326847, d2Dim: 0.201216, maxAtom: 0.592971 },
        { B: 4, rhoB: 0.545742, eqErr: 1.08e-13, tvHaar: 0.885627, hDim: 0.390486, d2Dim: 0.236977, maxAtom: 0.439028 },
        { B: 5, rhoB: 0.647034, eqErr: 1.57e-13, tvHaar: 0.906092, hDim: 0.510045, d2Dim: 0.408582, maxAtom: 0.103900 },
        { B: 6, rhoB: 0.698595, eqErr: 1.63e-13, tvHaar: 0.915778, hDim: 0.543167, d2Dim: 0.432117, maxAtom: 0.068989 },
        { B: 7, rhoB: 0.733423, eqErr: 1.71e-13, tvHaar: 0.929853, hDim: 0.562139, d2Dim: 0.436931, maxAtom: 0.045627 },
        { B: 8, rhoB: 0.766377, eqErr: 1.66e-11, tvHaar: 0.937194, hDim: 0.583067, d2Dim: 0.452227, maxAtom: 0.026908 }
      ],
      p5_a085: [
        { B: 2, rhoB: 0.225608, eqErr: 7.85e-14, tvHaar: 0.888751, hDim: 0.112332, d2Dim: 0.060502, maxAtom: 0.903126 },
        { B: 3, rhoB: 0.264946, eqErr: 1.09e-13, tvHaar: 0.901306, hDim: 0.249175, d2Dim: 0.143277, maxAtom: 0.694098 },
        { B: 4, rhoB: 0.376861, eqErr: 1.52e-13, tvHaar: 0.925905, hDim: 0.283027, d2Dim: 0.160355, maxAtom: 0.576235 },
        { B: 5, rhoB: 0.489041, eqErr: 1.78e-13, tvHaar: 0.935259, hDim: 0.441362, d2Dim: 0.336647, maxAtom: 0.194412 },
        { B: 6, rhoB: 0.539934, eqErr: 1.75e-13, tvHaar: 0.946904, hDim: 0.468904, d2Dim: 0.369817, maxAtom: 0.083839 },
        { B: 7, rhoB: 0.575707, eqErr: 1.60e-13, tvHaar: 0.958771, hDim: 0.479861, d2Dim: 0.364446, maxAtom: 0.081166 },
        { B: 8, rhoB: 0.612221, eqErr: 1.69e-11, tvHaar: 0.965004, hDim: 0.508307, d2Dim: 0.394950, maxAtom: 0.039519 }
      ],
      sb677: [
        { B: 2, tvHaar: 1 - 1 / 6, hDim: 0, d2Dim: 0 },
        { B: 4, tvHaar: 1 - 1 / 54, hDim: 0, d2Dim: 0 },
        { B: 6, tvHaar: 1 - 1 / 486, hDim: 0, d2Dim: 0 },
        { B: 8, tvHaar: 1 - 1 / 4374, hDim: 0, d2Dim: 0 },
        { B: 10, tvHaar: 1 - 1 / 39366, hDim: 0, d2Dim: 0 },
        { B: 12, tvHaar: 1 - 1 / 354294, hDim: 0, d2Dim: 0 },
        { B: 13, tvHaar: 1 - 1 / 1062882, hDim: 0, d2Dim: 0 }
      ]
    }
  };

  /* Exact precomputed frontier datasets from plot_code/req_figures/ + v1.82.0 + SB #752 */
  var FRONTIER_V173 = {"req06":{"M":[8,9,10,11,12,13,14,15,16,17,18,19],"h2":[169,415,968,2178,4715,9739,18895,34631,58252,87663,118550,138363],"h3":[22,48,90,175,335,565,831,1029,1182,1110,770,430],"dom3":[5,2,8,5,2,8,5,2,8,5,2,8],"extM":[19,20,21,22],"extH3":[430,183,43,12]},"req13":{"p3_K5_a1":[[3,1.2581,0.5806,0.5806],[4,1.2334,0.6917,0.7312],[5,1.2351,0.753,0.753],[6,1.2673,0.7888,0.7888],[7,1.4036,0.7995,0.7995],[8,1.3421,0.8322,0.8322],[9,1.3842,0.8462,0.8462],[10,1.4335,0.8567,0.8567],[11,1.443,0.8688,0.8688],[12,1.4688,0.8776,0.8776],[13,1.475,0.8865,0.8865],[14,1.4722,0.8948,0.8948]],"p3_inf_a1":[[3,1.2723,0.5759,0.5759],[4,1.1469,0.7133,0.7133],[5,1.1425,0.7715,0.7715],[6,1.1564,0.8073,0.8073],[7,1.1868,0.8305,0.8305],[8,1.1239,0.8595,0.8595],[9,1.1261,0.8749,0.8749],[10,1.1281,0.8872,0.8872],[11,1.1146,0.8987,0.8987],[12,1.0941,0.9088,0.9088],[13,1.078,0.9171,0.9171],[14,1.0511,0.9249,0.9249]],"p3_K5_a1355":[[3,1.8241,0.392,0.392],[4,1.8132,0.5467,0.5477],[5,2.0547,0.5891,0.5891],[6,2.2146,0.6309,0.6309],[7,2.4728,0.6467,0.6467],[8,2.4539,0.6933,0.6933],[9,2.5746,0.7139,0.7139],[10,2.7027,0.7297,0.7297],[11,2.795,0.7459,0.7459],[12,2.9098,0.7575,0.7575],[13,2.9977,0.7694,0.7694],[14,3.0703,0.7807,0.7807]],"p3_inf_a1355":[[3,1.8267,0.3911,0.3911],[4,1.8047,0.5488,0.5488],[5,1.9907,0.6019,0.6019],[6,2.1183,0.647,0.647],[7,2.3051,0.6707,0.6707],[8,2.263,0.7171,0.7171],[9,2.334,0.7407,0.7407],[10,2.4178,0.7582,0.7582],[11,2.4934,0.7733,0.7733],[12,2.5556,0.787,0.787],[13,2.6194,0.7985,0.7985],[14,2.659,0.8101,0.8101]],"p3_K5_a2":[[3,2.4721,0.176,0.176],[4,2.8084,0.2979,0.2979],[5,3.285,0.343,0.343],[6,3.7015,0.3831,0.3831],[7,4.2144,0.3979,0.3979],[8,4.4014,0.4498,0.4498],[9,4.7493,0.4723,0.4723],[10,5.0549,0.4945,0.4945],[11,5.3402,0.5145,0.5145],[12,5.6554,0.5287,0.5287],[13,5.9717,0.5406,0.5406],[14,6.2405,0.5542,0.5542]],"p3_inf_a2":[[3,2.4722,0.1759,0.1759],[4,2.8018,0.2996,0.2996],[5,3.2653,0.3469,0.3469],[6,3.6637,0.3894,0.3894],[7,4.1387,0.4088,0.4088],[8,4.2768,0.4654,0.4654],[9,4.5518,0.4942,0.4942],[10,4.8504,0.515,0.515],[11,5.1358,0.5331,0.5331],[12,5.4213,0.5482,0.5482],[13,5.708,0.5609,0.5609],[14,5.9598,0.5743,0.5743]],"aud_p3_K4_a1":[[3,2.4,0.2,0.2],[4,3.2,0.2,0.2],[5,4.0,0.2,0.2],[6,4.8,0.2,0.2],[7,5.6,0.2,0.2],[8,6.4,0.2,0.2],[9,7.2,0.2,0.2],[10,8.0,0.2,0.2],[11,8.8,0.2,0.4],[12,9.6,0.2,0.8497]],"aud_p3_K4_a2":[[3,2.8941,0.0353,0.0353],[4,3.8588,0.0353,0.0353],[5,4.8235,0.0353,0.0353],[6,5.7882,0.0353,0.0353],[7,6.7529,0.0353,0.0353],[8,7.7176,0.0353,0.0353],[9,8.6824,0.0353,0.0353],[10,9.6471,0.0353,0.0353],[11,10.6118,0.0353,0.1412],[12,11.5765,0.0353,1.156]],"p5_K12_twin":[[3,2.0616,0.3128,0.3128],[4,2.4248,0.3938,0.3938],[5,2.5283,0.4943,0.4943],[6,2.2681,0.622,0.622],[7,2.2826,0.6739,0.6739],[8,2.3176,0.7103,0.7103],[9,2.303,0.7441,0.7441]],"p5_inf_twin":[[3,1.9664,0.3445,0.3445],[4,2.3497,0.4126,0.4126],[5,2.2713,0.5457,0.5457],[6,2.1178,0.647,0.647],[7,2.1098,0.6986,0.6986],[8,2.1326,0.7334,0.7334],[9,2.1026,0.7664,0.7664]]},"req16":{"p3_a1":[[3,0.5793,0.7421,0.5518,0.2303,-0.3215],[4,0.6272,0.6303,0.3379,0.1858,-0.152],[5,0.6733,0.6432,0.2594,0.1192,-0.1402],[6,0.698,0.6145,0.2141,0.0972,-0.1169],[7,0.5922,0.6153,0.1858,0.0946,-0.0911],[8,0.7314,0.5645,0.1514,0.1123,-0.0391],[9,0.717,0.5452,0.1337,0.1241,-0.0096],[10,0.7206,0.5345,0.1197,0.122,0.0024],[11,0.7316,0.5248,0.1068,0.1246,0.0178],[12,0.7297,0.5154,0.0956,0.1273,0.0317],[13,0.727,0.5099,0.0866,0.1261,0.0396]],"p3_a1355":[[3,0.5396,0.6329,0.9388,0.4108,-0.528],[4,0.5408,0.4665,0.6,0.2919,-0.3081],[5,0.6194,0.5369,0.5077,0.1769,-0.3308],[6,0.6488,0.5051,0.4355,0.1371,-0.2984],[7,0.5347,0.518,0.3994,0.134,-0.2654],[8,0.6749,0.4572,0.3325,0.1453,-0.1872],[9,0.654,0.4309,0.3002,0.1727,-0.1275],[10,0.6745,0.4134,0.2768,0.1744,-0.1024],[11,0.6659,0.4099,0.2571,0.1751,-0.082],[12,0.6669,0.4049,0.2395,0.1807,-0.0588],[13,0.663,0.3989,0.225,0.1771,-0.0479]],"p3_a2":[[3,0.4553,0.5065,1.7377,0.8316,-0.9061],[4,0.6135,0.491,1.2055,0.3104,-0.8951],[5,0.5545,0.426,1.0586,0.2756,-0.783],[6,0.5394,0.4264,0.9432,0.1328,-0.8104],[7,0.4823,0.429,0.8946,0.1801,-0.7145],[8,0.6295,0.3605,0.7649,0.2226,-0.5423],[9,0.6016,0.336,0.7047,0.2357,-0.469],[10,0.6206,0.3245,0.6637,0.2375,-0.4261],[11,0.6032,0.3116,0.629,0.2515,-0.3776],[12,0.6125,0.3055,0.6011,0.258,-0.343],[13,0.5959,0.3051,0.5782,0.2481,-0.3301]],"p5_twin":[[3,0.2128,0.4941,1.0656,0.0882,-0.9774],[4,0.618,0.7021,0.8853,0.3796,-0.5058],[5,0.6779,0.7271,0.6056,0.4228,-0.1828],[6,0.6917,0.6041,0.4354,0.259,-0.1764],[7,0.7128,0.6083,0.3587,0.2142,-0.1445],[8,0.7212,0.6018,0.31,0.1811,-0.1289]],"p5_a1":[[3,0.0857,0.1818,1.8177,0.0551,-1.7626],[4,0.5353,0.481,1.6798,0.6523,-1.0275],[5,0.6058,0.5425,1.277,0.9466,-0.3305],[6,0.6624,0.4671,0.952,0.5589,-0.3932],[7,0.6504,0.4477,0.8339,0.4269,-0.4069],[8,0.6375,0.4461,0.7586,0.3587,-0.3999]]},"req17":{"p3_a1":[[3,7.924],[4,7.8204],[5,6.0879],[6,4.5514],[7,3.7504],[8,3.0511],[9,2.6787],[10,2.38],[11,2.1633],[12,1.9876],[13,1.8562]],"p3_a1355":[[3,15.7603],[4,9.1551],[5,7.654],[6,6.3005],[7,5.3837],[8,4.4973],[9,4.0137],[10,3.6256],[11,3.2994],[12,3.0506],[13,2.8411]],"p3_a150":[[3,16.5112],[4,9.3148],[5,8.1085],[6,6.9005],[7,6.0125],[8,5.0706],[9,4.466],[10,4.1279],[11,3.7589],[12,3.5018],[13,3.2659]],"p3_a2":[[3,18.5028],[4,10.242],[5,10.1025],[6,9.0739],[7,8.1777],[8,7.0536],[9,6.2642],[10,5.816],[11,5.4006],[12,5.0729],[13,4.7791]],"p5_twin":[[3,13.8372],[4,9.469],[5,6.7874],[6,5.5574],[7,4.6317],[8,4.032]],"p5_a0794":[[3,14.1844],[4,10.1645],[5,7.6533],[6,6.3095],[7,5.4118],[8,4.7769]],"p5_a085":[[3,14.3705],[4,10.3595],[5,7.8976],[6,6.6807],[7,5.7241],[8,5.0648]],"p5_a1":[[3,14.9801],[4,10.9127],[5,9.1229],[6,7.5388],[7,6.6709],[8,5.8797]]},"req18":{"p3_a1":[[2,1.5702,0.0,0.0,0.0,null,null,null,null],[3,1.5474,0.4883,0.4206,0.3333,3.0,3.0,0.0,0.0],[4,1.4396,0.5837,0.5,0.5,2.25,2.6667,0.0,0.0],[5,1.4051,0.6622,0.5931,0.5708,2.6667,2.5556,0.0,0.0],[6,1.3646,0.7103,0.6488,0.6052,2.6154,2.3043,0.0,0.0435],[7,1.3332,0.7382,0.6837,0.6289,2.5694,2.2407,0.0,0.0741],[8,1.2946,0.7603,0.7073,0.6431,2.5052,2.1667,0.0365,0.0635],[9,1.2739,0.7771,0.7244,0.6439,2.507,1.9719,0.0419,0.1368],[10,1.2548,0.7907,0.7358,0.6364,2.4605,1.8265,0.0434,0.1667],[11,1.2408,0.8015,0.7417,0.5939,2.3649,1.2006,0.0632,0.3431],[12,1.2229,0.8109,0.7425,0.4918,2.2514,0.4989,0.0924,0.6814],[13,1.2096,0.8185,0.7383,0.3196,2.1115,0.1468,0.1308,0.8884],[14,1.1989,0.8242,0.7269,null,1.8778,0.0,0.1913,1.0],[15,1.1894,0.8285,0.7028,null,1.4909,null,0.3141,null],[16,1.1791,0.8314,0.658,null,0.9845,null,0.5128,null]],"p3_a2":[[2,2.4221,0.3155,0.3155,0.0,null,null,null,null],[3,2.4753,0.5436,0.5436,0.5436,2.5,3.0,0.0,0.0],[4,2.2332,0.6817,0.6817,0.6817,2.8333,2.8333,0.0,0.0],[5,2.2151,0.7655,0.7328,0.7328,2.65,2.65,0.0,0.0],[6,2.1396,0.8053,0.8007,0.7709,3.0,2.6786,0.0,0.0],[7,2.0603,0.8287,0.8281,0.8224,2.8061,3.0,0.0,0.0],[8,1.9725,0.8567,0.8453,0.8439,2.7787,2.8047,0.0,0.0],[9,1.9147,0.8742,0.8674,0.8576,2.9501,2.7698,0.0,0.0],[10,1.888,0.8844,0.8829,0.8674,2.908,2.7251,0.0,0.0],[11,1.8662,0.8977,0.8916,0.8862,2.841,2.9584,0.0,0.0004],[12,1.8199,0.9072,0.898,0.8955,2.8042,2.8491,0.0,0.0],[13,1.7848,0.9131,0.9102,0.9017,2.9748,2.8076,0.0001,0.0001],[14,1.7572,0.9206,0.9162,0.9061,2.8873,2.7694,0.0,0.0],[15,1.7315,0.9265,0.9203,0.9154,2.8499,2.9296,0.0,0.0008],[16,1.7056,0.9303,0.9265,0.9204,2.9351,2.8593,0.0001,0.0003]],"p5_twin":[[2,1.3568,0.2153,0.0,0.0,null,null,null,null],[3,1.4588,0.4966,0.403,0.2871,4.0,3.0,0.0,0.0],[4,1.5001,0.6107,0.5383,0.4574,3.7143,3.25,0.0,0.0],[5,1.4711,0.6763,0.6049,0.5297,3.6562,3.1579,0.0,0.0],[6,1.4214,0.7178,0.6488,0.5722,3.6462,3.2113,0.0077,0.0563],[7,1.3865,0.7487,0.6782,0.5938,3.654,3.0159,0.0114,0.0797],[8,1.3605,0.7703,0.6972,0.6085,3.5913,2.9963,0.0264,0.1194],[9,1.3279,0.7857,0.7099,0.6153,3.5276,2.8515,0.0473,0.1445],[10,1.3043,0.7969,0.7176,0.6174,3.4279,2.7244,0.0687,0.1877]]},"req19":{"p3_a1":[[4,-0.334,-1.332,-4.161,-10.469,-23.327,3.919],[5,-0.318,-1.298,-4.052,-9.849,-21.13,1.873],[6,-0.304,-1.212,-3.729,-9.057,-20.458,1.857],[7,-0.302,-1.202,-3.666,-8.929,-20.42,1.812],[8,-0.304,-1.206,-3.658,-8.712,-19.394,1.602],[9,-0.303,-1.199,-3.625,-8.673,-18.994,1.452],[10,-0.304,-1.203,-3.652,-8.782,-19.562,1.354],[11,-0.303,-1.2,-3.643,-8.776,-19.726,1.206],[12,-0.303,-1.2,-3.647,-8.784,-19.836,1.09],[13,-0.303,-1.199,-3.644,-8.785,-19.732,0.978],[14,-0.302,-1.198,-3.643,-8.776,-19.666,0.858],[15,-0.302,-1.198,-3.642,-8.783,-19.708,0.766],[16,-0.302,-1.197,-3.641,-8.773,-19.687,0.685]],"p3_a2":[[4,-1.583,-4.988,-12.552,-27.868,-58.342,17.584],[5,-1.405,-4.278,-10.015,-21.176,-43.474,8.747],[6,-1.221,-3.864,-9.91,-23.387,-51.117,15.644],[7,-1.23,-3.918,-10.387,-24.868,-54.856,15.102],[8,-1.216,-3.482,-8.289,-19.926,-45.456,13.277],[9,-1.199,-3.372,-7.568,-17.321,-39.027,11.838],[10,-1.218,-3.526,-8.285,-19.02,-42.549,13.818],[11,-1.216,-3.581,-8.585,-20.525,-47.49,15.92],[12,-1.219,-3.591,-8.807,-23.105,-57.119,15.869],[13,-1.218,-3.652,-8.91,-21.618,-52.256,15.495],[14,-1.216,-3.656,-9.126,-22.824,-55.386,15.538],[15,-1.217,-3.677,-9.106,-21.911,-52.541,15.428],[16,-1.214,-3.65,-8.866,-21.671,-53.182,15.553]],"p5_twin":[[4,-0.013,-0.375,-2.807,-9.328,-22.373,8.089],[5,-0.032,-0.624,-4.478,-14.239,-33.991,9.733],[6,-0.062,-0.806,-5.381,-16.982,-40.489,5.549],[7,-0.071,-0.811,-5.138,-16.503,-40.088,2.696],[8,-0.072,-0.8,-5.009,-16.225,-40.616,2.914],[9,-0.072,-0.799,-4.964,-15.98,-40.345,3.024],[10,-0.073,-0.797,-4.926,-15.664,-38.651,2.701]]},"req20":{"p3_a1":[[2,0.090909,0.6742,2.7726,0.9048,0.9365],[3,0.101946,0.647092,2.6542,0.797,0.9375],[4,0.12637,0.594762,2.431,0.8278,1.0],[5,0.134149,0.543984,2.3685,0.8403,1.0],[6,0.140721,0.496947,2.3184,0.8809,0.986],[7,0.14519,0.455765,2.2856,0.9233,0.9832],[8,0.147119,0.419874,2.2717,0.9576,0.9832],[9,0.148007,0.388507,2.2654,0.9694,0.9828],[10,0.148572,0.360716,2.2614,0.9799,0.9832],[11,0.149148,0.335776,2.2573,0.9878,0.9849],[12,0.149429,0.313386,2.2553,1.0,0.9849],[13,0.149732,0.293138,2.2532,1.0,0.9851],[14,0.149871,0.274808,2.2522,1.0,0.9852],[15,0.149965,0.258126,2.2515,null,null]],"p3_a150":[[2,0.021033,0.795519,4.1589,0.7323,0.9714],[3,0.021959,0.788747,4.1155,0.5748,0.9714],[4,0.024692,0.772167,3.9975,0.5899,1.0],[5,0.025114,0.754268,3.9805,0.5955,1.0],[6,0.02543,0.736148,3.9679,0.6093,0.9946],[7,0.025578,0.719662,3.962,0.6362,0.9932],[8,0.025619,0.704767,3.9604,0.6775,0.9933],[9,0.025628,0.691413,3.9601,0.6942,0.9934],[10,0.025631,0.679444,3.96,0.7209,0.9931],[11,0.025637,0.668593,3.9597,0.7507,0.9944],[12,0.025638,0.658828,3.9597,0.7786,0.9943],[13,0.025639,0.649966,3.9597,0.8066,0.9942],[14,0.025639,0.641945,3.9596,0.8328,0.9942],[15,0.025639,0.634647,3.9596,null,null]],"p3_a2":[[2,0.004878,0.863911,5.5452,0.7978,0.9883],[3,0.004954,0.862177,5.5297,0.6361,0.9883],[4,0.005264,0.857515,5.469,0.6087,0.9941],[5,0.005287,0.852265,5.4646,0.5827,1.0],[6,0.005304,0.846788,5.4614,0.4679,0.9982],[7,0.005309,0.841756,5.4604,0.4942,0.9979],[8,0.00531,0.837194,5.4602,0.5044,0.9973],[9,0.00531,0.833123,5.4602,0.5497,0.9972],[10,0.00531,0.829534,5.4602,0.5169,0.9976],[11,0.00531,0.826356,5.4602,0.4984,0.9979],[12,0.00531,0.82358,5.4602,0.5029,0.9979],[13,0.00531,0.821147,5.4602,0.5104,0.9976],[14,0.00531,0.81903,5.4602,0.5439,0.9975],[15,0.00531,0.817185,5.4602,null,null]],"p5_twin":[[2,0.00238,0.932199,7.2189,0.9175,0.9975],[3,0.002492,0.878702,7.1727,0.8761,0.9975],[4,0.009557,0.807135,5.821,0.8829,0.9986],[5,0.016432,0.747171,5.1566,0.9004,0.9904],[6,0.019414,0.697346,5.0939,0.932,0.9933],[7,0.020327,0.655719,5.0556,0.9583,0.992],[8,0.022758,0.618511,4.9394,0.9789,0.9923],[9,0.026254,0.585788,4.7946,0.9928,0.9903]],"p5_a1":[[2,5.5e-05,0.986733,11.0904,0.7806,0.9998],[3,5.6e-05,0.97258,11.078,0.7092,0.9998],[4,0.000247,0.952287,9.5979,0.6855,0.9999],[5,0.000559,0.936326,8.4665,0.6935,0.9969],[6,0.000668,0.92301,8.2972,0.7012,0.9979],[7,0.000679,0.912771,8.2328,0.7113,0.9946],[8,0.000712,0.903939,8.1965,0.7268,0.9921],[9,0.000729,0.896554,8.1336,0.7453,0.9905]]},"sb707":{"rayleigh":0.886227,"regimes":{"p3_a1":{"M":11,"jMax":11,"rawD":43.79,"capD":1.3,"rawW":371.48,"capW":11.58,"satTop":0.8606,"rawSatTop":0.8721,"capE1":0.9905},"p3_a150":{"M":11,"jMax":53,"rawD":319.7,"capD":9.57,"rawW":2960.43,"capW":94.73,"satTop":0.8812,"rawSatTop":0.8821,"capE1":0.6082},"p3_a2":{"M":11,"jMax":143,"rawD":1094.03,"capD":27.19,"rawW":10338.64,"capW":287.19,"satTop":0.8841,"rawSatTop":0.9044,"capE1":0.2564},"p3_sb677_iid":{"M":10,"jMax":516,"rawD":191.74,"capD":74.36,"rawW":1461.36,"capW":563.43,"satTop":0.8876,"rawSatTop":0.8864,"capE1":0.0409},"p5_twin":{"M":7,"jMax":17,"rawD":47.41,"capD":3.66,"rawW":282.68,"capW":22.45,"satTop":0.8796,"rawSatTop":0.8796,"capE1":0.8838},"p5_a1":{"M":7,"jMax":31,"rawD":201.26,"capD":14.46,"rawW":1325.77,"capW":97.47,"satTop":0.8852,"rawSatTop":0.8819,"capE1":0.4512},"p5_sb677_iid":{"M":6,"jMax":43,"rawD":34.52,"capD":25.4,"rawW":172.36,"capW":127.21,"satTop":0.8865,"rawSatTop":0.8855,"capE1":0.1197}}},"v182":{"ptFixedBarrier":[{"label":"Nashida r8","c":0.0000035061,"mult":1.0,"ref":"Baseline"},{"label":"PT #331 Rat.","c":0.005,"mult":1426.1,"ref":"1/200"},{"label":"PT #331 Tier 1","c":0.00528988,"mult":1508.8,"ref":"33/(9000 ln 2)"},{"label":"PT #332 Rat.","c":0.014,"mult":3993.0,"ref":"7/500"},{"label":"PT #332 Tier 2","c":0.0146489,"mult":4178.1,"ref":"132/(13000 ln 2)"},{"label":"PT #332 Sup.","c":0.01668149,"mult":4757.8,"ref":"(1-h_2)/3"},{"label":"PT #337 W108","c":0.05004447,"mult":14273.38,"ref":"1-h_2(1/log2 3)"}],"abChernoff748":[{"label":"(3,2)","h":0.320852,"subHalf":true},{"label":"(3,3)","h":0.357919,"subHalf":true},{"label":"(3,4)","h":0.359134,"subHalf":true},{"label":"(3,inf)","h":0.359194,"subHalf":true},{"label":"(4,2)","h":0.550711,"subHalf":false},{"label":"(4,3)","h":0.708746,"subHalf":false},{"label":"(4,inf)","h":0.728754,"subHalf":false},{"label":"(inf,inf)","h":0.949956,"subHalf":false}],"sb752Metrics":{"gammaH2":1.673118,"sb752Witness74":[303,357],"sb752Witness85":[957,957],"wall2Coeff":"1/40"}}};

  /* 2026-12-31 Consolidated Landscape, Wall 2 Race, Wall 3 Closure, SB #748 Grid & 5-Foil Stress Cases */
  var LANDSCAPE_2026 = {
    rigourQuadrant: [
      { id: "ours", label: "Our Corpus (1,101 decls)", group: "ours", x: 3.35, y: 3.15, r: 16, detail: "762 SB + 339 PT (v1.87.0), 0 axioms, 32 Challenge.lean contracts (20 SB Core + 6 SB Atlas [6/6 CI] + 6 PT)", ref: "v1.87.0 (SB #752-#762, PT #335-#339)" },
      { id: "eljaouhari", label: "El Jaouhari ('26)", group: "lean_ext", x: 2.75, y: 1.85, r: 15, detail: "4,268 Lean files: CLOSED classical Wall 3 (p=3,a=1) & linear c_0 X/a", ref: "zenodo:23377671 / 24143728" },
      { id: "banthia", label: "Banthia (3,248 files)", group: "lean_ext", x: 2.65, y: 2.55, r: 12, detail: "Local density 1/2^414,806 in (N/3,N) & B^{-1/312} fixed-cutoff descent", ref: "banthia2026-density-local" },
      { id: "lau", label: "Lau / Axiom Math", group: "lean_ext", x: 2.95, y: 2.35, r: 11, detail: "Lean v4.35 comparator-verified pos. density 1/2^{2^{2^163}}", ref: "aiXiv:2610.00249v2" },
      { id: "nashida", label: "Nashida (GGM)", group: "lean_ext", x: 2.45, y: 2.20, r: 10, detail: "Lean 4 fixed-barrier 3.51e-6 & generalised C_{p,q,r} maps", ref: "zenodo:22986670 / 22986677" },
      { id: "morris", label: "Morris (Tao 2022)", group: "lean_ext", x: 2.85, y: 2.05, r: 9, detail: "Lean v4.31 nanoda-checked Tao Prop 1.17 almost-boundedness", ref: "tao-collatz-lean" },
      { id: "tauber236", label: "Tauber post/236", group: "lean_ext", x: 2.55, y: 0.78, r: 9, detail: "Kernel-checked Lean 4 decide+kernel: no cycles m <= 89 (132 w/ 2^71)", ref: "rStation post/236" },
      { id: "rs498", label: "rStation 498 (0.07014)", group: "prose_ext", x: 0.85, y: 2.75, r: 12, detail: "Unformalised prose record c' = 0.07014 (6-win, Gowers U^3, Subspace)", ref: "rStation collatz_498" },
      { id: "rs448", label: "Avitia rStation 448", group: "prose_ext", x: 0.65, y: 2.42, r: 10, detail: "Effective prose fixed-barrier c' = 0.066554 via abc", ref: "rStation collatz_448" },
      { id: "rs146", label: "rStation 146 / 434", group: "prose_ext", x: 0.72, y: 1.72, r: 10, detail: "Prose weak-L^2 / linear collision energy (El Jaouhari Thm 4.2)", ref: "collatz_146 / 434" },
      { id: "rs422", label: "rStation 422 / 489", group: "prose_ext", x: 0.82, y: 1.40, r: 9, detail: "Prose tilted alpha<1 L^{1+eps} & 5x+1 lower exp >= s_*(5)", ref: "collatz_422 / 489" },
      { id: "post235", label: "post/235 Gowers U^inf", group: "prose_ext", x: 1.05, y: 3.12, r: 10, detail: "4-for-4 affine identity & U^inf ceiling 0.81906 D(B) (B_crit=3.8992)", ref: "rStation post/235" },
      { id: "rscloud", label: "r/collatz (513 papers)", group: "prose_ext", x: 0.45, y: 2.08, r: 19, detail: "94.3% non-Lean prose across 513 accepted papers & 236 forum posts", ref: "rstation-collatz-api" }
    ],
    fixedBarrierRace: {
      lean: [
        { label: "Nashida (Sep '26)", c: 0.0000035061, mult: 1.0, note: "First Lean 4 barrier" },
        { label: "Banthia (Lean 4)", c: 1 / 312, mult: (1 / 312) / 0.0000035061, note: "anotb/collatz-density-local (1/312)" },
        { label: "PT #331 (Tier 1)", c: 0.00528988, mult: 1508.8, note: "0 axioms, odd-c" },
        { label: "PT #332 (Tier 2)", c: 0.01668149, mult: 4757.8, note: "(1-h_2)/3 supremum" },
        { label: "PT #337 (Challenge)", c: 0.05004447, mult: 14273.38, note: "1st Lean 4 1-win Cramer (6-thm Challenge.lean)" }
      ],
      prose: [
        { label: "Younso (Dec '26)", c: 0.05004447, mult: 14273.38, note: "hexagon:2612.01860v1" },
        { label: "rStation 102", c: 0.052893, mult: 15086.0, note: "delta=1/14 super-linear" },
        { label: "Avitia rStation 448", c: 0.066554, mult: 18982.3, note: "Effective via abc" },
        { label: "rStation 498 (Rec.)", c: 0.07014, mult: 20005.1, note: "6-win + U^3 + Subspace (ineff.)" }
      ],
      cramer1Win: 0.05004447,
      lundbergCliff: 1.0,
      post235BCrit: 3.8992
    },
    posDensityRace: [
      { label: "Lau / Axiom Math", expr: "1 / 2^(2^(2^163))", towerDepth: 3.9, badge: "Lean 4 comp." },
      { label: "Banthia (156)", expr: "1 / 2^(2^(2^156))", towerDepth: 3.65, badge: "Lean 4" },
      { label: "Shoukat (360)", expr: "1 / 2^(2^360)", towerDepth: 2.85, badge: "Prose" },
      { label: "Banthia Local", expr: "1 / 2^414,806", towerDepth: 1.85, badge: "3,248 Lean" },
      { label: "El Jaouhari", expr: "c_0 X / a (linear)", towerDepth: 0.65, badge: "Lean (ineff.)" }
    ],
    wall3Closure: {
      klLadder: [
        { label: "Krasikov-Lag. '03", val: 0.84, kind: "prose" },
        { label: "Sharpe Lean", val: 0.8676, kind: "lean" },
        { label: "El Jaouhari K17", val: 0.8968, kind: "lean" },
        { label: "Our Bellman B=12", val: 0.917079, kind: "ours" },
        { label: "El Jaouhari '26", val: 1.0, kind: "closed" }
      ],
      oddPrimeQStar: [
        { p: 3, sStar: 1.0, qStar: 2.0, subL2: false, critical: true },
        { p: 5, sStar: 0.650919, qStar: 1.536290, subL2: true, critical: false },
        { p: 7, sStar: 0.373501, qStar: 2.677369, subL2: false, critical: false },
        { p: 11, sStar: 0.195852, qStar: 5.105896, subL2: false, critical: false },
        { p: 13, sStar: 0.157208, qStar: 6.360999, subL2: false, critical: false },
        { p: 17, sStar: 0.112126, qStar: 8.918538, subL2: false, critical: false },
        { p: 19, sStar: 0.097822, qStar: 10.22265, subL2: false, critical: false }
      ],
      p5TwinM13: {
        units: "976,562,500",
        minH13: 0.002205,
        stepRatios: [[11, 0.8136], [12, 0.8644], [13, 0.9359]],
        ms: [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
        minH: [0.4490987, 0.1424211, 0.0490108, 0.0179485, 0.0101358, 0.0076719, 0.0057684, 0.0043281, 0.0038846, 0.0033499, 0.0027254, 0.0023558, 0.0022049],
        ratios: [0.317127, 0.344126, 0.366215, 0.564716, 0.756911, 0.751887, 0.750312, 0.897530, 0.862354, 0.813577, 0.864387, 0.935945],
        sb755Floor: 0.316,
        sb754Factor: 14.99,
        de0664Base: 1.110172
      }
    },
    abGrid748: {
      As: [2, 3, 4, 5, 6, 7],
      Bs: [2, 3, 4, 5, 6, 7],
      exactMap: {
        "3,2": 0.3209, "3,3": 0.3579, "3,4": 0.3591, "3,5": 0.3592, "3,6": 0.3592, "3,7": 0.3592,
        "4,2": 0.5507, "4,3": 0.7087, "4,4": 0.7288, "4,5": 0.7288, "4,6": 0.7288, "4,7": 0.7288,
        "5,2": 0.65, "5,3": 0.80, "5,4": 0.85, "5,5": 0.86, "5,6": 0.86, "5,7": 0.86,
        "6,2": 0.70, "6,3": 0.85, "6,4": 0.90, "6,5": 0.91, "6,6": 0.92, "6,7": 0.92,
        "7,2": 0.73, "7,3": 0.88, "7,4": 0.92, "7,5": 0.93, "7,6": 0.94, "7,7": 0.94
      }
    },
    foilStressCases: [
      { id: "f1a_cyc", label: "3x - 1 @ {5, 17}", killedBy: ["sign_blind", "odd_c_cov"], note: "Real positive cycles; kills sign-symmetric & mod-2^L arguments (#614)." },
      { id: "f1a_aper", label: "3x - 1 @ 11025", killedBy: ["sign_blind", "fixed_sunit"], note: "Aperiodic foil overlapping 3x + 1 on single-cut & fixed-arity stats." },
      { id: "f1c_pos", label: "3x + 5 @ {19, 23}", killedBy: ["odd_c_cov"], note: "Positive-offset cycles (Open Problem II); survives pure mod-2^L tests." },
      { id: "f2_5x1", label: "5x + 1 @ {13, 17}", killedBy: ["fixed_sunit", "sign_blind"], note: "Divergent & cyclic Foil 2 map breaking fixed-arity S-unit/Subspace bounds." },
      { id: "post235", label: "4-for-4 B=4 Affine", killedBy: ["gowers_u"], note: "post/235: 4 T_0110 = 3 T_1001 + T_1010; caps iterated Gowers U^inf at B_crit=3.8992." }
    ]
  };

  /* Phase 16: Wall 1C Deep Figures exact verified dataset (from plot_code/wall1c_figures/) */
  var WALL1C_DEEP_FIGURES = {"fig1":{"tightRows":[{"S":4,"m":2,"c":"7","f":"7","r":1.0},{"S":5,"m":3,"c":"23","f":"23","r":1.0},{"S":6,"m":3,"c":"37","f":"37","r":1.0},{"S":7,"m":4,"c":"101","f":"119","r":0.8487},{"S":8,"m":5,"c":"319","f":"319","r":1.0},{"S":9,"m":5,"c":"431","f":"557","r":0.7738},{"S":10,"m":6,"c":"1357","f":"1519","r":0.8934},{"S":11,"m":6,"c":"1805","f":"2795","r":0.6458},{"S":12,"m":7,"c":"5095","f":"6805","r":0.7487},{"S":13,"m":8,"c":"14501","f":"15797","r":0.918},{"S":14,"m":8,"c":"21109","f":"29407","r":0.7178},{"S":15,"m":9,"c":"60191","f":"69749","r":0.863},{"S":16,"m":10,"c":"159181","f":"159181","r":1.0}],"cliffRows":[{"S":8,"m":5,"lS":7.6,"lF":8.0,"lX":4.58,"lW":30.0,"l5":3.16},{"S":19,"m":12,"lS":18.05,"lF":19.0,"lX":0.0,"lW":42.48,"l5":4.47},{"S":46,"m":29,"lS":43.7,"lF":46.0,"lX":8.13,"lW":55.24,"l5":5.81},{"S":65,"m":41,"lS":61.75,"lF":65.0,"lX":9.76,"lW":60.22,"l5":6.34},{"S":84,"m":53,"lS":79.8,"lF":84.0,"lX":0.0,"lW":63.92,"l5":6.73},{"S":149,"m":94,"lS":141.54,"lF":149.0,"lX":11.24,"lW":72.19,"l5":7.6},{"S":214,"m":135,"lS":203.29,"lF":214.0,"lX":10.61,"lW":77.41,"l5":8.15},{"S":485,"m":306,"lS":460.73,"lF":485.0,"lX":16.14,"lW":89.22,"l5":9.39}]},"fig2":{"gammaH2":1.674737,"domRows":[{"M":1,"L":38,"a2":52,"sb":23,"ar":11,"h2":1,"wu":7.05},{"M":2,"L":76,"a2":104,"sb":47,"ar":22,"h2":1,"wu":8.4},{"M":3,"L":114,"a2":156,"sb":71,"ar":33,"h2":1,"wu":9.18},{"M":4,"L":152,"a2":208,"sb":95,"ar":44,"h2":1,"wu":9.74},{"M":5,"L":190,"a2":260,"sb":119,"ar":55,"h2":1,"wu":10.18},{"M":6,"L":228,"a2":312,"sb":143,"ar":66,"h2":1,"wu":10.53},{"M":7,"L":266,"a2":364,"sb":167,"ar":77,"h2":1,"wu":10.83},{"M":8,"L":304,"a2":416,"sb":191,"ar":88,"h2":1,"wu":11.09}],"sb752M1":{"h2":1,"asc":11,"y":[35.58,36.17,36.75,35.75,36.34,36.92,35.92,36.51,37.09,36.09,36.68,37.26,36.26,36.85,37.43,36.43,37.02,37.6,36.6,37.19,37.77,36.77,37.36,37.94,36.94,37.53,38.11,37.11,37.7,38.28,37.28,37.87,38.45,37.45,38.04,37.04,37.62,36.62]},"foilNeg1At5":{"h2":1,"asc":13,"y":[2.32,2.81,3.32,2.32,2.81,3.32,2.32,2.81,3.32,2.32,2.81,3.32,2.32,2.81,3.32,2.32,2.81,3.32,2.32,2.81,3.32,2.32,2.81,3.32,2.32,2.81,3.32,2.32,2.81,3.32,2.32,2.81,3.32,2.32,2.81,3.32,2.32,2.81]},"champ703":{"h2":6,"asc":6,"y":[9.46,10.04,10.63,11.21,11.8,12.38,12.97,11.97,12.55,11.55,12.14,12.72,13.31,13.89,14.48,15.06,14.06,14.65,15.23,14.23,14.82,13.82,14.4,14.99,15.57,14.57,13.57,14.16,13.16,12.16,11.16,11.74,12.33,12.91,13.5,12.5,13.08,13.67]}},"fig3":{"bs":[1,2,3,4,5,6,7,8],"holder":[1.32,1.32,1.32,0.8602,0.8135,0.7773,0.7479,0.7233],"gowers":[1.26,1.26,1.26,0.81906,0.7695,0.7312,0.7003,0.6746],"bCritHolder":3.851,"bCritGowers":3.8992,"maxAffineErr":0.0,"exclusionFrontier":[{"label":"SB #748 (3,2)","bitsPerStep":0.3209,"kind":"lean_inf","note":"0-axiom Lean 4 (all m)"},{"label":"SB #748 (3,inf)","bitsPerStep":0.3592,"kind":"lean_inf","note":"0-axiom Lean 4 (all m)"},{"label":"SB #742 00-free","bitsPerStep":0.6942,"kind":"lean_inf","note":"Schlickewei-free all d"},{"label":"SB #752 h2<=c log L","bitsPerStep":0.72,"kind":"lean_inf","note":"111-free glide-epoch Wu"},{"label":"SB #621 2D Wedge","bitsPerStep":0.9284,"kind":"lean_inf","note":"Peak critical slice ent."},{"label":"Aperiodic Bulk","bitsPerStep":0.949956,"kind":"open","note":"Open cliff (+0.0216 bits)"}],"finiteRecords":[{"label":"Tauber post/236 (Lean)","val":"m <= 89 (132 w/ 2^71)"},{"label":"Bonam (Zenodo 25577054)","val":"m <= 136 (L >= 1.40e13)"},{"label":"Barina (2025)","val":"n <= 2^71 verified"}]},"fig4":{"c1":[[3.86573,0.134273],[3.94421,0.055794],[4.10116,0.101165],[4.41508,0.415083],[5.04292,0.042918],[4.06193,0.061925],[4.21888,0.218884],[4.5328,0.467198],[5.16064,0.160638],[4.45432,0.454323],[4.76824,0.23176],[5.39608,0.396076],[5.23912,0.239117],[5.86695,0.133047],[5.49663,0.191294],[4.2385,0.238504],[4.39546,0.395463],[4.70938,0.290619],[5.33722,0.337216],[4.6309,0.369099],[4.94482,0.055181],[5.57265,0.427345],[5.4157,0.415696],[6.04353,0.043532],[5.65359,0.014715],[4.98406,0.015941],[5.29798,0.297977],[5.92581,0.074188],[5.76885,0.231147],[6.39669,0.396689],[5.9675,0.338443],[6.47517,0.475169],[7.103,0.103004],[6.59534,0.044758],[4.90067,0.457388],[4.50337,0.496628],[4.66033,0.339669],[4.97425,0.025751],[5.60208,0.397915],[4.89577,0.104231],[5.20969,0.209687],[5.83752,0.162477],[5.68056,0.319436],[6.3084,0.3084],[5.88903,0.250153],[5.24893,0.248927],[5.56284,0.437155],[6.19068,0.190681],[6.03372,0.033722],[6.66156,0.338443],[6.20294,0.396689],[6.74004,0.259963],[7.36787,0.367872],[6.83078,0.309626],[5.05763,0.277744],[5.77866,0.221337],[6.09258,0.092581],[6.72042,0.279583],[6.56346,0.436542],[7.19129,0.191294],[6.67382,0.133047],[7.26977,0.269773],[7.89761,0.102391],[7.30166,0.160638],[5.37155,0.251993],[6.17597,0.042918],[6.77192,0.101165],[5.99939,0.311465],[5.29307,0.293072],[5.60699,0.39301],[6.23483,0.234825],[6.07787,0.077866],[6.7057,0.294298],[6.24218,0.352544],[5.64623,0.353771],[5.96015,0.039853],[6.58798,0.412017],[6.43102,0.431024],[7.05886,0.05886],[6.5561,0.000613],[7.13734,0.137339],[7.76517,0.234825],[7.18394,0.293072],[6.48988,0.489884],[7.11772,0.117719],[6.96076,0.03924],[7.5886,0.411404],[7.02698,0.469651],[7.66708,0.332925],[8.29491,0.294911],[7.65481,0.236665],[7.08584,0.296137],[7.73329,0.324954],[8.26303,0.089516],[8.36113,0.031269],[7.71367,0.090742],[7.55671,0.443286],[8.18455,0.184549],[8.89086,0.109135]],"cm1":[[14.81295,0.18705],[15.27338,0.273381],[16.19424,0.194245],[18.03597,0.035971],[15.96403,0.035971],[16.88489,0.115108],[18.72662,0.273381],[18.26619,0.266187],[20.10791,0.107914],[20.88489,0.129496],[17.0,0.0],[17.92086,0.079137],[19.76259,0.23741],[19.30216,0.302158],[21.14388,0.143885],[21.80576,0.093525],[21.3741,0.374101],[23.21583,0.215827],[23.64748,0.021583],[18.55396,0.122302],[19.47482,0.47482],[21.31655,0.316547],[20.85612,0.143885],[22.69784,0.302158],[23.18705,0.460432],[22.92806,0.071942],[24.76978,0.230216],[25.02878,0.467626],[25.25899,0.359712],[27.10072,0.100719]],"c5":[[19.32863,0.328633],[19.72103,0.27897],[20.50582,0.494175],[22.07541,0.075414],[25.21459,0.214592],[20.30963,0.309626],[21.09442,0.094421],[22.66401,0.33599],[25.80319,0.196812],[22.27161,0.271613],[23.8412,0.158798],[26.98038,0.01962],[26.19559,0.195586],[29.33476,0.334764],[27.48314,0.043532],[21.19252,0.19252],[21.97731,0.022685],[23.5469,0.453096],[26.68608,0.313918],[23.15451,0.154506],[24.7241,0.275904],[27.86327,0.136726],[27.07848,0.078479],[30.21766,0.217658],[28.26793,0.073574],[24.92029,0.079706],[26.48988,0.489884],[29.62906,0.370938],[28.84427,0.155733],[31.98345,0.016554],[29.83752,0.307787],[32.37584,0.375843],[35.51502,0.484979],[32.9767,0.223789],[24.50337,0.286941],[22.51686,0.483139],[23.30166,0.301655],[24.87124,0.128755],[28.01042,0.010423],[24.47885,0.478847],[26.04844,0.048437],[29.18761,0.187615],[28.40282,0.40282],[31.542,0.458001],[29.44513,0.250766],[26.24464,0.244635],[27.81422,0.185776],[30.9534,0.046597],[30.16861,0.168608],[33.30779,0.307787],[31.01471,0.016554],[33.70018,0.299816],[36.83936,0.160638],[34.15389,0.45187],[25.28817,0.388719],[28.89332,0.106683],[30.46291,0.462906],[33.60208,0.397915],[32.81729,0.18271],[35.95647,0.043532],[33.3691,0.334764],[36.34887,0.348866],[39.48804,0.488044],[36.50828,0.196812],[26.85776,0.259963],[30.87983,0.214592],[33.8596,0.494175],[29.99693,0.442673],[26.46536,0.465359],[28.03495,0.034948],[31.17413,0.174126],[30.38933,0.389332],[33.52851,0.47149],[31.21091,0.237278],[28.23115,0.231147],[29.80074,0.199264],[32.93991,0.060086],[32.15512,0.15512],[35.2943,0.294298],[32.7805,0.003066],[35.6867,0.313305],[38.82587,0.174126],[35.91968,0.465359],[32.44942,0.449418],[35.5886,0.411404],[34.8038,0.196199],[37.94298,0.05702],[35.13489,0.348253],[38.33538,0.335377],[41.47456,0.474555],[38.27406,0.183323],[35.42918,0.480687],[38.66646,0.37523],[41.31514,0.447578],[41.80564,0.156346],[38.56836,0.453709],[37.78357,0.216432],[40.92275,0.077253],[44.45432,0.454323]],"fh":[[5.0,-1,5,3,2],[17.0,-1,17,11,7],[19.0,5,19,5,3],[23.0,5,23,5,3]],"int3x1":0,"intFoil":4,"orbits":[{"label":"3x+1@27","group":"champ","length":70,"carryDensity":0.5857,"h2Density":0.1,"h2Count":7},{"label":"3x+1@703","group":"champ","length":108,"carryDensity":0.5741,"h2Density":0.1296,"h2Count":14},{"label":"3x+1@9663","group":"champ","length":118,"carryDensity":0.5593,"h2Density":0.0932,"h2Count":11},{"label":"3x+1@270271","group":"champ","length":130,"carryDensity":0.7,"h2Density":0.1538,"h2Count":20},{"label":"3x-1@5","group":"foil1a","length":48,"carryDensity":0.3333,"h2Density":0.0208,"h2Count":1},{"label":"3x-1@17","group":"foil1a","length":66,"carryDensity":0.3636,"h2Density":0.1818,"h2Count":12},{"label":"3x-1@11025","group":"foil1a","length":96,"carryDensity":0.6458,"h2Density":0.1146,"h2Count":11},{"label":"3x+5@19","group":"foil1c","length":60,"carryDensity":0.6,"h2Density":0.2,"h2Count":12},{"label":"3x+5@213","group":"foil1c","length":72,"carryDensity":0.5694,"h2Density":0.1667,"h2Count":12},{"label":"5x+1@13","group":"foil2","length":48,"carryDensity":0.4375,"h2Density":0.1458,"h2Count":7},{"label":"5x+1@17","group":"foil2","length":54,"carryDensity":0.4444,"h2Density":0.1481,"h2Count":8}]}};

  /* Phase 17: Irreducible Collatz Barrier Taxonomy (DE-0001..DE-0677, 15 traps + 657 DEs -> 12 Walls) */
  var IRREDUCIBLE_TAXONOMY = {
    sourceSummary: "15 traps (DE-0001..0015) + 657 DEs (DE-0016..0677) = 672 logged headings | 67 SB refs | 25 PT refs | 78/166 Wall 3 families RETIRED | 13 anti-treadmill patterns",
    epochs: [
      { range: "Traps #1..#15 & DE-0016..0050", traps: 15, des: 35, total: 50, color: "#64748B", theme: "Foundations, abc/Z_(6) ghosts, AF-0001..0007, sub-entropy (DE-0043), Regime-II (DE-0042)" },
      { range: "DE-0051..0150", traps: 0, des: 100, total: 100, color: "#0072B2", theme: "Wall 1A/1B Fourier, Mellin L^4 halos, carry coupling, Euclidean vs. Z_2 mismatch" },
      { range: "DE-0151..0280", traps: 0, des: 130, total: 130, color: "#D55E00", theme: "50/50 Parseval equipartition, Poisson variance floor, soliton phantoms, 000-free spikes" },
      { range: "DE-0281..0385", traps: 0, des: 105, total: 105, color: "#E69F00", theme: "Regime-B h_min = 2 carry chains, S-units, automata/transducers, Wall 2 & Kirchhoff" },
      { range: "DE-0386..0542", traps: 0, des: 152, total: 152, color: "#0EA5E9", theme: "Wall 3 Q1 Bellman ladders, SB #677 cascade blindness, REQ-01..19, odometer/Fejer" },
      { range: "DE-0543..0649", traps: 0, des: 107, total: 107, color: "#009E73", theme: "Remote Waves 1-86, post-El Jaouhari audit, odd-prime p = 5, Wall 1C obstructions" },
      { range: "DE-0650..0677", traps: 0, des: 28, total: 28, color: "#CC79A7", theme: "Flagships 1-3: beyond-Cramer 2-window obstructions, subcritical p = 3, p = 5" }
    ],
    twelveWalls: [
      {
        num: "I",
        id: "wall-tax-1",
        cluster: "Wall 1",
        badgeColor: "#0072B2",
        title: "Sign-Reflection & Odd-c Symmetry (3x - 1 / 3x + 5)",
        mechanism: "Conjugation x -> -x maps positive 3x - 1 orbits to negative 3x + 1 orbits; residue laws, Fourier decay, and uniform atom floors hold identically for 3x - 1 (cycles {1, 5, 17}) and 3x + 5 (cycles {19, 23, 187, 347}).",
        anchors: "SB #614, SB #615, PT #303, PT #337 foil witnesses, El Jaouhari OffsetLawsStatement, Trap #6, AF-0004, rStation post/22, post/95",
        killTest: "Verify the exact lemma FAILS on 3x - 1 (5, 17) AND 3x + 5 (19, 23).",
        atlasWall: "ALL",
        atlasQuery: "3x-1",
        targetTab: "wall1"
      },
      {
        num: "II",
        id: "wall-tax-2",
        cluster: "Wall 1",
        badgeColor: "#0072B2",
        title: "Exact Emptiness vs. Statistical Averaging (Poisson Variance Floor)",
        mechanism: "Statistical equidistribution saturates at codimension O(log L / log log L), while Collatz requires exact count 0 where mu << 1. Any L^2 translation-variance bound obeys mu(1 - mu) <= winVar and cannot separate 0 from 1.",
        anchors: "SB #612, DyadicShellNaturalDensity.sparseDyadicUnion, Trap #3, DE-0183, DE-0219, DE-0324, DE-0336",
        killTest: "Ask whether the inequality still allows 1 exceptional integer out of 2^k.",
        atlasWall: "Wall 1A",
        atlasQuery: "Poisson",
        targetTab: "wall1"
      },
      {
        num: "III",
        id: "wall-tax-3",
        cluster: "Wall 1",
        badgeColor: "#0072B2",
        title: "50/50 Re/Im Parseval Equipartition & Top-3.63% Mellin Halo",
        mechanism: "Every strictly positive probability weight on C_L splits Fourier energy 50.00% / 50.00% between Re and Im, capping unsigned Cauchy-Schwarz bounds at 0.47498 L. L^4 Mellin clears 96.374% (vs. 96.693% CS ceiling), leaving the top 3.63% composite a*3^v halo and 000-free DE-0267 spikes (3^{m_min - 4}).",
        anchors: "SB #595, SB #614, SB #615, SB #696, SB #733, Trap #13, DE-0017, DE-0219, DE-0267, DE-0563",
        killTest: "Check whether absolute values |hat(f)| are taken before cancelling phases across a*3^v rays.",
        atlasWall: "Wall 1B",
        atlasQuery: "Parseval",
        targetTab: "wall1"
      },
      {
        num: "IV",
        id: "wall-tax-4",
        cluster: "Wall 1",
        badgeColor: "#0072B2",
        title: "Rational Z_(6) Ghosts, Soliton Phantoms & Convex LP/SDP Leakage",
        mechanism: "Every parity word with 3^m < 2^S admits an exact periodic rational orbit in Z_(6) (wEvader65 at (65, 41)). Finite-box degree-r LP/SDP, [0, 1] Newman, [0, 2] trit, and local memoryless relaxations admit fractional stationary phantoms (2/3 soliton notch, AF-0005, AF-0006).",
        anchors: "SB #617, Traps #1, #8, #10, #11, #14, AF-0001, AF-0005, AF-0006, DE-0016",
        killTest: "Screen against F3 (wEvader65) and F8/F9 fractional phantoms (collatz-tier3-phantom-sdp-gate).",
        atlasWall: "ALL",
        atlasQuery: "Soliton",
        targetTab: "phase"
      },
      {
        num: "V",
        id: "wall-tax-5",
        cluster: "Wall 1",
        badgeColor: "#0072B2",
        title: "Dirichlet Convergent Wall (kappa >= 1) & Entropy-Capacity Chasm (2^{0.949956 S})",
        mechanism: "Irrationality of log_2 3 forces |S log 2 - m log 3| < (log 3)/S along odd convergents (capping Baker/Wu bounds at x_min <= poly(S)). Meanwhile C_L holds ~2^{0.949956 S} words, defeating sub-entropy subclass carving ([1/d, 0.94996]), Regime-I polynomial-box assumptions, and power-rate Fourier decay.",
        anchors: "TwoLogWuPadeKappa9, SB #539, SB #550, SB #596, DE-0042, DE-0043, Patterns #5, #11, #12",
        killTest: "Check whether the bound handles full entropy H_2(log_3 2) = 0.949956 and super-polynomial x_max >> S^14.",
        atlasWall: "ALL",
        atlasQuery: "DE-0043",
        targetTab: "phase"
      },
      {
        num: "VI",
        id: "wall-tax-6",
        cluster: "Wall 1",
        badgeColor: "#0072B2",
        title: "Regime-B Linear-Arity Carry Chains (h_min = 2) & Transducer Blow-Up",
        mechanism: "Typical aperiodic strict-ballot words contain ~0.241 L short carry-coupled h_min = 2 runs. Fixed-arity S-unit, Subspace Theorem, and Zsigmondy bounds fail as arity grows linearly in L, and adaptive/finite-state carry transducers blow up as 4^K along extremal paths.",
        anchors: "SB #620-#622, SB #696, SB #742-#751, SB #761, DE-0247, DE-0254, DE-0326, DE-0652..DE-0663",
        killTest: "Test directly on 111-free / h_min = 2 carry-coupled words with Theta(L) alternating runs.",
        atlasWall: "Wall 1C",
        atlasQuery: "DE-0254",
        targetTab: "phase"
      },
      {
        num: "VII",
        id: "wall-tax-7",
        cluster: "Wall 1",
        badgeColor: "#0072B2",
        title: "Pure Modular & Local-Congruence Blindness (mod 2^k, mod 3^N, mod q | D)",
        mechanism: "Every k-bit parity pattern occurs uniquely mod 2^k (Terras bijection, defeating pointwise adaptive policies); pure mod 3^N closed loops admit trivial [2]^N prepending; and primes q | (2^S - 3^m) collapse the return map to a shift z -> z + c (mod q).",
        anchors: "Traps #2, #5, #7, #12, OddCShaikParityAndAffineBase.parityCodeC_bijective, DE-0018, rStation collatz_208",
        killTest: "Confirm the proof couples real positivity (x_j >= 1) non-modularly across both base 2 and base 3.",
        atlasWall: "ALL",
        atlasQuery: "mod",
        targetTab: "wall1"
      },
      {
        num: "VIII",
        id: "wall-tax-8",
        cluster: "Wall 2",
        badgeColor: "#D55E00",
        title: "Fixed-Barrier Cramer-Lundberg Cliff (c' = 0.050044 / 0.07014 << 1)",
        mechanism: "Pairing uniform predecessor floors c_0 X / a with K N_0^{-c'} X excludes cycles only for c' > 1 (PT #323, theta_* = 1 root). Pushing past the 1-window ceiling 0.05004447 (PT #337) hits un-excised quartic power-of-3 mass (73.99% on 26 powers +-3^r, 0.04853 < c'_0), Coset-Parseval satellite floors (PT #339), and the 4-for-4 / Gowers U^inf ceiling (B_crit = 3.8992 < 4, stalling prose at 0.07014).",
        anchors: "PT #323, PT #335-#339, DE-0670..DE-0677, rStation collatz_498, post/235",
        killTest: "Never log c' > 1 conditional reductions as frontier yield; check power-of-3 / satellite dominance before coding.",
        atlasWall: "Wall 2",
        atlasQuery: "DE-0677",
        targetTab: "wall3"
      },
      {
        num: "IX",
        id: "wall-tax-9",
        cluster: "Wall 3",
        badgeColor: "#009E73",
        title: "Abstract L^2/BMO/Martingale Blindness (SB #677 Mandelbrot Cascade)",
        mechanism: "Global L^2-boundedness, Log-BMO, Coifman-Fefferman A_inf, spine-tilt renewal invariance, and self-convolution regularity allow measure-zero exponentially cold leaves (rho_* < 1, d_max = 5.1918 in SB #677).",
        anchors: "SB #677, SB #692, SB #702, SB #704-#706, DE-0386..DE-0542, 78/166 retired Wall 3 families",
        killTest: "Test every Wall 3 mechanism on SB #677 (det1 and iid) and frozen controls (p3_a2, p5_a1).",
        atlasWall: "Wall 3",
        atlasQuery: "SB #677",
        targetTab: "wall3"
      },
      {
        num: "X",
        id: "wall-tax-10",
        cluster: "Wall 3",
        badgeColor: "#009E73",
        title: "Amenable Aff(Z_p) Norm-1 & Odometer Rayleigh sqrt(pi)/2 Wall",
        mechanism: "Metabelian amenability of Aff(Z_p) drives single-slice L^2 operator norms to 1 on Folner wave packets (SB #735, JMDJYS Thm 1.6), while phase-discarding l^1 Fejer/Wiener sums on full-period T_d odometers saturate at the complex-Gaussian Rayleigh constant sqrt(pi)/2 ~ 0.8862 and diverge exponentially.",
        anchors: "SB #707, SB #708, SB #735, DE-0539, DE-0540, JMDJYS Theorem 1.6, rStation post/194",
        killTest: "Check whether sliced L^2 norms hit 1 on Folner packets or l^1 sums lock at sqrt(pi)/2.",
        atlasWall: "Wall 3",
        atlasQuery: "Rayleigh",
        targetTab: "wall3"
      },
      {
        num: "XI",
        id: "wall-tax-11",
        cluster: "Wall 3",
        badgeColor: "#009E73",
        title: "Post-El Jaouhari Off-Central KL Blow-Up & Unique p = 5 L^2-Blowup Wall",
        mechanism: "El Jaouhari's central (p = 3, alpha = 1) box-packing picks up exp(d * D_KL(alpha)) > 1 for every alpha != 1 (1.11017^d on p5_twin). Subcritical p = 3 hits alpha = log_2(3/2) min-entropy and fibre-oscillation floors (> 2/(1 + z) > 1), while p = 5 is the unique odd prime with q_*(p) < 2 (p < 3 + 2 sqrt(2)), breaking L^2 smoothness while SB #754 proves mod-25 coarse-bulk non-shielding.",
        anchors: "SB #729, SB #731, SB #732, SB #752-#760, DE-0664..DE-0669, rStation collatz_420/422/489/491",
        killTest: "Condition on fixed total s when testing alpha != 1 and never assume L^2 boundedness on p = 5.",
        atlasWall: "Wall 3",
        atlasQuery: "DE-0664",
        targetTab: "wall3"
      },
      {
        num: "XII",
        id: "wall-tax-12",
        cluster: "External",
        badgeColor: "#CC79A7",
        title: "Prime-Power, Short-Progression & Euclidean-Carry Mismatches (External Tools)",
        mechanism: "Off-the-shelf theorems fail structurally at prime powers and binary carries: Eberhard-Varju (2021) skips density-0 families {3^k}, {5^k}; Breuillard-Varju (2019) and Di Benedetto et al. (2020) / BGK are prime-field only (DE-0615 nested subring trap, s = O(log q) << q^delta); Maynard (2019) l^1 Riesz products break under carry coupling and PT #339; Shmerkin/Wu (2019) x2/x3 flattening is qualitative and Euclidean-carry-blind.",
        anchors: "DE-0057, DE-0229, DE-0605, DE-0615, PT #339, 2026-12-31 Phase-0 paper-first kills",
        killTest: "Check exact modulus hypotheses (prime vs. p^k), progression length (O(log q) vs. q^delta), and carry coupling before quoting external theorems.",
        atlasWall: "ALL",
        atlasQuery: "EXT-",
        targetTab: "atlas"
      }
    ],
    breakthroughSpecs: [
      {
        id: "bt-wall1c",
        title: "1. Wall 1C (Positive Cycles)",
        badge: "OPEN | NO 2015-2026 THEOREM",
        tone: "orange",
        body: "Must couple real integer positivity (x_j >= 1 at every step of the orbit) directly to +1 carry propagation across Theta(L) carry-coupled h_min = 2 runs without factoring through Baker/Rhin linear forms in log 2, log 3, unsigned Parseval/Mellin norms, or finite-box convex relaxations, while explicitly failing on 3x - 1 (5, 17), 3x + 5 (19, 23), and wEvader65 (Z_(6)).",
        buttonLabel: "Open Wall 1C Lab",
        targetTab: "phase"
      },
      {
        id: "bt-wall2",
        title: "2. Wall 2 (Divergent Orbits / Fixed-Barrier Closure)",
        badge: "OPEN | 14x-20x CLIFF",
        tone: "orange",
        body: "Crossing from density-1 to universal convergence via the El Jaouhari-Mazur-Lundberg pincer requires pushing c' past 1.000 (a 14x to 20x leap past the 0.07014 prose / 0.050044 Lean frontier and past post/235's B_crit = 3.8992 Gowers U^inf ceiling), OR proving non-covariant global integrality without statistical averaging (Wall II).",
        buttonLabel: "Open Wall 2 Race Lab",
        targetTab: "wall3"
      },
      {
        id: "bt-wall3",
        title: "3. Open Wall 3 Sequels (High-Yield Un-Scooped Frontier)",
        badge: "TRACTABLE | WALL XI ONLY",
        tone: "teal",
        body: "Unlike full Collatz, the post-El Jaouhari odd-prime and subcritical questions (F2-A subcritical p = 3 uniform atom floors and F2-B decisive p = 5 p5_twin Q1 verdict) are cleanly isolated behind Wall XI alone and represent genuine, tractable open mathematics.",
        buttonLabel: "Open Wall 3 Sequels Lab",
        targetTab: "wall3"
      }
    ]
  };

  /* Phase 18: v1.87.0 Flagship Showcase & 32 Pure-Mathlib Challenge.lean Contracts */
  var FLAGSHIP_SHOWCASE = {
    phase4Curves: [
      { p: 3, alphaKP: 1.355091, sStar: 1.0, alphaCrit: 0.584963, qStar: 2.0 },
      { p: 5, alphaKP: 0.794222, sStar: 0.650919, alphaCrit: 0.321928, qStar: 1.536290 },
      { p: 7, alphaKP: 0.563799, sStar: 0.373501, alphaCrit: 0.222392, qStar: 2.677369 },
      { p: 11, alphaKP: 0.357425, sStar: 0.195852, alphaCrit: 0.137504, qStar: 5.105896 },
      { p: 13, alphaKP: 0.302217, sStar: 0.157208, alphaCrit: 0.115477, qStar: 6.360999 },
      { p: 17, alphaKP: 0.230932, sStar: 0.112126, alphaCrit: 0.087463, qStar: 8.918538 },
      { p: 19, alphaKP: 0.206579, sStar: 0.097822, alphaCrit: 0.078003, qStar: 10.222650 }
    ],
    fourRegimes: [
      { id: "p3_a1", label: "p3_a1 (3, 1.00)", p: 3, alpha: 1.0, phase: "unfrozen", status: "CLOSED (El Jaouhari '26)", note: "Classical Wall 3 Q1 closed externally; SB #760 bridge verified." },
      { id: "p5_twin", label: "p5_twin (5, 0.651)", p: 5, alpha: 0.650919, phase: "unfrozen", status: "OPEN (Flagship 2)", note: "Unique odd prime with q_*(5)=1.536 < 2 (L^2 blow-up, SB #731)." },
      { id: "p3_a2", label: "p3_a2 (3, 2.00)", p: 3, alpha: 2.0, phase: "frozen", status: "Frozen control", note: "Forced rho_* < 1 negative control (#650, Challenge Thm 19)." },
      { id: "p5_a1", label: "p5_a1 (5, 1.00)", p: 5, alpha: 1.0, phase: "frozen", status: "Frozen control", note: "Forced rho_* < 1 negative control (#625/#650, Challenge Thm 19)." },
      { id: "p3_a150", label: "p3_a150 (3, 1.50)", p: 3, alpha: 1.50, phase: "subcritical_650", status: "#650 control", note: "Above alpha_KP(3) = 1.3551; bulk collapses onto pole hairs." },
      { id: "p5_a085", label: "p5_a085 (5, 0.85)", p: 5, alpha: 0.85, phase: "subcritical_650", status: "#650 control", note: "Above alpha_KP(5) = 0.7942; frozen negative control." }
    ],
    p5TwinFrontier: {
      unitsAtM13: "976,562,500",
      ms: [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
      minH: [0.4490987, 0.1424211, 0.0490108, 0.0179485, 0.0101358, 0.0076719, 0.0057684, 0.0043281, 0.0038846, 0.0033499, 0.0027254, 0.0023558, 0.0022049],
      ratios: [0.317127, 0.344126, 0.366215, 0.564716, 0.756911, 0.751887, 0.750312, 0.897530, 0.862354, 0.813577, 0.864387, 0.935945],
      sb755Floor: 0.316,
      sb762Floor: 0.632,
      sb754Factor: 14.99,
      de0664Base: 1.110172,
      qStar5: 1.536290,
      cutoff3Plus2Sqrt2: 3 + 2 * Math.sqrt(2)
    },
    fixedBarrierLadder: [
      { label: "Nashida r8", c: 0.0000035061, kind: "lean", ref: "zenodo:22986670" },
      { label: "Banthia 1/312", c: 1 / 312, kind: "lean", ref: "collatz-density-local" },
      { label: "PT #331 Tier 1", c: 0.00528988, kind: "ours", ref: "OddCTier1 (0 axioms)" },
      { label: "PT #332 Tier 2", c: 0.01668149, kind: "ours", ref: "OddCTier2 (0 axioms)" },
      { label: "PT #337 (Challenge)", c: 0.05004447, kind: "challenge", ref: "PostTaoChallenge (4/4 local)" },
      { label: "Avitia collatz_448", c: 0.066554, kind: "prose", ref: "rStation 448 (abc, prose)" },
      { label: "rStation 498", c: 0.07014, kind: "prose", ref: "rStation 498 (Subspace, prose)" },
      { label: "Lundberg Cliff", c: 1.0, kind: "cliff", ref: "PT #323 cycle threshold" }
    ]
  };

  var CHALLENGE_CONTRACTS = {
    meta: {
      sb: {
        file: "stern-brocot-delta2-cycles/lean4/Challenge.lean",
        namespace: "CollatzChallenge",
        count: 20,
        tiers: "Fast (4) + Full (16)",
        kernels: "6-kernel Linux CI --paranoid (4/4 local macOS)",
        axioms: "[propext, Quot.sound, Classical.choice]"
      },
      atlas: {
        file: "stern-brocot-delta2-cycles/lean4/AtlasChallenge.lean",
        namespace: "AtlasChallenge",
        count: 6,
        tiers: "Paper 2 Odd-Prime Spectral Atlas (6)",
        kernels: "5/5 local (Lean paranoid, lean4lean, nanoda, con-leche, Lean default; 30,171 decls, 87.2s) + 6-kernel Linux CI",
        axioms: "[propext, Quot.sound, Classical.choice]"
      },
      pt: {
        file: "post-tao-density-bridge/lean4/Challenge.lean",
        namespace: "PostTaoChallenge",
        count: 6,
        tiers: "PT #337 Fixed-Barrier (6)",
        kernels: "4/4 local (Lean paranoid, lean4lean, nanoda, Lean default; 57,851 decls, 899.51s) + 6-kernel Linux CI",
        axioms: "[propext, Quot.sound, Classical.choice]"
      }
    },
    contracts: [
      { id: "pt-1", pkg: "PT", group: "posttao", tier: "PT #337", focus: "ladder", name: "collatz_fixed_barrier_rational_one_twentieth", shortName: "PT Thm 1: literal c' = 1/20", leanAnchor: "PT #337", statement: "Uniform-in-(N0, X) fixed-barrier power saving K * N0^{-1/20} * X (> 14,260x Nashida r8) for literal textbook 3n + 1.", signature: "theorem collatz_fixed_barrier_rational_one_twentieth : exists K > 0, forall N0 >= 1, X >= 1, |{N<=X : min orbit > N0}| <= K * N0^(-1/20) * X", targetTab: "wall3" },
      { id: "pt-2", pkg: "PT", group: "posttao", tier: "PT #337", focus: "ladder", name: "collatz_fixed_barrier_sharp_cramer_ceiling", shortName: "PT Thm 2: 0.050044 - eps", leanAnchor: "PT #337", statement: "First end-to-end 0-axiom Lean 4 proof reaching the exact 1-window Terras/Cramer ceiling c* = 1 - h_2(1/log_2 3) - eps (14,273x Nashida).", signature: "theorem collatz_fixed_barrier_sharp_cramer_ceiling : forall eps > 0, exists K > 0, forall N0 X, |{N<=X : min orbit > N0}| <= K * N0^(-(c* - eps)) * X", targetTab: "wall3" },
      { id: "pt-3", pkg: "PT", group: "posttao", tier: "PT #337", focus: "ladder", name: "odd_c_shortcut_fixed_barrier_rational_one_twentieth", shortName: "PT Thm 3: odd-c c' = 1/20", leanAnchor: "PT #337", statement: "Uniform rational exponent c' = 1/20 across every odd-c shortcut map with c >= 1 odd and 3 !| c.", signature: "theorem odd_c_shortcut_fixed_barrier_rational_one_twentieth : forall c odd (3 !| c), exists K > 0, forall N0 X, ncard <= K * N0^(-1/20) * X", targetTab: "wall3" },
      { id: "pt-4", pkg: "PT", group: "posttao", tier: "PT #337", focus: "ladder", name: "odd_c_shortcut_fixed_barrier_sharp_cramer_ceiling", shortName: "PT Thm 4: odd-c 0.050044 - eps", leanAnchor: "PT #337", statement: "Sharp Terras/Cramer 1-window ceiling c* - eps lifted unconditionally to every odd-c shortcut map (3 !| c).", signature: "theorem odd_c_shortcut_fixed_barrier_sharp_cramer_ceiling : forall c odd (3 !| c), forall eps > 0, exists K > 0, ncard <= K * N0^(-(c* - eps)) * X", targetTab: "wall3" },
      { id: "pt-5", pkg: "PT", group: "posttao", tier: "PT #337", focus: "ladder", name: "cramer_power_saving_ceiling_certified_bracket", shortName: "PT Thm 5: c* rational bracket", leanAnchor: "PT #336/#337", statement: "Pure-kernel rational enclosure 0.050044468 <= c* <= 0.050044476, confirming 1/20 < c* < 1/10 < 1.", signature: "theorem cramer_power_saving_ceiling_certified_bracket : 50044468/10^9 <= cStar /\\ cStar <= 50044476/10^9 /\\ 1/20 < cStar /\\ cStar < 1/10", targetTab: "wall3" },
      { id: "pt-6", pkg: "PT", group: "posttao", tier: "PT #337", focus: "ladder", name: "fixed_barrier_multi_foil_nonvacuity_witnesses", shortName: "PT Thm 6: multi-foil witnesses", leanAnchor: "PT #337", statement: "Literal non-vacuity and multi-foil separation: 3n+1 (1->4->2->1), 3n+5 (19, 23), 3n-1 (5), 5n+1 (13), and c=3 scaling.", signature: "theorem fixed_barrier_multi_foil_nonvacuity_witnesses : collatz 1 = 4 /\\ ... /\\ (shortcut 5)^[5] 19 = 19 /\\ (shortcut 5)^[5] 23 = 23", targetTab: "phase" },
      { id: "at-1", pkg: "ATLAS", group: "sb_atlas", tier: "Paper 2 Atlas", focus: "phase4", name: "odd_prime_l2_supercritical_iff_eq_five", shortName: "Atlas Thm 1: p=5 unique 3+2sqrt(2)", leanAnchor: "SB #731", statement: "Exact algebraic 3 + 2 sqrt(2) proof that p = 5 is the unique odd prime with L^2-supercritical twin-root measure (q_*(5) = 1.536 < 2).", signature: "theorem odd_prime_l2_supercritical_iff_eq_five (p : Nat) (hp : p.Prime) (hp3 : 3 <= p) : (1 < c2Twin p) <-> p = 5", targetTab: "wall3" },
      { id: "at-2", pkg: "ATLAS", group: "sb_atlas", tier: "Paper 2 Atlas", focus: "phase4", name: "odd_prime_syracuse_complex_hadamard_flatness", shortName: "Atlas Thm 2: Postnikov Hadamard", leanAnchor: "SB #752/#758", statement: "Exact all-M Postnikov stationary-phase complex-Hadamard flatness ||G_{M,c}^{(p)}(m', m)|| = 1/((p-1)p^{(M-2)/2}) and column isometry G^* G = p I.", signature: "theorem odd_prime_syracuse_complex_hadamard_flatness : forall p Artin-prim, M >= 2, ||G(m', m)|| = 1 / ((p - 1) * p^((M-2)/2))", targetTab: "wall3" },
      { id: "at-3", pkg: "ATLAS", group: "sb_atlas", tier: "Paper 2 Atlas", focus: "phase4", name: "odd_prime_aliasing_fibre_oscillation_and_artin_wieferich", shortName: "Atlas Thm 3: Artin & Wieferich 1093", leanAnchor: "SB #758/#759", statement: "Sharp aliasing threshold log_2((p+1)/(p-1)), exact floor(p/2) zero-sum fibre oscillation, 7 certified Artin primes, plus p=7, 17 and Wieferich 1093 obstructions.", signature: "theorem odd_prime_aliasing_fibre_oscillation_and_artin_wieferich : c2 < 1 <-> alpha < log_2((p+1)/(p-1)) /\\ Artin7 /\\ p7_p17_p1093", targetTab: "wall3" },
      { id: "at-4", pkg: "ATLAS", group: "sb_atlas", tier: "Paper 2 Atlas", focus: "phase4", name: "mandelbrot_cascade_l2_bounded_negative_moment_blowup", shortName: "Atlas Thm 4: SB #677 cascade barrier", leanAnchor: "SB #677", statement: "100% un-scooped formal counterexample: an L^2-bounded, Log-BMO, Coifman-Fefferman A_inf 3-adic Mandelbrot cascade still suffers negative-moment blowup (rho_* < 1).", signature: "theorem mandelbrot_cascade_l2_bounded_negative_moment_blowup : L2Bounded /\\ LogBMO /\\ Ainf /\\ (negMoment -> inf) /\\ rhoStar < 1", targetTab: "wall3" },
      { id: "at-5", pkg: "ATLAS", group: "sb_atlas", tier: "Paper 2 Atlas", focus: "p5twin", name: "p5_twin_pure_kernel_fekete_floor_and_alpha_max_lt_seven_fourths", shortName: "Atlas Thm 5: p5_twin floor (SB #762: 632/1000)", leanAnchor: "SB #755 / #762", statement: "Pure-kernel Fekete lower bound 316/1000 <= feketeKrasikovFloor 5 (s_*(5)) (alpha_max < 7/4, AtlasChallenge Thm 5), sharpened unconditionally in SB #762 (level B=6, 2,500-leaf tree) to 632/1000 and alpha_max < 9/7 (~1.2857).", signature: "theorem p5_twin_pure_kernel_fekete_floor_and_alpha_max_lt_seven_fourths : 316/1000 <= feketeFloor 5 s5 /\\ alphaMax < 7/4  [SB #762: 632/1000 & alphaMax < 9/7]", targetTab: "wall3" },
      { id: "at-6", pkg: "ATLAS", group: "sb_atlas", tier: "Paper 2 Atlas", focus: "phase4", name: "eljaouhari_syracuse_density_c_inv_twist_bridge_and_separation", shortName: "Atlas Thm 6: El Jaouhari c^-1 bridge", leanAnchor: "SB #760", statement: "Unconditional all-k, all-(3 !| c) definitional equivalence statSyracuseDensity 3 c 1 (k-1) r = ejDensity k (c^-1 * r) plus conditional MainTheoremA -> rho_* = 1.", signature: "theorem eljaouhari_syracuse_density_c_inv_twist_bridge_and_separation : forall k >= 1, 3 !| c, statDensity = ejDensity (c^-1 * r)", targetTab: "wall3" },
      { id: "sb-1", pkg: "SB", group: "sb_fast", tier: "Fast (1/4)", focus: "phase4", name: "christoffel_closed_form_monomial_mod_cycle_den", shortName: "SB Thm 1: Christoffel mod D", leanAnchor: "Fast Cone (7 files)", statement: "Closed-form single-monomial Christoffel congruence modulo 2^S - 3^A for coprime 1 <= A < S.", signature: "theorem christoffel_closed_form_monomial_mod_cycle_den (A S c r jStar : Nat) ... : ((3^A_r - 2^r) * christoffelSum) = ... [ZMOD (2^S - 3^A)]", targetTab: "wall1" },
      { id: "sb-2", pkg: "SB", group: "sb_fast", tier: "Fast (2/4)", focus: "ladder", name: "nonperiodic_shortcut_orbit_nineteen_twentieths_summable", shortName: "SB Thm 2: 19/20 orbit sum", leanAnchor: "#539 (7 files)", statement: "Uniform reciprocal (19/20)-power summability along every non-periodic shortcut orbit x_0 >= 1.", signature: "theorem nonperiodic_shortcut_orbit_nineteen_twentieths_summable : exists C > 0, forall x0 >= 1 injective, Summable (T^n x0)^(-19/20) /\\ sum <= C", targetTab: "wall1" },
      { id: "sb-3", pkg: "SB", group: "sb_fast", tier: "Fast (3/4)", focus: "phase4", name: "adjacent_swap_christoffel_effective_finiteness", shortName: "SB Thm 3: swap-(0,1) finite", leanAnchor: "Fast Cone (22 files)", statement: "Unconditional effective finiteness of adjacent-swap (0, 1) perturbed mechanical Christoffel cycle equations.", signature: "theorem adjacent_swap_christoffel_effective_finiteness : exists S0, forall A S c >= S0, wc 0 != wc 1 -> not ((2^S - 3^A) | wordSum)", targetTab: "wall1" },
      { id: "sb-4", pkg: "SB", group: "sb_fast", tier: "Fast (4/4)", focus: "phase4", name: "unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop", shortName: "SB Thm 4: gpf(2^S-3^A) -> inf", leanAnchor: "p-Adic Two-Log (35 files)", statement: "Unconditional p-adic two-logarithm proof that the greatest prime factor of 2^S - 3^A tends to infinity.", signature: "theorem unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop : forall B, exists S0, forall S >= S0, A >= 1, exists q prime > B, q | (2^S - 3^A)", targetTab: "wall3" },
      { id: "sb-5", pkg: "SB", group: "sb_wall1", tier: "Full (Wall 1)", focus: "ladder", name: "tao_remark_1_16_unconditional_natural_density_one", shortName: "SB Thm 5: Tao ND = 1", leanAnchor: "Full Cone (65 files)", statement: "Unconditional upgrade of Tao (2022) Remark 1.16 from logarithmic density 1 to natural density 1 for textbook 3n + 1.", signature: "theorem tao_remark_1_16_unconditional_natural_density_one (f : Nat -> Real) (hf : Tendsto f atTop atTop) : Tendsto (natDensity (< f n)) atTop (nhds 1)", targetTab: "wall3" },
      { id: "sb-6", pkg: "SB", group: "sb_wall1", tier: "Full (Wall 1)", focus: "ladder", name: "shortcut_cycle_kappa9_polynomial_min_bound", shortName: "SB Thm 6: Wu kappa=9 S^10", leanAnchor: "Wu Pade (82 files)", statement: "Unconditional Wu kappa = 9 polynomial minimum ceiling x_min <= (C_9 / 3) * S^10 for every positive periodic orbit.", signature: "theorem shortcut_cycle_kappa9_polynomial_min_bound : exists C9 > 0, forall S x_min, periodic -> x_min <= (C9 / 3) * S^10", targetTab: "phase" },
      { id: "sb-7", pkg: "SB", group: "sb_wall1", tier: "Full (Wall 1)", focus: "phase4", name: "shortcut_no_cycles_implies_textbook_collatz_no_nontrivial_cycles", shortName: "SB Thm 7: textbook reduction", leanAnchor: "Reduction Bridge", statement: "Absence of non-trivial shortcut cycles implies every positive textbook 3n + 1 cycle lies in {1, 2, 4}.", signature: "theorem shortcut_no_cycles_implies_textbook_collatz_no_nontrivial_cycles : (shortcut cycles in {1,2}) -> (collatz cycles in {1,2,4})", targetTab: "map" },
      { id: "sb-8", pkg: "SB", group: "sb_wall1", tier: "Full (Wall 1)", focus: "phase4", name: "sharp_k00_phase_transition_subcritical_and_converse", shortName: "SB Thm 8: #620 k_00 phase", leanAnchor: "SB #620", statement: "Exact closed-form two-sided k_00 phase transition at rho* ~ 0.0956425305 on unweighted strict-ballot words C_L.", signature: "theorem sharp_k00_phase_transition_subcritical_and_converse : (0.095642 < rhoCrit < 0.095643) /\\ expDecay /\\ polyConverse", targetTab: "phase" },
      { id: "sb-9", pkg: "SB", group: "sb_wall1", tier: "Full (Wall 1)", focus: "phase4", name: "sharp_2d_k00_k000_phase_transition_and_clumped_wedge", shortName: "SB Thm 9: #621 2D wedge", leanAnchor: "SB #621", statement: "Exact 2D (k_00, k_000) phase frontier Gamma* = 0, 3-binomial identity, and clumped wedge (0.11, 0.09) past #620.", signature: "theorem sharp_2d_k00_k000_phase_transition_and_clumped_wedge : card = choose3 /\\ 0.087700 < rho000 < 0.087701 /\\ clumpedWedge(0.11, 0.09)", targetTab: "phase" },
      { id: "sb-10", pkg: "SB", group: "sb_wall1", tier: "Full (Wall 1)", focus: "phase4", name: "unconditional_zero_axiom_blockcount_wu_floor_exclusion", shortName: "SB Thm 10: #622 block-count", leanAnchor: "SB #622", statement: "Zero-axiom alternating-run block-count Wu-floor exclusion (R(w) <= c log L) plus universal even 3-adic LTE.", signature: "theorem unconditional_zero_axiom_blockcount_wu_floor_exclusion : padicValNat 3 (2^r - 1) = 1 + padicValNat 3 r /\\ altRunExclusion", targetTab: "phase" },
      { id: "sb-11", pkg: "SB", group: "sb_kirch", tier: "Full (Wall 3)", focus: "phase4", name: "parametric_three_adic_kirchhoff_nilpotency_and_kakutani_threshold", shortName: "SB Thm 11: #623/#624 p=3 K", leanAnchor: "SB #623/#624", statement: "Universal p = 3 Kirchhoff r-step rank-1 nilpotency, odd-c conjugacy, L^2/Orlicz bounds, and Kakutani threshold log_2(3/2).", signature: "theorem parametric_three_adic_kirchhoff_nilpotency_and_kakutani_threshold : K^r f = lam^r * h * mean f /\\ L2 /\\ sSing = log(3/2)/log 2", targetTab: "wall3" },
      { id: "sb-12", pkg: "SB", group: "sb_kirch", tier: "Full (Wall 3)", focus: "p5twin", name: "general_prime_kirchhoff_nilpotency_dead_cosets_and_slope_dichotomy", shortName: "SB Thm 12: #625 all odd p", leanAnchor: "SB #625", statement: "All-odd-prime p >= 3 Kirchhoff rank-1 nilpotency, p = 7 dead cosets {3, 5, 6}, and p = 3 vs p >= 5 twin-root dichotomy.", signature: "theorem general_prime_kirchhoff_nilpotency_dead_cosets_and_slope_dichotomy : (forall p >= 3 odd prime, K^r = rank1) /\\ deadCosets7 /\\ sStarP", targetTab: "wall3" },
      { id: "sb-13", pkg: "SB", group: "sb_kirch", tier: "Full (Wall 3)", focus: "phase4", name: "truncated_subshift_kirchhoff_nilpotency_and_volume_obstruction", shortName: "SB Thm 13: #626 0^A-free", leanAnchor: "SB #626", statement: "Truncated 0^A-free 3-adic Kirchhoff nilpotency and sharp volume dichotomy (A <= 3 vs A >= 4 root s_*(A) -> 1).", signature: "theorem truncated_subshift_kirchhoff_nilpotency_and_volume_obstruction : K_trunc^r = rank1 /\\ (A in {1,2,3} < 1) /\\ (A >= 4 unique sStar)", targetTab: "wall3" },
      { id: "sb-14", pkg: "SB", group: "sb_kirch", tier: "Full (Wall 3)", focus: "p5twin", name: "general_prime_truncated_subshift_kirchhoff_dichotomy", shortName: "SB Thm 14: #627 (p, A) grid", leanAnchor: "SB #627", statement: "All-odd-prime truncated 0^A-free Kirchhoff dichotomy: A <= p strictly < 1 vs A >= p + 1 unique root s_*(p, A) in (0, 1).", signature: "theorem general_prime_truncated_subshift_kirchhoff_dichotomy : (A <= p -> lam < 1) /\\ (A >= p+1 -> exists! sStar) /\\ doubleDeadCosets", targetTab: "wall3" },
      { id: "sb-15", pkg: "SB", group: "sb_kirch", tier: "Full (Wall 3)", focus: "phase4", name: "general_prime_kakutani_corner_dichotomy_and_moment_phase", shortName: "SB Thm 15: #628 Kakutani", leanAnchor: "SB #628", statement: "Odd-prime Kakutani corner threshold s_sing(p) = log_2(p/(p-1)), A=1 Dirac bound (p-1)p^{r-1}, and moment-phase law.", signature: "theorem general_prime_kakutani_corner_dichotomy_and_moment_phase : sSing(p) = log(p/(p-1))/log 2 /\\ Phi(s,q) = lam(sq)/lam(s)^q", targetTab: "wall3" },
      { id: "sb-16", pkg: "SB", group: "sb_kirch", tier: "Full (Wall 3)", focus: "phase4", name: "macro_chain_resolvent_sherman_morrison_and_endpoint_lock", shortName: "SB Thm 16: Sherman-Morrison", leanAnchor: "SB #629", statement: "Macro-chain resolvent R = (I - A)^{-1}, Sherman-Morrison amplification law, r-step nilpotency, and endpoint lock.", signature: "theorem macro_chain_resolvent_sherman_morrison_and_endpoint_lock : mu_p(s) - 1 = (lam_p(s) - 1) / (1 - alpha_p(s)) /\\ endpointLock", targetTab: "wall3" },
      { id: "sb-17", pkg: "SB", group: "sb_kirch", tier: "Full (Wall 3)", focus: "phase4", name: "syracuse_step_algebra_subshift_resolvent_and_alt_centre_chain", shortName: "SB Thm 17: step algebra", leanAnchor: "SB #630", statement: "Syracuse (r+1)-nilpotent zero-mean ideal, 0^A-free resolvent, Bellman amplification, and (1^1, 2^M) exclusion.", signature: "theorem syracuse_step_algebra_subshift_resolvent_and_alt_centre_chain : bellmanAmp /\\ altCentreDual /\\ excl_1_2M", targetTab: "wall3" },
      { id: "sb-18", pkg: "SB", group: "sb_kirch", tier: "Full (Wall 3)", focus: "p5twin", name: "periodic_cross_prime_kirchhoff_and_multi_pair_pillai", shortName: "SB Thm 18: cross-prime Pillai", leanAnchor: "SB #631", statement: "Periodic contraction 1/(5 - 4 cos(2pi k/d)), composite cross-prime Kirchhoff collapse, and {2,3}-Pillai divisibility lock.", signature: "theorem periodic_cross_prime_kirchhoff_and_multi_pair_pillai : crossPrimeCollapse /\\ pillaiDualLock /\\ excl_1L_2_and_11_2M", targetTab: "wall3" },
      { id: "sb-19", pkg: "SB", group: "sb_kirch", tier: "Full (Wall 3)", focus: "p5twin", name: "odd_prime_subunit_collapse_and_above_sStar_krasikov_cutoff", shortName: "SB Thm 19: #649/#650 cutoff", leanAnchor: "SB #649/#650", statement: "Odd-prime sub-unit L^q collapse ceiling (p >= 5 < 39/40), all-alpha > s_*(p) Krasikov cutoff, and p = 3 alpha >= 3/2 freezing.", signature: "theorem odd_prime_subunit_collapse_and_above_sStar_krasikov_cutoff : p>=5 -> <39/40 /\\ forall alpha > sStar(p), cutoff /\\ p3_a32_freeze", targetTab: "wall3" },
      { id: "sb-20", pkg: "SB", group: "sb_kirch", tier: "Full (Wall 3)", focus: "phase4", name: "p3_kirchhoff_sandwich_and_haar_mutual_singularity_criterion", shortName: "SB Thm 20: #649/#650 TV->1", leanAnchor: "SB #649/#650", statement: "Exact p = 3, alpha = 1 [3/4, 3/2] Kirchhoff sandwich, TV -> 1 mutual singularity of sub-unit measures, and non-singularity iff.", signature: "theorem p3_kirchhoff_sandwich_and_haar_mutual_singularity_criterion : [3/4, 3/2] /\\ (mu<1 -> TV->1) /\\ (TV<=1-d -> mu=1)", targetTab: "wall3" }
    ]
  };

  root.DATA = {
    WALL1C_DEEP_FIGURES: WALL1C_DEEP_FIGURES,
    FRONTIER: FRONTIER,
    IRREDUCIBLE_TAXONOMY: IRREDUCIBLE_TAXONOMY,
    FLAGSHIP_SHOWCASE: FLAGSHIP_SHOWCASE,
    CHALLENGE_CONTRACTS: CHALLENGE_CONTRACTS,
    WALL_MAP_NODES: WALL_MAP_NODES,
    WALL_MAP_EDGES: WALL_MAP_EDGES,
    BARRIER_FAMILIES: BARRIER_FAMILIES,
    BARRIER_ENTRIES: BARRIER_ENTRIES,
    ORBIT_PRESETS: ORBIT_PRESETS,
    TMIN_TABLE: TMIN_TABLE,
    TWO_MAP_TRANSFER_DATA: TWO_MAP_TRANSFER_DATA,
    WALL3_FRONTIER_DATA: WALL3_FRONTIER_DATA,
    FRONTIER_V173: FRONTIER_V173,
    LANDSCAPE_2026: LANDSCAPE_2026,
    PHASE_LANDMARKS: PHASE_LANDMARKS,
    SOLVER_CLUES: SOLVER_CLUES,
    PAPER_GATE_QUESTIONS: PAPER_GATE_QUESTIONS
  };
})();
