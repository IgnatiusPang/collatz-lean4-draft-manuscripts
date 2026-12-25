/* Collatz Wall Observatory: Repository-Verified Data Atlas
 * Attaches to window.CollatzObservatory.DATA (classic non-module script, zero CDN).
 * Grounded in 915 = 667 + 248 Lean v4.36.0 declarations and DE-0001..DE-0385 + AF-0001..AF-0007.
 */
(function () {
  "use strict";

  var root = window.CollatzObservatory = window.CollatzObservatory || {};

  var ALPHA_BALLOT = Math.log(2) / Math.log(3);
  var RHO_620 = (Math.sqrt(ALPHA_BALLOT * (1 - ALPHA_BALLOT)) - (2 * ALPHA_BALLOT - 1)) /
    (1 + Math.sqrt(ALPHA_BALLOT / (1 - ALPHA_BALLOT)));

  var FRONTIER = {
    leanDeclTotal: 915,
    leanSbDecls: 667,
    leanPtDecls: 248,
    comparatorTheorems: 20,
    leanFilesTotal: 964,
    deTotal: 385,
    afTotal: 7,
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
    collatzClosed: false,
    auditDate: "2026-12-25",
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
      subtitle: "Natural density 1 for all f(n) -> inf",
      tag: "PT #220-#248",
      leanAnchors: ["UnconditionalNaturalDensityOne.lean", "OddCErgodicStoppingLawCore.lean", "OddCSubUnitSummabilityAndMahlerTailCore.lean", "OddCValleyExcessAndHighAltitudeExpulsionCore.lean", "OddCInfiniteBallotRayAndExactTailCore.lean", "OddCHarmonicPotentialAndValuationRunCore.lean"],
      summary: "Upgrades Tao (2022) logarithmic density to natural density 1 with explicit finite-N ergodic rates, odd-c transfers, #244 sub-unit power summability, #245 valley excess and (M, eta) cycle expulsion, #246 exact relative-excess tail identity with infinite all-horizon strict-ballot rays, #247 exact harmonic potential series, v_2(u_N + c) ascending-run lock, and > 41.5% all-K ascent-density floor, and #248 second-order harmonic identity, participation ratio > 3^m - 2^m, excursion locks, and mod-4/8 densities."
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
      subtitle: "Gamma* = 0; R(w) <= c log L killed",
      tag: "#620-#622",
      leanAnchors: ["SharpK00PhaseTransitionCore.lean", "Sharp2DK00K000PhaseTransitionCore.lean", "UnconditionalBlockCountWuFloorCore.lean"],
      summary: "Establishes the exact closed-form (k_00, k_000) phase boundary and the first zero-axiom block-count Wu-floor exclusion without Schlickewei."
    },
    {
      id: "red-kirch",
      kind: "reduction",
      col: 3,
      row: 1,
      title: "Odd-Prime Kirchhoff Theory",
      subtitle: "r-step nilpotency, Pillai & super-blocks",
      tag: "#623-#667",
      leanAnchors: ["KirchhoffOperatorNilpotencyCore.lean", "KrasikovPrimeDichotomyAndHaarSeparationCore.lean", "KrasikovHaarMutualSingularityCore.lean", "KrasikovConvolutionConductorRigidityCore.lean", "KrasikovWordConservationCycleDecayAndEnergyDivergenceCore.lean", "KrasikovBellmanPowerScalingCore.lean", "KrasikovDoobRankOneMixingAndDirichletEnergyCore.lean", "KrasikovDoobAdjointDonskerVaradhanAndFiberSummabilityCore.lean", "KrasikovDoobGeometricKernelAndThermodynamicFreeEnergyCore.lean"],
      summary: "Exact unified theory of K_{p,r}^(c,A)(s), two-map transfer (#647-#652), #653 Bellman/Fekete power scaling, #654-#657 strict finite-B power scaling & alpha = 81/100 cutoff, #658-#662 Kakutani spread proof & Doob h-transform quotient q_B = v_B / h_{B-1}, #663-#664 [3/5, 5/3] L^2 sandwich, rank-1 fiber mixing & Pinsker/KL ceiling, #665-#666 parameter-free adjoint M_B^{rev} & zero-gap Donsker-Varadhan, and #667 truncated-geometric kernel laws (H(M_B^{rev}) > log 3 vs < log 4 < log p) & thermodynamic free-energy split."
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
      subtitle: "50/50 Re/Im; 96.69% CS cap; DE-0267",
      tag: "OPEN",
      equation: "-sum_{r!=0} Im(W_hat(r)) Im(mu_hat(r)) >= mu(1^L) / 2 > 0",
      leanAnchors: ["#595 L4TwinParallelogramAndSingleSliceMellinCore", "#614 / #615 UnconditionalTreeExcisionLaplaceMalliavinAndSubshiftCore"],
      deIds: ["DE-0218", "DE-0219", "DE-0251", "DE-0266", "DE-0267", "DE-0274", "DE-0282", "DE-0289"],
      whyStalled: "Because Z_L^(+1) lies in 3 + 4Z and Z_L^(-1) lies in 1 + 4Z while 1^L anchors z_L^(-1)(1^L) = 1 inside [1, W), every strictly positive probability weight on C_L obeys exact 50/50 Re/Im Parseval equipartition. Unsigned CS stalls at 96.693% (top 3.63% composite a * 3^v rays) and 000-free words keep permanent DE-0267 boundary spikes.",
      clueSummary: "Inspect the signed imaginary pairing on composite a * 3^v rays without taking absolute values or Parseval norms first. Compare 00-free (decaying spikes) against 000-free (persistent spikes) to isolate the exact algebraic mechanism killing 3^(m_0 - 4) spikes."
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
      subtitle: "h_min = 2 (~0.241 L); #617 2/3 phantom",
      tag: "OPEN",
      equation: "h_min = 2 (u_j <= 8, r_j <= 6),   parity sum = (2L + 2) / 3 (#617)",
      leanAnchors: ["#617 TwoThirdsBitPolytopePhantomCore", "#618 BruhatTitsPgl2AndHashimotoBarrierCore", "#619 OrientedMatroidBlandMintyBarrierCore"],
      deIds: ["DE-0247", "DE-0254", "DE-0273", "DE-0280", "DE-0284", "DE-0301", "DE-0304", "DE-0318", "DE-0326", "DE-0341", "DE-0343"],
      whyStalled: "Real aperiodic 3x+1 champions sustain linearly many (~0.241 L) short h_min = 2 blocks overlapping 3x-1@11025 and 3x-23@4351. Local bit-polytopes, Lasserre-1/SA-2, oriented matroids, and Karr domains all admit #617's closed-form 2/3-stationary rational soliton-notch phantom, healing the -1 deficit in O(2^-(B - k)).",
      clueSummary: "Do not peel blocks one by one or use local fixed-K < B relaxations. Couple all ~0.241 L carries globally inside [6B, 21B] using a mechanism that demonstrably breaks odd-c scaling covariance and kills the 2/3 soliton notch."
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
      subtitle: "(2^S - 3^m) | C(w) as m ~ S -> inf",
      tag: "OPEN",
      equation: "x_0 = C(w) / (2^S - 3^m) in Z_{>0},   m ~ 0.63093 S -> inf",
      leanAnchors: ["#543 ParametricCheckpointSeamCollapseCore", "CoupledUnitPinchAndShiftIntegrality"],
      deIds: ["DE-0041", "DE-0168", "DE-0327", "DE-0335", "DE-0342"],
      whyStalled: "Every binary word w yields a valid rational periodic orbit C(w)/(2^S - 3^m) in Z[1/D]_+ matching local congruences and Archimedean bounds. Classic Diophantine hammers (abc, Vojta, p-adic Schanuel) control fixed-arity equations, not m-term sums with m -> infinity. Fast divergence also evades 3R - 1 deviation-cone packing (DE-0335).",
      clueSummary: "Test exact BigInt pseudo-cycles in the Seam2B workbench: look for global divisibility obstructions linking 2-adic carry alignment inside C(w) to the multiplicative order of 2 modulo prime factors of 2^S - 3^m."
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
      subtitle: "Free-energy split (#667): 3 routes to Q1; B=12 -> 0.9171",
      tag: "OPEN",
      equation: "log(1/rho_B) = (H_max(v_bar) - log 3 - H_rate) + phi_1(v_bar) (#667);  H_inf(1) - log 3 = log(4/3)",
      leanAnchors: ["#389, #421", "#623-#628 GeneralPrimeKakutaniCornerCore", "#634-#667 KrasikovDoobGeometricKernelAndThermodynamicFreeEnergyCore"],
      deIds: ["DE-0136", "DE-0141", "DE-0332", "DE-0334", "DE-0337", "DE-0344", "DE-0345", "DE-0357", "DE-0360", "DE-0362", "DE-0364", "DE-0367", "DE-0370", "DE-0371", "DE-0374", "DE-0375", "DE-0376", "DE-0377", "DE-0378", "DE-0379", "DE-0380", "DE-0381", "DE-0382", "DE-0383", "DE-0384", "DE-0385"],
      whyStalled: "Extended N1 ladder reaches mu_12 = 0.917079 (B(1 - mu_12) = 0.995, 1/B model R^2 = 0.9965), yet proving rho_B(3, 1) -> 1 (alpha_KL = 1) remains open. By #650 and #667, the Kahane-Peyriere threshold kpDerivP = log p - H_inf(alpha) splits frozen primes (p >= 5, alpha = 1: H_inf(1) = log 4 < log p) from unfrozen regimes (p = 3, alpha = 1: headroom log(4/3) = 0.2877; p = 5 left root s_*(5) = 0.6509). Both terms of #667's free-energy split shrink like ~0.5/B (0.237 -> 0.103 and 0.315 -> 0.111 over B = 2..5) with wrapped lifts collapsing to 7.80e-17 by B = 4. DE-0376..DE-0385 retire pointwise, greedy, deterministic, ergodicity, and TV <= 1 - delta shortcuts.",
      clueSummary: "Pursue one of three genuine routes exploiting H_inf(alpha) > log p: (1) Dual profinite rigidity on Z_3^x clashing the martingale small-value set E_M(mu_1) against additive-multiplicative entropy growth on sigma = gamma * tau; (2) Primal #666/#667 variational principle with a K-step Sinkhorn-balanced chain on Q_sigma; or (3) Desingularised Doob quotient q_B = v_B / h_{B-1} sub-exponential spread max q_B / min q_B = e^{o(B)}."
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

  /* Exact taxonomy summing to 385 DE entries (247 base + 42 post-#615 + 29 outside + 67 Wall1-3) */
  var BARRIER_FAMILIES = [
    { name: "Fourier, Mellin & Spectral", count: 84, color: "#0072B2", group: "DE-0001..0247" },
    { name: "Horizon & Meta-Treadmill", count: 45, color: "#64748B", group: "DE-0001..0247" },
    { name: "Post-#615 Rapid Triage (R1-R11)", count: 42, color: "#D55E00", group: "DE-0248..0289" },
    { name: "p-Adic, Carry & CRT", count: 39, color: "#009E73", group: "DE-0001..0247" },
    { name: "Outside Paradigms & Solvers", count: 29, color: "#CC79A7", group: "DE-0290..0318" },
    { name: "Two-Log, abc & S-Units", count: 25, color: "#E69F00", group: "DE-0001..0247" },
    { name: "Wall 1-3 Paper & Disjoint Audits", count: 67, color: "#56B4E9", group: "DE-0319..0385" },
    { name: "Lattices, Pade & Mahler", count: 15, color: "#0284C7", group: "DE-0001..0247" },
    { name: "Convex LP/SDP & Moments", count: 14, color: "#B45309", group: "DE-0001..0247" },
    { name: "Pseudorandomness & Entropy", count: 10, color: "#0F766E", group: "DE-0001..0247" },
    { name: "Ballot, Peeling & Transport", count: 9, color: "#9333EA", group: "DE-0001..0247" },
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
      why: "Theorem #615 proves exponential (39/40)^L boundary-spike decay on 00-free words, yet 000-free words immediately re-ignite persistent DE-0267 boundary spikes at r = 3^(m_0 - 4). Comparing these two tiny subshifts side by side strips away almost all combinatorial noise.",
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
      title: "Clue 4: Kill the 2/3-Stationary Soliton Notch Globally Across [6B, 21B]",
      wall: "Wall 1C",
      status: "Unlocks linear-horizon proofs",
      why: "Theorem #617 constructs an explicit closed-form 2/3-stationary rational phantom that passes every full-adder hull, mux hull, ballot inequality, and mod-3 lift, and DE-0326 shows bit-swap recombination escapes finite K = B windows. A real proof must forbid this wave globally via integrality or signed phase cancellation.",
      experiment: "Enable the #617 Soliton-Notch overlay beside a real champion orbit (3x+1@703) in the Phase & Carries tab to see why local carry-bit bounds cannot distinguish a genuine h_min = 2 chain from the 2/3 wave.",
      deepLink: { tab: "phase", landmark: "collatz-bulk", preset: "3x+1@703", showSoliton: true },
      buttonLabel: "Visualise #617 Soliton Notch"
    },
    {
      id: "clue-5",
      title: "Clue 5: Exploit H_inf(alpha) > log p Across the Three Genuine #667 Routes to Q1",
      wall: "Wall 2 & Wall 3",
      status: "Post-#667 Stage 1 core",
      why: "Lean #667 closes the exact thermodynamic free-energy identity log(1/rho_B) = (H_max(v_bar) - log 3 - H_rate) + phi_1(v_bar) and isolates kpDerivP = log p - H_inf(alpha) (p = 3 headroom log(4/3) = 0.2877 vs. frozen p >= 5). Both free-energy pieces shrink like ~0.5/B (0.237 -> 0.103 and 0.315 -> 0.111) while wrapped lifts drop to 7.80e-17 by B = 4. Three routes can close Q1: (1) Dual profinite rigidity on Z_3^x, (2) Primal K-step Sinkhorn-balanced chain on Q_sigma, and (3) Doob quotient q_B sub-exponential spread.",
      experiment: "In Wall 2 & 3, click experiment 7 (#664-#667 Doob, DV & free energy) to toggle p = 3 vs p = 5 live and inspect exact v_bar, phi_1, wrapped-lift decay, and kpDeriv1 = log p - log 4.",
      deepLink: { tab: "wall3", p: 3, r: 3, s: 1.0, A: "inf", c: 1, subFocus: "kirchhoff" },
      buttonLabel: "Inspect #658-#667 Free-Energy Lab"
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
      explain: "Any local LP, SDP, bit-polytope, or fixed-window K <= B relaxation lets a fake fractional 2/3 wave sneak right through.",
      failRef: "#617, #619, DE-0301 to DE-0304, DE-0318, DE-0326",
      failMsg: "Local bit-polytopes, fixed-rank CG/Balas, SA-2, and K <= B sliding windows all admit the 2/3-stationary phantom."
    },
    {
      id: "pg-arity",
      label: "Handles variable arity m ~ 0.63093 S with h_min = 2 (no finite-m bump or fixed dimension)",
      explain: "Classic Baker/abc/Schanuel tools handle a fixed number of terms, whereas Collatz carries grow linearly with trajectory length.",
      failRef: "DE-0168, DE-0254, DE-0334, #622",
      failMsg: "Stalls against linear-arity short carry-coupled chains (~0.241 L) or rational pseudo-cycles C(w)/(2^S - 3^m)."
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
    ]
  };

  root.DATA = {
    FRONTIER: FRONTIER,
    WALL_MAP_NODES: WALL_MAP_NODES,
    WALL_MAP_EDGES: WALL_MAP_EDGES,
    BARRIER_FAMILIES: BARRIER_FAMILIES,
    BARRIER_ENTRIES: BARRIER_ENTRIES,
    ORBIT_PRESETS: ORBIT_PRESETS,
    TMIN_TABLE: TMIN_TABLE,
    TWO_MAP_TRANSFER_DATA: TWO_MAP_TRANSFER_DATA,
    WALL3_FRONTIER_DATA: WALL3_FRONTIER_DATA,
    PHASE_LANDMARKS: PHASE_LANDMARKS,
    SOLVER_CLUES: SOLVER_CLUES,
    PAPER_GATE_QUESTIONS: PAPER_GATE_QUESTIONS
  };
})();
