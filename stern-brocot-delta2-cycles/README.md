# Collatz Non-Trivial Cycles (`Tier 3A`), Ballot-Cone Reductions, & `93.18%` Mellin Bit-Clearance

**Status:** Live `1,108`-declaration frontier verified baseline (`v1.92.0`, `2027-01-02`; Concept DOI `10.5281/zenodo.24750297`, `v1.92.0` Version DOI `10.5281/zenodo.25864279`; Paper 2 peer-reviewed on `rStation` as `collatz_526` v2; `SB #1..#766` + `PT #1..#342` + Barrier Atlases `DE-0001..DE-0698`, `AF-0001..AF-0007`; `1,122` tracked `.lean` files, `562,755` lines [`wc -l`], **`766/766`** `#print axioms`-verified declarations under `leanprover/lean4:v4.36.0`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides, `0` oversized, `0` private helper clones; Paper 3 `ShellChallenge.lean`/`ShellSolution.lean` (`SB #764..#766`, `6` theorems) **`5/5` local macOS kernels PASS (`150.93s`)** in `COMPARATOR_SHELL_AUDIT_LOG.json`; upgraded `6`-theorem Paper 2 odd-prime spectral atlas contract `AtlasChallenge.lean`/`AtlasSolution.lean` (`SB #762` `632/1000`, `d_cyl < 9/7`) **`6/6` Linux `bwrap --paranoid` CI PASS (`39m38s` / `40m59s`)** & **`5/5` author-verified local kernels PASS** over `30,420` decls in `COMPARATOR_ATLAS_AUDIT_LOG.json`, plus `20`-theorem `Challenge.lean`/`Solution.lean` harness with archived `6/6`-kernel Linux `bwrap` `--paranoid` PASS in `COMPARATOR_AUDIT_LOG.json` and `6/6` Linux `bwrap` CI in `../.github/workflows/lean-comparator.yml`; `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`, `p5_twin_q1_closed_ours = false`)  
**Consolidated Preprint & Guides:** [`docs/WALL3_Q1_LOCAL_DIMENSION_AND_BELLMAN_FRONTIER_FOR_HUMANS.pdf`](docs/WALL3_Q1_LOCAL_DIMENSION_AND_BELLMAN_FRONTIER_FOR_HUMANS.pdf) ([TeX](docs/WALL3_Q1_LOCAL_DIMENSION_AND_BELLMAN_FRONTIER_FOR_HUMANS.tex), 300 DPI Figure 5 [`docs/figures/fig_w3_5_post_eljaouhari_oddprime_and_p5_frontier.png`](docs/figures/fig_w3_5_post_eljaouhari_oddprime_and_p5_frontier.png)), [`docs/WALL1_UNCONDITIONAL_MELLIN_CLEARANCE_AND_BARRIER_ATLAS.pdf`](docs/WALL1_UNCONDITIONAL_MELLIN_CLEARANCE_AND_BARRIER_ATLAS.pdf) ([TeX](docs/WALL1_UNCONDITIONAL_MELLIN_CLEARANCE_AND_BARRIER_ATLAS.tex)), [`docs/KIRCHHOFF_PADIC_OPERATORS_AND_SUBSHIFT_OBSTRUCTIONS.pdf`](docs/KIRCHHOFF_PADIC_OPERATORS_AND_SUBSHIFT_OBSTRUCTIONS.pdf) ([TeX](docs/KIRCHHOFF_PADIC_OPERATORS_AND_SUBSHIFT_OBSTRUCTIONS.tex)), [`docs/STRICT_BALLOT_PHASE_TRANSITIONS_AND_ZERO_AXIOM_BLOCKCOUNT_EXCLUSION.pdf`](docs/STRICT_BALLOT_PHASE_TRANSITIONS_AND_ZERO_AXIOM_BLOCKCOUNT_EXCLUSION.pdf) ([TeX](docs/STRICT_BALLOT_PHASE_TRANSITIONS_AND_ZERO_AXIOM_BLOCKCOUNT_EXCLUSION.tex)), [`docs/COLLATZ_PROOF_GUIDE_FOR_HUMANS.pdf`](docs/COLLATZ_PROOF_GUIDE_FOR_HUMANS.pdf) ([TeX](docs/COLLATZ_PROOF_GUIDE_FOR_HUMANS.tex)), [`docs/WALL1_BARRIER_ATLAS_DE0001_DE0247.md`](docs/WALL1_BARRIER_ATLAS_DE0001_DE0247.md), [`docs/WALL1_POST615_BARRIER_ATLAS_DE0248_DE0289.md`](docs/WALL1_POST615_BARRIER_ATLAS_DE0248_DE0289.md), [`docs/WALL1_OUTSIDE_PARADIGMS_BARRIER_ATLAS_DE0290_DE0318.md`](docs/WALL1_OUTSIDE_PARADIGMS_BARRIER_ATLAS_DE0290_DE0318.md), and [`docs/WALL1_WALL3_BARRIER_ATLAS_DE0319_DE0337.md`](docs/WALL1_WALL3_BARRIER_ATLAS_DE0319_DE0337.md)  
**Historical `v1.9.0` Tier-3A Snapshot (`86` files, `259` decls, `DE-0001`--`DE-0043`):** [`ENTROPY_BOUNDARY_AND_DEAD_ENDS_TIER3A.md`](ENTROPY_BOUNDARY_AND_DEAD_ENDS_TIER3A.md)  
**Manifest, Audit Logs, & Workbench:** [`lean4/MANIFEST.md`](lean4/MANIFEST.md), [`lean4/AXIOM_AUDIT_LOG.txt`](lean4/AXIOM_AUDIT_LOG.txt), [`lean4/COMPARATOR_ATLAS_AUDIT_LOG.json`](lean4/COMPARATOR_ATLAS_AUDIT_LOG.json), [`lean4/COMPARATOR_AUDIT_LOG.json`](lean4/COMPARATOR_AUDIT_LOG.json), [`tools/README.md`](tools/README.md)  
**External Citations:** Keys (`bohm-sontacchi1978`, `rhin1987`, `brox2000`, `barina2025`, `birman-williams1983`, `lagarias1985`, `tao2019`, `eljaouhari2026-atoms`, `jmdjys2026-syracuse-fourier-energy`, `farrior-sultanow2026-primitive-energy`) refer to [`../references.md`](../references.md).

> **Scope note:** This suite formalises unconditional partial cycle-exclusion theorems (`SB #1..#622`, `#742..#751`, `#761` `h_min = 2` `(110)^M` glide-epoch Wu floor, exact Christoffel minimax carry supremum, and Regime-II-free midpoint bi-radix lock), Kirchhoff and Wall 3 structural theorems (`SB #623..#728`, including `SB #677` Kahane-Peyrière scalar total-mass vs. negative-leaf-moment cascade separation), the un-scooped `p = 5` sub-doubly-exponential Fourier mixing theorem (`SB #729`), the first zero-axiom Lean 4 proof of the `3 + 2√2` diagonal `L^2`-supercriticality trichotomy at `p = 5` (`SB #731`), exact all-$M$ odd-prime Postnikov one-step entry-modulus flatness and `G^* G = p I` column isometry (`SB #752`, `#755`, `#758`), `100%` un-scooped `p = 5` `p5_twin` mod-25 halving-orbit non-shielding (`SB #754`), pure-kernel `p5_twin` Fekete floors (`SB #755` `316/1000` -> **`SB #762` level-`B = 6` hit-chain Bellman Fekete floor `632/1000`, worst-cylinder exponent `d_cyl < 9/7 ≈ 1.2857`**), universal odd-prime coset/Plancherel/fourth-moment/Artin/Wieferich atlases (`SB #756..#759`), and the zero-axiom definitional bridge to Naoufal El Jaouhari's external closure of classical `p = 3, α = 1` `Q1` (`SB #760`, `doi:10.5281/zenodo.23377671`), plus the Barrier Atlas (`DE-0001..DE-0682`, `AF-0001..AF-0007`). It does **not** claim a proof of the full Collatz conjecture (`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`, `p5_twin_q1_closed_ours = false`).

---

## 1. Where the Exact Boundary Sits (`2 x 3` Height-Spread vs Entropy Map)

Every hypothetical non-trivial positive periodic shortcut cycle (`Tier3A_NoNontrivialPositiveCycles`) can be classified along two axes: **Height Spread** ($x_{\max}$ relative to $\mathrm{poly}(S)$) and **Word Shannon Entropy** $h(w) \in [0, H_2(\log_3 2)] \approx [0, 0.94996]$ bits per step:

| Word Entropy $h(w)$ | **Regime I:** Polynomial Box ($x_{\max} \le C_0 S^d$; $d = 14$ generic, $d = 2$ off-convergent) | **Regime II:** Super-Polynomial Excursion ($x_{\min} \le C_{13} S^{14}$, $x_{\max} \gg S^{14}$) |
| :--- | :--- | :--- |
| **$h = 0$** (Christoffel, single adjacent swaps, single-run transpositions, $W = o(S^{1/14})$ windows, $k = o(\sqrt{S})$ defects, $r \le 1.046 \log_2(S / L)$ tandem runs, Level-$n$ `brox2000` cascades, sub-`17/27` slopes, Lorenz torus unknots) | **`100%` CLOSED** (`NoChristoffelCycles`, `AdjacentSwapEffectiveFiniteness`, `RunTranspositionEffectiveFiniteness`, `LocalizedChristoffelDefectFiniteness`, `MultiBlockTandemRunFiniteness`, `RenormalizedBroxCascade`, `DeltaTwoPhaseTransition`, `LorenzBraidKnotRigidity`) | **`100%` CLOSED** (all proofs hold unconditionally without assuming $x_{\max} \le \mathrm{poly}(S)$) |
| **$0 < h < 1/d \le 1/2$** (Linear Sturmian defect cone $k \le \lfloor \eta S \rfloor$ with $d \cdot H_2(2\eta) < 1$: $\eta = 1/240$ for $O(S^{14})$, $\eta = 1/19$ for $O(S^2)$) | **`100%` CLOSED** up to the exact subword-pigeonhole capacity $1/d$ ([`SyracusePolyBoxDiscrepancyLock.lean`](lean4/CollatzAnalytic/SyracusePolyBoxDiscrepancyLock.lean), [`LinearDefectPolyBoxExclusion.lean`](lean4/CollatzAnalytic/LinearDefectPolyBoxExclusion.lean)) | **OPEN** (only return-glide duration and forced halving excess proved in [`ExcursionSpreadReturnPinch.lean`](lean4/CollatzAnalytic/ExcursionSpreadReturnPinch.lean); see `DE-0042`) |
| **$1/d \le h \le 0.94996$** ($\Delta \le 2$ scrambled 6-block words at $h = 0.5170$ and $2^{0.94996 S}$ Raney valley words satisfying $\mathcal{C}(w') < S \cdot 2^S$) | **OPEN CHASM (`DE-0040`, `DE-0043`):** Beyond Baker/Subspace, subword counting, Fourier/Parseval, subset-sum LLL ($0.9500 > 0.9408$), convex LP/SDP moments, and local `(2, 3)`-adic / Kummer carries | **OPEN CHASM (`DE-0041`–`DE-0043`):** Reduced cleanly to the two exact `↔` equivalences below |

For detailed evidence across `18` refuted positive-entropy probes (`0/18` surviving foil tests against $3x - 1$, `250` primitive $3x + c$ cycles, and $\mathbb{Z}_{(6)}$ ghosts) and the post-`v1.9.0` **Hard Tier-3A Freeze**, see [`ENTROPY_BOUNDARY_AND_DEAD_ENDS_TIER3A.md`](ENTROPY_BOUNDARY_AND_DEAD_ENDS_TIER3A.md).

---

## 2. Two Exact `↔` Equivalence Reductions of Non-Trivial Cycles

Whatever future mechanism resolves the `[1/d, 0.94996]` chasm must resolve one of two machine-checked `↔` equivalences:

1. **Trajectory-Free Single-Divisibility Formulation (`CoupledUnitPinchAndShiftIntegrality.tier3a_iff_single_wordC_divisibility_trivial`):**
   `Tier3A_NoNontrivialPositiveCycles` holds **if and only if** for all $1 \le m < S$ and compositions $w$ of $S$ into $m$ positive parts with $3^m < 2^S$:
   $$(2^S - 3^m) \mid \mathcal{C}(w) \implies \mathcal{C}(w) \in \{2^S - 3^m,\, 2(2^S - 3^m)\},$$
   paired unconditionally with $5 \cdot 3^m < 9 x_{\min}(2^S - 3^m)$, $13 S < 18 x_{\min}$ on convergents, $5 x_{\min} < 2 S^2$ (`S >= 76,830,710,680` past `barina2025`) off convergents (`LacunaryDichotomyAndPinskerDeficit`), and $x_{\min} \equiv 3 \pmod 4$, $x_{\min} \not\equiv 3 \pmod{32}$.
2. **Forward-Syracuse Small-Residue Lock (`Tier3ASharpenedFrontierAndSyracuseLock.sharpened_syracuse_small_residue_exclusion_iff_tier3a`):**
   Every non-trivial positive cycle reduces unconditionally to a `SharpenedFrontierCycleWitness` (`x_min <= (C_13 / 3) * S^14`, $17 S < 27 m$, spread $> 3^{15/14}$ globally and $> 3\sqrt{3}$ off convergents, and `(forwardSyrZMod m (syrLockHalvingTuple m x_t) 0).val = x_t < 3^m` for all odd cycle states $x_t$ at $S \ge 520$). Excluding `SharpenedFrontierCycleWitness` is equivalent (`↔`) to `Tier3A_NoNontrivialPositiveCycles`.

---

## 3. Standalone Reusable Number-Theory & Combinatorics Modules

Several foundational modules in `lean4/CollatzAnalytic/` are independent of open Collatz hypotheses and directly reusable in analytic number theory, combinatorics on words, and Mathlib formalisation:

| Module | Reusable Mathematical Theorem(s) | Primary Declaration(s) |
| :--- | :--- | :--- |
| [`LcmBoundChebyshev.lean`](lean4/CollatzAnalytic/LcmBoundChebyshev.lean) | Prefactor-free unconditional Chebyshev bound $\operatorname{lcm}(1, \dots, n) \le (291/100)^n$ for all $n \in \mathbb{N}$ via period-`1260` factorial-quotient induction (zero `native_decide`) | `lcmUpTo_le_291_div_100_pow_tight` |
| [`TwoLogPadeBeukersSharp.lean`](lean4/CollatzAnalytic/TwoLogPadeBeukersSharp.lean) | Unconditional Beukers–Rhin 2D rational integral kernel (`2 log 3 - 3 log 2`) and effective linear-form measure $|S \log 2 - A \log 3|^{-1} \le C_{13} S^{13}$ (`rhin1987`) | `beukers_rhin_2d_rational_kernel_identity`, `linear_form_two_log_kappa13_unconditional` |
| [`PadicTwoLogUnconditional.lean`](lean4/CollatzAnalytic/PadicTwoLogUnconditional.lean) | Lifting-the-Exponent `gcd` stripping, Laurent interpolation matrix bounds, unconditional $p$-adic two-log measure, and $P^+(2^S - 3^A) \to \infty$ | `lte_two_pow_sub_three_pow_gcd_strip`, `unconditional_hasPadicTwoLogBound`, `unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop` |
| [`LinearDefectPolyBoxExclusion.lean`](lean4/CollatzAnalytic/LinearDefectPolyBoxExclusion.lean) | Pure-Mathlib binary-entropy Hamming-ball bound $\sum_{j=0}^r \binom{n}{j} \le 2^{n H_2(r/n)}$ ($0 < 2r \le n$) and global cyclic Sturmian factor complexity $\le n + 1$ | `hamming_ball_card_le_exp_binEntropy`, `sturmian_cyclic_factor_card_le` |
| [`AffineSternBrocotCocycle.lean`](lean4/CollatzAnalytic/AffineSternBrocotCocycle.lean) & [`AffineCycleSharpness.lean`](lean4/CollatzAnalytic/AffineCycleSharpness.lean) | Universal $\mathbb{Z}[a, b]$ `{a, b}`-smooth Stern–Brocot determinant cocycle law and complete balanced $(2, b, 1)$ cycle classification via $2^S - b^A = 1$ | `gen_async_sternBrocot_divisibility_floor`, `sternBrocot_halbeisen_hungerbuhler_envelope`, `balanced_two_b_cycle_classification` |
| [`ProjectiveDigitErasureAlgebraBase.lean`](lean4/CollatzAnalytic/ProjectiveDigitErasureAlgebraBase.lean), [`GeneralBaseDisjointForestAndKirchhoffBase.lean`](lean4/CollatzAnalytic/GeneralBaseDisjointForestAndKirchhoffBase.lean), & [`MahlerAndCongruenceCoveringInstantiationsCore.lean`](lean4/CollatzAnalytic/MahlerAndCongruenceCoveringInstantiationsCore.lean) | Standalone pure-Mathlib (zero Collatz imports) projective digit-erasure algebra (5 universal laws), abstract backward forests & general-base `(p, b)` Kirchhoff / rational-centre / Pillai locks, composite-radix `m`-regular Mahler-Cartier operators (incl. `m = 6`), Korec-Znám / Erdős-Selfridge disjoint congruence coverings (`M = 12`), and cross-modulus 4-step commutator equilibrium (`#642`) | `projective_digit_erasure_general_base_mahler_and_covering_core` |

---

## 4. Directory Layout & Verification

- [`lean4/`](lean4/): Self-contained Lean 4 (`v4.36.0`) Lake workspace containing all `1,106` tracked `.lean` files (`1,104` zero-`sorry` + `2` isolated contracts, `553,179` lines [`wc -l`]; `zero sorryAx`, `zero Lean.ofReduceBool`, `0` oversized, `0` private helper clones), [`lean4/MANIFEST.md`](lean4/MANIFEST.md), [`lean4/AXIOM_AUDIT_LOG.txt`](lean4/AXIOM_AUDIT_LOG.txt) (`762/762` audited declarations), [`lean4/COMPARATOR_ATLAS_AUDIT_LOG.json`](lean4/COMPARATOR_ATLAS_AUDIT_LOG.json) (`6`-theorem Paper 2 `AtlasChallenge.lean` contract upgraded to `SB #762`, `6/6` Linux CI PASS & `5/5` author-verified local kernels PASS over `30,420` decls), and [`lean4/COMPARATOR_AUDIT_LOG.json`](lean4/COMPARATOR_AUDIT_LOG.json) (`20`-theorem `Challenge.lean` harness; archived `6/6`-kernel Linux `bwrap` `--paranoid` PASS).
- [`ENTROPY_BOUNDARY_AND_DEAD_ENDS_TIER3A.md`](ENTROPY_BOUNDARY_AND_DEAD_ENDS_TIER3A.md): Historical `v1.9.0` snapshot (`DE-0043` entropy proof, six-toolkit obstruction matrix, and Hard Tier-3A Freeze specification).
- [`simulations/`](simulations/): Exact SymPy, integer, transfer-matrix, Lorenz braid, Beatty strip, and polynomial-box verifiers alongside the automated kernel auditor [`simulations/verify_lean4_kernel.py`](simulations/verify_lean4_kernel.py), comparator runner [`simulations/verify_lean4_comparator.py`](simulations/verify_lean4_comparator.py), and manuscript auditor [`simulations/verify_manuscript_claims.py`](simulations/verify_manuscript_claims.py) (all AST loop-free).

```bash
# Incrementally verify all 762 declarations and check disk parity across 1,106 tracked .lean files:
python3 simulations/verify_lean4_kernel.py --incremental

# Verify the 6-theorem Paper 2 AtlasChallenge contract (5/5 local kernels PASS in 149.3s):
python3 simulations/verify_lean4_comparator.py --tier atlas --five-kernel --badge-md --log-out lean4/COMPARATOR_ATLAS_AUDIT_LOG.json

# Verify the 20-theorem Challenge contract (archived 6/6-kernel Linux bwrap PASS):
python3 simulations/verify_lean4_comparator.py --tier both --five-kernel --badge-md

# Standard Lake build (builds defaultTargets = ["CollatzFrontier"]):
cd lean4 && lake exe cache get && lake build
```

<!-- APAF Bioinformatics | README.md | Approved | 2027-01-01 -->
