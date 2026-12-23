# Wall 1 to Wall 3 Formal and Computational Collatz Barrier Atlas (`DE-0319` to `DE-0337`)

**Date:** `2026-12-23`  
**Sequel to:** [`WALL1_OUTSIDE_PARADIGMS_BARRIER_ATLAS_DE0290_DE0318.md`](WALL1_OUTSIDE_PARADIGMS_BARRIER_ATLAS_DE0290_DE0318.md), [`WALL1_POST615_BARRIER_ATLAS_DE0248_DE0289.md`](WALL1_POST615_BARRIER_ATLAS_DE0248_DE0289.md), and [`WALL1_BARRIER_ATLAS_DE0001_DE0247.md`](WALL1_BARRIER_ATLAS_DE0001_DE0247.md)  
**Companion Standalone Preprint:** [`KIRCHHOFF_PADIC_OPERATORS_AND_SUBSHIFT_OBSTRUCTIONS.pdf`](KIRCHHOFF_PADIC_OPERATORS_AND_SUBSHIFT_OBSTRUCTIONS.pdf) ([TeX](KIRCHHOFF_PADIC_OPERATORS_AND_SUBSHIFT_OBSTRUCTIONS.tex))  
**Master Dead-End Catalogue:** [`../../../collatz_lean/notes/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md`](../../../collatz_lean/notes/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md) (synchronised byte-identically with `../collatz-lean4-draft-hidden/invariant-discovery-lab/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md`, `DE-0001` to `DE-0337`; `AF-0001` to `AF-0007`)  
**Verified Lean `v4.36.0` Frontier:** **`857` kernel-verified declarations** (`627` in `stern-brocot-delta2-cycles/lean4/` + `230` in `post-tao-density-bridge/lean4/`) across `834` `.lean` files (`728 + 106`; `403,120 = 345,576 + 57,544` lines), zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`), zero `maxHeartbeats` overrides.  
**Honest Closure Flag:** `collatz_conjecture_closed = False`.

> **Scope note:** This sequel synthesises all `19` post-`DE-0318` dead-end and barrier entries (`DE-0319` to `DE-0337`) alongside `8` new `stern-brocot-delta2-cycles` Lean 4 milestones (`#620` to `#627`), `7` companion `post-tao-density-bridge` milestones (`#224` to `#230`), and the expanded `13`-theorem multi-kernel `lake comparator` contract (`Challenge.lean`/`Solution.lean`). Across this cycle, paper-first screening (`proof_lab paper-gate` / `prooflab paper-gate`) retired `13` of `19` entries (`DE-0319` to `DE-0325`, `DE-0327` to `DE-0331`, `DE-0335`, `DE-0336`) with zero throwaway code bloat, while `5` targeted computational audits (`DE-0326`, `DE-0332` to `DE-0334`, `DE-0337`) produced exact finite-scale obstructions. None of these results closes the full Collatz conjecture.

---

## 1. Machine-Checked Lean `v4.36.0` Milestones (`#620` to `#627` & `#224` to `#230`)

### 1.1 `stern-brocot-delta2-cycles` (`#620` to `#627`, Advancing `619 -> 627` Declarations)

All eight milestones below are standalone, `0`-axiom (`[propext, Classical.choice, Quot.sound]`), zero-`sorryAx`, zero-`Lean.ofReduceBool`, and zero-`maxHeartbeats` theorems directly advancing the post-`#619` frontier (five `Side A`/`Side B` mixed theorems and three pure `Side B` / unified operator theorems):

| Milestone | Lean 4 Module (`lean4/CollatzAnalytic/`) | Class | Summary of Unconditional Result |
| :--- | :--- | :--- | :--- |
| **`#620`** | [`SharpK00PhaseTransitionCore.lean`](../lean4/CollatzAnalytic/SharpK00PhaseTransitionCore.lean) | `Side A`/`B` | Exact closed-form two-sided `k_00` phase transition at $\rho^* \approx 0.0956425305$ (`95642 / 1000000 < rhoCritK00 < 95643 / 1000000`), upgrading `#616` nearly `10x` on unweighted $\mathcal{C}_L$: subcritical exponential decay for $\alpha \in [0, \rho^*)$ and supercritical polynomial ($c / (L + 1)^6$) boundary-density and pruned-depth `mod 9` spike converse for $\alpha \in [\rho^*, 1]$ (paired with `K00CyclicShiftAndBinomLowerBase.lean`, `SharpK00PhaseTransitionBase.lean`, `SharpK00SubcriticalDecayBase.lean`). |
| **`#621`** | [`Sharp2DK00K000PhaseTransitionCore.lean`](../lean4/CollatzAnalytic/Sharp2DK00K000PhaseTransitionCore.lean) | `Side A`/`B` | Exact 2D `(k_00, k_000)` saddle-point frontier $\Gamma^*(\rho_2, \rho_3) = 0$ on unweighted $\mathcal{C}_L$: 3-binomial stars-and-bars identities, 6-digit brackets for `rhoCritNo000` ($\approx 0.08770024$) and `rhoCritClumpMax` ($\approx 0.12807653$), two-sided `000`-free subcritical/supercritical transition, and clumped 2D wedge exponential decay strictly past `#620` (witness `(11/100, 9/100)`; `W06` promoted in `W10`). |
| **`#622`** | [`UnconditionalBlockCountWuFloorCore.lean`](../lean4/CollatzAnalytic/UnconditionalBlockCountWuFloorCore.lean) | `Side A`/`B` | First `0`-axiom (zero `SchlickeweiSAdicSubspaceProp`) alternating-run block-count upgrade of `#598`: `3`-adic LTE for all even $r \ge 2$ (with `Foil 3` `c = 9` counterexample), 4-case bidirectional altitude contraction (`epsRunBi = 14 / 10^9`, `9.3333x` `#606`), elimination of `3 x_0 <= C_9 (L + 1)^{10}` words for $R(w) \le c \log L$, $R(w) \le c_0 \log L / (\log\log L)^2$, and bounded $R(w) \le K$, plus sharp constant-$\eta$ two-log adversary (`W08` promoted in `W10`). |
| **`#623`** | [`KirchhoffOperatorNilpotencyCore.lean`](../lean4/CollatzAnalytic/KirchhoffOperatorNilpotencyCore.lean) | `Side A`/`B` | Universal $\forall r \ge 1, \forall c \in \mathbb{Z}$ (`3 ∤ c`) theory of the backward `3`-adic Kirchhoff operator $K_r^{(c)}$: top-trit fibre factorisation, projection commutation, `r`-step rank-`1` nilpotency, spectrum `{1, 0, ..., 0}`, odd-`c` automorphism conjugacy, exact `#389` bridge `h_r^{(+1)} = (2/21) towerEigVec r`, and universal `DE-0136` exponential sup growth `>= (44/21) (3/2)^{r-2}`. |
| **`#624`** | [`ParametricKirchhoffPhaseTransitionCore.lean`](../lean4/CollatzAnalytic/ParametricKirchhoffPhaseTransitionCore.lean) | `Side A`/`B` | All-$s$ ($s > 0$) parametric `3`-adic Kirchhoff operator $K_r^{(c)}(s)$ with eigenvalue $\lambda_3(s) = 3^{s-1}/(2^s - 1)$, `r`-step rank-`1` nilpotency, odd-`c` conjugacy, `L^2` Pythagoras orthogonality, unconditional odd-`c` transfer of `#421` (`L^2`, subcritical `L^p`, Orlicz `L log L`), and sharp Kakutani singularity corner threshold $s_{\mathrm{sing}} = \log_2(3/2)$. |
| **`#625`** | [`GeneralPrimeKirchhoffOperatorCore.lean`](../lean4/CollatzAnalytic/GeneralPrimeKirchhoffOperatorCore.lean) | `Side A`/`B` | Standalone Mathlib-only all-odd-prime ($\forall p \ge 3$ prime, $p \nmid c$) Kirchhoff operator $K_{p,r}^{(c)}(s)$ with eigenvalue $\lambda_p(s) = p^{s-1}/(2^s - 1)$, `r`-step rank-`1` nilpotency, dead-coset dichotomy (`ord_p(2) = p - 1`: `p = 3, 5` strictly positive vs. `p = 7` dead coset `{3, 5, 6}`), and critical-slope dichotomy (`p = 3` vs. $\forall p \ge 5$ unique second root $s_*(p) \in (0, 1)$, $s_*(5) \in (1/2, 2/3)$). |
| **`#626`** | [`TruncatedSubshiftKirchhoffCore.lean`](../lean4/CollatzAnalytic/TruncatedSubshiftKirchhoffCore.lean) | `Side A`/`B` | Truncated `0^A`-free subshift Kirchhoff operator $K_r^{(c, A)}(s)$ ($\forall A \ge 1$) with eigenvalue $\lambda_3^{(A)}(s) = 3^{s-1}(1 - 2^{-sA})/(2^s - 1)$, `r`-step rank-`1` nilpotency, convergence to `#624`, and sharp W1-B backward-volume obstruction dichotomy ($A \in \{1, 2, 3\}$ strictly `< 1` on `(0, 1]`; $\forall A \ge 4$ unique root $s_*(A) \in (0, 1)$ with $3/5 < s_*(4) < 2/3$ and $s_*(A) \to 1$). |
| **`#627`** | [`GeneralPrimeTruncatedSubshiftKirchhoffCore.lean`](../lean4/CollatzAnalytic/GeneralPrimeTruncatedSubshiftKirchhoffCore.lean) | `Side A`/`B` | Standalone Mathlib-only unification of `#625` and `#626` for all odd primes $p \ge 3$ and step caps $A \ge 1$: eigenvalue $\lambda_p^{(A)}(s) = p^{s-1}(1 - 2^{-sA})/(2^s - 1)$, `r`-step rank-`1` nilpotency, exact `r = 1` live support size $\min(A, \mathrm{ord}_p(2))$, double dead-coset positivity iff ($\mathrm{ord}_p(2) = p - 1 \land p - 1 \le A$), exact weight fidelity iff ($\mathrm{ord}_p(2) \mid A$), and prime-subshift critical-exponent dichotomy ($1 \le A \le p$ strictly `< 1` on `(0, 1]`; $\forall A \ge p + 1$ unique $s_*(p, A) \in (0, 1)$, $1/4 < s_*(5, 6) < 1/3$). |

### 1.2 Companion `post-tao-density-bridge` Milestones (`#224` to `#230`, Advancing `223 -> 230` Declarations)

| Declarations | Lean 4 Files (`post-tao-density-bridge/lean4/`) | Scope |
| :--- | :--- | :--- |
| **`#224`--`#226`** | `CollatzAnalytic/TwoLogWuKernelCert.lean`, `TwoLogWuKernelCore.lean`, `TwoLogWuPadeKappa9.lean`, `PostTaoBridge/KappaOnePlusEpsCycleCompression.lean` | Cross-repo Wu $\kappa = 9$ simultaneous Padé unification upgrading `KappaOnePlusEpsCycleCompression.lean` unconditionally from $\kappa = 13$ to $\kappa = 9$ (`unconditional_kappa9_valley_harmonic_xmin_cap`, `unconditional_kappa9_cycle_min_cap`, `kappa9_unification_and_cycle_compression_core`). |
| **`#227`--`#228`** | `PostTaoBridge/QuantitativeErgodicNaturalDensityRateCore.lean` (`307` lines) | Unconditional explicit finite-$N$ natural-density upper bounds for linear stopping time and exact ergodic stopping time ($\forall N \ge 2^8$ two-term bound; $\forall N \ge 2^{128}$ $\le 3 \cdot 2^{-(\log_2 \log_2 N)^2}$). |
| **`#229`--`#230`** | `PostTaoBridge/OddCModularTwistedTransferCore.lean` (`636` lines) | Odd-$c$ ($3 \nmid c$) multiplicative scaling bijection on $\mathbb{Z}/3^s\mathbb{Z}$, transferring `AllLevelTwistedFourierDecay`, `DoubleExpTwistedFourierDecay`, `3`-adic KL regularity, Track 3.1 weighted DFT collision, Orlicz, stationary $L^2$, critical $L^p$ / double-exp $L^2$ slice-difference envelopes, signed-$\mathbb{Z}$ shortcut map, and conditional `TaoTheorem13Harmonic_c -> HasNatDensityOne_c`. |

---

## 2. Thirteen-Theorem Multi-Kernel `lake comparator` Contract

The external reviewer contract ([`../lean4/Challenge.lean`](../lean4/Challenge.lean), pure Mathlib/Core imports, zero internal project imports) and zero-`sorry` bridge ([`../lean4/Solution.lean`](../lean4/Solution.lean)) were expanded to **`13` headline theorems** audited in [`../lean4/COMPARATOR_AUDIT_LOG.json`](../lean4/COMPARATOR_AUDIT_LOG.json) (`2026-12-23T04:38:19Z`, `leanprover/lean4:v4.36.0`):

- **Fast tier (`comparator.json`, `4` theorems, `209.59s`):** `5/5` local kernels accepted (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `Lean default`; `con-ron` skipped locally due to `>90m` runtime on `339MB` Mathlib `Real` exports, retained in CI `--paranoid`).
- **Full tier (`comparator_full.json`, `13` theorems, `433.25s`):** `5/5` local kernels accepted (`con-leche` verified `56,980` declarations, `lean4lean` checked `56,981` declarations, `nanoda`, `Lean paranoid`, and `Lean default` all accepted; `con-ron` skipped locally and retained in CI).

| # | Tier | `CollatzChallenge.*` Theorem Name | Mathematical Pillar |
| :---: | :---: | :--- | :--- |
| 1 | fast/full | `christoffel_closed_form_monomial_mod_cycle_den` | Christoffel cycle congruence |
| 2 | fast/full | `nonperiodic_shortcut_orbit_nineteen_twentieths_summable` | Non-periodic `19/20`-power summability |
| 3 | fast/full | `adjacent_swap_christoffel_effective_finiteness` | Adjacent-swap effective finiteness |
| 4 | fast/full | `unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop` | $P^+(2^S - 3^A) \to \infty$ |
| 5 | full | `tao_remark_1_16_unconditional_natural_density_one` | Tao Remark 1.16 natural density `1` |
| 6 | full | `shortcut_cycle_kappa9_polynomial_min_bound` | Wu $\kappa = 9$ polynomial cycle-minimum bound |
| 7 | full | `shortcut_no_cycles_implies_textbook_collatz_no_nontrivial_cycles` | Shortcut-to-textbook cycle equivalence |
| 8 | full | `sharp_k00_phase_transition_subcritical_and_converse` | `#620` sharp $k_{00}$ phase transition ($\rho^*$) |
| 9 | full | `sharp_2d_k00_k000_phase_transition_and_clumped_wedge` | `#621` 2D $(k_{00}, k_{000})$ frontier & wedge |
| 10 | full | `unconditional_zero_axiom_blockcount_wu_floor_exclusion` | `#622` `0`-axiom block-count Wu-floor exclusion |
| 11 | full | `parametric_three_adic_kirchhoff_nilpotency_and_kakutani_threshold` | `#623`/`#624` `3`-adic Kirchhoff & Kakutani threshold |
| 12 | full | `general_prime_kirchhoff_nilpotency_dead_cosets_and_slope_dichotomy` | `#625` odd-prime Kirchhoff, dead cosets & slope |
| 13 | full | `truncated_subshift_kirchhoff_nilpotency_and_volume_obstruction` | `#626` truncated `0^A`-free Kirchhoff obstruction |

*(Note: `#627` was banked after the `2026-12-23T04:38:19Z` comparator run and is verified via `lake build` and `verify_lean4_kernel.py --incremental` (`627/627` pass); adding it as a `14`th comparator theorem is an optional follow-up.)*

---

## 3. Taxonomic Summary of `DE-0319` to `DE-0337` (`19` Entries)

### 3.1 Zero-Code Paper-First Kills (`DE-0319` to `DE-0325`, `7` Entries)

| DE ID | Gate | Paradigm Evaluated | Fatal Paper Obstruction |
| :--- | :---: | :--- | :--- |
| `DE-0319` | `0/6` | Asymmetric sparse Beurling-Selberg majorants on $\mathbb{Z}/2^L\mathbb{Z}$, decoupling / large sieve, diffraction / Rauzy fractals, amoebas, Ruelle zeta | Non-negativity forces $|\widehat{F}(r)| \le \widehat{F}(0)$, giving exact lower bound $|S| > \max(|\mathcal{C}_L|, (|\mathcal{C}_L|^2 / 2^L) W) \approx 2^{0.949956 L}$; odd-$c$ rescaling and `DE-0267` spikes persist. |
| `DE-0320` | `2/6` | Syracuse one-hot valuation `v_k` bit-polytope LP, fixed-$K$-step ($K < B$) local integer hulls, `AHL` LLL flatness cuts, Kikuchi / GBP / `1-RSB`, `AvN` sheaf contextuality | Exact integer state $x_t = 2^B - 1$ executes $B - 1$ steps with $v_k = 1$ under `3x + 1`, so every $K \le B - 1$ local integer hull admits the `-1` soliton-notch wave (`#617`). |
| `DE-0321` | `0/6` | `OBDD(∧, ∃)` bucket elimination, `PR` coalescence, `PC_Z` / `IPS`, Boolean analysis (`Stab_ρ`, KKL, junta, sensitivity, comm. complexity), `2`-tag / FRACTRAN, Büchi | Universal collapse onto tree-like resolution / linear proof width (`DE-0305`), carry-circuit symmetry, or undecidability/non-asymmetry across `3x - 1` and `5x + 1`. |
| `DE-0322` | `0/6` | Optimal transport ($W_1$ / Sinkhorn), Bost-Connes KMS / Koopman-Toeplitz, Hilbert symbols / Brauer-Manin, Berg-Meinardus $(z^3, z^2, z^6)$ Mahler equation, unsigned `DBNS`, slice rank, flag algebras, MR / Elliott, ultrafilters / Hindman | Metric/operator norms collapse onto `#612`--`#614` averaging barriers; Berg-Meinardus functional equations are satisfied identically by `3x - 1`'s `basin(5)`. |
| `DE-0323` | `1/6` | `00`-free two-map IFS (`> B`-step carry-cascade tracking & signed test functions on `1^K`-excised `00`-free words) | `00`-free contains `3x - 1@1` (`1^\infty`), `3x - 1@5` (`(110)^\infty`), and `#617`'s soliton-notch `-1` wave; odd-$c$ covariance holds verbatim; `B = 14` reaches `L = 37` (`3x+1`) vs `36` (`3x+5`). |
| `DE-0324` | `1/6` | Local small-$|r|$ compression of `#610` `freeExceptionalSet` to push `#614` codimension $K(L)$ past $\log L / \log\log L$ | Requiring $2^K \lambda_{\mathrm{free},6}^{2K'} \to 0$ forces $K' \ge C K$, where `#610`'s bound $(L/K)^{2CK} \gg 2^{3K}$ for all $K = o(L)$, collapsing back to $O(\log L / \log\log L)$. |
| `DE-0325` | `2/6` | Extended Frege (`eFrege`) & passive carry-block / parity-run / `t = B` bit-cliff extension variables (`B = 4..9`) | Universal `dB(2, B)` prefix-tree isomorphism (`pruned + |S_B| = (5,5,8,12,20,33)`); `3x+1` has `0/23` UNSAT coarse bit-cliff buckets; `mod 16` shatters `19` survivors into `18` buckets; passive Tseitin definitions cannot replace inductive lemmas. |

### 3.2 Overnight W02 to W09 Probes (`DE-0326` to `DE-0331`, `6` Entries)

| DE ID | Mode / Gate | Paradigm Evaluated | Exact Counterexample / Kill Mechanism |
| :--- | :---: | :--- | :--- |
| `DE-0326` | `cbr.py lab sliding-window-int-hull` (`6/6` pre-gate) | W02: Sliding-window exact integer convex hulls (`K >= B`, `B = 3..7`) | `BARRIER_SIMPLEX_MIRAGE_AND_EXP_WINDOW_COMPLEXITY` (`false_refutes = 0`, `sound_viols = 0`, `b_ge_8_escaped = True`): narrows `DE-0320` at $B \le 4$ under sound bit-only outer bounds, but bit-swap recombination escapes at $B \ge 8$ and carry-transducer complexity scales as $O(W_t \cdot 4^K)$. |
| `DE-0327` | `paper-first` (`2/6`) | W03: Positive monotone $S$-unit carry sums $C(w)/2^L$ & $3 z_L^{(c)}(w)$ on `000`-free / `h_min = 2` words (`L = 6..20`) | $C(w)$ is $c$-independent and $z_L^{(-1)}(w) = 2^L - z_L^{(+1)}(w)$, making $\mathrm{dist}(C(w)/2^L, \mathbb{Z})$ `100%` $+1/-1$-symmetric; fails to beat generic $2^{-L}$ scaling at linear arity $m \approx 0.63 L$. |
| `DE-0328` | `paper-first` (`2/6`) | W04: Mahler `3/2` Z-number & Flatto-Lagarias-Pollington fractional-part coupling (`L in [6B, 21B]`) | $x_t^{(c)} + c \equiv c(x_t^{(+1)} + 1) \pmod{2^{L-t}}$ gives exact odd-$c$ covariance $r_{t,k}^{(c)}(w) = \{c \cdot r_{t,k}^{(+1)}(w)\}$ and `c mod 2^{k+1}` sign-blindness. |
| `DE-0329` | `paper-first` (`2/6`) | W05: Signed non-positive Fourier support-minimising duals on $\mathcal{C}_L^{\mathrm{aper}}$ (`L = 6..15`) | Reduced coset $G = \mathbb{Z}/2^{L-2}\mathbb{Z}$ Farkas/Gram lower bound proves signed negative allowance outside $Z_L^{(c)}$ cannot break `DE-0319`'s exponential Fourier support barrier or `#614`/`#615` reflection equipartition. |
| `DE-0330` | `paper-first` (`1/6`) | W07: Forward-backward exact seam intersection & carry-matched energy at `t = B` (`B = 4..10`) | Exact full-cone and dyadic-half reflection $x_B^{(+1)}(u) + x_B^{(-1)}(u) = 3^{m_B(u)}$ forces $+1/-1$ symmetry across the `t = B` seam; `5x+1` and `#617` survive relaxed seam bounds. |
| `DE-0331` | `paper-first` (`1/6`) | W09: Positive-cone $\mathbb{Z}_{>0}$ semigroup action, tropical reachability & horoball projections (`B = 4..12`) | Entrywise non-negativity of $M_{a,c}^{(0)}, M_{a,c}^{(1)}$ forces `fwdX = 0` for every $c > 0$ and for `#617`'s rational phantom, breaking `#618` only cosmetically without excluding non-integer or positive-offset foils. |

*(Note: W06 and W08 were positive Side-A successes promoted directly to `#621` and `#622` in Section 1.1; W01 is `DE-0325` above.)*

### 3.3 Wall 3 Disjoint-Set & Two-Pincer Audits (`DE-0332` to `DE-0337`, `6` Entries)

| DE ID | Mode / CLI | Wall / Stage Audited | Exact Counterexample / Kill Mechanism |
| :--- | :--- | :--- | :--- |
| `DE-0332` | `cbr.py lab disjoint-set-audit` | Wall 3, Stage 3: $Q_{B-1}$ inter-basin Hamming cuts, Walsh cross-spectra, Córdoba-Kakeya $L^2$ packing (`B = 10..16`) | `STAGE1_ONLY_NO_STAGE3_SEP` (`plancherel_defect = 0.0`, `stage1_kirchhoff_ok = True`): at `B = 16` (`b = 4, r = 2`), `3x+1` (`cut/rnd = 0.9500`, `cb/rnd = 1.0021`) overlaps `3x-1` (`0.9517`, `1.0000`), `3x+5` (`1.0972`, `1.0000`), and `3x+13` (`1.0567`, `1.0000`). |
| `DE-0333` | `cbr.py lab disjoint-stage1-vbar-probe` | Wall 3, Stage 1 `#423` pinhole: coupled negative moments & mod-`3^k` Wiener `L^1` Fourier norm (`k = 2..12`) | `STAGE1_PINHOLE_BLOCKED_FOURIER_AND_JENSEN` (`max_abs_err = 7.11e-15`): strict Jensen submartingale on all $p > 0$ negative moments (`cond_p1 = 1.3975` at `k = 11 -> 12`); Wiener `L^1` explodes `23.722 (k=2) -> 185.383 (k=6)` (`~1.68x/level`, tracking `DE-0136`). |
| `DE-0334` | `cbr.py lab disjoint-min-envelope-probe` | Wall 3, Stage 1: nonlinear min-over-lifts Perron operator $T_{\min}^{(m)}$ (`m = 2..9`, `r = 2..13`) | `INCONCLUSIVE_FINITE_DEPTH` (`0.0` parity err at `m = 2, 3`): Perron rates stay `< 1` (`0.5759 -> 0.8872`) with `m * (1 - rho_min)` plateauing near `1.00`; `min_h` drops `0.190476 -> 0.033400` on `min_y % 243 = 79`. Finite-$m$ bumps blocked by anti-treadmill Pattern `#1`/`#4`. |
| `DE-0335` | `paper-first` (`CAND-0335`) | Wall 2 (`W2-A`): disjoint deviation-cone packing along `3R - 1` shadow | Summing `c_0 / w_{t,a}` over off-spine live exponents yields `<= 4 / u(t+1)`, dominated by `#539`'s unconditional $\sum u(t)^{-\sigma} < \infty$ ($\sigma > H_2(\log_3 2)$); fast divergence evades via $O(1/u(N)) \to 0$. |
| `DE-0336` | `paper-first` (`CAND-0336`) | Wall 1 (`W1-A`): Two-Pincer fixed-$|c|=1$ basin-conditioned Tao `o(1/M)` upgrade | Double open problem (Pincer 1 unproved beyond Krasikov $X^{0.84}$ / Lean $X^{0.81}$); growing-$|c|$ trap floor $c\mathbb{N}_{>0}$ has exact density $1/c$; Stage V `DoubleExpTwistedFourierDecay` yields only $(\log M)^{-c \log\log\log M}$ and `CriticalL2SubpolyEndpoint` needs $\delta_{\log}(M) = o(M^{-2-\varepsilon})$. |
| `DE-0337` | `cbr.py lab disjoint-truncation-subshift-audit` | Wall 3, Stage 1: dual-weighted finite-cutoff truncation (`B = 10..18, r = 2..10`) & $V_{*,\le T}$ Doob $L^{3/2}$ balance | `W3B_TRUNCATION_BLOCKED_DE0141_AND_KAKUTANI_SPIKES` (`max_abs_err = 1.42e-14`): Kakutani corner spike `h_r(3^r - 1)` explodes `2.0952 -> 56.1180` at $s = 1$ (`38.03x` above `max top_h_mean = 1.4755`); Doob $L^{3/2}$ optimisation gives `13.9248 * delta^{1/3}`, losing to `delta^{1/2}` (`DE-0141`). |

---

## 4. Structural Synthesis & Go/No-Go Boundaries Across Walls 1, 2, and 3

1. **Paper-First Gating Dramatically Reduced Treadmill Waste:** `13 / 19` entries (`DE-0319` to `DE-0325`, `DE-0327` to `DE-0331`, `DE-0335`, `DE-0336`) were eliminated cleanly on paper before writing a single line of throwaway solver code.
2. **Exact Sharp Subshift & Block-Count Boundaries Are Now Closed (`#620`--`#622`):** Inside unweighted $\mathcal{C}_L$, the 1D `k_00` phase transition (`#620`, $\rho^* \approx 0.0956425305$), the 2D `(k_00, k_000)` frontier (`#621`), and `0`-axiom block-count Wu-floor exclusion ($R(w) \le c \log L$, `#622`) mark the sharp edge of currently unconditional Side-A theorems.
3. **The Unified $p$-Adic Kirchhoff Theory Is Complete (`#623`--`#627`):** Exact $r$-step rank-$1$ nilpotency, $p \nmid c$ conjugacy, exact $\mathrm{ord}_p(2)$ dead-coset criteria, and truncated $0^A$-free critical-exponent dichotomies now sit in standalone Mathlib-only Lean 4 cones, closing backward-volume subshift shortcuts (`A <= p`, including `0`-free/`00`-free/`000`-free for `p = 3` in `#626`) while exposing the exact Kakutani corner explosion (`DE-0337`) and `DE-0141` Hölder barrier blocking Stage 1 (`#423`).
4. **Honest Closure Verdict (`collatz_conjecture_closed = False`):** Neither Wall 1 (`#612`--`#622`, `DE-0319`--`DE-0331`, `DE-0336`), Wall 2 (`#537`/`#539`/`#541`, `DE-0335`), nor Wall 3 (`#623`--`#627`, `DE-0332`--`DE-0334`, `DE-0337`) currently yields a closure of the full Collatz conjecture. Crossing the remaining cliff face still requires a genuinely new mechanism providing global cancellation across linearly many ($\approx 0.24 L$) short carry-coupled steps (`h_min = 2`), a non-density Diophantine obstruction on $2^{a_N} R_{N+1} = 3 R_N - 1$, or a universal $\forall m$ analytic lower bound on the nonlinear min-envelope operator $T_{\min}^{(m)}$ (`DE-0334`).

<!-- APAF Bioinformatics | WALL1_WALL3_BARRIER_ATLAS_DE0319_DE0337.md | Approved | 2026-12-23 -->
