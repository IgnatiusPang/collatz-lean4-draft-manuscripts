---
name: collatz-disjoint-set-lab
description: >-
  Reusable zero-loop OOP workbench for the Wall 3 disjoint-set view of Collatz:
  maximal unbranched chains, fast O(2^B) odd-hypercube branch-set partitioning,
  exact rational 3-adic Kirchhoff operator K_r (parity-checked with Lean #389 and
  DE-0136 singularity), Q_{B-1} Walsh-Hadamard Plancherel orthogonality and Hamming
  cut boundaries, Stage 1 mod-3^r self-correction past 3^k > 2^B, and multi-scale
  Cordoba-Kakeya bi-radix tube-shadow overlaps on (Z/2^b Z) x (Z/3^r Z).
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-12-24 -->
<!-- apaf_approved: true -->
<!-- apaf_version: "1.6.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# Collatz Disjoint-Set, Hypercube Partition, & Córdoba-Kakeya Lab (`collatz-disjoint-set-lab`)

Use this skill alongside [`collatz-wall1-lab`](../collatz-wall1-lab/SKILL.md), [`collatz-barrier-breaking-math`](../collatz-barrier-breaking-math/SKILL.md), and [`collatz-anti-treadmill`](../collatz-anti-treadmill/SKILL.md) when studying pairwise-disjoint backward branch sets $\mathrm{ReachesSeed}(w) \cap [1, 2^B)$, exact rational $3$-adic Kirchhoff operators $K_r$, hypercube $Q_{B-1}$ partition geometry, or bi-radix Córdoba-Kakeya tube packing.

---

## 1. Mandatory Deduplication & Anti-Treadmill Guardrails

1. **Do not re-prove Lean `#389` / `#623` / `#624` / `#625` / `#626` / `#627` / `#628` / `#629` / `#630` / `#631` / `#632` or forget `DE-0136`:** Lean 4 `ModThreePowMartingaleTowerResolventBase.lean` and `ModThreePowMartingaleOrthogonalityAndSingularityCore.lean` (`#389`) prove `towerEigVec k` ($\forall k \ge 1$, equal to $\frac{21}{2} h_k^{(+1)}$ identically), martingale consistency, and $L^2$ Pythagoras orthogonality. Lean `#623` (`KirchhoffOperatorNilpotencyBase.lean` + `KirchhoffOperatorNilpotencyCore.lean`) proves universal $K_r^{(c)}$ nilpotency, odd-$c$ conjugacy, `#389` bridge, and `DE-0136` growth. Lean `#624` (`ParametricKirchhoffOperatorBase.lean` + `ParametricKirchhoffPhaseTransitionCore.lean`) extends this to all $s > 0$ ($\lambda_3(s) = 3^{s - 1} / (2^s - 1)$), transfers `#421`'s $L^2$/$L^p$/Orlicz bounds to all $3 \nmid c$, and pins down the exact Kakutani singularity corner threshold $s_{\mathrm{sing}} = \log_2(3/2)$. Lean `#625` (`GeneralPrimeKirchhoffOperatorBase.lean` + `GeneralPrimeKirchhoffSlopeDichotomyBase.lean` + `GeneralPrimeKirchhoffOperatorCore.lean`) proves universal all-odd-prime $p \ge 3$ $r$-step rank-$1$ nilpotency ($\lambda_p(s) = p^{s - 1} / (2^s - 1)$), positivity vs. dead-coset dichotomy (`p = 3, 5` vs. `p = 7` `{3, 5, 6}`), and universal critical-slope dichotomy (`p = 3` vs. $\forall p \ge 5$, $s_*(5) \in (1/2, 2/3)$). Lean `#626` (`TruncatedSubshiftKirchhoffBase.lean` + `TruncatedSubshiftKirchhoffCore.lean`) proves universal truncated `0^A`-free subshift Kirchhoff operator `K_r^{(c, A)}(s)` rank-$1$ nilpotency ($\lambda_3^{(A)}(s) = 3^{s - 1}(1 - 2^{-s A})/(2^s - 1)$, `1 - 2^{-A}` at `s = 1`), pointwise dominance by `#624`, convergence as $A \to \infty$, and the sharp W1-B subshift volume-obstruction dichotomy ($A \in \{1, 2, 3\}$ strictly $< 1$ on $(0, 1]$ vs. $\forall A \ge 4$ unique $s_*(A) \in (0, 1)$ with $3/5 < s_*(4) < 2/3$ and $s_*(A) \to 1$; `collatz_conjecture_closed = false`). Lean `#627` (`GeneralPrimeTruncatedSubshiftKirchhoffBase.lean` + `GeneralPrimeTruncatedNilpotencyBase.lean` + `GeneralPrimeTruncatedSlopeDichotomyBase.lean` + `GeneralPrimeTruncatedSubshiftKirchhoffCore.lean`) unifies `#625` and `#626` across all odd primes $p \ge 3$, $A \ge 1$, $r \ge 1$, $s > 0$, $p \nmid c$, proving universal $r$-step rank-$1$ nilpotency, exact $r = 1$ live support cardinality $\min(A, \operatorname{ord}_p(2))$, double dead-coset positivity iff ($\operatorname{ord}_p(2) = p - 1 \land A \ge p - 1$), exact stationary-weight fidelity iff ($\operatorname{ord}_p(2) \mid A$), and the universal prime-subshift critical-exponent dichotomy ($A \le p$ subcritical on $(0, 1]$ vs. $A \ge p + 1$ unique $s_*(p, A) \in (0, 1)$ with $s_*(3, A) \to 1$, $s_*(p, A) < s_*(p) < 1$ and $s_*(p, A) \uparrow s_*(p)$ for all $p \ge 5$, and $1/4 < s_*(5, 6) < 1/3$). Lean `#628` (`GeneralPrimeKakutaniCornerBase.lean` + `GeneralPrimeKakutaniCornerCore.lean`, standalone Mathlib-only cone) completes the odd-prime Kakutani corner-factor dichotomy at $y_*(p, r) = -(p - 2)^{-1} \bmod p^r$ ($s_{\mathrm{sing}}(p) = \log_2(p / (p - 1))$, $A \le p$ unbounded for all $s > 0$ vs. $A \ge p + 1$ unique $s_{\mathrm{sing}}(p, A) \uparrow s_{\mathrm{sing}}(p)$, exact $A = 1$ Dirac bound $(p - 1) p^{r - 1}$, moment-phase identity $\Phi_{p, A}(s, q) = \lambda_p^{(A)}(s q) / \lambda_p^{(A)}(s)^q$, and $\forall p \ge 5, \forall s > 1, 1 < \lambda_p(s)$). Lean `#629` (`MacroChainResolventKirchhoffBase.lean` + `MacroChainResolventKirchhoffCore.lean`) proves the universal exact finite degree-$r$ resolvent polynomial $R = (I - A)^{-1}$ for the $a = 1$ chain operator $A_{p, r}^{(c)}(s)$, the Sherman-Morrison macro eigenvalue $\mu_p(s) = p^{s - 1} / ((2^s - p^{s - 1})(2^s - 1))$ with exact amplification law $\mu_p(s) - 1 = (\lambda_p(s) - 1) / (1 - \alpha_p(s))$, universal $r$-step rank-$1$ nilpotency and $p \nmid c$ conjugacy of $M = R (K - A)$, $s = 1$ stationary-weight invariance, the general first-to-last ascending-chain endpoint lock $2^L ((a - 2) x_L + c) = a^L ((a - 2) x_0 + c)$, and the $1$-circuit Diophantine law (`collatz_conjecture_closed = false`). Lean `#630` (`SyracuseStepAlgebraBase.lean` + `SyracuseStepAlgebraAndAltCentreChainCore.lean`) generalises `#629` to the full signed-weight non-commutative Syracuse step algebra (inhomogeneous $r$-fold rank-$\le 1$ collapse, right-scalar absorption, $(r+1)$-nilpotent zero-mean ideal), arbitrary-threshold `0^A`-free subshift resolvents $R^{(A)}$ and universal pointwise sub-eigenvector Bellman amplification ($K^{(A)} v + d \le \rho v \implies R^{(A)} d \le \rho v$), constant-valuation $v$ chain endpoint locks, and `00`-free alternating-centre $\pm c$ block-pair dual identities separating $(1^1, 2^M)$ `3x+1` cycles from `3x-1@5`.
2. **Avoid already-falsified routes:** `DE-0107` (truncated lower-boundary Krasikov LPs), `DE-0109`/`DE-0110`/`DE-0111` (uniform $c_0 / w^\beta$ for $\beta < 0.81$), `DE-0240`/`DE-0290`/`DE-0301`/`DE-0309`/`DE-0315`/`DE-0329` (naive Walsh/Delsarte on forward cones & 2-slope Dvir Kakeya), `DE-0287` (generic finite-set flow LPs), `DE-0322` (Berg-Meinardus basin generating functions), `DE-0332` (Stage 3 $Q_{B-1}$ Hamming cuts & Córdoba-Kakeya $L^2$ bush ratios), `DE-0333` (coupled negative-moment 1-step contractions on $v^{(k)}$ & mod-$3^k$ Wiener $L^1$ DFT bounds on `towerMaxEnv`), `DE-0334` (finite-$m$ `T_min^(m)` Perron constant bumps without proving $\rho_{\min}(m) \to 1$ or $\rho_{\min}^* < 1$ universally), `DE-0335` (Wall 2 disjoint deviation-cone packing along the `3R - 1` shadow, dominated by `#539` and evaded by sparse fast divergence), `DE-0336` (Wall 1 Two-Pincer fixed-`|c| = 1` basin-conditioned Tao `o(1/M)` upgrade, blocked by `post-tao-density-bridge` Stage V `(\log M)^{-c \log\log\log M}` / `delta^{1/2}` transfer and growing-`|c|` `c N_{>0}` traps), `DE-0337` (Stage 1 dual-weighted finite-cutoff `h_r^{(+1, s)}` truncation past `3^r > 2^B` with `56.12x` Kakutani corner spikes and `DE-0141` `O(delta^{1/3})` truncated Doob `L^{3/2}` loss), `DE-0338` (universal `∀ m` `h_m^theta` / `max(h_m, eps)` Side-A test vectors and single-residue greedy stationary policies on `T_min^(m)`), and `DE-0339` (chain-collapsed macro-step nonlinear min-envelope `T_{min, macro}^(m)` starvation amplification: `0.488809..0.768882` strictly below `T_min^(m)` `0.575890..0.807270` for `m = 2..5`, gap ratios `1.1835..1.2607x`), `DE-0340` (`0^A`-free multi-threshold starvation amplification for `A = 1, 2, 3`, `m = 2..4`, and identical open multi-pair `00`-free switching dispersion across `3x+1`, excised `3x-1`, and excised `3x+5`, `spread = 0.0029` at `B = 16`), and `DE-0345` (naive `mod 2^b` KL LP refinement, proved identically equal to `b = 1` via exact transition-proportional splitting in `#634` `KrasikovMod2bCollapseBase.lean`).
3. **Zero-loop & Python `3.9.6`-safe mandate:** All modules in this lab have zero `for`/`while` loops, zero multi-clause/nested comprehensions, `HAS_SYMPY`-guarded `DomainMatrix(QQ)` with pure `Fraction` fallback, `< 500` lines/file, and APAF watermark footers.

---

## 2. Reusable OOP Modules & API

All modules live under `stern-brocot-delta2-cycles/tools/collatz_cbr/wall1_lab/` and are re-exported from `wall1_lab` and `collatz_cbr`:

| Module | Key Public Classes |
| :--- | :--- |
| `disjoint_branch_sampler_ops.py` | `BranchChainSet`, `BranchLinkEdge`, `MaximalBranchDecompositionEngine`, `BoundaryAntichainBuilder`, `DisjointBranchSetSampler` |
| `disjoint_kirchhoff_symbolic_ops.py` | `SymbolicKirchhoffOperatorEngine` (`K_r`, rank-$1$ nilpotency $(K_r)^r = \mathbf{h}_r \mathbf{1}^T / N_r$, `#389` parity, and `#667` truncated-geometric kernel & thermodynamic free-energy oracle `run_doob_geometric_kernel_and_free_energy_667_audit`, `508`L, `frac_ok = true`, `fe_ok = true`, `all_ok = true`), `DisjointPatternFormulaFitter` |
| `disjoint_hypercube_kakeya_ops.py` | `DisjointGeometryEmbedding` ABC, `HypercubePartitionAnalyzer` (`fwht_radix2` Plancherel orthogonality, Hamming 1-bit cuts, Stage 1 mod-$3^r$ self-correction, joint Walsh $\times$ mod-$3^r$ decay), `CordobaKakeyaTubeAnalyzer` (Córdoba $L^2$ bush ratios & shadow-overlap matrices $O_{w, w'}^{(b, r)}$) |
| `disjoint_stage1_vbar_ops.py` | `Stage1VbarProbeEngine` (single-cycle backward doubling solver, B1 `vBar`/`DE-0142` floor/negative-moment submartingale ratios, B2 `TopShellMaxEnv` stats & mod-$3^k$ DFT Wiener $L^1$ norm, B3 starvation-seed escape profiles) |
| `disjoint_min_envelope_ops.py` | `MinEnvelopePerronEngine` (exact `Fraction` certification and Perron solver for nonlinear min-over-lifts `T_min^(m)`, `r`-level `min_h` / negative-moment traces, `3`-adic adversary probes, `DE-0334`, and `#666` Doob adjoint / zero-gap Donsker-Varadhan / all-policy fiber-summability oracle `run_doob_adjoint_dv_and_fiber_summability_666_audit`, `602`L, `all_ok = true`), `ParametricKirchhoffOracleEngine` (pure-stdlib parity oracle for Lean `#624` and `#625`) |
| `disjoint_truncation_subshift_ops.py` | `DualWeightedTruncationAuditEngine` (fast `O(3^r)` doubling solver, finite-cutoff backward-tree dual-weighted truncation audit across `B = 10..18`, `r = 2..10`, and `DE-0141` Doob `L^{3/2}` `delta^{1/3}` balance, `DE-0337`), `TruncatedSubshiftKirchhoffOracleEngine` (exact `Fraction` & float parity oracles for Lean `#626` and general-prime `#627`, including `ord_p(2)` dead-coset and divisibility checks) |
| `disjoint_kakutani_corner_ops.py` | `GeneralPrimeKakutaniOracleEngine` (zero-loop pure-stdlib exact `Fraction` & float parity oracle for Lean `#628`: `y_*(p, r)`, `s_sing(p)`, `s_sing(p, A)`, moment-phase identity `Φ_{p, A}(s, q)`, and `E[h_{p, r}^2]` ratios approaching `λ_p(2) = p / 3`; plus `#663` two-sided `L²` operator sandwich, Doob `L²` contraction, exact `KL` increment, and `p = 3` vs. `p ≥ 5` Foil-2 `L^{9/5}` audit `run_operator_l2_sandwich_and_doob_kl_663_audit`, and `#664` rank-1 fiber-average mixing, Bellman quotient ceiling, Dirichlet-plus-harmonic energy, and Pinsker/KL audit `run_doob_rank1_mixing_and_dirichlet_664_audit`, `591`L, `__all__` invariant) |
| `disjoint_macro_chain_ops.py` | `MacroChainResolventEngine` (zero-loop pure-stdlib exact `Fraction` & float oracle for Lean `#629`, nonlinear `T_{min, macro}^(m)` starvation-amplification test `DE-0339`, maximal ascending `a = 1` chain partitioner across `B = 10..16`, and `1`-circuit Diophantine solver) |
| `disjoint_step_algebra_ops.py` | `SyracuseStepAlgebraEngine` (zero-loop pure-stdlib exact `Fraction` oracle for Lean `#630` signed-weight step algebra and `0^A`-free resolvent, multi-threshold Bellman amplification `A = 1..3`, constant-`v` and `00`-free block-pair checks, and switching dispersion `DE-0340`) |
| `disjoint_cross_prime_periodic_ops.py` | `CrossPrimePeriodicKirchhoffEngine` (zero-loop pure-stdlib exact `Fraction` oracle for Lean `#631`: `d`-periodic multiplier collapse, degree-`r` resolvent, root-of-unity contraction, joint `(Z/p^r Z)^* x (Z/q Z)` `Π_q` collapse & commutator unique uniform mod-`q` equilibrium vs. Foil-3 split, `{2, 3}`-Pillai dual divisibility lock, `(1^L, 2^1)` / `(1^2, 2^M)` exclusions, and `k`-pair block-Horner telescoping) |
| `disjoint_pillai_superblock_ops.py` | `PillaiFinitenessAndSuperBlockEngine` (zero-loop pure-stdlib oracle for Lean `#632`: all-`(L, M)` `1`-pair `00`-free positive cycle finiteness witnesses `c=5@23`, `c=13@283`, `c=-1@5`, period-`2`-collapsing `superBlockCount` domination & Regime-B `L=4M` family, and `3,019` glide gap checks) |
| `disjoint_fekete_jensen_escape_ops.py` | `FeketeJensenEscapeEngine` (zero-loop `HAS_NUMPY`-guarded exact `Fraction` oracle for Lean `#638` Fekete supermultiplicativity, odd-`c` invariance, `p = 7` dead-coset zero floor, stationary martingale conservation, plus `Q_B` / `1^4`-free `Q_tilde_B` `L^2`-mixing blow-up diagnostics `DE-0349` and beam search `M = 9..15`) and `#662` universal martingale Doob quotient & `L^2` two-map energy oracle (`run_martingale_quotient_l2_energy_662_audit`; `638`L, `__all__` invariant) |
| `disjoint_projective_mahler_covering_ops.py` | `ProjectiveDigitErasureAndCoveringEngine` (zero-loop pure-stdlib exact `Fraction` oracle for standalone pure-Mathlib `#642`: abstract projective digit-erasure tower laws, general-base `(p, b)` Kirchhoff base-flip & Kakutani threshold, composite-radix `m = 6` Mahler-Cartier operators, Korec-Znám / Erdős-Selfridge `M = 12` covering witness, and cross-modulus `(Z/6^2 Z) x ZMod 5` commutator equilibrium) |
| `disjoint_bellman_spectral_ops.py` | Exact Bellman-Fekete adversary microscope (`HAS_NUMPY` + pure-Python `Fraction` fallback, `564L`, zero loops/comprehensions) backing Lean `#643` (`B = 1..7`, zero duality gap, odd-`c` invariance `<= 3.33e-16`, `p7_b1_rho = 0.0`, `rho_NL(3, 1.0) = 0.285714..0.859508`, `s*(3, 7) = 0.803197`) |
| `disjoint_profinite_thread_ops.py` | Profinite Farkas/Hölder/König-thread microscope (`590L`, `HAS_NUMPY`-guarded with exact `Fraction` oracle, zero loops/comprehensions) backing Lean `#645` (`B = 1..8`, `rho_NL(3, 1.0) = 0.285714..0.874878`, `s*(3, 8) = 0.816831`, fractal adversary `H = 0.6283`, `D_2 = 0.5413`, `DE-0357`) |
| `disjoint_two_map_ifs_ops.py` | Two-map forward-Collatz profinite transfer & Artin primitive-root microscope (`617L`, `HAS_NUMPY`-guarded with exact `Fraction` oracle, zero loops/comprehensions) backing Lean `#647` (`p = 3` vs `p = 5` Bellman `s = 1.0`, LP-free `L_{1, alpha}^n 1` sweep locked at `r_min = 79`, Dirichlet-character spectra, `DE-0360`) |
| `disjoint_3adic_starvation_dynamics_ops.py` | `#641` closed-form `p = 3` martingale oracle, `3`-adic starvation dynamics, and Track A four-regime `min_h` audit `run_four_regime_min_h_starvation_audit` (`634`L, `HAS_NUMPY` + pure-stdlib fallback, zero loops/comprehensions, `DE-0352`, `DE-0386..DE-0391`) |
| `disjoint_cyclic_kl_hochman_ops.py` | `#648` exact level-2 cylinder, `div2`-closed support (incl. `p = 7` dead cosets), cyclic log-product oracle, `#625` critical slope `s_*(p)`, certified primal-marginal residual diagnostics, and Track B stationary Doob quotient & `m = 4B` certificate audit `run_stationary_doob_quotient_track_b_audit` (`645`L, `HAS_NUMPY` + pure-stdlib fallback, zero loops/comprehensions, `DE-0362`, `DE-0388..DE-0389`) |
| `disjoint_two_map_eigenmeasure_ops.py` | `#649` Bellman-optimal left-eigenvector primal `nu_B` (exact zero-slack equality `<= 2.78e-16` for `p = 3, 5`), sub-unit `L^q` collapse, fixed-`k` Haar `L^2` convergence vs explosion, and `p = 3` `[3/4, 3/2]` `Fraction` oracle (zero loops/comprehensions, `DE-0364`) |
| `disjoint_kahane_peyriere_rigidity_ops.py` | `#650` Kahane-Peyriere curve `α_KP(p)`, exact KL/JS conservation (`<= 1.78e-15`), `p = 5, alpha = s_*(5)` Haar convergence, and Probe `D1` `4`-step `T_0^{-j}(S_1)` full-covering `L^2` ratio oracle (zero loops/comprehensions, `DE-0367`) |
| `disjoint_convolution_conductor_ops.py` | `#651` multiplicative convolution `σ_k = γ_{α,k} * τ_k`, Young `l^∞`/`l^2`/entropy bounds, Dirichlet spectral envelope, conductor-shift nilpotency, primitive shell energy cascade, Probe `D2a` (`DE-0370`), and Probe `D2b` (`DE-0371`) (zero loops/comprehensions) |
| `disjoint_word_cycle_energy_ops.py` | `#652` exact `n`-step parity-word adjoint conservation, `p`-adic periodic-orbit decay & Kakutani-corner suppression (inverting `DE-0136`), Plancherel primitive-shell decomposition, universal `TV -> KL / L^q` lower bounds, Probe `D3a` non-monotone Renyi dimensions (`DE-0374`), and Probe `D3b` word-shell Haar cap failure (`DE-0375`) (zero loops/comprehensions) |
| `disjoint_linear_kirchhoff_floor_ops.py` | Track 1 exact `Fraction`/NumPy `normalizedSyracuseDensity` floor microscope (`L0`--`L3`: exact `5/21` oracle, `alpha`-grid power vs. exp fits, Haar left tail & `7 mod 9` visit count, finite-`M` rational/argmin thread scan; `DE-0376`), `#660` Kakutani corner spread & `v / h_{B-1}` sharpness oracle (`run_kakutani_bellman_spread_660_audit`), and `#661` Doob `h`-transform Bellman quotient & multi-scale step-ratio monotonicity oracle (`run_doob_quotient_step_ratio_661_audit`; `617`L, no `*Analyzer`, zero loops/comprehensions) |
| `disjoint_bellman_radius_ladder_ops.py` | Track 3 `klBellmanRadius` ladder, `#653` power-scaling microscope (`B1`--`B5`: Collatz-Wielandt gap `<= 1.78e-15`, `kappa_B` collapse `DE-0377`, policy locality `DE-0378`, `1,600/1,600` pointwise power checks, `1`-step telescoping saturation `DE-0379`, plus `N1`--`N3` extensions `DE-0380`--`DE-0381`), and `#658` exact two-map / policy-equivariance / Haar-shell-log-ratio / potential-reduction / fiber-oscillation sandwich oracle (`run_bellman_twomap_fiber_sandwich_658_audit`, `all_ok = true`; no `*Analyzer`, zero loops/comprehensions) |
| `disjoint_strict_subadditivity_defect_ops.py` | `#654`--`#657` exact Euler-theorem two-map recurrence, zero-loss `rpow` subadditivity defect conservation & telescoping oracle, two-root `α_KP(p)` bracketing (`p = 3, 5, 11, 13`), Foil-2 sign-flip check, `p = 5` left-root ladder, `N4` multi-step telescoping, `E1`--`E3` eigenmeasure defect probes (`--eigenmeasure`, `max_id_res = 4.649e-16`), `#656` universal Haar log-ratio conservation / `DE-0384` concave kink / `log(4/p)` sign-flip / `α = 81/100` prime-cutoff audit, and `#657` general-weight log-ratio master identity / Bellman slack cancellation (`DE-0385`) / `π₁` log-Jensen audit (zero loops/comprehensions, no `*Analyzer`, `DE-0382`--`DE-0385`) |
| `disjoint_set_workbench.py` | `DisjointSetConfig`, `DisjointSetAuditReport`, `DisjointSetViewProbe(Probe)`, `DisjointSetViewAnalyzer` |

CLI routers: `stern-brocot-delta2-cycles/tools/collatz_cbr/cli_lab_disjoint_sets.py` (`19` subcommands) and `cli_lab_disjoint_sets_b.py` (`disjoint-cyclic-kl-hochman`, `disjoint-two-map-eigenmeasure`, `disjoint-kahane-peyriere-rigidity`, `disjoint-convolution-conductor-rigidity`, `disjoint-word-cycle-energy-divergence`, `disjoint-linear-kirchhoff-floor`, `disjoint-bellman-radius-ladder`, `disjoint-strict-subadditivity-defect`, total `lab_cmds = 130`, `97` `wall1_lab` / `100` `collatz_cbr` `*Analyzer` classes, verified frontier `915 = 667 + 248` across `964 = 831 + 133` `.lean` files with `20`-theorem comparator, `#645`--`#667`, `#243`--`#248`, `DE-0001..DE-0391`).

---

## 3. Standard CLI Workflows

```bash
# 1. Certify exact rational K_r nilpotency, #389 towerEigVec parity, and DE-0136 growth
.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-kirchhoff-formula --max-level 4

# 2. Sample disjoint backward branch sets, maximal unbranched chains, and density fit
.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-branch-sample --bits 12 --root 11

# 3. Measure Q_{B-1} Walsh orthogonality, Hamming cuts, and Cordoba-Kakeya tube overlaps
.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-hypercube-kakeya --bits 12 --mod2-bits 4 --mod3-exp 2

# 4. Run full Stage 1 & Stage 3 5-Foil disjoint-set audit (B = 10, 12, 14, 16)
.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-set-audit --bits 10,12,14,16 --json

# 5. Run Stage 1 #423 pinhole probe (vBar, negative moments, TopShellMaxEnv DFT, starvation escape)
.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-stage1-vbar-probe --max-k 12 --bits 10,12,14,16 --fourier-max-k 6 --max-generations 24 --json

# 6. Run B1 nonlinear min-over-lifts Perron probe (DE-0334) and #624/#625 oracle sweep
.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-min-envelope-probe --max-m 7 --max-r 13 --json

# 7. Run W3-B Part 2 dual-weighted truncation audit (DE-0337) and #626 exact oracle
.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-truncation-subshift-audit --bits 10,12,14,16 --max-r 8 --json

# 8. Run #629 macro-chain resolvent oracle, DE-0339 min-envelope test, and ascending-chain partition audit
.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-macro-chain-audit --bits 10,12,14,16 --max-m 5 --json

# 9. Run #631 periodic-multiplier, cross-prime composite Kirchhoff, and 00-free Pillai/block-Horner audit
.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-cross-prime-audit --bits 10,12,14,16 --json

# 10. Run #632 1-pair Pillai finiteness & constant-valuation super-block audit
.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-pillai-superblock-audit --json

# 11. Run exact lift-conserving Krasikov-Lagarias asymptotic LP audit (DE-0344: matches T_min^(k-1))
.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-krasikov-lp-limit --max-k 8 --json

# 12. Run #633 arbitrary-period rational-centre finiteness, all-v recurrence, & Wall-2 suffix-min oracle
.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-general-period-audit --json

# 13. Run #634 Krasikov-Lagarias MDP lift-policy extractor, mod 2^b collapse (DE-0345), & Perron parity oracle
.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-krasikov-mdp-policy --max-k 8 --json

# 14. Run #636 exact multi-scale telescoping T_lift, Syracuse min_h scaling, spike-excision (DE-0347), & accelerated-base audit
/Users/ignatiuspang/anaconda3/bin/python3 stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-telescoping-min-h --max-m 13 --json

# 15. Run #638 Fekete spectral collapse exact oracle & Q_B / Q_tilde_B L^2-mixing escape sweep (DE-0349)
/Users/ignatiuspang/anaconda3/bin/python3 stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-fekete-jensen-escape --max-b 5 --json

# 16. Run #641 closed-form p=3 martingale oracle, r_min(M) branching (M=8: 19519), survival tail, & spike-capped escape sweep (DE-0352)
/Users/ignatiuspang/anaconda3/bin/python3 stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-starvation-dynamics --max-m 12 --max-b 5 --json

# 17. Run #643 exact Bellman-Fekete spectral adversary microscope (B = 1..7)
python3 stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-bellman-spectrum --max-b 7 --iters 280 --json

# 18. Run #645 profinite Farkas/Holder/Konig-thread microscope (B = 1..8, DE-0357)
python3 stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-profinite-thread-microscope --max-b 8 --json

# 19. Run #647 two-map forward-Collatz transfer & primitive-root microscope (DE-0360)
python3 stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-two-map-collatz-ifs --max-n 12 --p3-max-b 6 --p5-max-b 4 --iters 200 --char-p3-b 5 --char-p5-b 3 --json

# 19. Run standalone 5-Foil gate self-test
.venv/bin/python .agents/skills/collatz-disjoint-set-lab/scripts/audit_disjoint_set_gate.py --self-test
```

---

## 4. Promotion & Logging Protocol

- **Stage 1 (Krasikov horizon & mod-$3^r$ self-correction past $3^k > 2^B$):** Promote to Lean 4 only after passing `rust_sieve treadmill-audit` (`ApprovedForLean`) and proving it does **not** duplicate `#389` or assume uniform boundedness of $h_r$ (`DE-0136`).
- **Stage 3 (inter-basin hypercube/Kakeya separation):** Require strict multi-scale separation of `3x+1` from `3x-1` (`{1, 5, 17}`), `3x+5`, `3x+13`, `Foil 3` (`c = 9`), `5x+1`, and matched random partitions (`cut_over_random` or `cordoba_over_random` margin `> 0.15` across all foils). If not achieved, log sequential `DE-XXXX` identically in both `DEAD_ENDS_AND_TREADMILL_CATALOGUE.md` mirrors.

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-12-24 -->
