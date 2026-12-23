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
<!-- apaf_version: "1.4.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# Collatz Disjoint-Set, Hypercube Partition, & Córdoba-Kakeya Lab (`collatz-disjoint-set-lab`)

Use this skill alongside [`collatz-wall1-lab`](../collatz-wall1-lab/SKILL.md), [`collatz-barrier-breaking-math`](../collatz-barrier-breaking-math/SKILL.md), and [`collatz-anti-treadmill`](../collatz-anti-treadmill/SKILL.md) when studying pairwise-disjoint backward branch sets $\mathrm{ReachesSeed}(w) \cap [1, 2^B)$, exact rational $3$-adic Kirchhoff operators $K_r$, hypercube $Q_{B-1}$ partition geometry, or bi-radix Córdoba-Kakeya tube packing.

---

## 1. Mandatory Deduplication & Anti-Treadmill Guardrails

1. **Do not re-prove Lean `#389` / `#623` / `#624` / `#625` / `#626` / `#627` / `#628` or forget `DE-0136`:** Lean 4 `ModThreePowMartingaleTowerResolventBase.lean` and `ModThreePowMartingaleOrthogonalityAndSingularityCore.lean` (`#389`) prove `towerEigVec k` ($\forall k \ge 1$, equal to $\frac{21}{2} h_k^{(+1)}$ identically), martingale consistency, and $L^2$ Pythagoras orthogonality. Lean `#623` (`KirchhoffOperatorNilpotencyBase.lean` + `KirchhoffOperatorNilpotencyCore.lean`) proves universal $K_r^{(c)}$ nilpotency, odd-$c$ conjugacy, `#389` bridge, and `DE-0136` growth. Lean `#624` (`ParametricKirchhoffOperatorBase.lean` + `ParametricKirchhoffPhaseTransitionCore.lean`) extends this to all $s > 0$ ($\lambda_3(s) = 3^{s - 1} / (2^s - 1)$), transfers `#421`'s $L^2$/$L^p$/Orlicz bounds to all $3 \nmid c$, and pins down the exact Kakutani singularity corner threshold $s_{\mathrm{sing}} = \log_2(3/2)$. Lean `#625` (`GeneralPrimeKirchhoffOperatorBase.lean` + `GeneralPrimeKirchhoffSlopeDichotomyBase.lean` + `GeneralPrimeKirchhoffOperatorCore.lean`) proves universal all-odd-prime $p \ge 3$ $r$-step rank-$1$ nilpotency ($\lambda_p(s) = p^{s - 1} / (2^s - 1)$), positivity vs. dead-coset dichotomy (`p = 3, 5` vs. `p = 7` `{3, 5, 6}`), and universal critical-slope dichotomy (`p = 3` vs. $\forall p \ge 5$, $s_*(5) \in (1/2, 2/3)$). Lean `#626` (`TruncatedSubshiftKirchhoffBase.lean` + `TruncatedSubshiftKirchhoffCore.lean`) proves universal truncated `0^A`-free subshift Kirchhoff operator `K_r^{(c, A)}(s)` rank-$1$ nilpotency ($\lambda_3^{(A)}(s) = 3^{s - 1}(1 - 2^{-s A})/(2^s - 1)$, `1 - 2^{-A}` at `s = 1`), pointwise dominance by `#624`, convergence as $A \to \infty$, and the sharp W1-B subshift volume-obstruction dichotomy ($A \in \{1, 2, 3\}$ strictly $< 1$ on $(0, 1]$ vs. $\forall A \ge 4$ unique $s_*(A) \in (0, 1)$ with $3/5 < s_*(4) < 2/3$ and $s_*(A) \to 1$; `collatz_conjecture_closed = false`). Lean `#627` (`GeneralPrimeTruncatedSubshiftKirchhoffBase.lean` + `GeneralPrimeTruncatedNilpotencyBase.lean` + `GeneralPrimeTruncatedSlopeDichotomyBase.lean` + `GeneralPrimeTruncatedSubshiftKirchhoffCore.lean`) unifies `#625` and `#626` across all odd primes $p \ge 3$, $A \ge 1$, $r \ge 1$, $s > 0$, $p \nmid c$, proving universal $r$-step rank-$1$ nilpotency, exact $r = 1$ live support cardinality $\min(A, \operatorname{ord}_p(2))$, double dead-coset positivity iff ($\operatorname{ord}_p(2) = p - 1 \land A \ge p - 1$), exact stationary-weight fidelity iff ($\operatorname{ord}_p(2) \mid A$), and the universal prime-subshift critical-exponent dichotomy ($A \le p$ subcritical on $(0, 1]$ vs. $A \ge p + 1$ unique $s_*(p, A) \in (0, 1)$ with $s_*(3, A) \to 1$, $s_*(p, A) < s_*(p) < 1$ and $s_*(p, A) \uparrow s_*(p)$ for all $p \ge 5$, and $1/4 < s_*(5, 6) < 1/3$). Lean `#628` (`GeneralPrimeKakutaniCornerBase.lean` + `GeneralPrimeKakutaniCornerCore.lean`, standalone Mathlib-only cone) completes the odd-prime Kakutani corner-factor dichotomy at $y_*(p, r) = -(p - 2)^{-1} \bmod p^r$ ($s_{\mathrm{sing}}(p) = \log_2(p / (p - 1))$, $A \le p$ unbounded for all $s > 0$ vs. $A \ge p + 1$ unique $s_{\mathrm{sing}}(p, A) \uparrow s_{\mathrm{sing}}(p)$, exact $A = 1$ Dirac bound $(p - 1) p^{r - 1}$, moment-phase identity $\Phi_{p, A}(s, q) = \lambda_p^{(A)}(s q) / \lambda_p^{(A)}(s)^q$, and $\forall p \ge 5, \forall s > 1, 1 < \lambda_p(s)$).
2. **Avoid already-falsified routes:** `DE-0107` (truncated lower-boundary Krasikov LPs), `DE-0109`/`DE-0110`/`DE-0111` (uniform $c_0 / w^\beta$ for $\beta < 0.81$), `DE-0240`/`DE-0290`/`DE-0301`/`DE-0309`/`DE-0315`/`DE-0329` (naive Walsh/Delsarte on forward cones & 2-slope Dvir Kakeya), `DE-0287` (generic finite-set flow LPs), `DE-0322` (Berg-Meinardus basin generating functions), `DE-0332` (Stage 3 $Q_{B-1}$ Hamming cuts & Córdoba-Kakeya $L^2$ bush ratios), `DE-0333` (coupled negative-moment 1-step contractions on $v^{(k)}$ & mod-$3^k$ Wiener $L^1$ DFT bounds on `towerMaxEnv`), `DE-0334` (finite-$m$ `T_min^(m)` Perron constant bumps without proving $\rho_{\min}(m) \to 1$ or $\rho_{\min}^* < 1$ universally), `DE-0335` (Wall 2 disjoint deviation-cone packing along the `3R - 1` shadow, dominated by `#539` and evaded by sparse fast divergence), `DE-0336` (Wall 1 Two-Pincer fixed-`|c| = 1` basin-conditioned Tao `o(1/M)` upgrade, blocked by `post-tao-density-bridge` Stage V `(\log M)^{-c \log\log\log M}` / `delta^{1/2}` transfer and growing-`|c|` `c N_{>0}` traps), `DE-0337` (Stage 1 dual-weighted finite-cutoff `h_r^{(+1, s)}` truncation past `3^r > 2^B` with `56.12x` Kakutani corner spikes and `DE-0141` `O(delta^{1/3})` truncated Doob `L^{3/2}` loss), and `DE-0338` (universal `∀ m` `h_m^theta` / `max(h_m, eps)` Side-A test vectors and single-residue greedy stationary policies on `T_min^(m)`).
3. **Zero-loop & Python `3.9.6`-safe mandate:** All modules in this lab have zero `for`/`while` loops, zero multi-clause/nested comprehensions, `HAS_SYMPY`-guarded `DomainMatrix(QQ)` with pure `Fraction` fallback, `< 500` lines/file, and APAF watermark footers.

---

## 2. Reusable OOP Modules & API

All modules live under `stern-brocot-delta2-cycles/tools/collatz_cbr/wall1_lab/` and are re-exported from `wall1_lab` and `collatz_cbr`:

| Module | Key Public Classes |
| :--- | :--- |
| `disjoint_branch_sampler_ops.py` | `BranchChainSet`, `BranchLinkEdge`, `MaximalBranchDecompositionEngine`, `BoundaryAntichainBuilder`, `DisjointBranchSetSampler` |
| `disjoint_kirchhoff_symbolic_ops.py` | `SymbolicKirchhoffOperatorEngine` (`K_r`, rank-$1$ nilpotency $(K_r)^r = \mathbf{h}_r \mathbf{1}^T / N_r$, `#389` parity), `DisjointPatternFormulaFitter` |
| `disjoint_hypercube_kakeya_ops.py` | `DisjointGeometryEmbedding` ABC, `HypercubePartitionAnalyzer` (`fwht_radix2` Plancherel orthogonality, Hamming 1-bit cuts, Stage 1 mod-$3^r$ self-correction, joint Walsh $\times$ mod-$3^r$ decay), `CordobaKakeyaTubeAnalyzer` (Córdoba $L^2$ bush ratios & shadow-overlap matrices $O_{w, w'}^{(b, r)}$) |
| `disjoint_stage1_vbar_ops.py` | `Stage1VbarProbeEngine` (single-cycle backward doubling solver, B1 `vBar`/`DE-0142` floor/negative-moment submartingale ratios, B2 `TopShellMaxEnv` stats & mod-$3^k$ DFT Wiener $L^1$ norm, B3 starvation-seed escape profiles) |
| `disjoint_min_envelope_ops.py` | `MinEnvelopePerronEngine` (exact `Fraction` certification and Perron solver for nonlinear min-over-lifts `T_min^(m)`, `r`-level `min_h` / negative-moment traces, and `3`-adic adversary probes, `DE-0334`), `ParametricKirchhoffOracleEngine` (pure-stdlib parity oracle for Lean `#624` and `#625`) |
| `disjoint_truncation_subshift_ops.py` | `DualWeightedTruncationAuditEngine` (fast `O(3^r)` doubling solver, finite-cutoff backward-tree dual-weighted truncation audit across `B = 10..18`, `r = 2..10`, and `DE-0141` Doob `L^{3/2}` `delta^{1/3}` balance, `DE-0337`), `TruncatedSubshiftKirchhoffOracleEngine` (exact `Fraction` & float parity oracles for Lean `#626` and general-prime `#627`, including `ord_p(2)` dead-coset and divisibility checks) |
| `disjoint_kakutani_corner_ops.py` | `GeneralPrimeKakutaniOracleEngine` (zero-loop pure-stdlib exact `Fraction` & float parity oracle for Lean `#628`: `y_*(p, r)`, `s_sing(p)`, `s_sing(p, A)`, moment-phase identity `Φ_{p, A}(s, q)`, and `E[h_{p, r}^2]` ratios approaching `λ_p(2) = p / 3`) |
| `disjoint_set_workbench.py` | `DisjointSetConfig`, `DisjointSetAuditReport`, `DisjointSetViewProbe(Probe)`, `DisjointSetViewAnalyzer` |

CLI router: `stern-brocot-delta2-cycles/tools/collatz_cbr/cli_lab_disjoint_sets.py` (`7` subcommands, total `lab_cmds = 108`).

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

# 8. Run standalone 5-Foil gate self-test
.venv/bin/python .agents/skills/collatz-disjoint-set-lab/scripts/audit_disjoint_set_gate.py --self-test
```

---

## 4. Promotion & Logging Protocol

- **Stage 1 (Krasikov horizon & mod-$3^r$ self-correction past $3^k > 2^B$):** Promote to Lean 4 only after passing `rust_sieve treadmill-audit` (`ApprovedForLean`) and proving it does **not** duplicate `#389` or assume uniform boundedness of $h_r$ (`DE-0136`).
- **Stage 3 (inter-basin hypercube/Kakeya separation):** Require strict multi-scale separation of `3x+1` from `3x-1` (`{1, 5, 17}`), `3x+5`, `3x+13`, `Foil 3` (`c = 9`), `5x+1`, and matched random partitions (`cut_over_random` or `cordoba_over_random` margin `> 0.15` across all foils). If not achieved, log sequential `DE-XXXX` identically in both `DEAD_ENDS_AND_TREADMILL_CATALOGUE.md` mirrors.

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-12-24 -->
