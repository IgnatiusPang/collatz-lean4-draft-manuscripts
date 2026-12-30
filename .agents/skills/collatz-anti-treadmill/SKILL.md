---
name: collatz-anti-treadmill
description: >-
  Mandatory structural quality gate, dead-end catalogue consult-and-append loop (DE-XXXX),
  ansatz-family sunset circuit-breaker (Pattern #18), and 5-Foil pre-flight sieve workflow
  for any Collatz, Syracuse, or (bx + c)/a cycle-exclusion, stopping-time, Lyapunov, or
  Diophantine formalisation or research plan. Rejects finite-m bumps, +k-bit sieve extensions,
  tautological bridges, patch-chain micro-treadmills, and bounded decide tables.
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-12-29 -->
<!-- apaf_approved: true -->
<!-- apaf_version: "2.10.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# Collatz Anti-Treadmill Structural Gate & 5-Foil Sieve (`collatz-anti-treadmill`)

Before proposing, planning, or formalising any theorem, script, or Lean 4 module in any Collatz-related repository, consult [`DEAD_ENDS_AND_TREADMILL_CATALOGUE.md`](../../../../collatz-lean4-draft-hidden/invariant-discovery-lab/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md) and [`AGENT_FAILED_INVARIANT_LEDGER.md`](../../../../collatz-lean4-draft-hidden/invariant-discovery-lab/AGENT_FAILED_INVARIANT_LEDGER.md) first, then enforce a strict **universal ($m \to \infty$, $\forall n$, $\forall S$, $\forall p$) structural-only** standard, `Pattern #18` ansatz-family sunset limits, and automated **5-Foil pre-flight screening + persistent failure logging** (`AF-XXXX` and `DE-XXXX`).

> [!CAUTION]
> If a proposed track only increments a finite horizon (`m <= 34 -> 37`, `+1`-bit `SieveFloor`, `S <= N` lookup table), matches an already-refuted signature (`FI-*`, `MR-*`, `AF-*`) in `collatz_invariant_sieve`, **re-enters a retired `Pattern #18` ansatz family**, or fails `treadmill-audit`, **drop the track immediately**.

## 1. Forbidden Treadmill Patterns (Immediate Rejection)

1. **Incremental Finite-$m$ Circuit Bumps (`m <= M -> m <= M + d`):** Never tune or extend Simons-de Weger / Hercher cascades without a qualitatively new $m \to \infty$ mechanism.
2. **Incremental `+1` / `+k`-Bit Sieve, Residue-Tree, or Popcount Extensions:** Never add another finite tier to `SieveFloor`, `mod 2^W` drop trees, or fixed `popcount <= P` casework.
3. **Bounded-Horizon `S <= N` / `k <= K` Brute-Force `decide` Tables:** Never replace a universal ($\forall S$, $\forall n$, $\forall p$) proof with a lookup table up to cutoff $N$.
4. **In-Regime Constant Shaving & Algebraic Disguises:** Never tweak minor constants or rewrite algebraically equivalent linear expressions (`W2-B1` conservation shifts, cyclic rotations, positive rational scalings) inside a refuted ansatz class.
5. **Convergent-Slice Horizon & Tree-Depth Pushing:** Never chase open slices by deepening fixed-$d$ lookback trees or enlarging static prime tables.
6. **Multi-Step Horizon Tabulation:** Never tabulate `C_min(1..M)` across $m = 4, 5, 6, \dots$ unless collapsing immediately into an inductive $\forall k$ or $\forall m$ theorem.
7. **Parameter-Grid Trawling Meta-Treadmill:** Never scale candidate grids to trawl for algebraic corollaries; use `collatz_invariant_sieve` strictly as a **sniper rifle**.
8. **Tautological Conditional-Bridge / Equivalent-Reformulation Treadmill:** Reject any `Hyp -> Target` theorem where `Hyp` is algebraically, graph-theoretically, or Plancherel-equivalent to the target (including `DE-0389` `q_spread` and `DE-0392` `avg_parent_ratio`).
9. **Diminishing-Returns Barrier-Cataloguing Treadmill:** Do not author new Lean 4 barrier modules for repeated manifestations of the same convex, local-congruence, or spectral-norm wall; verify in Python/Rust first and log `AF-*` / `DE-*`.
10. **3-Adic Low-Frequency Fourier Non-Concentration & Unweighted $\ell^2$ Renewal (`DE-0024`):** Screen via `three-adic-fourier-gate --record` (`AF-0007`) and `treadmill-audit`.
11. **Sub-Entropy Subclass-Carving (`Pattern #11`, `DE-0043`):** Reject Tier-3A exclusions restricted to parity-word subclasses of entropy $< H_2(\log_3 2) = 0.94996$.
12. **Regime-I Polynomial-Box-Conditional (`Pattern #12`, `DE-0042`):** Reject exclusions assuming $x_{\max} \le \mathrm{poly}(S)$ without closing Regime-II super-polynomial excursions ($x_{\max} \gg S^{14}$).
13. **Equivalent-Frontier Witness Re-Packaging (`Pattern #13`):** Reject new `Witness` wrappers merely equivalent to `Tier3A_NoNontrivialPositiveCycles`.
14. **High-Height / $2$-Adic Sign-Blindness (`Pattern #14`, `DE-0187`--`DE-0198`):** Require clearing (i) $x \mapsto -x$ and $O(1/x_0)$ blindness, (ii) measure-zero blindness, and (iii) fixed-rank/per-word collapse.
15. **Phase-Transition Horizon & Global-Integrality Gate (`Pattern #15`, `DE-0219`--`DE-0245`):** Do not test standalone `L = B` / `2 B` averages; target exact global integrality across $L \in [6 B, 21 B]$.
16. **Post-`#615` Rapid-Triage Mirage & Odd-`c` Scaling Gate (`Pattern #16`, `DE-0275`--`DE-0289`):** Require odd-`c` rescaled controls, free-depth/height-parity-matched nulls, positive `foil1a_margin_last`, persistence across `L = 15..18` and `B = 81..86`, and exact `Fraction` LP dual certification.
17. **Outside-Paradigm Phantom & Cross-Adelic Equipartition Gate (`Pattern #17`, `DE-0290`--`DE-0337`):** All `29` post-`DE-0289` outside-paradigm tracks (`DE-0290`--`DE-0318`) plus `DE-0319`--`DE-0337` closed cleanly against `#616`--`#627`. Full verbatim archive: [pattern17_outside_paradigms_archive.md](./references/pattern17_outside_paradigms_archive.md).
18. **Ansatz-Family Patch-Chain Micro-Treadmill & Sunset Circuit-Breaker (`Pattern #18`, `DE-0386..DE-0544`):**
    - Declare an explicit `ansatz_family` ID in every plan (Wall 3 `Q1`: [`wall3_q1_family_ledger.json`](../collatz-disjoint-set-lab/references/wall3_q1_family_ledger.json); **`15 / 105` `RETIRED`**, `90` active: `88` at `1` kill incl. `W3-R20A..L36`, plus `W3-R20B`/`W3-R35C` at `0` kills empirical diagnostic).
    - **Hard sunset cap:** **`2` consecutive `DE` kills** (or **`3` total**) mark a family `RETIRED` unless a reproducible counterexample breaks the kill hypothesis.
    - **Retired `DE-0414..DE-0466` sub-routes:** multi-step AM-GM/Holder/Gram (`DE-0414`), $\mathrm{BMO}^-$ (`DE-0415`), $X_M$/Parseval/`ExactPrefixGood` (`DE-0416`), shell log-shift/Doob-KL (`DE-0417`), `W1C-B5A/B5B` (`DE-0418..DE-0421`), `W2-B6A` (`DE-0422..DE-0423`), `W3-EXT-A/B` (`DE-0428..DE-0431`), `W3-R6B` (`DE-0437/0439/0440`), `W1C-R12` (`DE-0442..DE-0443`), `R14` `S_0`-core transfer (`DE-0444`), `W3-R15A` `P_{S_0}` Doeblin/gap (`DE-0445`), `W3-R15B` `D_B^{top}` (`DE-0446`), `W1C-R15C` `h_min = 2` integer-tube collisions (`DE-0447`), `W1C-R16A` Dedekind sums (`DE-0448`), `W3-R16A` Dirichlet/Kemeny/resistance/Hellinger (`DE-0449`), `W3-Q1-AffBranchPairing-Decoupling` (`DE-0450`), `W3-R17A` GMC/FKG (`DE-0451`), `W3-R17B` compressed Sinkhorn (`DE-0452`), `W3-R17C` conductor-Fourier `L^2`/`l^inf` (`DE-0453`), `W3-R18A` fixed-point tube excision (`DE-0454`), `W3-R18B` Karp MPG tropical recentring (`DE-0455`), `W3-R19A` CW primal anatomy (`DE-0456`), `W3-R19B` soft-Karp/`E_B`-shell (`DE-0457`), `W3-R20A` `H_M` sublevel intersection (`DE-0458`), `W3-R21` rank-1 `q`-series `E_min`/escape-multiplier/pure-PL `R^2` trap (`DE-0459`), `W3-R22A` ultrametric $\mathrm{VMO}^-$/Garnett-Jones (`DE-0460`), `W3-R22B` Doob martingale CWW/Freedman (`DE-0461`), `W3-R23A` spine-tilted $\Theta_q$/sibling spread (`DE-0462`), `W3-R23B` 7-regime $\tau_M(s)$/bulk KP coupling (`DE-0463`), `W3-R24A` $p$-adic Frostman $D_2(Q_{M,q})$/Riesz $I_s$ (`DE-0464`), `W1C-R24B` bi-radix `(2^L, 3^k)` Minkowski lattice height (`DE-0465`), `W3-R25A` ultrametric $C^\gamma$/$B^\gamma_{q,\infty}$ Lasota-Yorke RPF (`DE-0466`), `W3-R26A..C` finite-$K$ IFS/Feng, Iwasawa $\Theta$ top-cap, and cold-spot Padé/CW (`DE-0467..DE-0469`), `W3-R27` exact-$r$ carry conv (`DE-0470`), `W3-R27B` small-$\alpha$/pole-free (`DE-0471..DE-0472`), and one-sided semigroup `E_2` (`DE-0473`).
    - **Pause & 10-Model Symbolic Gate:** Require external non-covariant Archimedean or global-integrality machinery outside `DE-0001..DE-0544` (`3` zero-Lean rounds trigger a fork). Run `cbr.py lab disjoint-padic-symbolic-preflight --json` (`model_count: 10`, `RamBudgetSpec`) before dense `>= 3^{14}`/`5^9` Wall 3 sweeps; route $c$-blind `Q1` proposals to `audit_disjoint_set_gate.py --mode q1-paper-gate`.
    - **Wall 3 `Q1` Strategic Rule:** Ban blind automated finite-$B$ CW/pole-cap/Bellman/Schur sweeps (`DE-0386..DE-0510`, `SB #677`). Focus `Q1` on paper-first math for $\alpha_{\max}(\nu_{3, 1}) = 1$ and measurable frontier gains; `Pattern #18` retires exhausted ansatz families fast (e.g. Hour-1 `DE-0552`), never the open problem.

### 1.1 Epistemic Safeguards & Evidence-Override Protocol

1. **False-Negative Guard:** Do not reject sound mechanisms that accept genuine short-horizon `3x + 1` survivors ($L \le 6 B$) or combine $L^2$/block estimates with global integrality across $L \in [6 B, 21 B]$.
2. **False-Positive Guard:** Reject trivial `c == 1` anchoring and single-$B$ (`B <= 12`) `< 1` coincidences whose multi-$B$ slope drifts toward `>= 1`.
3. **Counterexample Override:** Treat `Patterns #10`--`#18` and `DE-XXXX` entries as falsifiable priors scoped to their tested hypotheses. A reproducible Rust/Python counterexample breaking a kill assumption reopens the gate.
4. **Last-Cliff-Face Calibration & Kill-in-5-Minutes Filter:** Three final walls remain on Wall 1C (`#612` Poisson variance floor, `#614`/`#615` origin-anchored Re/Im reflection barrier and `DE-0219` `0.475 L` ceiling, and Regime-B `h_min = 2` chains). On Wall 1/2, discard any idea on paper that does not provably fail on `3x - 1` or applies `|.|`/CS/Parseval before using `+1`. Run `proof_lab paper-gate` (Wall 1/2) or `audit_disjoint_set_gate.py --mode q1-paper-gate` (Wall 3 `Q1`) before coding.
5. **Two-Axis Evaluation & Frontier-Yield Calibration:** Never conflate low one-run closure probability with "stop working on Wall 3 / `Q1`". Always report **(a) Conjecture-Closure Status** (`collatz_conjecture_closed = false`, `wall3_q1_closed = false`, exact cliff e.g. `T0 -> T2` / escaping `SB #677`) separately from **(b) Frontier-Yield Status** (measurable unconditional progress such as tightening $\alpha_{\max}(\nu_{3, 1})$ `> 30 -> 2.1403 -> 1.8212`, stronger universal regimes such as polynomial-block `T0`, or live unexplained positive anomalies such as Wave 28's deep-cold escape at low compute/quota cost). Retire dead ansatz families (`Pattern #18`), not the open problem, while strictly banning micro-lemma Lean bloat, finite-$k$ bumps, near-circular bootstraps, and redundant barrier-only Lean files.

## 2. Legitimate Uses of Finite Kernel Computation (`rfl` / `decide`)

Finite kernel computation (`rfl`, `decide`, zero `Lean.ofReduceBool` / `native_decide`) is valid only for:
1. **Inductive / Universal Base Cases** supporting an asymptotic $\forall n \ge n_0$ proof.
2. **Fixed Generator Algebra** powering an infinite $\forall n$ or $\forall s \ne []$ hierarchy.
3. **Mandatory Witnesses & Sharp Barrier Counterexamples** (explicit $> 2^{27}$ non-vacuity witnesses and Foil `F1`--`F5` / $\mathbb{Z}[1/6]$ ghosts).

## 3. Mandatory Pre-Plan & Pre-Implementation Check

| Gate Question | Pass Requirement | Action on Failure |
| :--- | :--- | :--- |
| **1. Infinite Quantification?** | Quantifies universally ($m \to \infty$, $\forall S$, $\forall n$, $\forall p$) | Drop immediately |
| **2. Genuine Structural Mechanism?** | New algebraic, Diophantine, dynamical, or formal-barrier mechanism | Redesign or reject |
| **3. Paper-Gate & Sunset Clearance?** | Wall 1/2: `proof_lab paper-gate` + `collatz_invariant_sieve`; Wall 3 `Q1`: `audit_disjoint_set_gate.py --mode q1-paper-gate` + `Pattern #18` (`wall3_q1_family_ledger.json`) | Block coding |
| **4. Fast Pre-Filter & Non-Tautology?** | Screened in Rust/Python (`Wall3Q1FastScreener` `< 2 s` for `Q1`) and `treadmill-audit` returns `ApprovedForLean` | Block Lean edits |
| **5. Dead-End Catalogue Loop (`DE-XXXX`)?** | Consulted catalogue before proposing; append any failure sequentially to both mirrors | Halt |

## 4. Mandatory Sniper-Only Sieve & Recording Procedure

Use `collatz_invariant_sieve` strictly as a **sniper rifle, never a trawler** (never read the `18 MB` `output/mass_failed_invariants_registry.json` into context):

```bash
cargo run --release --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- query-profile
cargo run --release --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- query-profile --foil F3
cargo run --release --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- sniper
cargo run --release --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- check <batch.json> --record
cargo run --release --offline --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- open-mixture-moment-gate --record
cargo run --release --offline --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- three-adic-fourier-gate --record
cargo run --release --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- treadmill-audit <lean_proposal.json>
```

Schema and example: [candidate_spec_schema.md](./references/candidate_spec_schema.md), [sample_batch.json](./examples/sample_batch.json). Triage: `SyntacticPreflightBlocked`/`SemanticPreflightBlocked` (stop immediately), `CertifiedRefuted` (confirm `AF-*` logged), `QuarantinedLeaky` (never permanently blacklist), `Survived`/`ApprovedForLean` (eligible for Lean).

## 5. Consult & Append Dead-End Catalogue (`DE-XXXX`) Protocol

1. **Before every proposal:** Read [`DEAD_ENDS_AND_TREADMILL_CATALOGUE.md`](../../../../collatz-lean4-draft-hidden/invariant-discovery-lab/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md) and [`AGENT_FAILED_INVARIANT_LEDGER.md`](../../../../collatz-lean4-draft-hidden/invariant-discovery-lab/AGENT_FAILED_INVARIANT_LEDGER.md), and state in one sentence which prior barrier and `Pattern #18` family status the proposal clears.
2. **After every failed probe:** Persist Rust-sieve failures with `--record` (`AF-XXXX`). Append Python, analytical, conceptual, or meta-treadmill refutations sequentially as `DE-XXXX` identically in **both** catalogue mirrors (`diff -u` exit `0`), and update `wall3_q1_family_ledger.json` for any Wall 3 `Q1` kill.
3. **Live Verified Snapshot (`2026-12-27`, L36/`v1.80.0`):** `1,015 = 710 (SB) + 305 (PT)` Lean `v4.36.0` decls (`SB`: `933` files, max `949`L, `0` clones, `SB #710`; `PT`: `214` files, max `799`L, `0` clones, `PT #305` dyadic/Dirichlet), `5/5` live `bwrap` (`6/6` arch `--paranoid`), `132` `cbr.py lab` cmds (`100` `*Analyzer`), `10`-model OOP, `DE-0001..DE-0544`, `AF-0001..AF-0007`, `15 / 105` `Q1` `RETIRED` (`90` active: `88` at `1`, `2` at `0`), `SB #672..#710` & `PT #265..#305` banked, `collatz_conjecture_closed = false`. Chronicle: [milestone_and_de_chronicle.md](./references/milestone_and_de_chronicle.md).

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-12-29 -->
