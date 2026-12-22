---
name: collatz-anti-treadmill
description: >-
  Mandatory structural quality gate, dead-end catalogue consult-and-append loop (DE-XXXX),
  and 5-Foil pre-flight sieve workflow for any Collatz, Syracuse, or (bx + c)/a cycle-exclusion,
  stopping-time, Lyapunov, or Diophantine formalisation or research plan. Rejects finite-m bumps,
  +k-bit sieve extensions, tautological bridges, and bounded decide tables; enforces reading
  DEAD_ENDS_AND_TREADMILL_CATALOGUE.md first and logging failed Rust/Python/math probes.
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-12-22 -->
<!-- apaf_approved: true -->
<!-- apaf_version: "2.0.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# Collatz Anti-Treadmill Structural Gate & 5-Foil Sieve (`collatz-anti-treadmill`)

Before proposing, planning, or formalising any theorem, script, or Lean 4 module in any Collatz-related repository, consult [`DEAD_ENDS_AND_TREADMILL_CATALOGUE.md`](../../../../collatz-lean4-draft-hidden/invariant-discovery-lab/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md) and [`AGENT_FAILED_INVARIANT_LEDGER.md`](../../../../collatz-lean4-draft-hidden/invariant-discovery-lab/AGENT_FAILED_INVARIANT_LEDGER.md) first, then enforce **both** a strict **universal ($m \to \infty$, $\forall n$, $\forall S$, $\forall p$) structural-only** standard and automated **5-Foil pre-flight screening + persistent failure logging** (`AF-XXXX` and `DE-XXXX`) via `../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve`. Do **not** spend compute or proof lines turning a finite crank one notch further or rediscovering a disguised failed ansatz.

> [!CAUTION]
> If a proposed track only increments a finite horizon (`m <= 34 -> 37`, `+1`-bit `SieveFloor`, `S <= N` lookup table), matches an already-refuted signature (`FI-*`, `MR-*`, `AF-*`) in `collatz_invariant_sieve`, **or** fails `treadmill-audit` (tautological conditional bridge or diminishing-returns barrier cataloguing), **drop the track immediately**.

---

## 1. Forbidden Treadmill Patterns (Immediate Rejection)

1. **Incremental Finite-$m$ Circuit Bumps (`m <= M -> m <= M + d`):**
   - Never tune or extend Simons–de Weger / Hercher convergent cascades without introducing a qualitatively new asymptotic mechanism scaling as $m \to \infty$.
2. **Incremental `+1` / `+k`-Bit Sieve, Residue-Tree, or Popcount Extensions:**
   - Never add another finite tier to `SieveFloor`, `mod 2^W` drop trees, or fixed `popcount <= P` casework using an already-formalised method.
3. **Bounded-Horizon `S <= N` / `k <= K` Brute-Force `decide` Tables:**
   - Never replace a universal ($\forall S$, $\forall n$, $\forall p$) algebraic or Diophantine proof with a finite-range lookup table up to an arbitrary cutoff $N$.
4. **In-Regime Constant Shaving & Algebraic Disguises:**
   - Never tweak minor constants or rewrite algebraically equivalent linear expressions (`W2-B1` conservation shifts, cyclic rotations, positive rational scalings) inside an already-refuted ansatz class.
5. **Convergent-Slice Horizon & Tree-Depth Pushing (`[1, 30]^2 -> [1, 80]^2`, deeper fixed-$d$ boundary trees, static prime tables $\le B$):**
   - Because $\log_2 3$ is irrational and block-sorted quotient upper bounds grow exponentially faster than fixed local moduli (`unbounded_coprime_slices_evade_every_fixed_depth_floor`), never chase open slices by deepening lookback trees ($d = 2 \to 3 \to 4$, CRT ceiling $\le 288^d$) or enlarging prime factor tables.
6. **Multi-Step Horizon Tabulation (`C_min(1..M)` via $\bmod\ 2^W$ tables):**
   - Never tabulate multi-step carry or drop minima across $m = 4, 5, 6, \dots$ unless collapsing immediately into a single inductive $\forall k \in \mathbb{N}$ or $\forall m$ cycle theorem (such as `syracuse_nontrivial_cycle_carry_rate_five_thirds`).
7. **Parameter-Grid Trawling Meta-Treadmill (`1.3k -> 27k -> 105k` candidates):**
   - Once a local template grammar's independent generators are identified, never scale the grid to trawl for algebraic corollaries. Use `collatz_invariant_sieve` strictly as a **sniper rifle** (`sniper` or `check <batch.json> --record` on targeted batches) to falsify a specific $\forall$ conjecture before attempting Lean 4 formalisation.
8. **Tautological Conditional-Bridge / Equivalent-Reformulation Treadmill:**
   - Reject any proposed `Hyp -> Tier3A` Lean theorem where `Hyp` is algebraically, combinatorial-graph, or Plancherel-equivalent to "no active seed closes a cycle" (e.g., bounding signed Fejér/Fourier sums over active seeds without an independent cancellation method, finite-box DAG-iff-coboundary equivalence when low-rank moments are blocked, or assuming an unproven deterministic post-$B_0 / 2$ drop hazard).
9. **Diminishing-Returns Barrier-Cataloguing Treadmill:**
   - Do not author new Lean 4 barrier modules for repeated manifestations of the same convex, local-congruence, or spectral-norm wall (`Trap #12`, `#13`, `#14`, `#15`, ...). Verify the counterexample in Python/Rust first (`open-mixture-moment-gate --record`, `cantor-intersection-sieve`, `three-adic-fourier-gate --record`) and log certified refutations concisely in `AF-*` and `AGENT_FAILED_INVARIANT_LEDGER.md` instead.
10. **3-Adic Low-Frequency Fourier Non-Concentration & Unweighted $\ell^2$ Renewal Treadmill (`DE-0024`):**
   - Reject unconditional or conditional "One-Sentence Translation" proposals claiming that a single phase wave $e(2^x / 3^{m+1})$ (or binomial shift $2^{A_t}-1$) prevents $3$-adic Fourier mass from concentrating in $|\theta| < \pi/3$, or seeking unweighted $\ell^2$ renewal contraction. Exact $3$-cubic Ramanujan annihilation zeros $k \equiv 0 \pmod 3$, yet multiplication preserves low-band mass ($\|P_{\text{low}} M_{w_m} P_{\text{low}}\|_{2\to 2} > 0.99$ at $m=4$), unweighted $\ell^2$ renewal expands ($\|T_{m+1}\|_{2\to 2}^2 \to 5/3$), and Cramér tails limit decay to $\rho^m$ ($\rho \approx 0.9465$). Screen via `three-adic-fourier-gate --record` (`AF-0007`) and `treadmill-audit`.
11. **Sub-Entropy Subclass-Carving Treadmill (`Pattern #11`, `DE-0043`):**
   - Reject any Tier-3A cycle exclusion restricted to parity-word subclasses of local/topological entropy $< H_2(\log_3 2) = 0.94996$ or constant-shaving $\eta$ (`1/240 -> 1/115`) inside $d \cdot H_2(2\eta) < 1$, because box subword-distinctness pigeonhole (`cyclicFactorComplexity w n_0 = S`) caps strictly at $1/d \le 1/2 < 0.94996$ while Raney valley words (`DE-0027`, entropy $0.94996$) and $\Delta \le 2$ 6-block words (`DE-0040`, entropy $0.5170$) saturate complexity cleanly.
12. **Regime-I Polynomial-Box-Conditional Treadmill (`Pattern #12`, `DE-0042`):**
   - Reject any Tier-3A exclusion or formalisation assuming $\forall t,\; R_t \le C_0 S^d$ ($x_{\max} \le \mathrm{poly}(S)$) unless accompanied by an unconditional theorem closing Regime-II super-polynomial excursions ($x_{\max} \gg S^{14}$).
13. **Equivalent-Frontier Witness Re-Packaging Treadmill (`Pattern #13`):**
   - Reject authoring new `Witness` wrapper structures (`SharpenedFrontierCycleWitness -> ...`) whose non-emptiness is merely `↔ Tier3A_NoNontrivialPositiveCycles`.
14. **High-Height / $2$-Adic Sign-Blindness & Three-Filter Wall-1 Probe Freeze (`Pattern #14`, `DE-0187`–`DE-0198`):**
   - Any new Wall 1 / Wall 2 ansatz must pass all three filters upfront: (i) **Filter 1 ($x \mapsto -x$ & High-Height $O(1/x_0)$ Blindness):** reject invariants symmetric under $2$-adic negation (unsigned Walsh/Gowers/Fourier $\ell^1$, NAF weight) or relying on $O(1/x_0)$ high-height perturbations (`DE-0192`, `DE-0198`); (ii) **Filter 2 (Dimension-Zero / Measure-Zero Blindness):** reject fractal-dimension or Haar-measure theorems claimed to eliminate `0`-dimensional integer exceptions (`DE-0197`); (iii) **Filter 3 (Fixed-Rank / Per-Word / Local-Relation Collapse):** reject fixed-arity `abc`/Vojta bounds (`DE-0190`), homogeneous LLL collapsing onto $3 w_{j+1} = 2^d w_j$ (`DE-0195`), and per-word inhomogeneous CVP restatements of $D \mid C(w)$ (`DE-0198`).
   - **Low-Height Sign-Asymmetry Localisation & Probe Freeze:** Because `+1` vs. `-1` is invisible $2$-adically and vanishes as $O(1/x_0)$ at large Archimedean heights (while `#563` proves `3x - 1` shares `#560`'s universal `1/3` carry-active floor and saturates `1/3` at low height `x_0 = 5`), **freeze** further local, spectral, or fixed-word lattice Wall 1 probing unless a proposed mechanism clears Filters 1–3 and transports large-$x_0$ orbits down to bounded height where $2^S > 3^m$ vs. $3^m > 2^S$ acts.
15. **Phase-Transition Horizon & Global-Integrality Gate (`Pattern #15`, `DE-0219`–`DE-0245`):**
    - Targets *standalone* `L = B` / `L = 2 B` statistical or norm toolkit-shopping while allowing composite transference or integrality mechanisms across $L \in [6 B, 21 B]$:
    - **If you attack Wall 1 again after banking this milestone**, do not test statistical distributions at $L = B$ or $L = 2 B$ (where survivors exist). Any real attack on the core has to operate **specifically across the phase transition $L \in [6 B, 21 B]$** where the survivor count drops from `> 1` to `0`, using exact global integrality (not statistical averages or $L^2$ norms).
16. **Post-`#615` Rapid-Triage Mirage, Odd-`c` Scaling, & `L = 15..18` Persistence Gate (`Pattern #16`, `DE-0275`--`DE-0289`):**
    - Reject any `rapid-triage` `SURVIVED` claim based solely on `L <= 14` horizons, unsigned `|pos - null|` differences against `rand_odd`, first-24-leaf slices, or unrescaled `+1` vs `-1` comparisons. Before promoting any mechanism past `wall1_lab`, require: (a) odd-`c` rescaled controls (`c^{-1}` / `(r c^{-2}, s c^{-1})` and `Foil 3` `c = 9, 27` stripping $k_0 = v_3(c)$), (b) free-depth-matched ($L \in \{6, 9, 11, 14\}$) and height-parity-matched (`Null R1`/`R2`/`N2_shell`) controls, (c) positive `foil1a_margin_last` (explicitly ruling out `neg > pos` mirages like Round 10), (d) persistence across `L = 15..18` and deep primitive `B = 81..86` (`m > 306`) foils, and (e) exact `Fraction` dual certification for any LP (`PhantomFeasible` for non-integer upper-bin flows). See [`WALL1_POST615_BARRIER_ATLAS_DE0248_DE0289.md`](../../../stern-brocot-delta2-cycles/docs/WALL1_POST615_BARRIER_ATLAS_DE0248_DE0289.md).
17. **Outside-Paradigm Bit-Polytope Phantom, Proof-Complexity Flatness, Quotient/Karr Collapse, & Cross-Adelic Equipartition Gate (`Pattern #17`, `DE-0290`--`DE-0318`, `#616`--`#619`):**
    - All `29` post-`DE-0289` tracks (`8` paper-first kills `DE-0290`--`DE-0297`, `6` pre-overnight sprints `DE-0298`--`DE-0303`, interlude `DE-0306`, and `14` overnight sprints `DE-0304`, `DE-0305`, `DE-0307`--`DE-0318`) closed at `0 / 14` overnight (`0 / 20` executable) survivors with `exact_viols = 0`, while `#616`--`#619` raised the verified Lean `v4.36.0` frontier to `842 = 619 + 223` declarations. Reject new campaigns pursuing: (a) local full-adder/mux LP, `CG`/Balas rank-`<= 2`, `CS-SOS-2`, `SA-2`/`N_+`, or word-envelope McCormick relaxations (trapped by `#617`'s `2/3`-stationary / `-1` soliton-notch phantom, $O(2^{-(B-k)})$ shift, and `~2^{1.4 L}` dual amplification); (b) unwrapped Tseitin `1-UIP` CDCL, `Res_3`/`Res_4`, primal treewidth, internal backdoors, `3L + O(1)` Group-MUS, or hybrid `UP + Bit-Octagon + Karr GF(2) XOR` (`tree_overhead_ratio <= 1.0012`); (c) bare mod-$Q$ quotient Hashimoto/Ihara, de Bruijn `dB(2, a)`, or single-step Karr mod-$2^k$ join invariants (`#618`, $r(a) = v_2(a - 1) + 1$); (d) realisable oriented-matroid sign elimination, pure-sign full-adder abstractions, or Ax-Katz/Chevalley-Warning carry systems (`#619`, `mu_AK = 0`); or (e) `NAF_2`/`BT_3`, `p`-adic CFs, MacWilliams/Delsarte/`RM`, `NRF_d`/SCT/VASS, MPS/Bethe BP, covering/Korec-Znam/LLL, Kloosterman/Salié/hyperbolic sums, Witt/Dwork/formal-group logs without breaking odd-$c$ covariance, `~q` complements, and Haar-$\mathbb{Z}_p$ baselines. Always pass HiGHS `options={"time_limit": ...}` and Balas guards (`n_vars > 4200` or `max_w > 45`). A subsequent zero-code paper-first kill batch (`DE-0319` to `DE-0322`, `prooflab paper-gate` `CAND-0319`--`CAND-0322`) retired `16` further zero-hit outside paradigms (sparse non-negative Fourier majorants forcing $|S| > \max(2^{0.949956 L}, 2^{0.899911 L} W)$, Syracuse one-hot `v_k` / fixed-$K$-step local integer hulls preserving $x_t = 2^B - 1$, `OBDD(\wedge, \exists)`/`PR`/Boolean-analysis/`PC_Z`/`IPS`/Büchi, and Berg-Meinardus $(z^3, z^2, z^6)$ / unsigned `DBNS` / optimal transport / Bost-Connes / Hilbert-symbol / flag-algebra / Ramsey). See [`WALL1_OUTSIDE_PARADIGMS_BARRIER_ATLAS_DE0290_DE0318.md`](../../../stern-brocot-delta2-cycles/docs/WALL1_OUTSIDE_PARADIGMS_BARRIER_ATLAS_DE0290_DE0318.md).

### 1.1 Epistemic Safeguards: False-Negative / False-Positive Prevention & Counterexample Override

1. **False-Negative Guard:** Do not reject a sound mechanism for accepting genuine short-horizon `3x + 1` survivors ($L \le 6 B$) or for combining $L^2$/block estimates with an exact global-integrality piece across $L \in [6 B, 21 B]$.
2. **False-Positive Guard:** Reject trivial `c == 1` predicate anchoring on `FoilGate` and single-$B$ (`B <= 12`) `< 1` coincidences whose multi-$B$ slope grows toward `>= 1`.
3. **Counterexample & Evidence-Override Protocol:** Treat `Patterns #10–#15` and `DE-XXXX` hard rules as empirical priors scoped to their tested hypotheses. Whenever an agent exhibits a concrete counterexample or broken assumption backed by reproducible Rust/Python data, open the gate to pursue that evidence and narrow the overstated rule rather than blocking discovery.
4. **Last-Cliff-Face Calibration, Averaging-Saturation & Reflection-Barrier Gate (Post-`#615`, `615 + 223 = 838` Certified Declarations, `DE-0267`--`DE-0289`):** Milestones `#605`--`#615` unconditionally (`0` axioms) settled zero-dimension `E_L^{free}` (`#610`), tilted ballot measures and fixed-$K$ short-interval translate equidistribution (`#611`), cross-adelic $\mathbb{R}/\mathbb{Z} \times \mathbb{Z}/3^k\mathbb{Z}$ equidistribution and the Poisson translation-variance floor (`#612`), full odd-profinite $\mathbb{R}/\mathbb{Z} \times \mathbb{Z}/q\mathbb{Z}$ and post-horizon future-parity equidistribution (`#613`), growing $K(L) = \lfloor c_1 \log L / \log\log L \rfloor$, $Q(L) = \lfloor \exp(c_2 \log L / \log\log L) \rfloor$, `z3Output` profinite equidistribution, and origin-anchored reflection (`#614`), and `1^K`-excision, arbitrary-signed-real `50/50` Parseval equipartition, Tree Laplace / `t = B` split, all-shell Malliavin parity waves, and `00`-free supercritical decay (`#615`). All `11` rapid-triage rounds (`DE-0279`--`DE-0289`) plus `DE-0275`--`DE-0278` returned `0 / 11` full-scale survivors (`NO-GO` for Lean promotion; full synthesis in [`WALL1_POST615_BARRIER_ATLAS_DE0248_DE0289.md`](../../../stern-brocot-delta2-cycles/docs/WALL1_POST615_BARRIER_ATLAS_DE0248_DE0289.md)). Subject to Item 3's Counterexample & Evidence-Override Protocol, **reject** new campaigns aimed at solving Collatz that only refine sub-polynomial equidistribution, typical-translate $L^2$ variance, real-part-only / complex-chirped Fourier norms, complex Tree Laplace contours, compressed hybrid tube LPs, or bi-radix Hankel/MI statistics (`DE-0258`--`DE-0289`). **Three current cliff-face walls remain:** (i) `#612`'s Poisson translation-variance floor and the exact-emptiness vs. averaging gap ($K(L) \asymp \log L / \log\log L$ vs. $L - O(\log L)$); (ii) `#614`/`#615`'s origin-anchored Re/Im reflection barrier and arbitrary-signed-real `50/50` equipartition, paired with `DE-0219`'s `0.475 L` unsigned Parseval ceiling and `DE-0267`'s permanent boundary spikes; and (iii) Regime-B linear short carry-coupled chains (`~0.24 L` steps at `h_min = 2`, overlapping aperiodic `3x - 1@11025`, `3x - 23@4351`, and deep `B = 81..86` primitive foils across `DE-0247`--`DE-0289`). Nobody in mathematics has found such a mechanism yet, so the prior probability of closing the entire Collatz conjecture remains low unless an unexpected exact algebraic cancellation is uncovered; direct discovery probes exclusively toward genuinely outside exact global cancellations breaking odd-`c` covariance and real-axis positivity on those three bottlenecks.
5. **Rapid-Triage Decoupling & Two-Question "Kill-in-5-Minutes" Pre-Code Filter (Post-`#615`):**
   - **Decouple discovery from full Lean 4 campaigns:** Run **10--20 rapid pen-and-paper + Python/SymPy hypothesis cycles** strictly inside the adversarial funnel (`wall1_lab` + Baby Problems A/B/C) before opening a full Lean 4 formalisation campaign. Promote to Lean 4 only when a mechanism either (a) genuinely beats a Baby Problem (`+epsilon` over `96.693%` / `0.475 L` / `DE-0267` / `h_min = 2`) or (b) establishes a sharp new universal barrier ruling out an entire class of attacks.
   - **Kill-in-5-minutes filter before writing code:** Discard any new ansatz on paper immediately if (a) it does not *provably fail* for $3x - 1$ (`+1` vs `-1` Foil 1a asymmetry), or (b) it takes absolute values, Cauchy-Schwarz, or Parseval *before* using the $+1$ sign (already trapped behind `#595` `96.693%`, `#612` Poisson variance floor, and `#614`/`#615` 50/50 signed Parseval equipartition).
   - **Focus on minimal sub-walls & genuinely outside machinery:** Target one minimal unsolved sub-wall at a time (`00`-free $\to$ `000`-free via SymPy transfer matrices; signed cancellation on a single composite ray $a \cdot 3^v$ at $L \le 8$; global carry-chain rigidity in Regime B at $h_{\min} = 2$) and prioritise genuinely outside machinery (simultaneous base-2/base-3 carry-automata or $p$-adic Mahler/Ostrowski constraints, inhomogeneous lattice/LLL geometry on $+1$ vs $-1$, and signed multiplicative/reciprocity structures) over recombining `DE-0001`--`DE-0274`.

---

## 2. Legitimate Uses of Finite Kernel Computation (`rfl` / `decide`)

Finite kernel computation (`rfl`, `decide`, zero `Lean.ofReduceBool` / `native_decide`) is valid **only** when it directly supports a universal statement:

1. **Inductive / Universal Base Cases:** Discharging small $n \le n_0$ below an asymptotic $\forall n \ge n_0$ Diophantine, slope, or induction proof.
2. **Fixed Generator Algebra:** Certifying finitely many generator identities (e.g., Stern–Brocot $\det = 1$, cyclotomic norms, or block transition laws) that power an infinite $\forall n$ or $\forall s \ne []$ hierarchy.
3. **Mandatory Witnesses & Sharp Barrier Counterexamples:**
   - Explicit $> 2^{27}$ non-vacuity examples (`example : ∃ n > 2^27, ...`), and
   - Concrete Foil `F1`–`F5` / $\mathbb{Z}[1/6]$ ghost witnesses establishing universally quantified ($\forall$) **Side B Barrier Theorems**.

---

## 3. Mandatory Pre-Plan & Pre-Implementation Check

Before creating a branch, discovery scan, Python/Rust probe, or Lean 4 file for any Collatz invariant or bound, verify all five gates pass:

| Gate Question | Pass Requirement | Action on Failure |
| :--- | :--- | :--- |
| **1. Infinite Quantification?** | Does the target theorem quantify universally over an infinite family ($m \to \infty$, $\forall S$, $\forall n$, $\forall p$, or $\forall$ functions in an ansatz class) rather than capping at a finite horizon? | **Drop immediately:** do not implement finite-horizon bumps |
| **2. Genuine Structural Mechanism?** | Does it introduce a new algebraic, Diophantine, dynamical, or formal-barrier mechanism beyond extending an existing finite computation? | **Redesign or reject:** target genuine unconditional closures (`Side A`) |
| **3. 5-Foil Sniper & Failure-Ledger Clearance?** | Does `collatz_invariant_sieve` (`sniper` / `check --record` / `open-mixture-moment-gate`) clear the single $\forall$ conjecture as an independent structural law (`INDEPENDENT_BASIS_CANDIDATE`) without hitting `FI-*` / `MR-*` / `AF-*` or sparse/ghost counterexamples? | **Do not formalise:** record the failure via `--record` |
| **4. Rust/Python Pre-Filter First & Non-Tautology Audit?** | Was the claim numerically tested in Rust/Python first, and does `collatz_invariant_sieve treadmill-audit <spec.json>` return `ApprovedForLean` (no tautological conditional bridge or redundant barrier cataloguing)? | **Block Lean formalisation:** fix or abandon in Rust/Python before editing `.lean` files |
| **5. Dead-End Catalogue Consulted & Failures Logged (`DE-XXXX`)?** | Did you read [`DEAD_ENDS_AND_TREADMILL_CATALOGUE.md`](../../../../collatz-lean4-draft-hidden/invariant-discovery-lab/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md) before proposing, verify which `Wall 1–3` / `Trap #1–#15` / `DE-XXXX` barrier the idea breaks, and append any failed Rust, Python, or mathematical probe as `DE-XXXX`? | **Halt:** consult the red-list or log the failure before moving on |

---

## 4. Mandatory Sniper-Only Sieve & Failed-Result Recording Procedure

Use `collatz_invariant_sieve` as a **sniper rifle, never a trawler** whenever formulating universal ($\forall$) Collatz conjectures, inequalities, or quotient bounds:

1. **Formulate a Universal $\forall$ Claim & Orient (`query-profile`):**
   - State a single universally quantified law (`Side A`) or $\forall$-depth / $\forall$-modulus barrier (`Side B`), then query the compact failure taxonomy (`FI-*`, `MR-*`, and `AF-*`); **never** trawl large candidate grids or read the `18 MB` `output/mass_failed_invariants_registry.json` into context:
     ```bash
     cargo run --release --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- query-profile
     cargo run --release --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- query-profile --foil F3
     ```
2. **Adversarial Sniper Falsification & Failure Recording (`sniper` / `check <batch.json> --record`):**
   - Run targeted sniper falsification to try to break the $\forall$ claim on extremal sparse binary constructions (`2^k ± 1`, fibbinary words), non-trivial cycles, and rational ghost convergents, and persist any certified refutations via `--record`:
     ```bash
     cargo run --release --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- sniper
     cargo run --release --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- check <batch.json> --record
     cargo run --release --offline --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- open-mixture-moment-gate --record
    cargo run --release --offline --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- three-adic-fourier-gate --record
     cargo run --release --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- treadmill-audit <lean_proposal.json>
     ```
   - Serialise ad-hoc candidate(s) as `CandidateSpec` JSON using [candidate_spec_schema.md](./references/candidate_spec_schema.md) and [sample_batch.json](./examples/sample_batch.json) (store transient scratch JSON inside the conversation scratch directory or `../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/output/scratch_batch.json`).
   - Certified refutations append idempotently to `../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/output/agent_failed_ledger.json` (`AF-0001`, ...) and regenerate [AGENT_FAILED_INVARIANT_LEDGER.md](../../../../collatz-lean4-draft-hidden/invariant-discovery-lab/AGENT_FAILED_INVARIANT_LEDGER.md), preserving failed trajectories across `/compact` and future sessions.
3. **Strict Verdict & Promotion Triage Rules:**
   - **`SyntacticPreflightBlocked` / `SemanticPreflightBlocked`:** Stop immediately. Do not tune constants or rewrite algebraically disguised equivalents (`claim_equiv_hash` already catches `W2-B1` conservation shifts, cyclic rotations, and positive rational scalings).
   - **`CertifiedRefuted`:** Confirm an `AF-*` ID was logged. Review `foil_fail_signature` (`F1`–`F5`), `minimal_counterexample`, and `diagnostic_root_cause`; only formalise if the minimal witness lifts to a universally quantified ($\forall d$, $\forall M$, $\forall S$) Lean 4 **Side B Barrier Theorem**.
   - **`QuarantinedLeaky`:** Recorded strictly in `output/agent_quarantine_ledger.json`: **never** permanently blacklist (non-linear or asymptotic fixes remain valid per `InvariantFilterSoundness.finite_horizon_slope_not_sound_barrier`).
   - **`Survived` / `ApprovedForLean`:** Only promote universal $\forall$ statements (`Side A`) that survive both Rust/Python sniper falsification and `treadmill-audit` non-tautology checks; reject finite-horizon coverage extensions, tautological conditional wrappers, and redundant barrier-only files.

---

## 5. Mandatory "Consult & Append Dead-End Catalogue (`DE-XXXX`)" Protocol

To accumulate institutional memory across sessions and prevent retrying disguised forms of settled barriers during the active post-`v1.6.0` Lean freeze:

1. **Before Every Proposal or Probe (Mandatory Consult):**
   - Read [`DEAD_ENDS_AND_TREADMILL_CATALOGUE.md`](../../../../collatz-lean4-draft-hidden/invariant-discovery-lab/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md) (and its synchronised mirror in `collatz_lean/notes/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md`, when working in `collatz_lean`) together with [`AGENT_FAILED_INVARIANT_LEDGER.md`](../../../../collatz-lean4-draft-hidden/invariant-discovery-lab/AGENT_FAILED_INVARIANT_LEDGER.md).
   - Check the proposed idea explicitly against **Walls `1–3`**, **Foils `F1–F9`**, **Patterns `#1–#13`**, **`Traps #1–#15`**, **`AF-0001+`**, and **`DE-0016..DE-0043`**, and state in one sentence which previously fatal barrier and `[1/d, 0.94996]` entropy obstruction (`DE-0043`) the proposal actually circumvents.
2. **After Every Failed Rust, Python, or Mathematical Probe (Mandatory Append):**
   - **Rust-sieve refutations:** Always run with `--record` (`check <batch.json> --record`, `phantom-gate <spec.json> --record`, `open-mixture-moment-gate --record`, or `three-adic-fourier-gate --record`) so `AF-XXXX` is persisted idempotently.
   - **Python, analytical, conceptual, or meta-treadmill refutations:** Whenever a probe fails against a foil, reveals an exponential/treadmill scaling curve, or exposes a new wall or tautological equivalence outside an already-logged `AF-*` entry, append a sequential **`DE-XXXX`** entry (`DE-0016` onwards) to Section 5 of `DEAD_ENDS_AND_TREADMILL_CATALOGUE.md` (recording `Date & Probe`, `Tempting Idea`, `Exact Counterexample / Kill Mechanism`, and `Hard Rule`). Keep both workspace copies (`../collatz-lean4-draft-hidden/invariant-discovery-lab/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md` and `collatz_lean/notes/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md`) synchronised whenever both repositories are present.
3. **Active & Hard Tier-3A Lean-Freeze Enforcement (`v1.9.0` Terminal Boundary):**
   - **Hard Tier-3A Lean Freeze (`stern-brocot-delta2-cycles/lean4/` past `v1.9.0`, `259/259` declarations across `86` files):** Do **not** translate newly discovered dead ends into redundant Lean 4 barrier modules (`Pattern #9`) and do **not** launch further Tier-3A Lean campaigns caught by `Patterns #11–#13` or `DE-0043`. Record certified refutations in `AF-XXXX` and `DE-XXXX`, and spend proof effort in Lean 4 only if a genuinely post-Subspace-Theorem mechanism first separates `F1`, all `250` `F2` (`3x + c`) cycles, `F3` (`wEvader65`), and full-entropy `0.94996` Raney valley words in Rust + Python.

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-12-22 -->
