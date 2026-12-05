---
name: collatz-anti-treadmill
description: >-
  Mandatory structural quality gate and 5-Foil pre-flight sieve workflow for any Collatz,
  Syracuse, or (bx + c)/a cycle-exclusion, stopping-time, Lyapunov, or Diophantine formalisation
  or research plan. Rejects finite-m bumps, +k-bit sieve extensions, and bounded decide tables;
  enforces screening candidates via collatz_invariant_sieve and recording failed results.
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-12-05 -->
<!-- apaf_approved: true -->
<!-- apaf_version: "1.3.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# Collatz Anti-Treadmill Structural Gate & 5-Foil Sieve (`collatz-anti-treadmill`)

Before proposing, planning, or formalising any theorem, script, or Lean 4 module in any Collatz-related repository, enforce **both** a strict **universal ($m \to \infty$, $\forall n$, $\forall S$, $\forall p$) structural-only** standard and automated **5-Foil pre-flight screening + persistent failure logging** via `invariant-discovery-lab/rust_sieve`. Do **not** spend compute or proof lines turning a finite crank one notch further or rediscovering a disguised failed ansatz.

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
   - Do not author new Lean 4 barrier modules for repeated manifestations of the same convex, local-congruence, or spectral-norm wall (`Trap #12`, `#13`, `#14`, `#15`, ...). Verify the counterexample in Python/Rust first (`open-mixture-moment-gate --record`, `cantor-intersection-sieve`) and log certified refutations concisely in `AF-*` and `AGENT_FAILED_INVARIANT_LEDGER.md` instead.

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

Before creating a branch, discovery scan, or Lean 4 file for any Collatz invariant or bound, verify all three gates pass:

| Gate Question | Pass Requirement | Action on Failure |
| :--- | :--- | :--- |
| **1. Infinite Quantification?** | Does the target theorem quantify universally over an infinite family ($m \to \infty$, $\forall S$, $\forall n$, $\forall p$, or $\forall$ functions in an ansatz class) rather than capping at a finite horizon? | **Drop immediately:** do not implement finite-horizon bumps |
| **2. Genuine Structural Mechanism?** | Does it introduce a new algebraic, Diophantine, dynamical, or formal-barrier mechanism beyond extending an existing finite computation? | **Redesign or reject:** target genuine unconditional closures (`Side A`) |
| **3. 5-Foil Sniper & Failure-Ledger Clearance?** | Does `collatz_invariant_sieve` (`sniper` / `check --record` / `open-mixture-moment-gate`) clear the single $\forall$ conjecture as an independent structural law (`INDEPENDENT_BASIS_CANDIDATE`) without hitting `FI-*` / `MR-*` / `AF-*` or sparse/ghost counterexamples? | **Do not formalise:** record the failure via `--record` |
| **4. Rust/Python Pre-Filter First & Non-Tautology Audit?** | Was the claim numerically tested in Rust/Python first, and does `collatz_invariant_sieve treadmill-audit <spec.json>` return `ApprovedForLean` (no tautological conditional bridge or redundant barrier cataloguing)? | **Block Lean formalisation:** fix or abandon in Rust/Python before editing `.lean` files |

---

## 4. Mandatory Sniper-Only Sieve & Failed-Result Recording Procedure

Use `collatz_invariant_sieve` as a **sniper rifle, never a trawler** whenever formulating universal ($\forall$) Collatz conjectures, inequalities, or quotient bounds:

1. **Formulate a Universal $\forall$ Claim & Orient (`query-profile`):**
   - State a single universally quantified law (`Side A`) or $\forall$-depth / $\forall$-modulus barrier (`Side B`), then query the compact failure taxonomy (`FI-*`, `MR-*`, and `AF-*`); **never** trawl large candidate grids or read the `18 MB` `output/mass_failed_invariants_registry.json` into context:
     ```bash
     cargo run --release --manifest-path invariant-discovery-lab/rust_sieve/Cargo.toml -- query-profile
     cargo run --release --manifest-path invariant-discovery-lab/rust_sieve/Cargo.toml -- query-profile --foil F3
     ```
2. **Adversarial Sniper Falsification & Failure Recording (`sniper` / `check <batch.json> --record`):**
   - Run targeted sniper falsification to try to break the $\forall$ claim on extremal sparse binary constructions (`2^k ± 1`, fibbinary words), non-trivial cycles, and rational ghost convergents, and persist any certified refutations via `--record`:
     ```bash
     cargo run --release --manifest-path invariant-discovery-lab/rust_sieve/Cargo.toml -- sniper
     cargo run --release --manifest-path invariant-discovery-lab/rust_sieve/Cargo.toml -- check <batch.json> --record
     cargo run --release --manifest-path invariant-discovery-lab/rust_sieve/Cargo.toml -- open-mixture-moment-gate --record
     cargo run --release --manifest-path invariant-discovery-lab/rust_sieve/Cargo.toml -- treadmill-audit <lean_proposal.json>
     ```
   - Serialise ad-hoc candidate(s) as `CandidateSpec` JSON using [candidate_spec_schema.md](./references/candidate_spec_schema.md) and [sample_batch.json](./examples/sample_batch.json) (store transient scratch JSON inside the conversation scratch directory or `invariant-discovery-lab/rust_sieve/output/scratch_batch.json`).
   - Certified refutations append idempotently to `invariant-discovery-lab/rust_sieve/output/agent_failed_ledger.json` (`AF-0001`, ...) and regenerate [AGENT_FAILED_INVARIANT_LEDGER.md](../../../invariant-discovery-lab/AGENT_FAILED_INVARIANT_LEDGER.md), preserving failed trajectories across `/compact` and future sessions.
3. **Strict Verdict & Promotion Triage Rules:**
   - **`SyntacticPreflightBlocked` / `SemanticPreflightBlocked`:** Stop immediately. Do not tune constants or rewrite algebraically disguised equivalents (`claim_equiv_hash` already catches `W2-B1` conservation shifts, cyclic rotations, and positive rational scalings).
   - **`CertifiedRefuted`:** Confirm an `AF-*` ID was logged. Review `foil_fail_signature` (`F1`–`F5`), `minimal_counterexample`, and `diagnostic_root_cause`; only formalise if the minimal witness lifts to a universally quantified ($\forall d$, $\forall M$, $\forall S$) Lean 4 **Side B Barrier Theorem**.
   - **`QuarantinedLeaky`:** Recorded strictly in `output/agent_quarantine_ledger.json`: **never** permanently blacklist (non-linear or asymptotic fixes remain valid per `InvariantFilterSoundness.finite_horizon_slope_not_sound_barrier`).
   - **`Survived` / `ApprovedForLean`:** Only promote universal $\forall$ statements (`Side A`) that survive both Rust/Python sniper falsification and `treadmill-audit` non-tautology checks; reject finite-horizon coverage extensions, tautological conditional wrappers, and redundant barrier-only files.

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-12-05 -->
