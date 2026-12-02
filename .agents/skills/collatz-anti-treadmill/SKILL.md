---
name: collatz-anti-treadmill
description: >-
  Mandatory structural quality gate for any Collatz, Syracuse, or (bx + c)/a cycle-exclusion,
  stopping-time, Lyapunov, or Diophantine formalization or research plan across all Collatz
  repositories. Rejects incremental finite-m Hercher bumps, +k-bit sieve extensions, and
  bounded-horizon brute-force decide tables in favor of universal (m -> infinity, all-n, all-S,
  all-p) algebraic and Diophantine theorems.
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-12-02 -->
<!-- apaf_approved: true -->
<!-- apaf_version: "1.0.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# Collatz Anti-Treadmill Structural Gate (`collatz-anti-treadmill`)

Before proposing, planning, or formalizing any theorem, Python discovery script, or Lean 4 module in any Collatz-related repository, enforce a strict **universal ($m \to \infty$, $\forall n$, $\forall S$, $\forall p$) structural-only** standard. Do **not** spend compute or proof lines turning an already-formalized finite crank one notch further.

> [!CAUTION]
> If a proposed track only increments a finite horizon (`m <= 34 -> 37`, `+1`-bit `SieveFloor`, `S <= N` lookup table) without adding a genuinely new algebraic, Diophantine, or dynamical mechanism that scales as $m \to \infty$ or $\forall S$, **reject and drop the track immediately**.

---

## 1. Forbidden Treadmill Patterns (Immediate Rejection)

1. **Incremental Finite-$m$ Circuit Bumps (`m <= M -> m <= M + d`):**
   - Never tune or extend Simons–de Weger / Hercher convergent cascades (such as pushing `SieveFloor (2^28)` from `m <= 34` to `m <= 37` by generating another `HercherAllPairsCert` tier).
   - Hercher $m$-bounds scale only linearly in $\log_2(\text{SieveFloor})$ (exponentially in external brute-force compute: even $2^{71}$ stops at $m \le 91\text{--}111$, while `BroxTwoLogThreshold` needs $m \ge 225 \approx 2^{145}$), adding hundreds of lines of convergent boilerplate with zero $m \to \infty$ insight.
2. **Incremental `+1` / `+k`-Bit Sieve, Residue-Tree, or Popcount Extensions:**
   - Never add another shard tier to `SieveFloor`, `mod 2^W` drop trees, or fixed `popcount <= P` casework using an already-formalized method.
3. **Bounded-Horizon `S <= N` / `k <= K` Brute-Force `decide` Tables:**
   - Never replace a universal ($\forall S$, $\forall n$, $\forall p$) algebraic or Diophantine proof with a finite-range lookup table checked up to an arbitrary cutoff $N$.
4. **In-Regime Constant Shaving:**
   - Never tweak minor prefactors inside an unchanged asymptotic regime when closing the real gap requires a qualitatively stronger theorem.

---

## 2. Legitimate Uses of Finite Kernel Computation (`rfl` / `decide`)

Finite kernel computation (`rfl`, `decide`, zero `Lean.ofReduceBool` / `native_decide`) is valid **only** when it directly supports a universal statement:

1. **Inductive / Universal Base Cases:** Discharging small $n \le n_0$ below an asymptotic $\forall n \ge n_0$ Diophantine, slope, or induction proof.
2. **Fixed Generator Algebra:** Certifying finitely many generator identities (e.g., Stern–Brocot $\det = 1$, cyclotomic norms, or block transition laws) that power an infinite $\forall n$ or $\forall s \ne []$ hierarchy.
3. **Mandatory Witnesses & Sharp Barrier Counterexamples:**
   - Explicit $> 2^{27}$ non-vacuity examples (`example : ∃ n > 2^27, ...`), and
   - Concrete Foil 1–5 / $\mathbb{Z}[1/6]$ ghost witnesses establishing universally quantified ($\forall$) Barrier Theorems in `BARRIER_LEDGER.md`.

---

## 3. Mandatory Pre-Plan & Pre-Implementation Check

Before creating a branch, Python lab, or Lean 4 file for any Collatz task, verify both conditions pass:

| Gate Question | Pass Requirement | Action on Failure |
| :--- | :--- | :--- |
| **1. Infinite Quantification?** | Does the target theorem quantify universally over an infinite family ($m \to \infty$, $\forall S$, $\forall n$, $\forall p$, or $\forall$ functions in an ansatz class) rather than capping at a finite horizon? | **Drop immediately** — do not implement finite-horizon bumps |
| **2. Genuine Structural Mechanism?** | Does it introduce a new algebraic, Diophantine, dynamical, or formal-barrier mechanism beyond extending an existing finite computation? | **Redesign or reject** — target universal closures (`Side A`) or sharp barriers (`Side B`) instead |

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-12-02 -->
