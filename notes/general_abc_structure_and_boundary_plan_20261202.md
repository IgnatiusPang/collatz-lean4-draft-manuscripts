# General $(a, b, c)$ / $(2, b, c)$ Structure, Classification, and Synchronous-Boundary Plan

**Date:** 2026-12-02  
**Context:** Extends the merged Route 1 + Route 2 + Target 2 manuscript ([`delta2-phase-transition/manuscript/main.tex`](../delta2-phase-transition/manuscript/main.tex), commit `9e82232`, `104/104` kernel-verified Lean 4 declarations) cleanly across general $(2, b, c)$ and $(a, b, c)$ piecewise-affine maps:
$$T_{a,b,c}(n) = \begin{cases} n / a, & a \mid n, \\ (b n + c)/a, & \text{on odd / active branch } (\gcd(a, b) = 1), \end{cases}$$
sharpening the exact if-and-only-if algebraic boundaries separating excluded zero-entropy / synchronous subshifts from genuine positive integer cycles.

---

## Anti-Treadmill Pre-Plan Gate (`collatz-anti-treadmill`)

| Gate Question | Verification | Status |
| :--- | :--- | :--- |
| **1. Infinite Quantification?** | Every main theorem quantifies universally ($\forall b, \forall c, \forall S, \forall A, \forall N$, $m \to \infty$); zero finite-$m$ Hercher bumps or bounded-$S$ brute-force `decide` tables. Finite modular `decide` checks are used solely on fixed periods (`16`, `256`) of $\mathbb{Z}/(64 \cdot 17)\mathbb{Z}$ and $\mathbb{Z}/(512 \cdot 17 \cdot 257)\mathbb{Z}$ to solve Pillai equations for **all** $(S, A) \in \mathbb{N}^2$. | **PASS** |
| **2. Genuine Structural Mechanism?** | Establishes three sharp if-and-only-if boundaries: $(2^S - b^A) \mid c$ spread-to-$b$ divisibility dichotomy, elementary Fermat-prime Pillai balanced classification across $c > 1$, and exact coprimality $\gcd(c / \gcd(c, 2^P - b^Q), G_N) = 1$ on synchronous subshifts (with $3x + 7$ `1001` sharpness and $5x + 1$ $\Delta = 2$ `17` ray isolation). | **PASS** |

---

## 1. Exact Mathematical Boundaries Discovered During Planning

1. **Universal $(2, b, c)$ Spread Floor $x_{\max} > b \cdot x_{\min}$ vs. $(2^S - b^A) \mid c$:**
   - The cyclic order-permutation proof in `CollatzAnalytic/UniformSpreadCycleExclusion.lean` ($x_{\max} > 3 x_{\min}$ for $T_{2,3,1}$) generalizes directly to $T_{2,b,c}$ for **every** odd $b \ge 3$ and odd $c \ge 1$: any positive periodic orbit confined to $[m, M]$ with $M \le b \cdot m$ produces an adjacent-swap sub-orbit pair `u ++ [1, 0]` and `u ++ [0, 1]` satisfying
     $$(2^S - b^A)(q - p) = c \cdot 2^{S - 2},$$
     forcing **$(2^S - b^A) \mid c$** (since $\gcd(2^S - b^A, 2) = 1$).
   - **Specialization $c = 1$:** $(2^S - b^A) \mid 1 \iff A = 1 \text{ and } b = 2^S - 1$ (Mersenne trivial $1$-circuit $\{1, 2, \dots, 2^{S-1}\}$). Hence for every **non-Mersenne** odd $b \ge 3$ (e.g. $5x + 1, 9x + 1, \dots$), **every** positive cycle has $x_{\max} > b \cdot x_{\min}$ (explaining why $5x + 1$'s cycles at $13$ and $17$ have spreads $16 > 5$ and $108/17 \approx 6.35 > 5$).
   - **Sharpness at $c > 1$:** For $3x + 5$ ($c = 5 = 2^5 - 3^3$), the genuine periodic orbit $\{23, 37, 58, 29, 46\}$ has $x_{\max} = 58 < 3 \cdot 23 = 69$, proving the divisibility guard $(2^S - b^A) \mid c$ is sharp.

2. **Complete Balanced ($\Delta = 1$) $(2, b, c)$ Classification via Fermat-Prime Pillai Solvers ($S, A \to \infty$):**
   - By `balanced_two_b_drift_coprime` ($\gcd(2^S - b^A, \mathcal{C}_{2,b}(w_{\mathrm{mech}}(A, S))) = 1$ in `CollatzAnalytic/AffineCycleSharpness.lean`), a primitive mechanical word $R^r(\text{mechList } S\; A)$ carries a positive integer $T_{2,b,c}$ orbit **if and only if $(2^S - b^A) \mid c$**, with unique trajectory $x_r = \frac{c}{2^S - b^A} \mathcal{C}_{2,b}(R^r w)$.
   - For concrete odd $c$, this reduces full balanced cycle classification across all $(S, A) \in \mathbb{N}^2$ to elementary Pillai equations solved purely mod $2^k \cdot F_2 \cdot F_3$ (Fermat primes $17, 257$, zero transcendence):
     - **$2^S - 3^A = 5 \iff (S, A) \in \{(3, 1), (5, 3)\}$:** For $S \ge 6$, $64 \mid 2^S \implies 3^A \equiv 59 \pmod{64} \implies A \equiv 11 \pmod{16}$; yet $3^{11} \equiv 7 \pmod{17}$ forces $2^S \equiv 12 \pmod{17}$, which never occurs (`2^s mod 17 in {1, 2, 4, 8, 16, 15, 13, 9}`). Contrast: $3x + 5$ ALSO admits the non-balanced $\Delta = 2$ cycle $\{19, 31, 49, 76, 38\}$ (`11100`) at the exact same $(S, A) = (5, 3)$.
     - **$2^S - 3^A = 13 \iff (S, A) \in \{(4, 1), (8, 5)\}$:** Killed for $S \ge 9, A \ge 6$ directly in $\mathbb{Z}/(512 \cdot 17 \cdot 257)\mathbb{Z}$ ($M = 2,236,928$: period $16$ for $2^S$ vs. period $256$ for $3^A$). Proves Foil 5's `211` at $(8, 5)$ is balanced while `131` at $(24, 15)$ must have $\Delta > 1$ ($\Delta = 5$).
     - **$2^S - 5^A = 3$ ($A \ge 1$) $\iff (S, A) \in \{(3, 1), (7, 3)\}$:** Killed for $S \ge 8, A \ge 4$ in the exact same modulus $M = 2,236,928$, classifying all primitive balanced positive cycles of $5x + 3$.

3. **Exact Synchronous Subshift Dichotomy Boundary & $5x + 1$ $\Delta = 2$ Cycle Isolation:**
   - For any adjacent-swap pair $B_0 = u \mathbin{+\!+} [1, 0] \mathbin{+\!+} v$, $B_1 = u \mathbin{+\!+} [0, 1] \mathbin{+\!+} v$ of length $P$ and weight $Q$ ($b^Q < 2^P$), let $d = 2^P - b^Q$, $G_N = \frac{2^{PN} - b^{QN}}{d}$, and $c' = \frac{c}{\gcd(c, d)}$.
   - **If $\gcd(c', G_N) = 1$** (true **automatically for all $N \ge 2$** whenever $c \mid d$, including resonance $c = 2^P - b^Q$), **all $2^N - 2$ non-constant selectors** fail $(2^{PN} - b^{QN}) \mid c \cdot \mathcal{C}_{2,b}(W(s))$.
   - **Exact Failure When $\gcd(c', G_N) > 1$:** At $b = 3, B_0 = \texttt{10}, B_1 = \texttt{01}$ ($P = 2, Q = 1, d = 1$), $G_2 = 2^2 + 3^1 = 7$. Choosing $c = 7$ makes $\gcd(c', G_2) = 7 > 1$, and the **non-constant selector $s = [0, 1]$ (`1001`) realizes the genuine positive $3x + 7$ cycle `[11, 20, 10, 5]`**.
   - **$\Delta = 2$ Zero-Entropy Ray Isolation ($5x + 1$ at `17`):** Pairing $B_0 = \texttt{1100100}$ ($x_0 = 17$, $\mathcal{C}_{2,5} = 51$) with adjacent swap $B_1 = \texttt{1101000}$ ($\mathcal{D}_{2,5} = 3 = 2^7 - 5^3$, $\gcd(1, G_N) = 1$) proves across all $2^N$ words of $\{B_0, B_1\}^N$ ($\forall N \ge 1$) that **only** the constant ray $0^N$ carries a positive $5x + 1$ periodic orbit.

---

## 2. Ordered Execution Phases

### Phase 0 — Isolated Worktree & Fast Lake Cache Setup
1. Create `/Users/ignatiuspang/Workings/2026/collatz-lean4-abc-structure` on branch `feat/general-abc-structure-sharpness` from `/Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts` (`9e82232`).
2. Copy/sync warm `delta2-phase-transition/lean4/.lake` into the worktree and run plain `lake build` inside `delta2-phase-transition/lean4/` to confirm incremental build works cleanly.

---

### Phase 1 — Universal $(2, b, c)$ Spread Floor & $(a, b, c)$ Discrepancy–Spread Law
**New module:** `delta2-phase-transition/lean4/CollatzAnalytic/GenSpreadAndDiscrepancy.lean`

1. Define `IsGenTwoBCOrbit` / `GenSpreadOrbit f S m M b c` generalizing `SpreadOrbit` from `UniformSpreadCycleExclusion.lean` ($T_{2,b,c}$ step `if n % 2 = 0 then n / 2 else (b * n + c) / 2` for odd $b \ge 3$ and odd $c \ge 1$, assuming $M \le b \cdot m$).
2. Prove the generalized order-preserving lemmas (`odd_iff_lt_mul_m` via $M \le b \cdot m \iff x < 2m$ under odd parity, `even_image_lt_odd_image`, `adj_start`, `adj_step`, `adj_mixed`, `exists_parity_split`, and the adjacent-swap Diophantine identity $(2^{t+2} - b^{A+1})(q - p) = c \cdot 2^t$):
   - **`gen_two_b_c_spread_le_b_forces_den_dvd_shift`:** Every positive periodic $T_{2,b,c}$ trajectory confined to $[m, M]$ with $M \le b \cdot m$ either reduces to an adjacent swap with $t = 0$ (forcing $b = 3$, $4 - 3 = 1 \mid c$ or $\{1, 2\}$ when $c = 1$) or yields a sub-period $(S', A')$ with $(2^{S'} - b^{A'}) \mid c$ (`[Manuscript: Section 6]`). *(When implementing, read lines 310–410 of `UniformSpreadCycleExclusion.lean` carefully to align exact sub-period hypotheses on a single cyclic orbit vs. two disjoint swap orbits.)*
   - **`gen_two_b_one_nontrivial_spread_gt_b`:** Specialize $c = 1$: any nontrivial positive $T_{2,b,1}$ cycle with $x_{\max} \le b \cdot x_{\min}$ forces $2^{S'} - b^{A'} = 1$, hence $A' = 1$ and $b = 2^{S'} - 1$ (Mersenne); for every non-Mersenne odd $b \ge 3$ (e.g. $5x + 1$), **every** positive cycle satisfies $x_{\max} > b \cdot x_{\min}$.
   - **`three_x_plus_five_spread_lt_three_witness`:** Concrete sharpness witness `{23, 37, 58, 29, 46}` under $3x + 5$ ($58 < 3 \cdot 23$).
3. **`gen_abc_window_discrepancy_spread_bound`:** Pure-integer proof that across any two $L$-windows of odd-step counts $m_1, m_2$ along a positive periodic $T_{a,b,c}$ orbit ($b > a \ge 2, c \ge 1$),
   $$b^{m_1} x_{\min}^{m_2 + 2} \le x_{\max}^2 (b x_{\min} + c)^{m_2},$$
   linking $\Delta_L(w) = \max m_1 - \min m_2$ directly to archimedean spread $x_{\max}/x_{\min}$.

---

### Phase 2 — Complete $(2, b, c)$ Balanced ($\Delta = 1$) Classification & Elementary Fermat-Prime Pillai Solvers
**Extend module:** `delta2-phase-transition/lean4/CollatzAnalytic/AffineCycleSharpness.lean`

1. **`balanced_two_b_c_cycle_iff_den_dvd_shift`:** Using `balanced_two_b_drift_coprime`, prove that for all odd $b \ge 3$, positive odd $c \ge 1$, and primitive mechanical words $w = R^r(\text{mechList } S\; A)$ ($1 \le A < S, \gcd(A, S) = 1, b^A < 2^S$), a positive integer $S$-periodic `IsGenAffineStep 2 b c` trajectory along $w$ exists **if and only if** $(2^S - b^A) \mid c$, with unique cycle points $x_r = \frac{c}{2^S - b^A} \mathcal{C}_{2,b}(R^r w)$.
2. **Exact Elementary Fermat-Prime Pillai Solvers ($\forall S, A \in \mathbb{N}$, zero transcendence):**
   - **`two_pow_sub_three_pow_eq_five_iff`:** $2^S - 3^A = 5 \iff (S = 3 \land A = 1) \lor (S = 5 \land A = 3)$ using $\bmod\, 64$ ($S \ge 6 \implies 3^A \equiv 59 \pmod{64} \implies A \equiv 11 \pmod{16}$) and $\bmod\, 17$ ($3^{11} \equiv 7 \pmod{17} \implies 2^S \equiv 12 \pmod{17}$, empty).
   - **`two_pow_sub_three_pow_eq_thirteen_iff`:** $2^S - 3^A = 13 \iff (S = 4 \land A = 1) \lor (S = 8 \land A = 5)$ using $\bmod\, (512 \cdot 17 \cdot 257)$ ($S \ge 9, A \ge 6$, bounded small cases closed by `interval_cases`).
   - **`two_pow_sub_five_pow_eq_three_iff`:** For $A \ge 1$, $2^S - 5^A = 3 \iff (S = 3 \land A = 1) \lor (S = 7 \land A = 3)$ using $\bmod\, (512 \cdot 17 \cdot 257)$ ($S \ge 8, A \ge 4$).
3. **Balanced Classification Corollaries + Same-$(S, A)$ $\Delta = 2$ Contrast:**
   - Classify all primitive balanced positive cycles of $3x + 5$ (`1`, `23`/`29`), $3x + 13$ (`1`, `211`), and $5x + 3$ (`1`, `29`), paired with `three_x_plus_five_delta2_cycle_19` (`11100` at $19 \to 31 \to 49 \to 76 \to 38 \to 19$ having the same $(5, 3)$ as balanced `23` yet $\Delta = 2$).

---

### Phase 3 — Exact Synchronous Subshift Boundary & $5x + 1$ $\Delta = 2$ Cycle Isolation
**New module:** `delta2-phase-transition/lean4/CollatzAnalytic/GenSynchronousCycleBoundary.lean`

1. **`gen_two_b_c_synchronous_nonconst_exclusion` & `gen_two_b_resonance_synchronous_dichotomy`:**
   - Given odd $b \ge 3$, odd $c \ge 1$, and an adjacent-swap pair $(B_0, B_1)$ of length $P$ and weight $Q$ ($b^Q < 2^P$), set $d = 2^P - b^Q$, $G_N = \frac{2^{PN} - b^{QN}}{d}$, and $c' = \frac{c}{\gcd(c, d)}$.
   - Prove that whenever $\gcd(c', G_N) = 1$ (including **every** $c \mid d$ across all $N \ge 2$), all $2^N - 2$ non-constant selectors $s \in \{0, 1\}^N$ satisfy $(2^{PN} - b^{QN}) \nmid c \cdot \mathcal{C}_{2,b}(W(s))$ and admit zero periodic $T_{2,b,c}$ orbits.
   - Specialize at exact resonance $c = 2^P - b^Q$: both constant selectors $0^N, 1^N$ generate genuine cycles while all $2^N - 2$ non-constant selectors fail ($\forall N \ge 2$).
2. **`three_x_plus_seven_nonconstant_synchronous_cycle`:**
   - Explicit counterexample showing the $\gcd(c', G_N) = 1$ condition is **sharp**: at $b = 3, B_0 = \texttt{10}, B_1 = \texttt{01}, c = 7 = G_2$, non-constant $s = [0, 1]$ (`1001`) realizes the genuine positive $3x + 7$ periodic orbit $[11, 20, 10, 5]$.
3. **`five_x_plus_one_delta2_subshift_isolation`:**
   - On $\{B_0 = \texttt{1100100}, B_1 = \texttt{1101000}\}^N$ under $5x + 1$ ($2^7 - 5^3 = 3, c = 1$), prove that for **every** $N \ge 1$, **only** $s = 0^N$ realizes a positive integer periodic orbit (the $\Delta = 2$ cycle at `17`), while all $2^N - 1$ selectors containing at least one $B_1$ admit zero cycles.

---

### Phase 4 — Verification Audit & Documentation in `collatz_lean` (`collatz-lean4-verified`)
> *Scope update (2026-12-02):* Per user direction, keep this generalized $(a, b, c)$ / $(2, b, c)$ formalization exclusively in `/Users/ignatiuspang/Workings/2026/collatz_lean` (`collatz-lean4-verified`) without syncing to `delta2-phase-transition/manuscript/main.tex`.

1. Place `GenSpreadAndDiscrepancy.lean`, `GenSynchronousCycleBoundary.lean`, and the extended `AffineCycleSharpness.lean` cleanly in `/Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/CollatzAnalytic/`, wiring them into `CollatzAnalytic/CollatzAnalytic.lean` and `CollatzSynthesis/CollatzSynthesis.lean`.
2. Append `B-75` to `collatz_lean/BARRIER_LEDGER.md` and document the new modules in `collatz_lean/notes/COLLATZ_PLAN.md`.
3. Run incremental `lake build` across root, `CollatzAnalytic`, and `CollatzSynthesis` confirming zero errors, zero `sorryAx`, and zero `Lean.ofReduceBool`.

---

## Re-Plan Triggers
- If extending `SpreadOrbit` in Phase 1 reveals an edge case where an adjacent swap crosses distinct cycle components rather than staying on one primitive orbit, isolate that cleanly with a `Primitive` orbit hypothesis matching `CircularTwoBalancedStructure.primitive_cycle_odd_count_le`.
- Reject any helper proof relying on finite-$S$ / finite-$m$ lookup tables outside the fixed modular period checks for Pillai divisibility.

<!-- APAF Bioinformatics | general_abc_structure_and_boundary_plan_20261202.md | Approved | 2026-12-02 -->
