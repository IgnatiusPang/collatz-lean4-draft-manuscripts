# Pointwise Positive-Entropy $\times 2, \times 3$ Rigidity Exploration & Target 2 Execution Plan

**Date:** 2026-12-02  
**Context:** Branched research plan capturing both:
1. **Part I — Pointwise Positive-Entropy $\times 2, \times 3$ Rigidity Exploration Plan** (hunting inside the high-entropy $\Theta(S)$-term blind spot via falsification-first experiments), and
2. **Part II — Target 2 Execution Plan** (Universal $(a, b, c)$ Affine Cocycle Theory, Balanced Cycle Classification, Higher-Order Halbeisen–Hungerbühler Envelopes, Multi-Block $k$-Ary Synchronous Closure, and Parameterized Diophantine Towers).

---

## Part I — Exploration Plan: Hunting for Pointwise Positive-Entropy $\times 2, \times 3$ Rigidity

### Guiding Design Principles

1. **Isolated Exploration Worktree:** Run in a separate git worktree (e.g. `../collatz-lean4-blindspot-lab` on branch `exp/pointwise-entropy-rigidity`), symlinked to the existing Mathlib `.lake/packages` cache, leaving the Target 2 manuscript branch clean.
2. **Mandatory Five-Foil Filter Before Any Proof Attempt:** Any candidate rigidity inequality must simultaneously:
   - Hold on all candidate $3x + 1$ configurations above $2^{27}$, and
   - **Fail** (admit real solutions) on at least one of $3x - 1$ ($\{5, 7, 10\}$, $\{17, \dots\}$), $5x + 1$ ($13, 17$), $3x + c$ ($c = c(w) > 1$), or $\mathbb{Z}[1/6]$ rational ghosts—proving it genuinely uses positivity, $+1$, slope $< \log_3 2$, and integrality rather than rediscovering a dead local congruence.
3. **Time-Boxed Triage Rule:** Spend at most one Python discovery script per track before deciding **Prove Positive Theorem** vs. **Formalize Barrier `B-71+`**. Never attempt an open-ended Lean proof of an untested conjecture.

### Viability & Empirical Signal Matrix

| Stage / Idea | Solve *All* Loops Globally? | Yield a New Provable Theorem / Barrier? | Exact Bottleneck / Live Python Check |
| :--- | :--- | :--- | :--- |
| **Stage 1: Multi-Scale Ostrowski Defect-Tree Vise** | $< 2\text{--}5\%$ | **~75–85%** (*Logarithmic Window Imbalance Theorem*) | Alternating $+1/-1$ defects at scale $1$ (`{11010, 110}^*`) cap spread $< 4$ without boosting the smooth floor past $5$; however, zero defects up to length $L$ triggers `baker_rhin_cycle_min_poly_bound` once $L \ge C \log S$. |
| **Stage 2: $\mathrm{GL}_3(\mathbb{Z})$ Eliminants & Multi-Rotation Syzygies** | $< 5\%$ | **~95%** (Identity + **Barrier `B-71`**) | Live Python BFS (depth $\le 3$, total length $\le 40$, 115 smooth triples) confirmed all smooth triples keep the middle pivot frozen at `110` ($2/3$); updating the pivot immediately injects primes $23, 29, 61, 67$. |
| **Stage 3: Discretized BLMV ($\times 2, \times 3$) Difference Dispersion** | $< 1\text{--}2\%$ | **~20%** (or **Barrier `B-72`**) | Single-orbit difference sets may lack sufficient $\times 2, \times 3$ invariance to trigger Bourgain–Lindenstrauss–Michel–Venkatesh expansion. |
| **Stage 4: Base-$2$ Ultra-Sparsity vs. Mixed Horner Complexity** | $< 1\text{--}3\%$ | **~85%** computationally, **~15%** theoretically (or **Barrier `B-73`**) | $B$-bit seed ($B \approx 15 \log_2 S$) burns through its initial $2$-adic bits in $B$ steps; remaining $S \approx 2^{B/15}$ steps are nonlinear carry chaos. |
| **Stage 5: Degree-3 Chordal SoS / Walsh Carry Cones** | $< 1\text{--}2\%$ | **~80%** (separation or **Barrier `B-74`**) | Probes whether exact cubic full-adder clauses kill `B-69`'s $(7,3,4)$ / $(10,4,6)$ free-word SDP fakes. |

---

### Stage 1 — Multi-Scale Ostrowski Defect-Tree Vise *(Guaranteed Baseline + High-Entropy Push)*

- **Hypothesis:** Low-scale word defects inflate archimedean spread $x_{\max}/x_{\min}$ (via the Pythagorean pump), whereas absence of defects up to window length $L$ forces Stern–Brocot parsing $\{U_m, V_m\}^*$ of block length $\asymp L$, triggering the smooth floor $x_{\text{bdry}} \ge 2^{\Omega(L)}$.
- **Python Lab (`simulations/blindspot_defect_vise_lab.py`):**
  1. Implement bottom-up Ostrowski/Stern–Brocot desubstitution with defect emission across scales $m = 0, 1, \dots, n$:
     $$\mathcal{C}(w) = \mathcal{C}_{\text{Sturmian}} + \sum_{m=0}^{n} 2^{|V_m|-1} 3^{|U_m|_1} \cdot \Delta Q_m.$$
  2. Measure both the **first defect scale** $L_{\min}(w) = \min\{k : \Delta_k(w) \ge 2\}$ and the **valuation drop per defect** on $\mathcal{C}(w) - \mathcal{C}_{\text{Sturmian}}$ across narrow-spread words ($S \le 200$).
- **Expected Lean 4 Deliverable (`CollatzAnalytic/LogarithmicWindowImbalance.lean`):**
  - **Positive Theorem (~75–85% viable):** *Every non-trivial positive Collatz cycle of period $S$ must break Sturmian balance ($\Delta_k(w) \ge 2$) already on a microscopic window $k \le C \log S$* (combining local-to-global Sturmian parsing, `lowerSternBrocotPair_stammerDet`, and `baker_rhin_cycle_min_poly_bound`).
  - **Stretch / Barrier Check:** Test whether bounded *average* defect density across scales forces super-polynomial $x_{\max}$, or isolate the minimal alternating-defect rational ghost that evades the multi-scale valuation bound.

### Stage 2 — Higher-Rank $\mathrm{GL}_3(\mathbb{Z})$ Eliminants & Multi-Rotation Syzygies

- **Exact Identity Foundation:** On the 3-letter strict-spread-$<4$ alphabet $\{10, 110, 1110\}^*$, consecutive Syracuse circuits $B_a = 1^a 0$ obey
  $$\det_{\mathrm{stam}}(1^a 0,\; 1^{a+1} 0) = 2^a \cdot 3^a \quad (\forall a \ge 0), \qquad \det_{\mathrm{stam}}(1^a 0,\; 1^b 0) = 2^a 3^a (3^{b-a} - 2^{b-a}),$$
  and pivoting on the middle letter $V = 110$ ($\mathcal{D} = -1$, $\mathcal{C} = 5$) yields
  $$\mathcal{C}(w) + 5\,\mathcal{D}(w) = 6\,\big(Q_{10}(s) - 6\,Q_{1110}(s)\big).$$
- **Hypothesis:** While $2 \times 2$ $\mathrm{GL}_3(\mathbb{Z})$ pivot updates inject non-smooth primes ($23, 29, 61, 67$), **multi-rotation $3 \times 3$ determinants** across $(w, R^{r_1} w, R^{r_2} w)$ on higher block triples $(U', V', W')$ might cancel two non-smooth directions simultaneously.
- **Python Lab (`simulations/blindspot_gl3_syzygy_lab.py`):**
  1. Exhaustively search $\mathrm{GL}_3(\mathbb{Z})$ substitutions up to block length $60$ for $3 \times 3$ multi-rotation eliminants whose $\gcd$ over $\mathbb{Z}$ is $\{2, 3\}$-smooth (cross-checking against `HigherOrderHornerSyzygyBarrier.lean` in `collatz_lean`).
- **Expected Lean 4 Deliverable (`CollatzSynthesis/GL3FrozenPivotBarrier.lean`):**
  - Formalize the universal adjacent-circuit identity $\det_{\mathrm{stam}}(1^a 0, 1^{a+1} 0) = 2^a 3^a$ alongside **Barrier `B-71` (Frozen-Pivot $\mathrm{GL}_3(\mathbb{Z})$ Non-Smoothness)**—or, if a smooth $3 \times 3$ rotational eliminant exists, formalize the resulting 3-letter cycle floor.

### Stage 3 — Discretized Bourgain–Lindenstrauss–Michel–Venkatesh ($\times 2, \times 3$) Difference-Set Dispersion

- **Theoretical Anchor:** Bourgain, Lindenstrauss, Michel, & Venkatesh (*Annals of Math.*, 2009) proved an effective, finite-modulus version of Furstenberg/Rudolph: subsets/measures on $\mathbb{Z}/N\mathbb{Z}$ ($\gcd(N, 6) = 1$) with small positive discrete entropy that are almost-invariant under $\times 2$ and $\times 3$ must expand across $\mathbb{Z}/N\mathbb{Z}$.
- **Application to the Blind Spot:** Set $N = \mathcal{D}(w) = 2^S - 3^A$ ($\gcd(N, 6) = 1$). On a positive cycle, every iterate $x_k \in [1, X_{\max}]$ occupies a tiny arc of $\mathbb{Z}/N\mathbb{Z}$. Even steps act by $\times 2^{-1} \bmod N$, while **differences between odd-step iterates** $x_{k_1+1} - x_{k_2+1} \equiv \frac{3}{2}(x_{k_1} - x_{k_2}) \pmod N$ **cancel the $+1/2$ inhomogeneous shift identically**, giving genuine $\times 2^{-1}$ and $\times (3/2)$ transitions on pairs of matched-parity segments.
- **Python Lab (`simulations/blindspot_blmv_dispersion_lab.py`):**
  1. For high-entropy parity words $w \in \{0, 1\}^S$ ($30 \le S \le 90$), construct the graph of matched-prefix difference transitions $(x_{r_1} - x_{r_2}) \bmod \mathcal{D}(w)$ under $\times 2^{-1}$ and $\times (3/2)$.
  2. Measure whether matched-word collisions in positive-entropy words force large multiplicative $\langle 2, 3 \rangle$-orbits inside $[-X_{\max}, X_{\max}] \bmod \mathcal{D}(w)$ (contradicting $X_{\max} \ll \mathcal{D}(w)$), or whether differences collapse onto short synchronizing chains.
- **Expected Output:** Either a **Difference-Orbit Dispersion Exclusion** for words with long repeated subwords, or **Barrier `B-72`** showing why single-orbit difference sets have insufficient $\times 2, \times 3$ invariance to trigger BLMV expansion.

### Stage 4 — Base-$2$ Ultra-Sparsity vs. Mixed $(2, 3)$-Horner Complexity

- **Hypothesis:** Rewriting $(2^S - 3^A) x_{\min} = \mathcal{C}(R^{r_0} w)$ as $2^S x_{\min} = 3^A x_{\min} + \mathcal{C}(R^{r_0} w)$ with $x_{\min} \le 5 \cdot 10^{55} S^{15}$ implies that the $(S + O(\log S))$-bit integer $M = 3^A x_{\min} + \mathcal{C}(R^{r_0} w)$ has **binary popcount** $\mathrm{wt}_2(M) = \mathrm{wt}_2(x_{\min}) \le 186 + 15 \log_2 S = O(\log S)$—over $99.9\%$ of its bits are zero.
- **Python Lab (`simulations/blindspot_popcount_carry_lab.py`):**
  1. Across positive-entropy subshifts ($\{11010, 110\}^*$, $\{c_{27}, c_{19}\}^*$, $\{10, 110, 1110\}^*$), compute the true $2$-adic seed $r(w) = (-3^{-A}\mathcal{C}(w)) \bmod 2^S$ and profile $\min_j \mathrm{bitLen}(r(R^j w))$ and popcount as $S$ grows ($S \le 150$).
  2. Measure the empirical maximum $\Delta \le 2$ residence time $L_{\Delta \le 2}(x_0)$ for $B$-bit odd seeds $x_0 \in [1, 2^B]$ ($B \le 30$) vs. $B$.
- **Expected Output:** Quantitative scaling law for $L(B)$ (if $L(B) = O(B)$ or $o(2^{B/15})$, proving an asymptotic residence cap coupled with `baker_rhin_cycle_min_poly_bound` would close all $\Delta \le 2$ cycles globally; if long-lived $\Delta \le 2$ bursts occur, record **Barrier `B-73`**).

### Stage 5 — Degree-3 Chordal Sum-of-Squares / Walsh Carry Cones (Above `B-69`)

- **Hypothesis:** `B-69` proved free-word degree-2 Lasserre SDP admits PSD fakes at $(S=7, B=3, A=4)$. Adding **degree-3 cubic carry-product constraints** (exact full-adder clauses $c_{\text{out}} = \mathrm{maj}(x_j, x'_j, c_{\text{in}})$, algebraic degree $3$) makes carry propagation exact on each 3-bit adder gate.
- **Python Lab (`simulations/blindspot_lasserre3_adder_lab.py`):**
  1. Test sparse chordal degree-3 Lasserre / SoS feasibility on $(S=7, B=3, A=4)$ and $(S=10, B=4, A=6)$ with free parity words.
  2. Check whether degree $3$ refutes $(7, 3, 4)$ and $(10, 4, 6)$ cleanly, or whether free-word PSD solutions survive at degree $3$ (**Barrier `B-74`**).

### Execution Order & Stopping Criteria (Part I)

1. **Run Stages 1 & 2 first:** High certainty (~75–95%) of immediately producing both a clean positive theorem (`LogarithmicWindowImbalance.lean`) and `GL3FrozenPivotBarrier.lean` (`B-71`).
2. **Run Stage 4's $L(B)$ Residence-Time Experiment next:** Checking how many steps a $B$-bit integer sustains $\Delta_k(w) \le 2$ ($B \le 30$) is the single highest-signal empirical test in Part I.
3. **Run Stages 3 & 5** to probe BLMV difference dispersion and degree-3 adder SoS, converting every negative finding into a clean barrier theorem.
4. **Re-plan / Escalate immediately if:** Stage 4 finds empirically that $\max_{x_0 < 2^B} L_{\Delta \le 2}(x_0) \le C \cdot B$ (linear residence cap), because proving $L_{\Delta \le 2}(x_0) = O((\log x_0)^k)$ coupled with `baker_rhin_cycle_min_poly_bound` would genuinely close all $\Delta(w) = 2$ cycles and prove $x_{\max} > 4 x_{\min}$ unconditionally. Otherwise, lock in the formal barriers and prioritize shipping **Target 2** (Part II).

---

## Part II — Target 2 Execution Plan: Universal $(a, b, c)$ Affine Cocycle Theory, Balanced Classification, and Stern–Brocot Subshift Exclusions

### Goal & Positioning

Lift the manuscript from a $3x + 1$-specific note into a general **Number Theory / Symbolic Dynamics** paper on piecewise-affine maps $T_{a,b,c}(x) = (bx + c)/a$ (on $w_k = 1$) and $x/a$ (on $w_k = 0$) with $\gcd(a, b) = 1$, establishing:
1. A **complete if-and-only-if classification of all balanced ($\Delta = 1$) positive integer cycles** across *every* odd $(bx + 1)/2$ map ($b \ge 3$) together with **full rational-cycle irreducibility** $\gcd(2^S - b^A, \mathcal{C}_{2,b}(w)) = 1$ (proved elementarily without Catalan/Mihăilescu), paired with the sharp $\Delta = 2$ cycle witness `1100100` for $5x + 1$ at $x_0 = 17$.
2. Universal **$\mathbb{Z}[a, b]$ Stern–Brocot determinant smoothness** (highlighting the exact base anomaly factor $a - 1$, explaining why binary halving $a = 2$ is uniquely unit-valued) and the **higher-order Halbeisen–Hungerbühler two-sided extremal rational cycle envelope** across all Stern–Brocot levels.
3. **Multi-block $k$-ary synchronous positive-entropy closure** ($h_{\mathrm{top}} = \frac{\log k}{P}$, exceeding $0.5$ bits/symbol at $P=7, Q=4$) and **exact sharpness** on $3x + 5$ and $3x - 1$.
4. A **parameterized $(a, b, \kappa, C)$ Diophantine Stern–Brocot tower exclusion** instantiated unconditionally at $(2, 3, \kappa = 14)$ ($S \le 2^{57}$ at Level 4) with clean Laurent ($\kappa = 2$) and $abc$ ($\kappa = 1$) corollaries.
5. **FRACTRAN / Undecidability Framing (Motivation Only):** In Section 1 / Discussion, cite Conway (1972) and Kurtz–Simon (2007) on Turing completeness of multi-branch generalized Collatz / FRACTRAN maps ($c_i = 0 \implies \mathcal{C} \equiv 0$, $\det_{\mathrm{stam}} \equiv 0$) to contrast undecidable homogeneous branching with the algebraic rigidity unlocked by inhomogeneous carries $c \neq 0$ in 2-branch systems.

### Prerequisites & Shared Verification Discipline
- **Kernel hygiene:** Zero `sorry`, zero `admit`, zero `native_decide` / `Lean.ofReduceBool`; every `#print axioms` footprint stays within `{propext, Classical.choice, Quot.sound}`.
- **Sync contract:** Every new Lean module is registered in `ManuscriptVerification.lean`, `simulations/verify_lean4_kernel.py` (`PAPER_TARGETS` + `expected_count`), `lean4/MANIFEST.md`, `simulations/delta2_sympy_verification.py`, and tagged with `-- [Manuscript: ...]` for `simulations/sync_lean_manuscript.py`.

---

### Phase 0 — Worktree & Fast Lean Cache Setup

1. Create a dedicated git worktree (e.g. `../collatz-lean4-target2` on branch `feat/target2-affine-stern-brocot`), carrying forward the uncommitted `DiophantineCycleBounds.lean` + `TwoLogMeasureSharp.lean` changes (or committing them on `main` first).
2. Symlink `delta2-phase-transition/lean4/.lake/packages` to `/Users/ignatiuspang/Workings/2026/collatz_lean/CollatzAnalytic/.lake/packages` so `lake build` reuses prebuilt Mathlib `.olean`s.
3. Restore `CollatzAnalytic/UniformSpreadCycleExclusion.lean` (from `HEAD~1`, extracting the minimal `SpreadOrbit` proof chain if needed) so $x_{\max} > 3 x_{\min}$ is included as the unconditional Phase I spread baseline.

### Phase 1 — Universal $\mathbb{Z}[a, b]$ Affine Cocycle & Higher-Order Halbeisen–Hungerbühler Envelope

**New module:** `delta2-phase-transition/lean4/CollatzAnalytic/AffineSternBrocotCocycle.lean`

1. **Core Definitions:**
   - `genDrift (a b : ℕ) : List Bool → ℕ` (`[] => 0`, `false :: u => a * genDrift a b u`, `true :: u => b ^ shortcutOnes u + a * genDrift a b u`), plus `genDrift_two_three : genDrift 2 3 w = shortcutWordDrift w`.
   - `genCycleDen (a b : ℕ) (w : List Bool) : ℤ := (a : ℤ) ^ w.length - (b : ℤ) ^ shortcutOnes w`.
   - `genStammerDet (a b : ℕ) (U V : List Bool) : ℤ := genCycleDen a b U * genDrift a b V - genCycleDen a b V * genDrift a b U`.
   - `genAsyncSelPoly (a b : ℕ) (U V : List Bool) : List Bool → ℕ`.
   - `IsGenCollatzStep (a b : ℕ) (c : ℤ) (bit : Bool) (x y : ℕ) : Prop`: `(a : ℤ) * y = if bit then (b : ℤ) * x + c else (x : ℤ)`.
   - Periodic orbit bridge (`periodic_genCollatz_rot_eq`): $\mathcal{D}_{a,b}(w) \cdot x_r = c \cdot \mathcal{C}_{a,b}(R^r w)$ over $\mathbb{Z}$.
2. **Exact Identities & Universal Stern–Brocot Smoothness:**
   - `genDrift_append`: $\mathcal{C}_{a,b}(u \mathbin{+\!+} v) = b^{|v|_1} \mathcal{C}_{a,b}(u) + a^{|u|} \mathcal{C}_{a,b}(v)$.
   - `genAsyncBlocksWord_drift_det_identity`:
     $$\mathcal{D}_{a,b}(U)\,\mathcal{C}_{a,b}(W_{U,V}(s)) - \mathcal{C}_{a,b}(U)\,\mathcal{D}_{a,b}(W_{U,V}(s)) = \det_{\mathrm{stam}}^{(a,b)}(U, V) \cdot Q_{U,V}^{(a,b)}(s).$$
   - `genDrift_UV_sub_VU`: $\mathcal{C}_{a,b}(U \mathbin{+\!+} V) - \mathcal{C}_{a,b}(V \mathbin{+\!+} U) = \det_{\mathrm{stam}}^{(a,b)}(U, V)$.
   - **Four Stern–Brocot recurrences** (`genStammerDet_sternBrocot_recurrences`):
     - $\det_{\mathrm{stam}}^{(a,b)}(U, U V) = a^{|U|}\det_{\mathrm{stam}}^{(a,b)}(U, V)$,
     - $\det_{\mathrm{stam}}^{(a,b)}(U V, V) = b^{|V|_1}\det_{\mathrm{stam}}^{(a,b)}(U, V)$,
     - $\det_{\mathrm{stam}}^{(a,b)}(U, V U) = b^{|U|_1}\det_{\mathrm{stam}}^{(a,b)}(U, V)$,
     - $\det_{\mathrm{stam}}^{(a,b)}(V U, V) = a^{|V|}\det_{\mathrm{stam}}^{(a,b)}(U, V)$.
   - **Exact Base Case & Universal Closed Forms** (`genStammerDet_lowerSternBrocot`, `genStammerDet_upperSternBrocot`):
     - Base case: $\det_{\mathrm{stam}}^{(a,b)}([0], [1]) = a - 1$ (equals $1$ uniquely when $a = 2$).
     - Lower tree: $\det_{\mathrm{stam}}^{(a,b)}(U, V) = (a - 1) \cdot a^{|V| - 1} b^{|U|_1}$.
     - Upper tree: $\det_{\mathrm{stam}}^{(a,b)}(U, V) = (a - 1) \cdot a^{|U| - 1} b^{|V|_1 - 1}$.
3. **Higher-Order Halbeisen–Hungerbühler Two-Sided Extremal Envelope (`sternBrocot_halbeisen_hungerbuhler_envelope`, `halbeisen_hungerbuhler_level0`):**
   - Because $\det_{\mathrm{stam}}^{(a,b)}(U, V) > 0$ for all $a \ge 2, b \ge 1$ across the entire Stern–Brocot tree, prove both bubble-sort directions:
     $$\mathcal{C}_{a,b}(V^{n_1} \cdot U^{n_0}) \le \mathcal{C}_{a,b}\big(W_{U,V}(s)\big) \le \mathcal{C}_{a,b}(U^{n_0} \cdot V^{n_1}).$$
   - Instantiate at Level 0 $(U, V) = ([0], [1])$ to recover the classical Halbeisen–Hungerbühler (1997) extremal bounds $\mathcal{C}_{a,b}(1^A 0^{S-A}) \le \mathcal{C}_{a,b}(w) \le \mathcal{C}_{a,b}(0^{S-A} 1^A)$.
4. **Universal $(a, b, 1)$ Smooth Cycle Floor (`gen_async_smooth_det_floor`):**
   - Whenever $a \ge 2$, $\gcd(a, b) = 1$, $\gcd(\mathcal{D}_{a,b}(w), a - 1) = 1$ (automatic for $a = 2$), $b^{|U|_1} < a^{|U|}$, and $\mathcal{D}_{a,b}(U) \nmid \mathcal{C}_{a,b}(U)$, every block-boundary iterate of any $T_{a,b,1}$ cycle in $\{U, V\}^*$ satisfies:
     $$(a - 1) a^{|V| - 1} b^{|U|_1} \le (a^{|U|} - b^{|U|_1}) x_{r_j} + \mathcal{C}_{a,b}(U).$$

### Phase 2 — Complete Balanced ($\Delta = 1$) Classification, Coprime Irreducibility, & Sharpness Theorems

**New module:** `delta2-phase-transition/lean4/CollatzAnalytic/AffineCycleSharpness.lean`

1. **General Adjacent-Swap Formula (`genDrift_adjacent_swap`):**
   $$\mathcal{C}_{a,b}(u \mathbin{+\!+} [0, 1] \mathbin{+\!+} v) - \mathcal{C}_{a,b}(u \mathbin{+\!+} [1, 0] \mathbin{+\!+} v) = (a - 1) \cdot a^{|u|} b^{|v|_1}.$$
   At $a = 2$, the difference is strictly $\{2, b\}$-smooth ($2^{|u|} b^{|v|_1}$) for **every** $b$.
2. **Elementary Solution of $2^S - b^A = 1$ for Odd $b \ge 3$ (`two_pow_sub_odd_pow_eq_one_iff`, zero Catalan/Mihăilescu):**
   - **Even $A = 2k \ge 2$:** $2^S = b^{2k} + 1 \ge 10 \implies 4 \mid 2^S$, contradicting $b^{2k} + 1 \equiv 2 \pmod 4$.
   - **Odd $A \ge 3$:** Factor $2^S = b^A + 1 = (b + 1)\, M$ with $M = \sum_{j=0}^{A-1} (-1)^j b^j$. Since $A$ and $b$ are odd, $M$ is odd, so $M \mid 2^S \implies M = 1$; yet pairing terms gives $M = 1 + \sum_{r=0}^{(A-3)/2} b^{2r+1}(b - 1) \ge 7 > 1$, contradiction.
   - Hence $2^S - b^A = 1$ for odd $b \ge 3$ holds **if and only if** $A = 1$ and $b = 2^S - 1$ (Mersenne).
3. **Full Coprimality / Rational-Cycle Irreducibility (`balanced_two_b_cycleDen_coprime_drift`):**
   - For **every** odd $b \ge 3$ and **every** primitive mechanical word $w_{\mathrm{mech}}(A, S)$ ($1 \le A < S, \gcd(A, S) = 1, b^A < 2^S$), any common divisor $g \mid \gcd(2^S - b^A, \mathcal{C}_{2,b}(w))$ divides every rotation $\mathcal{C}_{2,b}(R^r w)$, hence divides $2^u b^v$, while $\gcd(g, 2b) = 1$, forcing
     $$\gcd\!\big(2^S - b^A,\; \mathcal{C}_{2,b}(w_{\mathrm{mech}}(A, S))\big) = 1.$$
   - Connects directly to Lagarias (1990): every Sturmian rational cycle over $(2, b)$ is an irreducible fraction in lowest terms (zero denominator cancellation).
4. **Main Classification Theorem (`balanced_two_b_cycle_classification`):**
   - For **every** odd $b \ge 3$, a primitive balanced ($\Delta(w) = 1$) parity word $w_{\mathrm{mech}}(A, S)$ ($1 \le A < S, \gcd(A, S) = 1, b^A < 2^S$) carries a positive integer periodic orbit of $T_{2,b,1}$ **if and only if** $A = 1$ and $b = 2^S - 1$ (realizing the unique trivial Mersenne cycle $1 \to 2^{S-1} \to \dots \to 1$).
   - For every non-Mersenne odd $b \ge 3$ ($b = 5, 9, 11, 13, \dots$), **zero** balanced positive cycles exist.
5. **Sharpness Witnesses Across the $\Delta = 2$, $c \ne 1$, and Sign Boundaries:**
   - **`five_x_plus_one_delta2_cycle_17`:** For $b = 5$ (zero $\Delta = 1$ cycles), $w = \texttt{1100100}$ has $\Delta(w) = 2$, $\mathcal{D}_{2,5} = 3$, $\mathcal{C}_{2,5} = 51 = 3 \cdot 17$, and realizes the positive integer $5x + 1$ cycle $[17, 43, 108, 54, 27, 68, 34]$.
   - **`three_x_plus_five_synchronous_sharpness`:** Under $3x + 5$ on $\{11010, 10110\}^N$, the $2$ constant selectors realize real cycles ($[23, 37, 58, 29, 46]$ and $[29, 46, 23, 37, 58]$), while **all $2^N - 2$ non-constant selectors** admit zero cycles—proving Theorem A's single-block hypothesis is sharp.
   - **`three_x_minus_one_spread_two_cycle`:** Under $3x - 1$, $[5, 7, 10]$ realizes balanced `110` with spread $2 \le 3$, proving $+1$ sign sharpness in both the balanced classification and $x_{\max} > 3 x_{\min}$.

### Phase 3 — Multi-Block $k$-Ary Synchronous Closure & Parameterized $(a, b, \kappa, C)$ Diophantine Tower

1. **Multi-Block $k$-Ary Synchronous Closure (`CollatzAnalytic/MultiBlockSynchronousClosure.lean`):**
   - Define `kBlocksWord (B : Fin k → List Bool) (s : List (Fin k)) := s.flatMap B` and `weightedSelPoly (a b P Q : ℕ) (m : Fin k → ℕ) (s : List (Fin k)) : ℕ`.
   - Prove the rotation difference identity for $s = c :: u$:
     $$\texttt{weightedSelPoly}(c :: u) - \texttt{weightedSelPoly}(u \mathbin{+\!+} [c]) = (a^P - b^Q)\big(\texttt{weightedSelPoly}(u) - m(c)\,\mathrm{geom}_{a,b,P,Q}(|u|)\big).$$
   - Rotate the minimal occurring symbol $c_{\min}$ to position $0$ to obtain `multi_block_synchronous_nonconst_no_integer_cycle` for all $k^N - k$ non-constant selectors whenever $0 \le m_i \le a^P - b^Q$ (and all $k^N$ when $(a^P - b^Q) \nmid \mathcal{C}_{a,b}(B_i)$).
   - Prove two concrete high-entropy $(2, 3)$ showcase corollaries:
     - **Ternary $(5, 3)$:** $\{11010, 10110, 11001\}^N$ ($k = 3$, drifts $23, 29, 31$, reduced span $4 \le 5$, all $3^N$ closed, $h_{\mathrm{top}} = \frac{\log 3}{5}$).
     - **High-entropy $(7, 4)$:** $k \ge 12$ length-$7$, weight-$4$ blocks starting with `1` in drift window $[65, 159]$ (common factor $2$, reduced span $\le 47 = 2^7 - 3^4$, none divisible by $47$, all $k^N$ closed, $h_{\mathrm{top}} > 0.5$ bits/symbol).
   - Prove universal single-swap non-constant synchronous closure for **every** $(2, b, 1)$ map ($b$ odd, $b^Q < 2^P$).
2. **Parameterized $(a, b, \kappa, C)$ Diophantine Tower (`CollatzAnalytic/DiophantineCycleBounds.lean`):**
   - Add `HasLogMeasure (a b : ℕ) (C : ℝ) (κ : ℕ) : Prop`, generalized telescoping $a^S x_{r_0}^A \le (b x_{r_0} + 1)^A$, generalized suffix bound $b^{|v|_1} \le (a b) a^{|v|}$ on `mechList P Q` ($b^Q \le a^{P+1}$), and `gen_measure_stern_brocot_tower_no_cycle` closing all $w \in \{U, V\}^*$ with $(a C + 3 a b) S^{\kappa+1} < (a - 1) a^{|V|-1}$ and $\gcd(\mathcal{D}_{a,b}(w), a - 1) = 1$.
   - Instantiate unconditionally at $(2, 3, \kappa = 14)$ (recovering $S \le 2^{57}$ at Level 4) and state clean conditional corollaries for Laurent ($\kappa = 2$) and $abc$ ($\kappa = 1$), plus the $O(S^{\kappa+2} e^{-h S})$ exponential frequency decay corollary on arbitrary positive-entropy subshifts.

### Phase 4 — Manuscript Reframing, SymPy Cross-Check, & Full Audit Gate

1. **Manuscript Reframing (`delta2-phase-transition/manuscript/main.tex` + `references.bib`):**
   - Reframe around the unified general theory: **Stern–Brocot Affine Cocycles, Universal Balanced Cycle Classification, Higher-Order Halbeisen–Hungerbühler Envelopes, and Positive-Entropy / Diophantine Exclusions for $(bx + c)/a$ Maps** (with Collatz $3x + 1$ as the central application, and FRACTRAN undecidability vs. carry rigidity in Section 1 / Discussion).
   - Keep the main body focused on theorems, proofs, and sharpness; move internal engineering/CI tooling details into a concise 1-page *Formal Verification & Reproducibility* section.
   - Add missing standard literature citations (Crandall 1978, Böhm–Sontacchi 1978, Lagarias 1985/1990/2010, Eliahou 1993, Conway 1972, Kurtz–Simon 2007, Laurent 2008).
2. **Synchronization & Verification Commands (all must exit `0`):**
   ```bash
   cd delta2-phase-transition/lean4 && lake build
   python3 ../simulations/verify_lean4_kernel.py --rebuild
   python3 ../simulations/delta2_sympy_verification.py
   cd ../manuscript && make
   python3 ../simulations/verify_manuscript_claims.py
   ```
   - Update `ManuscriptVerification.lean`, `verify_lean4_kernel.py` (`PAPER_TARGETS` + `expected_count`), `lean4/MANIFEST.md`, and `delta2_sympy_verification.py` so every cited declaration is kernel-audited with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `Overfull \hbox` warnings.

### Re-Plan Triggers (For the Main Session Executor)
Hand back to planning if:
- Any `decide` certificate in Phase 2/3 requires `maxRecDepth > 16384` (refactor into a verified fast evaluator like `fastOnesDrift` instead of raising recursion depth further).
- `UniformSpreadCycleExclusion.lean` from `HEAD~1` drags in heavy transitive dependencies (extract only the minimal `SpreadOrbit` proof chain so the self-contained closure stays compact).
- Any step in `balanced_two_b_cycle_classification` reveals an edge case on non-primitive words (restrict explicitly to primitive coprime $(A, S)$ or reduce via `Nat.gcd A S` first, matching `no_nontrivial_balanced_cycle`).

<!-- APAF Bioinformatics | pointwise_entropy_rigidity_and_target2_plan_20261202.md | Approved | 2026-12-02 -->
