# Procedural Loop Generation & Combined Diophantine Cycle-Pinpointing Plan ($m \to \infty$ / All-$S$ Structural Edition)

**Date:** 2026-12-02  
**Context:** Synthesizes [`notes/integer_only_procedural_generations.md`](integer_only_procedural_generations.md) with [`notes/pointwise_entropy_rigidity_and_target2_plan_20261202.md`](pointwise_entropy_rigidity_and_target2_plan_20261202.md) and `collatz_lean` (`main` at `97771c8`, barriers `B-01`–`B-74`), strictly targeting **universal ($m \to \infty$, $\forall n$, $\forall S$, $\forall p$) structural cycle exclusions, exact Diophantine cycle-pinpointing equivalences, and sharp $\mathbb{Z}[1/6]$ barriers**.

> [!IMPORTANT]
> **Anti-Treadmill Design Mandate (Zero Finite-$m$ / Bounded-$S$ Crank-Turning):**
> Incremental finite-$m$ bumps (such as pushing `SieveFloor (2^28)` from $m \le 34 \to m \le 37$) and bounded-$S$ (`S <= 99` or `S <= 120`) brute-force `decide` tables are **explicitly excluded** from this plan:
> - Hercher two-rise bounds scale only linearly in $\log_2(\text{SieveFloor})$ (and exponentially in external compute, reaching only $m \le 91\text{--}111$ at $2^{71}$ while Brox's $2\log|\Gamma|$ threshold needs $m \ge 225$), adding hundreds of lines of hardcoded convergent boilerplate with zero new $m \to \infty$ structural insight.
> - Every positive theorem (`Side A`) and every formal barrier (`Side B`) in this plan MUST quantify universally over infinite families ($\forall n$, $\forall S$, $\forall p$, $m \to \infty$) without brute-force finite-range lookup tables.
>
> **Core Mathematical Thesis:** Procedural loop generators (LFSRs, switched LCGs / Hull–Dobell, Modular Multiplication Circles, Arnold's Cat Map, and Gaussian/Eisenstein lattice walks) create guaranteed finite-modulus loops. **Alone**, finite-modulus procedural invariants hit sharp $\mathbb{Z}[1/6]$ ghost obstructions (`Side B`: `B-75`–`B-78`). **Combined** with archimedean Diophantine clamps (Baker–Rhin $\kappa = 14$, Stern–Brocot smooth determinants, Sub-Full Bi-Radix CRT, and Crandall–Eliahou $17/27$ slope bounds), they produce **all-$n$ / all-$p$ / all-$S$ infinite-family cycle exclusions and global cycle-pinpointing equivalences (`Side A`)**.

---

## 1. Scope, Guardrails & Mandatory Five-Foil Early Screening

- **Isolated Worktree:** Branch `feat/procedural-diophantine-pinpointing` at `/Users/ignatiuspang/Workings/2026/collatz-lean4-procedural-lab` branched from `/Users/ignatiuspang/Workings/2026/collatz_lean` (`main` at `97771c8`), sharing/syncing warm `.lake` caches across root, `CollatzAnalytic/`, and `CollatzSynthesis/`. Do **not** modify `collatz_lean` `main` directly or touch `collatz_lean_andaloro2000`.
- **Kernel & Python Verification Discipline:**
  - Zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide` forbidden; pure-kernel `rfl` / `decide` only on small fixed algebraic base lemmas), axioms strictly within `{propext, Classical.choice, Quot.sound}`.
  - Every Python discovery lab under `simulations/discovery/procedural_*.py` must pass the strict loop-free AST gate (zero `ast.For`, `ast.AsyncFor`, `ast.While`, `ast.ListComp`, `ast.SetComp`, `ast.DictComp`, `ast.GeneratorExp` nodes) and use exact integer/rational arithmetic only.
  - Contiguous barrier registration in `CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean` and `BARRIER_LEDGER.md` verified by `simulations/barriers/ledger_sync_check.py`.
- **Mandatory 5-Foil Early Screen Before Every Lean Proof:** Every candidate theorem or pinpointer must pass $3n + 1$ above $2^{27}$ yet **fail** cleanly on at least one of the 5 `collatz_lean` foils (checked in `simulations/discovery/blindspot_five_foil_oracle.py`):
  1. $3n - 1$ integer cycles at $n = 5$ and $n = 17$,
  2. $\mathbb{Z}[1/6]$ rational ghost cycles (`-5/7`, `ghostWord28`, `wDelta2_29`, `wEvader37`),
  3. $5n + 1$ integer cycles at $n = 13$ and $n = 17$ (and density-$1$ divergence),
  4. Pointwise $> 2^{27}$ counterexamples (versus density-$1$ ergodic bounds),
  5. Odd-shift $3n + 13$ cycles at $n = 211$ and $n = 131$.

```mermaid
flowchart TD
    A["Universal Procedural Loop Generators + Diophantine Clamps (m -> inf, all S)"] --> T1["Track 1: LFSRs (GF(2) m-Sequences) + Block Subshifts"]
    A --> T2["Track 2: Switched LCGs / Hull-Dobell + Mod-D / Bi-Radix CRT"]
    A --> T3["Track 3: Arnold Cat Map SL2(Z) + All-Prime Cardioid Circles"]
    A --> T4["Track 4: Gaussian Z[i] & Eisenstein Z[omega] Spirals (Mod 105)"]
    T1 --> O1["All-Degree LFSR & Subshift Exclusions + Barrier B-75"]
    T2 --> O2["Universal Mod-D Translation & CRT Equivalence + Barrier B-76"]
    T3 --> O3["All-Level Cat Map & Index-<=2 Prime Circle Exclusions + Barrier B-77"]
    T4 --> O4["Gaussian (2-i) + Joint Mod-105 Carry Pinpointer + Barrier B-78"]
```

---

## 2. Structural Results Already Verified in Planning

1. **All-Degree Maximal-Length LFSR Exclusion ($S = 2^n - 1,\; A = 2^{n-1}$):**
   - At $n = 2$ ($\texttt{110}$, $X^2 + X + 1$), $2^3 < 3^2$ rules out positive $3x + 1$ integer cycles while realizing the exact $3x - 1$ cycle $5 \to 7 \to 10 \to 5$ (Foil 1).
   - For **every $n \ge 3$**, $27 A = 27 \cdot 2^{n-1} < 17(2^n - 1) = 17 S$, so `no_nontrivial_cycle_of_slope_le_17_27` in `CollatzAnalytic/DiophantineCycleBounds.lean` eliminates every primitive LFSR parity word unconditionally ($m \sim 2^{n-2} \to \infty$).
2. **All-Prime Index-$\le 2$ Cardioid / Paley Multiplication Circles ($i \mapsto k i \bmod p$):**
   - Whenever an odd prime $p$ and multiplier $k$ satisfy $\mathrm{ord}_p(k) \ge (p - 1)/2$ (for example, any $p \equiv 7 \pmod 8$ where $k = 2$ generates all quadratic residues), the non-zero residues split into at most two multiplicative cosets of size $(p - 1)/2$, forcing any $\times k \bmod p$ invariant word to have weight $A \in \{0, 1, (p-1)/2, (p+1)/2, p-1, p\}$.
   - Weights $A \ge p - 1$ violate $3^A < 2^p$ for $p \ge 3$ ($p = 3, A = 2$ yields $\texttt{110}$, realizing $3x - 1$ at $x = 5$), while $1 \le A \le (p + 1)/2$ satisfies $27 A \le 17 p$ for all $p \ge 5$ (and $A = 1$ gives $p = 3$), excluding **all** nontrivial positive integer cycles across infinitely many primes $p \to \infty$ with zero brute-force tables.
   - Across higher-index coset fields ($\le 8$ orbits) up to $S = 300$, exact Python search found zero $\times 2 \bmod S$ integer cycles ($\mathcal{D} \mid \mathcal{C}(w)$).

---

## 3. Ordered Execution Tracks

### Stage 0 — Isolated Worktree & Five-Foil Harness
- Create `/Users/ignatiuspang/Workings/2026/collatz-lean4-procedural-lab` on branch `feat/procedural-diophantine-pinpointing` from `collatz_lean` (`97771c8`), clone/sync warm `.lake` caches across root, `CollatzAnalytic/`, and `CollatzSynthesis/`, verify incremental baseline `lake build`, and wire the 5-foil oracle from `simulations/discovery/blindspot_five_foil_oracle.py`.

---

### Track 1 — LFSRs ($m$-Sequences over $\mathbb{F}_2$) Alone & Combined with Block Subshifts (`B-75`)
- **Python Lab (`simulations/discovery/procedural_lfsr_subshift_lab.py`):**
  - Verify primitive $\mathbb{F}_2$ polynomials as direct parity words and as selectors feeding `{11010, 10110}^N`, `{11010, 110}^*`, and `{c27, c19}^*`.
  - Compute Berlekamp–Massey $\mathbb{F}_2$ linear complexity across $> 2^{27}$ rational ghosts (`wDelta2_29`, `wEvader37`, and LFSR-selected `{c27, c19}^*` ghosts) to verify linear-complexity blindness early against Foil 2.
- **Lean 4 Modules:**
  - **Side A (`CollatzAnalytic/CollatzAnalytic/LFSRCycleExclusion.lean`):**
    1. Define `IsMaximalLFSRBalance w n` ($S = 2^n - 1$, $A = 2^{n-1}$) and explicit Fibonacci LFSR generator `fibLFSR taps state steps`.
    2. Prove **universal all-degree exclusion of maximal-length LFSR cycle words ($\forall n \ge 1$, $m \to \infty$)** (`no_nontrivial_maximal_lfsr_cycle`: $n = 1, 2$ via $2^S < 3^A$ with $n = 2$ `110` Foil 1 sharpness at $x = 5$ under $3x - 1$; all $n \ge 3$ via $27 A < 17 S$ and `no_nontrivial_cycle_of_slope_le_17_27`).
    3. **Combined LFSR + Block-Code Exclusions ($\forall n$):** Prove zero nontrivial integer cycles for every maximal-balance LFSR selector fed into synchronous `{11010, 10110}^{2^n - 1}` ($\forall n \ge 1$), asynchronous `{11010, 110}^{2^n - 1}` ($\forall n \ge 2$), and `{c27, c19}^{2^n - 1}` within the parametric Stern–Brocot / Baker–Rhin cap.
  - **Side B (`CollatzSynthesis/CollatzSynthesis/LFSRLinearComplexityBarrier.lean` — Barrier `B-75`):**
    - Prove that $\mathbb{F}_2$-polynomial annihilators and low Berlekamp–Massey LFSR linear complexity fail to separate integer cycles from $> 2^{27}$ critical-slope $\mathbb{Z}[1/6]$ ghosts, exhibiting an explicit LFSR-driven $\Delta_k = 2$, strict-spread-$< 4$ ghost above $2^{27}$ with $\mathcal{D}(w) \nmid \mathcal{C}(w)$.

---

### Track 2 — Switched LCGs, Hull–Dobell Dichotomy, & All-$S$ Bi-Radix CRT Pinpointing (`B-76`)
- **Python Lab (`simulations/discovery/procedural_lcg_crt_pinpointer_lab.py`):**
  - Profile switched LCG composite affine maps modulo $2^L$, $3^M$, and $\mathcal{D} = 2^S - 3^A$, and verify the critical-slope `{11010, 110}^*` mod-$\mathcal{D}$ translation vs. sub-full bi-radix $(2^L, 3^M)$ discrepancy across $23/37 \le A/S < 17/27$ (`wEvader37`, `wSlope78`).
- **Lean 4 Modules:**
  - **Side A (`CollatzAnalytic/CollatzAnalytic/SwitchedLCGCyclePinpointer.lean`):**
    1. **Universal $2$-Adic Hull–Dobell Obstruction ($\forall B \ge 2$):** Prove $x \mapsto (3x + 1) \bmod 2^B$ fails Hull–Dobell condition $a \equiv 1 \pmod 4$, preventing single-cycle $2^B$-LCG orbits and forcing exact $v_2(x + 1)$ consumption across odd-step runs.
    2. **Universal Mod-$\mathcal{D}$ Switched LCG Pure-Translation Law ($\forall S, w$ with $\mathcal{D} = 2^S - 3^A > 0$):** Prove iterating the parity-switched LCG along $w$ modulo $\mathcal{D}$ has unit multiplier $3^A \cdot 2^{-S} \equiv 1 \pmod{\mathcal{D}}$ and acts as pure modular translation $x \mapsto x + 2^{-S}\mathcal{C}(w) \pmod{\mathcal{D}}$, having fixed-point period $1$ iff $\mathcal{D} \mid \mathcal{C}(w)$ and exact orbit period $\mathcal{D} / \gcd(\mathcal{D}, \mathcal{C}(w)) \ge 2$ on every $\mathbb{Z}[1/6]$ ghost.
    3. **Universal All-$S$ Bi-Radix + Baker–Rhin Pinpointing Equivalence ($\forall S, A, w$):** Couple forward $\bmod\, 2^S$ LCG fixed point $u_2$, sub-full backward $\bmod\, 3^M$ LCG fixed point $u_3$ (`SubFullBiRadixPincher`), and Baker–Rhin's poly-$S$ ceiling $u_2 \le 5 \cdot 10^{55} S^{15}$ into a universal necessary-and-sufficient integer-cycle criterion.
  - **Side B (`CollatzSynthesis/CollatzSynthesis/SwitchedLCGCoprimeBarrier.lean` — Barrier `B-76`):**
    - Prove universally that for **every** modulus $m$ coprime to $\mathcal{D}$ ($\gcd(m, \mathcal{D}) = 1$, including all $2^L$, $3^M$, and $2^L 3^M$), the switched LCG along any ghost (`wEvader37`, `wDelta2_29`, $\mathcal{D} > 2^{27}$) closes a unique $S$-periodic modular loop $x_0 \equiv \mathcal{C}(w)\mathcal{D}^{-1} \pmod m$, while modulo $\mathcal{D}$ the translation condition is shift-invariant under $x_0 \mapsto x_0 + k\mathcal{D}$.

---

### Track 3 — Arnold's Cat Map ($\mathrm{SL}_2^+(\mathbb{Z})$ Substitutions) & All-Prime Index-$\le 2$ Cardioid Multiplication Circles (`B-77`)
- **Python Lab (`simulations/discovery/procedural_cat_cardioid_lab.py`):**
  - Test Arnold's Cat Map $\begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}^n$ and general hyperbolic $\mathrm{SL}_2^+(\mathbb{Z})$ substitutions straddling $\log_3 2$.
  - Analyze cyclotomic cosets $i \mapsto (k i) \bmod p$ across primes (confirming index $\le 2$ universal exclusion and locating the exact critical-slope $p = 73, k = 2$ boundary word where $\mathrm{ord}_{73}(2) = 9$, index $= 8$, gives $A = 46, S = 73, 27A - 17S = 1$), plus decimation $i \mapsto (k i) \bmod S$ spectra on Foil 2 ghosts.
- **Lean 4 Modules:**
  - **Side A (`CollatzAnalytic/CollatzAnalytic/HyperbolicCatAndCardioidCycles.lean`):**
    1. **Infinite Arnold Cat-Map Substitution Hierarchy Exclusion ($\forall n \ge 2,\; \forall s \ne []$):** Define `catStepPair (U, V) := (U ++ V ++ U, U ++ V)` (implementing $\begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ on block lengths/weights) and prove **unconditional cycle exclusion across ALL levels $n \ge 2$ and ALL non-empty selectors** ($27 A < 17 S$ holds uniformly inside the golden-ratio cone, $m \to \infty$).
    2. **General Hyperbolic $\mathrm{SL}_2^+(\mathbb{Z})$ Straddling Substitution Cap ($\forall n$):** Combine exponential growth $|V_n| \ge 2^n$ with $\{2, 3\}$-smooth `listStammerDet` and `LogarithmicWindowImbalance` to cap cycles across arbitrary periodic continued-fraction substitutions straddling $\log_3 2$.
    3. **Universal All-Prime Index-$\le 2$ Cardioid / Paley Circle Exclusion ($\forall$ odd prime $p \ge 3$, $\forall k$ with $\mathrm{ord}_p(k) \ge (p - 1)/2$, zero brute-force tables):** Prove any $\times k \bmod p$-invariant binary word of prime length $p$ decomposes into $\{0\}$ plus at most $2$ cosets of size $(p - 1)/2$, forcing $A \in \{0, 1, (p-1)/2, (p+1)/2, p-1, p\}$ and excluding every nontrivial positive Collatz cycle across all such primes $p \to \infty$ (with $p = 3$ realizing the exact Foil 1 cycle on $3x - 1$ at $x = 5$).
  - **Side B (`CollatzSynthesis/CollatzSynthesis/TorusCatAndDecimationBarrier.lean` — Barrier `B-77`):**
    - Prove finite-torus Pisano periodicity for Arnold's Cat Map $\bmod\, N$, prove index decimation $i \mapsto (k i) \bmod S$ ($\gcd(k, S) = 1$, generalizing `B-60`'s $k = -1$) preserves $(S, A)$ and chord spectra while breaking $\mathcal{D} \mid \mathcal{C}(w)$ above $2^{27}$, and exhibit the sharp higher-index Cardioid critical-slope $\mathbb{Z}[1/6]$ ghost at $p = 73, k = 2$ ($S = 73, A = 46, 27A - 17S = 1, \mathcal{D} > 2^{27}, \mathcal{D} \nmid \mathcal{C}(w)$).

---

### Track 4 — Gaussian ($\mathbb{Z}[i]$) & Eisenstein ($\mathbb{Z}[\omega]$) Cyclotomic Spiral Pinpointer (`B-78`)
- **Python Lab (`simulations/discovery/procedural_gaussian_eisenstein_lab.py`):**
  - Simulate $2$D binary bit-walks $P_n(i) \in \mathbb{Z}[i]$ ($90^\circ$ turns) and $P_n(\omega) \in \mathbb{Z}[\omega]$ ($120^\circ$ turns), verify joint norm-$5$ $(2 - i)$, norm-$7$ $(2 - \omega)$, and norm-$3$ $(2 - (-1))$ scattering ($\bmod\, 105$) across all 5 foils, and construct infinite families of $> 2^{27}$ rising integers returning to identical $2$D lattice endpoints.
- **Lean 4 Modules:**
  - **Side A (`CollatzAnalytic/CollatzAnalytic/GaussianEisensteinCyclePinpointer.lean`):**
    1. Define pure-kernel `GaussianInt` ($\mathbb{Z}[i]$, $N(a + b i) = a^2 + b^2$, norm-$5$ prime $2 - i$, `dvdTwoSubI_iff_mod5`) alongside `EisensteinInt` ($N(2 - \omega) = 7$ from `CollatzLean/EisensteinUnitaryScattering.lean`).
    2. Prove the universal **Gaussian Syracuse Scattering Law** $(2 - i) \mid \big((1 + i) P_n(i) + 1 - i^{v_2(3n+1)} P_{S(n)}(i)\big)$ with explicit Foil 1 ($3n - 1$ at $n = 5$) and Foil 3 ($5n + 1$ at $n = 13$) separations.
    3. **Universal All-$n$ Joint Mod-$105$ Cyclotomic Spiral Pinpointer:** Couple $X \in \{-1, i, \omega\}$ with exact evaluation quotients $n - P_n(\zeta) = (2 - \zeta) Q_n(\zeta)$ to pin cycle residues modulo $3 \times 5 \times 7 = 105$ directly from $2$D lattice walk endpoints.
  - **Side B (`CollatzSynthesis/CollatzSynthesis/CyclotomicLatticeWalkBarrier.lean` — Barrier `B-78`):**
    - Prove universal evaluation collapse $(2 - \zeta_d) \mid P_n(\zeta_d) - n$ for $d \in \{2, 3, 4, 6\}$ and construct an infinite ($\forall k$) $> 2^{27}$ strictly rising family $n_k < S(n_k)$ whose $2$D Gaussian $P_n(i) \in \mathbb{Z}[i]$ **and** Eisenstein $P_n(\omega) \in \mathbb{Z}[\omega]$ bit-walk endpoints remain invariant simultaneously (`P_{S(n_k)}(i) = P_{n_k}(i)` and `P_{S(n_k)}(\omega) = P_{n_k}(\omega)`).

---

### Stage 5 — Root Wiring, Ledger Sync (`B-75 .. B-78`), & Full Audit Gate
1. Export all new theorems + `#print axioms` in `CollatzLean.lean`, `CollatzAnalytic/CollatzAnalytic.lean`, `CollatzSynthesis/CollatzSynthesis.lean`, and `CollatzSynthesis/CollatzSynthesis/BarrierRegistry.lean`.
2. Append contiguous rows `| **B-75** |` .. `| **B-78** |` (and folklore cross-reference entries without `| **B-` prefix) to `BARRIER_LEDGER.md`.
3. Run:
   - `python3 simulations/barriers/ledger_sync_check.py` (`B-01 .. B-78`),
   - Strict AST + exact execution gate across all 4 `simulations/discovery/procedural_*.py` labs,
   - `lake build` across `CollatzLean`, `CollatzAnalytic`, and `CollatzSynthesis`, confirming zero `sorryAx` and zero `Lean.ofReduceBool`.

---

## 4. Re-Plan Triggers
- If Track 3's algebraic investigation discovers a general $2$-adic or cyclotomic valuation identity extending index-$\le 2$ Cardioid exclusion cleanly to higher index $r \ge 3$ (covering $\mathrm{ord}_p(k) = (p-1)/r$ for small $r$), upgrade Track 3 `Side A` accordingly; if critical-slope $> 17/27$ index-$r$ coset ghosts appear generically as soon as index $\ge 8$ ($p = 73$), sharpen the exact index threshold into Barrier `B-77`.
- Reject any candidate helper lemma that requires finite-horizon (`S <= N` or fixed `m <= M`) brute-force `decide` enumeration in place of a universal algebraic or Diophantine argument.

<!-- APAF Bioinformatics | procedural_diophantine_cycle_pinpointing_plan_20261202.md | Approved | 2026-12-02 -->
