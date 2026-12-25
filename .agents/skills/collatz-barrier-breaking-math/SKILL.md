---
name: collatz-barrier-breaking-math
description: >-
  Use when designing, evaluating, or testing genuinely new barrier-breaking mathematical
  mechanisms to attack the remaining post-#615 aperiodic Collatz core
  (3 z_L^{+1}(w) > C_9 (L + 1)^{10} on C_L^{aper}), breaking past #612's Poisson variance floor,
  #614's reflection barrier, #615's 50/50 Parseval equipartition, DE-0219's 0.475 L ceiling,
  #595's top-3.63% halo wall, DE-0267's boundary spikes, and h_min = 2 Regime-B carry chains.
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-12-25 -->
<!-- apaf_approved: true -->
<!-- apaf_version: "1.6.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# Barrier-Breaking Mathematical Invention Workflow (`collatz-barrier-breaking-math`)

Use this skill alongside [`collatz-anti-treadmill`](../collatz-anti-treadmill/SKILL.md) and [`collatz-wall1-lab`](../collatz-wall1-lab/SKILL.md) for **Wall 1 and Wall 2** attacks on the open aperiodic Collatz core after `#615` (`838 = 615 + 223` baseline; current live frontier `915 = 667 + 248`, `DE-0001..DE-0405`, `collatz_conjecture_closed = false`). Full verbatim `DE-0248..DE-0375` barrier digest and pre-screen rules `(1)..(25)`: [wall1_post598_barrier_digest.md](./references/wall1_post598_barrier_digest.md).

> [!IMPORTANT]
> **Wall 3 Routing Note:** This skill's `3x - 1` (`c = +1`) gate (`check_baby_problem_gate.py`) applies **only** to Wall 1 / Wall 2. For $c$-blind **Wall 3 / `Q1`** ($\rho_*(3, 1) = 1$) proposals, route directly to [`collatz-disjoint-set-lab`](../collatz-disjoint-set-lab/SKILL.md)'s 5-check `q1-paper-gate` (`audit_disjoint_set_gate.py --mode q1-paper-gate`), the four-regime matrix (`(3, 1)`, `(5, s_*(5))`, `(3, 2)`, `(5, 1)`), and `Pattern #18` ansatz-family sunset caps (`wall3_q1_family_ledger.json`).

> [!NOTE]
> **Three Final Cliff-Face Walls (Post-`#615`):**
> 1. **Exact emptiness vs. averaging (`#612`):** $\mu(1 - \mu) \le \mathrm{winVar}$ blocks $L^2$ from distinguishing `0` from `1` across $K(L) = \lfloor c_1 \log L / \log\log L \rfloor \to L - O(\log L)$.
> 2. **Signed imaginary-part cancellation (`#614`/`#615`, `DE-0219`, `DE-0267`):** `1^L` anchors $z_L^{(-1)}(1^L) = 1 \in [1, W)$ under exact `50/50` Re/Im Parseval equipartition; unsigned CS caps at `96.693%` (`#595` clears `96.374%`).
> 3. **Regime-B linear short carry-coupled chains (`h_min = 2`, `~0.24 L` steps, `DE-0247..DE-0289`):** Real aperiodic `3x + 1` champions overlap aperiodic `3x - 1@11025` and `3x - 23@4351` across all local and single-cut statistics tested so far.

---

## 1. The Exact Post-`#615` Aperiodic Open Target

By `#594` and `#596` (`wu_horizon_aperiodic_strict_ballot_collatz_reduction`), paired with `#550` and finite checking below $X_0$, Collatz reduces to:

$$\exists L_0 \in \mathbb{N},\ \forall L \ge L_0,\ \forall w \in \mathcal{C}_L^{\mathrm{aper}},\quad 3 z_L^{+1}(w) > C_9 (L + 1)^{10},$$

where $x_0, \dots, x_L$ are pairwise distinct and $2^L \mid 3^{m_L(w)} z_L^{+1}(w) + C_L(w)$.

**Do not re-solve settled baselines (full details in [wall1_post598_barrier_digest.md](./references/wall1_post598_barrier_digest.md)):** periodic cycles and $0^+$ vs. $0^-$ poles (`#594`, `#596`), polynomial tube and past-future MITM lock (`#594`, `#597`), `96.37%` single-slice $L^4$ Mellin clearance (`#595`), elementary $2$-adic peeling and super-logarithmic zero runs (`#598`, `#622`), `00`-free supercritical decay (`#615`), sharp `k_00` and 2D `(k_00, k_000)` frontiers (`#620`, `#621`), and `#601..#614` equidistribution.

---

## 2. The Three Post-`#598` Canonical $+\varepsilon$ Baby Problems

### Baby Problem A: Regime-B Short-Run Ordered $\{2, 3\}$-Unit Exclusion Past `h_min = 2`
- **$+\varepsilon$ Target:** Exclude $k(L) \le L^\eta$ ($\eta \in (0, 1)$) or tiny linear $k(L) \le \varepsilon L$ ($\varepsilon > 0$, towards `0.2407 L`) on $\mathcal{C}_L^{\mathrm{aper}}$ with $3 x_0 \le C_9 (L + 1)^{10}$ **without requiring `h_min` to grow**.
- **Structural handle:** Multi-block collective carry propagation, `#596` reciprocal even-state budget, and `#597` Pillar 4 level-crossing conservation $2(A \setminus \{x_0\}) = (3 A_{\mathrm{odd}}' + 1) \sqcup A_{\mathrm{even}}'$.
- **Workbench:** `BabyAShortRunProbe` (`post598_baby_frontier.py`); CLI `cbr.py lab baby-a-shortrun`.

### Baby Problem B: Signed Imaginary-Part Cancellation Past `#614` & `DE-0219`
- **$+\varepsilon$ Target:** A signed imaginary-part cancellation mechanism (or genuinely `1^L`-excised aperiodic operator) clearing strictly past `0.96693` at $\delta = 0.06$ and pushing towards $\delta \to 1$ on `3x + 1` while respecting `3x - 1`.
- **Structural handle:** Coherent phase oscillation across composite rays $r \equiv \pm a \cdot 3^v \pmod{2^B}$, exact physical twin-difference identity, and `O(B * m)` rank-position DP.
- **Workbench:** `BabyBOffBackboneProbe` (`post598_baby_frontier.py`, `post598_pascal_supermartingale.py`); CLI `cbr.py lab baby-b-offbackbone`.

### Baby Problem C: Multi-Split Past-$3$-Adic / Future-$2$-Adic MITM & Growing-Degree Rigidity
- **$+\varepsilon$ Target:** Multi-split ($m \ge 3$ interior cuts) or growing-degree ($s(L) \to \infty$) bi-radix compatibility / resultant / elimination operator coupling $r_3(w_{\le t_j}) = r_2(w_{> t_j})$ across nested checkpoints inside `#594`'s tube, showing growing multi-scale deficit over matched random odd controls (`0` false kills on champions `27..35655`).
- **Workbench:** `BabyCMultiSplitProbe` and `BigPictureAperiodicCoreProbe`; CLI `cbr.py lab baby-c-multisplit`, `cbr.py lab big-picture-core`.

---

## 3. The 5-Step Barrier-Breaking Creation Workflow

> [!TIP]
> **Rapid-Triage Discipline:** (1) Declare an `ansatz_family` per `Pattern #18` (`2` consecutive kills retire the family; `3` zero-Lean rounds trigger a strategy fork). (2) Run the two-question kill-in-5-minutes filter before coding (must provably fail on `3x - 1`; must not apply `|.|`/CS/Parseval before `+1`). (3) Target one minimal sub-wall (`000`-free past $\Gamma^* = 0$, signed cancellation on a composite ray $a \cdot 3^v$, or global Regime-B carry rigidity). (4) Prioritise genuinely outside machinery over recombining `DE-0001..DE-0274`.

1. **Inspect Baselines & Commit to One Baby Problem (Paper First):**
   ```bash
   python3 .agents/skills/collatz-barrier-breaking-math/scripts/check_baby_problem_gate.py --self-test
   python3 .agents/skills/collatz-barrier-breaking-math/scripts/check_baby_problem_gate.py --list-baby-problems
   python3 .agents/skills/collatz-barrier-breaking-math/scripts/check_baby_problem_gate.py --verify-workbench
   ```
2. **Hunt for Exact Zeroes & Signed Cancellations Against Null Controls:**
   ```bash
   python3 .agents/skills/collatz-barrier-breaking-math/scripts/check_baby_problem_gate.py --exact-zero-scan --horizon 12
   ```
   Check all post-`#615` anti-mirage rules (odd-`c` scaling, `50/50` equipartition, free-depth/`L = 15..18`/`neg > pos`, trivial offsets, `Fraction` LP duals, `>= 200`-leaf sampling and `B = 81..86` deep foils) documented in [wall1_post598_barrier_digest.md](./references/wall1_post598_barrier_digest.md).
3. **Inject Collective Carry & Aperiodic Local-Time Coupling** across scales $L \in [6 B, 21 B]$.
4. **Run the 5-Condition Pre-Flight Gate (`C1`--`C5`) & `WuScreeningHarness`:**
   ```bash
   python3 .agents/skills/collatz-barrier-breaking-math/scripts/check_baby_problem_gate.py --audit <scratch_dir>/idea_spec.json
   ```
   Requires: `C1` (`retains_phase_or_exact_algebra`), `C2` (`couples_x0_plus_c`), `C3` (`handles_regime_b_linear_runs`), `C4` (`beats_baby_baseline_multi_scale`), `C5` (`clears_post598_residual_traps`). Log any falsification synchronously as `DE-XXXX` in both mirrors.
5. **Promote Verified $+\varepsilon$ Breakthroughs to Modular Lean 4** only after clearing Step 4 and `rust_sieve treadmill-audit` (`ApprovedForLean`).

---

## 4. Scientific Calibration & Counterexample Override

1. **Composite bridges are encouraged** (for example combining `#595`'s `96.37%` $L^4$ Mellin clearance with signed-phase/MITM integrality on the remaining `3.63%`).
2. **Valid champions (`27`, `703`, `10,087`, `35,655`, `270,271`) are must-pass witnesses** (`champ_fp == 0`).
3. **Evidence-override protocol:** All `DE-XXXX` entries and `C1`--`C5` are falsifiable priors; a reproducible `"counterexample_override"` witness reopens the gate.
4. **Adelic pruned-tree guidance:** Couple at least two projections of $\mathbb{R}_{>0} \times \mathbb{Z}_2 \times \mathbb{Z}_3$ simultaneously (`Gate6MultiProjectionOperator` enforces `>= 2`). Full tool index and `#631..#652` chronology live in [wall1_post598_barrier_digest.md](./references/wall1_post598_barrier_digest.md).

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-12-25 -->
