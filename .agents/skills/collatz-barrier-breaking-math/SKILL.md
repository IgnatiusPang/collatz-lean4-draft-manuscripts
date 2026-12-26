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
<!-- last_verified_date: 2026-12-27 -->
<!-- apaf_approved: true -->
<!-- apaf_version: "1.8.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# Barrier-Breaking Mathematical Invention Workflow (`collatz-barrier-breaking-math`)

Use this skill alongside [`collatz-anti-treadmill`](../collatz-anti-treadmill/SKILL.md) and [`collatz-wall1-lab`](../collatz-wall1-lab/SKILL.md) for **Wall 1/2** attacks on the open aperiodic Collatz core post-`#615` (`979 = 681 SB + 298 PT`, `PT`: `204` files/`0` near-limit, Tao Remark 1.16 closed, `DE-0001..DE-0502`, `13 / 68` `Q1` `RETIRED`, `55` active, `collatz_conjecture_closed = false`). Digest: [wall1_post598_barrier_digest.md](./references/wall1_post598_barrier_digest.md).

> [!IMPORTANT]
> **Wall 3 Routing Note:** `check_baby_problem_gate.py` (`3x - 1`, `c = +1`) applies **only** to Wall 1/2. **`13 / 68`** Wall 3 `Q1` families (`DE-0386..DE-0440`), `W1C-B5A`/`B5B` (`DE-0418..DE-0421`), and `W2-B6A` (`DE-0422..DE-0423`) are **`RETIRED`** under `Pattern #18` ([`collatz-disjoint-set-lab`](../collatz-disjoint-set-lab/SKILL.md)); `53` Wall 3 families sit at `1` kill (`DE-0436..DE-0502`) and `W3-R20B`/`W3-R35C` at `0` kills. New proposals need external non-covariant Archimedean or global-integrality machinery outside `DE-0001..DE-0502`.

> [!NOTE]
> **Three Final Cliff-Face Walls (Post-`#615`):**
> 1. **Exact emptiness vs. averaging (`#612`):** $\mu(1 - \mu) \le \mathrm{winVar}$ blocks $L^2$ from distinguishing `0` from `1` across $K(L) = \lfloor c_1 \log L / \log\log L \rfloor \to L - O(\log L)$.
> 2. **Signed imaginary-part cancellation (`#614`/`#615`, `DE-0219`, `DE-0267`):** `1^L` anchors $z_L^{(-1)}(1^L) = 1 \in [1, W)$ under exact `50/50` Re/Im Parseval equipartition; unsigned CS caps at `96.693%` (`#595` clears `96.374%`).
> 3. **Regime-B linear short carry-coupled chains (`h_min = 2`, `~0.24 L` steps, `DE-0247..DE-0289`):** Real aperiodic `3x + 1` champions overlap aperiodic `3x - 1@11025` and `3x - 23@4351` across all local and single-cut statistics tested so far.

## 1. The Exact Post-`#615` Aperiodic Open Target

By `#594` and `#596` (`wu_horizon_aperiodic_strict_ballot_collatz_reduction`), paired with `#550` and finite checking below $X_0$, Collatz reduces unconditionally (`0` extra Diophantine hypotheses) to:

$$\exists L_0 \in \mathbb{N},\ \forall L \ge L_0,\ \forall w \in \mathcal{C}_L^{\mathrm{aper}},\quad 3 z_L^{+1}(w) > C_9 (L + 1)^{10},$$

where $x_0, \dots, x_L$ are pairwise distinct and $2^L \mid 3^{m_L(w)} z_L^{+1}(w) + C_L(w)$.

**Do not re-solve settled baselines (full details in [wall1_post598_barrier_digest.md](./references/wall1_post598_barrier_digest.md)):** periodic cycles and $0^+$ vs. $0^-$ poles (`#594`, `#596`), polynomial tube and past-future MITM lock (`#594`, `#597`), `96.37%` single-slice $L^4$ Mellin clearance (`#595`), elementary $2$-adic peeling and super-logarithmic zero runs (`#598`, `#622`), `00`-free supercritical decay (`#615`), sharp `k_00` and 2D `(k_00, k_000)` frontiers (`#620`, `#621`), and `#601..#614` equidistribution.

## 2. The Three Post-`#598` Canonical $+\varepsilon$ Baby Problems

### Baby Problem A: Regime-B Short-Run Ordered $\{2, 3\}$-Unit Exclusion Past `h_min = 2`
- **$+\varepsilon$ Target:** Exclude $k(L) \le L^\eta$ ($\eta \in (0, 1)$) or tiny linear $k(L) \le \varepsilon L$ ($\varepsilon > 0$, towards `0.2407 L`) on $\mathcal{C}_L^{\mathrm{aper}}$ with $3 x_0 \le C_9 (L + 1)^{10}$ **without requiring `h_min` to grow**.
- **Structural handle:** Multi-block collective carry propagation, `#596` reciprocal even-state budget, and `#597` Pillar 4 level-crossing conservation $2(A \setminus \{x_0\}) = (3 A_{\mathrm{odd}}' + 1) \sqcup A_{\mathrm{even}}'$.
- **Workbench:** `BabyAShortRunProbe` (`post598_baby_frontier.py`); CLI `cbr.py lab baby-a-shortrun`.

### Baby Problem B: Signed Imaginary-Part Cancellation Past `#614` & `DE-0219`
- **$+\varepsilon$ Target:** A signed imaginary-part cancellation mechanism (or genuinely `1^L`-excised aperiodic operator) clearing strictly past `0.96693` at $\delta = 0.06$ and pushing towards $\delta \to 1$ on `3x + 1` while respecting `3x - 1`.
- **Structural handle:** Coherent phase oscillation across small-integer lifts $|a| \ll 2^B$ (not full `2`-adic cosets `a * 3^v`, see `W1C-M2` below), exact physical twin-difference identity, and `O(B * m)` rank-position DP.
- **Workbench:** `BabyBOffBackboneProbe` (`post598_baby_frontier.py`, `post598_pascal_supermartingale.py`); CLI `cbr.py lab baby-b-offbackbone`.

### Baby Problem C: Multi-Split Past-$3$-Adic / Future-$2$-Adic MITM & Growing-Degree Rigidity
- **$+\varepsilon$ Target:** Multi-split ($m \ge 3$ interior cuts) or growing-degree ($s(L) \to \infty$) bi-radix compatibility / resultant / elimination operator coupling $r_3(w_{\le t_j}) = r_2(w_{> t_j})$ across nested checkpoints inside `#594`'s tube, showing growing multi-scale deficit over matched random odd controls (`0` false kills on champions `27..35655`).
- **Workbench:** `BabyCMultiSplitProbe` and `BigPictureAperiodicCoreProbe`; CLI `cbr.py lab baby-c-multisplit`, `cbr.py lab big-picture-core`.

## 3. Pre-Screened `W1C-M1..M3` & Wall 2 `Seam2B` Guardrails (Do Not Retry)

### 3.1 Pre-Screened Wall 1C Guardrails (`W1C-M1..M3`, `BLOCKED_PAPER_GATE` on Paper)
1. **`W1C-M1` (Uncoupled Pillar-4 Flux vs. `#617` Soliton Notch, `2/6`):** Pairwise distinctness cuts off only the literal height-`2` point of `#617`. High-bit-padded mixtures $M_t 2^k + (2/3, 2/3, 0, \dots)$ (and the `-1`-soliton vertex $x_t = 2^B - 1$, `DE-0320`) bypass uncoupled Pillar-4 flux across $[6B, 21B]$, while Pillar-4 flux holds identically on `3x - 1@11025` and `3x + 5@123`. Confirmed by `rust_sieve` `L-Gate:F1|F2|F3` (`31 = 11111_2` self-loop blocks 5-bit local Lyapunov potentials universally).
2. **`W1C-M2` (Composite-Ray `a * 3^v` Signed Pairing, `2/6`):** For every $B \ge 3$, $(\mathbb{Z}/2^B\mathbb{Z})^* = \{\pm 1\} \times \langle 3 \rangle$, so every odd $a$ defines the **identical** two-orbit pairing; `DE-0251` composite spikes are small-integer lifts $|a| \ll 2^B$, not distinct $2$-adic cosets. Summing signed $\operatorname{Re}\widehat{W}\operatorname{Re}\widehat{\mu}_B - \operatorname{Im}\widehat{W}\operatorname{Im}\widehat{\mu}_B$ over all $v$ collapses by Parseval into a `Pattern #8` tautology for the target window mass.
3. **`W1C-M3` (Unconstrained `m >= 3` Multi-Split Coupling, `3/6`):** Each additional interior cut $t_j$ adds one congruence *and* one new bounded unknown $x_{t_j} = O(B L)$, leaving linear arity $O(m) \sim 0.48 L$ (`DE-0247`) and holding identically on raw `3x - 1` (`1 = 1 = 1` at every cut) and `3x - 1@11025` (`G1_foil_asymmetry` kill). Use `BabyCMultiSplitProbe` strictly for syzygy discovery, never as a standalone closure proof.
4. **`W1C-B5A` (`DE-0418..DE-0419`, `RETIRED`, `BLOCKED_PAPER_GATE` `2/6`):** Bivariate `mod 2^k / 3^j` cyclotomic/resultant reductions exhibit exact odd-`c` covariance and Galois conjugation `B^(-1)(X, Y) === B^(+1)(X^{-1}, Y^{-1})`, while `mod 3^j` lifted `000`-free automata conjugate by permutation `P_c M^(+1) P_c^{-1} = M^(c)` (`c = 9` real Tribonacci degeneracy).
5. **`W1C-B5B` (`DE-0420..DE-0421`, `RETIRED`, `BLOCKED_PAPER_GATE` `2/6`):** Degree-2 `QQ` Booleanity defects are bypassed by `(1/3) delta_0 + (2/3) delta_3` and `2^B - 1`, and unconstrained `k`-block `DomainMatrix(QQ)` linear elimination has rank `k` on `k + 1` unknowns (infinite odd-`c` progressions; `#622` `gamma_steady = 1.584962491362`).
6. **`W1C-R15C` (`DE-0447`, `1` kill, `BLOCKED_PAPER_GATE` `3/6`, `BLOCKED_PREFLIGHT_REDESIGN_ON_PAPER`):** Across `L = 6..26` (`|C_26| = 1,037,374`), exact integer-tube survival and pairwise-distinctness collision spectra give `coll = 0` on both `c = +1` and `c = +17`, exact odd-`c` scaling covariance (`0` violations), identical `h_min = 2` fractions (`0.534547`, slope `+0.00945`), and overlapping aperiodic foils (`3x-1@11025`, `3x-23@4351`, `Foil3_9x703/27x703`).
7. **`W1C-R16A` (`DE-0448`, `1` kill, `BLOCKED_PAPER_GATE` `4/6`, `BLOCKED_PREFLIGHT_REDESIGN_ON_PAPER`):** Modular-group Dedekind sums `s(z_L^(c), 2^L)` keep exact mod-`2^L` reflection (`err = 0.0`, `z_mean in [-0.56, -0.16]`), `v_2(12 * 2^L * s) = 1` identically, cross-radix `s(z, 3^m)` positive bias is a `(0, 2^L/3^m)` window-truncation artefact (`null_mod16` `+25.19` matches `+1` `+26.85`), and orbit means overlap all foils.
8. **`W1C-R24B` (`DE-0465`, `1` kill, `2/6`):** Bi-radix Minkowski height keeps `(a, t) -> (-a, t)` reflection isometry, odd-`c` scaling, `v_3` bracketing, `#617` bypass, and `0` sieve survivors.
9. **`W1C-R28B` (`DE-0475`, `1` kill, `4/6`):** Real carry-parity twists $(-1)^{K_L^{(c)}}$ keep `#615` `50/50` equipartition identically; Newman law $\alpha_c (3/4)^{k-1}$ ($\alpha_{13}=\alpha_{+1}=-1$) decays as $O(2^{-0.2075 b})$ and fails Foil 4.
10. **`W1C-R29A` (`DE-0481`, `1` kill, `3/6`):** Complex $f$ on $3+4\mathbb{Z}$ ($L\ge 3$) keeps `#615` `50/50` equipartition; Rudin-Shapiro `12`-state automaton gives $\mu_{\mathrm{RS}}(b;+1)=O(2^{-0.2697b})$ oscillating, $\mu_{\mathrm{RS}}(b;-1)=2^{2-b}$, full foil overlap.
11. **`W1C-R30A` (`DE-0484`, `1` kill, `3/6`):** $x_L^{(c)}$ and $\Delta_L^{(c)}$ escape $3+4\mathbb{Z}$ support yet $\eta_{\mathrm{RI}}$ oscillates around `0` (`c=25`: `+0.1056`), `dl_win ~ 0.25` is wraparound ($I_{\mathrm{pair}}\le 0$), $2\Delta_L^{(c)}-3^{m_L}$ stays antisymmetric, full foil overlap.
12. **`W1C-R32C` (`DE-0490`, `1` kill, `3/6`):** Unnormalised $|x_i-x_j|\ge 1$ creates slack `c-1`; $g_{\min}R_{\mathrm{even}}$ is odd-$c$ invariant, `pillar4_defect=0`; antipodal pairing kills odd-$a$ sums at `L=6,14`; `both_exc` keeps `c<->-c` conjugation; `1/z` puts `63%..75%` mass near `0^+`.

### 3.2 Wall 2 `Seam2B` Guardrails (Positive Cycles Only, Conditional on `EffectiveABC` & $\mu(\log 2/\log 3) = 2$)
Do **not** retry these retired Wall 2 routes (`proof_lab paper-gate` `BLOCKED`):
- **`DE-0335`:** Disjoint deviation-cone packing along `3R - 1` shadows (dominated by `#539` and evaded by sparse fast divergence).
- **`DE-0346`:** Generic 3-block periodic `(P_1^{L_1}, P_2^{L_2}, P_3^{L_3})` Baker/Schlickewei locks (fail `+1`-specific separation vs. `3x - 1` and `5x + 1`).
- **`DE-0348`:** Tightening `#539` + `#541` + `#635` + `3R - 1` valley-tail summability past `u(N)^{-0.050044}` (holds verbatim for every odd `c > 0`).
- **`DE-0351`:** Pure rationality (`alpha_c in Q`) exclusions on the `3R - c` remainder cascade (scale-invariant under `(u_N, alpha_c, R_N, c) -> (c u_N, c alpha_c, c R_N, c)`).
- **`DE-0363`:** Combining `#244` (`sum x_t^{-19/20} <= C_19`), `#543` endpoint slope lock, and `#647` backward-tree growth alone as a direct `Seam2B`/`Tier3C` closure.
- **`DE-0369`:** Using `#247` harmonic potential, `v_2(u_N + c)` run lock, or `> 41.5%` ascent-density floor alone to kill `#617`'s `2/3`-stationary soliton across `[6B, 21B]`.
- **`DE-0373`:** Using `#248` harmonic moments, participation ratios, excursion locks, or mod-`4`/`8` congruence densities alone to kill `#617`'s `2/3`-stationary soliton notch.
- **`DE-0422` (`W2-A1`, `W2-B6A` kill `1/2`):** Parametric `(\delta, \theta, M)` `Seam2B` trade-off yields `L_max / W_box = 2\theta / (1 - \delta - \theta)` blowing up `Seam2A`, while global `EffectiveABC` radical surplus `81/2020 = 0.040099` drops to `34.84%` of strip surplus `93/808 = 0.115099`.
- **`DE-0423` (`W2-A2`, `W2-B6A` kill `2/2`, `RETIRED`):** `#640` `ascRunCount` / $r$-circuit Böhm-Sontacchi coupling fails on bulk `0.146917 S`, growing $S$-unit arity `2r -> infty`, endpoint ratio log-width `log 3`, and exact odd-`c` scaling covariance across all `11` foil cycles (`abv35 = 0/S`).

## 4. The 5-Step Barrier-Breaking Creation Workflow

> [!TIP]
> **Rapid-Triage Discipline:** (1) Declare an `ansatz_family` per `Pattern #18` (`2` consecutive kills retire the family; `3` zero-Lean rounds trigger a strategy fork). (2) Run the two-question kill-in-5-minutes filter before coding (must provably fail on `3x - 1`; must not apply `|.|`/CS/Parseval before `+1`). (3) Target one minimal sub-wall (`000`-free pruned `mod 9` spikes past $\Gamma^* = 0$, short-range small-integer lifts $|a| \le 15$, or global Regime-B carry rigidity). (4) Prioritise genuinely outside machinery over recombining `DE-0001..DE-0274`.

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
   Enforce all post-`#615` anti-mirage rules (odd-`c` scaling, `50/50` equipartition, free-depth/`L = 15..18`/`neg > pos`, trivial offsets, `Fraction` LP duals, `>= 200`-leaf sampling and `B = 81..86` deep foils) in [wall1_post598_barrier_digest.md](./references/wall1_post598_barrier_digest.md).
3. **Inject Collective Carry & Aperiodic Local-Time Coupling** across scales $L \in [6 B, 21 B]$.
4. **Run the 5-Condition Pre-Flight Gate (`C1`--`C5`) & `WuScreeningHarness`:**
   ```bash
   python3 .agents/skills/collatz-barrier-breaking-math/scripts/check_baby_problem_gate.py --audit <scratch_dir>/idea_spec.json
   ```
   Requires: `C1` (`retains_phase_or_exact_algebra`), `C2` (`couples_x0_plus_c`), `C3` (`handles_regime_b_linear_runs`), `C4` (`beats_baby_baseline_multi_scale`), `C5` (`clears_post598_residual_traps`). Log any falsification synchronously as `DE-XXXX` in both mirrors.
5. **Promote Verified $+\varepsilon$ Breakthroughs to Modular Lean 4** only after clearing Step 4 and `rust_sieve treadmill-audit` (`ApprovedForLean`).

## 5. Scientific Calibration & Counterexample Override

1. **Composite bridges are encouraged** (for example combining `#595`'s `96.37%` $L^4$ Mellin clearance with signed-phase/MITM integrality on the remaining `3.63%`).
2. **Valid champions (`27`, `703`, `10,087`, `35,655`, `270,271`) are must-pass witnesses** (`champ_fp == 0`).
3. **Evidence-override protocol:** All `DE-XXXX` entries and `C1`--`C5` are falsifiable priors; a reproducible `"counterexample_override"` witness reopens the gate.
4. **Adelic pruned-tree guidance:** Couple at least two projections of $\mathbb{R}_{>0} \times \mathbb{Z}_2 \times \mathbb{Z}_3$ simultaneously (`Gate6MultiProjectionOperator` enforces `>= 2`).

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-12-27 -->
