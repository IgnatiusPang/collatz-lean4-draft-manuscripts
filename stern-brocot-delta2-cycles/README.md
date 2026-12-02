# Universal $\mathbb{Z}[a,b]$ Stern–Brocot Cocycles, Balanced Classifications, and the $\Delta(w) = 2$ Transition for Generalized Collatz Cycles

This directory contains the draft manuscript, machine-checked Lean 4 formalisation modules, and Python/SymPy verification and figure generation suite for the $\mathbb{Z}[a,b]$ Stern–Brocot cocycle and $\Delta(w) = 2$ Collatz cycle manuscript (`stern-brocot-delta2-cycles/`).

## Scope & Principal Machine-Checked Results

This formalisation establishes a collection of partial cycle-exclusion and renormalisation-barrier results (summarised in `DeltaTwoPhaseTransition.delta_two_phase_transition_dichotomy` and supporting barrier theorems; Myhill discrepancy $\Delta(w)$ is verified separately on concrete witness families rather than appearing in `delta_two_phase_transition_dichotomy` itself):

- **Balanced / mechanical words:** No non-trivial periodic positive Collatz trajectory follows a balanced mechanical parity word (`NoChristoffelCycles.no_nontrivial_balanced_cycle`).
- **Synchronous `{11010, 10110}^N` & universal single-swap closure:** Every non-empty selector fails `cycleDen w ∣ shortcutWordDrift w` (`five_three_subshift_all_selectors_no_integer_cycle`, ruling out periodic natural-number trajectories via `periodic_collatz_trajectory_rot_eq`), and any arbitrary single adjacent swap `(u ++ 10 ++ v, u ++ 01 ++ v)` with $3^Q < 2^P$ closes all non-constant selectors automatically (`adjacent_swap_synchronous_nonconst_no_integer_cycle`), with rational heights trapped inside $[\mathcal{C}(B_0)/(2^P-3^Q), \mathcal{C}(B_1)/(2^P-3^Q)]$ (`synchronous_subshift_drift_sandwich`).
- **Quasi-Sturmian stammers:** For every $r \ge 1$, no $(5r + 3)$-periodic natural-number trajectory follows `(11010)^r ++ 110` on steps $0 \le k < 5r + 3$ (`coprime_five_three_stammer_no_cycle`, and similarly `(c27)^r ++ c19`).
- **Continued-fraction cone `{c27, c19}^*` infinite exclusion rays:** Every selector along the infinite rays $(n_0 \ge 1, n_1 = 2)$, $(n_0 \ge 2, n_1 = 5)$, and $(n_0 \ge 6, n_1 = 17)$ fails `cycleDen w ∣ shortcutWordDrift w` and admits no periodic natural-number trajectory (`async_sorted_below_floor_infinite_ray_no_integer_cycle`, `cf_tower_infinite_rays_no_integer_cycle`).
- **Continued-fraction cone `{c485, c84}^*` & `{c485, c1054}^*` Baker–Rhin tower closure:** Universal concatenation recurrences (`listStammerDet_sternBrocot_recurrences`) prove exact $\{2,3\}$-smooth closed forms across all levels of the lower and upper Stern–Brocot Christoffel trees (`lowerSternBrocotPair_stammerDet`, `upperSternBrocotPair_stammerDet`); every non-empty word $w \in \{c_{485}, c_{84}\}^*$ with $3^A < 2^S$ satisfies $x_j \ge 2^{92}$ (`c485_c84_async_floor_gt_two_pow_71`), and every selector on $(n_0 \ge 3, n_1 = 1)$ starting at $(1539, 971)$ is excluded (`cf_tower_infinite_rays_no_integer_cycle`). Coupling the Stern–Brocot determinant law with the machine-checked Padé linear-form measure (`TwoLogMeasureSharp.linear_form_kappa14_tight_small`) proves $x_{\min} \le 5 \cdot 10^{55} S^{15}$ (`baker_rhin_cycle_min_poly_bound`) and unconditionally excludes all asynchronous words $w \in \{U, V\}^*$ ($3^A < 2^S$) satisfying $2^{189} S^{15} \le 2^{|V|-1}$ (`baker_rhin_stern_brocot_tower_no_cycle`), closing all $S \le 2^{57}$ at Level 4 $(c_{485}, c_{1054})$ (`c485_c1054_sub_two_pow_57_no_cycle`, $A/S \nearrow \log_3 2$, $x_0 > 2^{92}$).
- **Sub-`17/27` slope-cone separation & unconditional trajectory closure:** No word with $27|w|_1 < 17|w|$ has a cyclic rotation in `{c27, c19}^* \cup {c485, c84}^*` (`no_c27_c19_or_c485_c84_rotation_of_slope_lt_17_27`), with the infinite coprime $\Delta(w) = 2$ witness family $w_{\mathrm{Slope}}(k)$ and same-$(S, A)$ phase-split evaders proved in `CollatzSynthesis`. Dynamically, Crandall–Eliahou telescoping closes the entire sub-`17/27` regime (`no_nontrivial_cycle_of_slope_le_17_27`): any positive periodic orbit with $27|w|_1 \le 17|w|$ satisfies $x_{\min} \le 146$ and collapses to `{1, 2}` (ruled out completely when $|w| < 2|w|_1$).
- **Subshift-free Stern–Brocot junction floors & unrestricted periodic-subword caps (`SubshiftFreeSubwordVise`):** Trajectory-level junction floors (`subshift_free_lower_sternBrocot_junction_floor`, `c485_c84_subshift_free_junction_floor`), spread-`< 4` cycle exclusion at $S \le 2^{57}$ (`c485_c1054_subshift_free_spread_four_no_cycle`), and unrestricted cycle state, zero-run, and periodic-subword caps (`unrestricted_cycle_zero_run_cap`, `unrestricted_supercritical_stammer_no_cycle`, `unrestricted_subcritical_stammer_no_cycle`).
- **Universal $\mathbb{Z}[a,b]$ Stern–Brocot cocycles & balanced $(2, b, 1)$ classification (`AffineSternBrocotCocycle`, `AffineCycleSharpness`):** `{a, b}`-smooth Stern–Brocot determinants over $\mathbb{Z}[a, b]$, Higher-Order Halbeisen–Hungerbühler envelopes (`sternBrocot_halbeisen_hungerbuhler_envelope`), and complete balanced $(2, b, 1)$ cycle classification (`balanced_two_b_cycle_classification`) contrasted with real $3x+5$, $5x+1$, and $3x-1$ sharpness witnesses.

## Directory Layout

- [`lean4/`](lean4/) — Lean 4 (`v4.36.0`) modules extracted from `collatz-lean4-verified` (`CollatzAnalytic` positive theorems + `TwoLogMeasureSharp` Padé stack + `CollatzSynthesis` formal barrier witnesses), accompanied by [`lean4/MANIFEST.md`](lean4/MANIFEST.md), [`lean4/CROSSREF.md`](lean4/CROSSREF.md), and [`lean4/ManuscriptVerification.lean`](lean4/ManuscriptVerification.lean).
- [`manuscript/`](manuscript/) — Publication-grade LaTeX manuscript (`main.tex`, `references.bib`, `Makefile`, `main.pdf`, and `figures/`).
- [`simulations/`](simulations/) — Exact Python & SymPy symbolic verification (`delta2_sympy_verification.py`), loop-free phase-transition laboratory (`delta_two_phase_transition_lab.py`), 300 DPI figure generator (`generate_delta2_figures.py`), and bidirectional manuscript-to-Lean claim auditor (`verify_manuscript_claims.py`).
- [`../PRE_ADVERTISEMENT_CHECKLIST.md`](../PRE_ADVERTISEMENT_CHECKLIST.md) — Pre-release verification gates required before public announcement.

## Quick Reproduction

```bash
# 1. Run exact SymPy & integer verification + emit summary JSON
python3 simulations/delta2_sympy_verification.py
python3 simulations/delta_two_phase_transition_lab.py

# 2. Regenerate 300 DPI publication figures into manuscript/figures/
python3 simulations/generate_delta2_figures.py

# 3. Compile LaTeX manuscript and run bidirectional Lean/Python claim audit
make -C manuscript
python3 simulations/verify_manuscript_claims.py

# 4. Verify Lean 4 kernel compilation & #print axioms footprint across all 118 declarations
python3 simulations/verify_lean4_kernel.py           # fast audit of lean4/AXIOM_AUDIT_LOG.txt
python3 simulations/verify_lean4_kernel.py --rebuild # recompiles all 33 paper modules (36 .lean files)

# Clean build from scratch (builds defaultTargets = ["ManuscriptVerification"]):
cd lean4 && lake exe cache get && lake build
```

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-02 -->
