---
name: collatz-wall1-lab
description: >-
  Mandatory bidirectional Python/SymPy <-> Lean 4 Wall 1 research loop, "Extend, Do Not Fork" rule,
  Anti-Tangent Pre-Planning & Lean-Promotion Gate (k >= B ceiling, Foil 1a sign separation, and
  (x_0, +1) shell coupling), living capability registry for
  stern-brocot-delta2-cycles/tools/collatz_cbr/wall1_lab/, and co-evolution Definition of Done
  enforcing 5-Foil screening and DE-XXXX dead-end logging.
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-12-26 -->
<!-- apaf_approved: true -->
<!-- apaf_version: "1.9.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# Wall 1 Reusable Python & SymPy Lab (`collatz-wall1-lab`)

Use the unified 7-layer `collatz_cbr` + `wall1_lab` workbench ([tools/](../../../stern-brocot-delta2-cycles/tools/)) as the mandatory entry point for Wall 1/Wall 3 discovery, screening, and Lean 4 oracle verification. Verbatim historical pre-screen rules (`DE-0280..DE-0344`), full Living Capability Registry, and campaign changelog: [wall1_capability_registry_and_prescreen_archive.md](./references/wall1_capability_registry_and_prescreen_archive.md).

> [!NOTE]
> **Live Verified Frontier (`2026-12-26`, Wave 1 post-R16/Q1-Aff-1/R17/PT#264):** `935 = 671 (SB) + 264 (PT)` kernel-verified Lean `v4.36.0` principal declarations across `1,005 = 842 (SB) + 163 (PT)` `.lean` files (`494,524 = 407,074 + 87,450` lines), `131` `cbr.py lab` subcommands, `97` `*Analyzer` in `wall1_lab/` (`100` in `collatz_cbr/`), `6`-model SymPy OOP preflight (`model_count: 6`, dual-interpreter green, `k00_k000_phase_frontier_ops.py` `HAS_NUMPY`-guarded), `DE-0001..DE-0453`, `AF-0001..AF-0007`, `13 / 23` Wall 3 `Q1` families `RETIRED` (`10` active at `1` kill), `W1C-B5A/B5B`/`N1-A/B`/`W1C-EXT-A/B`/`W1C-R12` and `W2-B6A` `RETIRED`, `W1C-R15C` (`DE-0447`) & `W1C-R16A` (`DE-0448`) at `1` kill, `PT #262` (`699`L), `PT #263` (`374`L/`622`L), & `PT #264` (`370`L) banked (`SB #672/#673/#674` queued behind `con-ron` `RUNNING`), `collatz_conjecture_closed = false`.

## 1. The Bidirectional Loop (`wall1_lab` <-> Lean 4)

Every Wall 1 campaign follows one closed, reproducible loop:

1. **Explore & Screen in `wall1_lab`:** Express the candidate mechanism via `HomogeneityProbe` (`symbolic.py`), `FoilGate` (`foil_gate.py`), or `BabyProblemProbe` (`post598_workbench_base.py`). Screen against the three canonical Baby Problems A to C (`cbr.py lab baby-a-shortrun`, `baby-b-offbackbone`, `baby-c-multisplit`) and `W1C-M1..M3` guardrails in [`collatz-barrier-breaking-math`](../collatz-barrier-breaking-math/SKILL.md).
2. **Fail Fast (`DE-XXXX` Export):** Whenever a probe returns `Verdict.KILLED` or `Verdict.INCONCLUSIVE` on a falsified ansatz, export the structured record and append sequentially to both `DEAD_ENDS_AND_TREADMILL_CATALOGUE.md` mirrors (`diff -u` exit `0`).
3. **Gate & Formalise (`rust_sieve` -> Lean 4):** Only if a candidate clears `HomogeneityProbe`, all `5` foils in `FoilGate`, `proof_lab paper-gate`, and `rust_sieve treadmill-audit` (`ApprovedForLean`), promote the universal theorem to modular Lean 4 (`< 1,000` lines/file).
4. **Feed Back Into the Tool:** Add a matching Lean oracle assertion in `tests/` so Python and Lean remain permanently synchronised.

### 1.1 Mandatory Anti-Tangent Pre-Planning & Lean-Promotion Gate

1. **Ceiling-and-Sign Gate:** Refuse to formalise a positive mechanism in Lean 4 if its asymptotic ceiling stalls below `k >= B` or fails to separate `3x + 1` from `3x - 1` (`Foil 1a`).
2. **Python-Only Falsification Sprints:** Zero-Lean discovery rounds are explicitly permitted and preferred over incremental patch theorems.
3. **Mandatory `(x_0, +1)` Coupling:** Reject positive core-attack plans that analyse `wordC(w) mod 2^k` detached from $x_0 \in [2^B, 2^{B+1})$ and fixed `+1`.
4. **Global-Integrality Horizon Gate (`L in [6B, 21B]`):** Do not promote standalone `L = B` or `L = 2B` averages; require exact global integrality across $L \in [6B, 21B]$.
5. **Post-`#615` Base-Rate Calibration & Cross-Projection Rule:** Three walls remain (`#612` Poisson variance floor, `#614`/`#615` `50/50` Parseval equipartition & `DE-0267` spikes, and `h_min = 2` Regime-B carry chains). Couple at least two projections of $\mathbb{R}_{>0} \times \mathbb{Z}_2 \times \mathbb{Z}_3$ simultaneously (`Gate6MultiProjectionOperator` enforces `>= 2`). Prior probability of closing Collatz remains low without an unexpected exact algebraic cancellation.

#### 1.1.1 Post-`#615` Rapid-Triage Protocol
1. Run rapid pen-and-paper + Python/SymPy hypothesis cycles before opening Lean campaigns.
2. **Two-Question Kill-in-5-Minutes Filter:** (a) Does it *provably fail* on `3x - 1`? (b) Does it avoid taking `|.|`, CS, or Parseval *before* using `+1`?
3. Zoom into one minimal unsolved sub-wall: `000`-free pruned `mod 9` spikes past $\Gamma^* = 0$ (Baby A/C), signed cancellation on short-range lifts $|a| \le 15$ (Baby B, not full `2`-adic cosets `W1C-M2`), or global Regime-B carry rigidity (Baby A).
4. Respect `W1C-M1..M3` and retired `W1C-B5A`/`W1C-B5B` (`DE-0418..DE-0421`) in `collatz-barrier-breaking-math` Section 3.1, plus `Pattern #18` (`10 / 10` Wall 3 `Q1` families and `W2-B6A` `RETIRED`).

### 1.2 Scientific Calibration

1. **False-Negative Guard:** Do not kill valid mechanisms merely for permitting genuine short-horizon `3x + 1` prefixes ($L \le 6B$).
2. **False-Positive Guard:** Reject `c == 1` anchoring (`Pattern #13`) and single small-$B$ (`B <= 12`) `< 1` coincidences whose multi-$B$ slope drifts toward `>= 1`.
3. **Counterexample Override:** All `DE-XXXX` entries and `Pattern #N` rules are falsifiable priors; a reproducible counterexample breaking a kill assumption reopens the gate.

## 2. "Extend, Do Not Fork" Rule & AST Engineering Invariants

- **No Throwaway Probe Modules:** Subclass `BabyProblemProbe` / `Post598WorkbenchProbe`, `Hypothesis`, or `Probe`, or register a `FoilCase`, directly inside `collatz_cbr/wall1_lab/`.
- **Shared Foundation Layer & Line Ceiling:** Import shared primitives from the `6` cohesive libraries (`grid2d.py`, `fourier_2adic.py`, `harmonic_barriers.py`, `three_adic_ops.py`, `spectral_operators.py`, `orbit_census.py`); target `< 600` lines for new modules (`< 1,000` hard cap); never cross-import `_`-prefixed private peer symbols.
- **AST Zero-Loops Standard:** Zero `ast.For`, `ast.AsyncFor`, `ast.While`, loop-emulating recursion, and nested/multi-clause comprehensions in `wall1_lab/`. Use `map`, `filter`, `functools.reduce`, `itertools.accumulate`, `starmap`, and `chain.from_iterable`.
- **Python `3.9.6` & Dual-Interpreter Discipline:** No `slots=True` dataclasses or `int.bit_count()`. Guard SymPy/NumPy with `HAS_SYMPY`/`HAS_NUMPY` (pure-stdlib `Fraction` fallback, zero `mpmath` requirement) so `/usr/bin/python3`, `.venv/bin/python`, and Anaconda Python all pass.
- **Surgical SymPy & `6`-Model Wall 3 OOP Preflight:** Keep large-$L$ walks in native `int`/`numpy`; use SymPy for exact transfer matrices, rational identities, and cyclotomic syzygies. For Wall 3 `Q1` models, reuse all **`6`** `PadicTransferModel` subclasses (`disjoint_padic_transfer_base.py` incl. `ord_p_2`/`exact_h0_seed_frac`, `disjoint_odometer_ifs_models.py`, `disjoint_strictness_defect_model.py` incl. `S2-A`/`S2-B`, `disjoint_symbolic_elevation_model.py`, `disjoint_all_alpha_cf_model.py`, and `disjoint_tropical_double_shift_model.py` `438`L covering `SB #672`/`#673`, `R14` `S_0` cores, `p=7` `active_only=False` fix, and `PT #262` `prime_radical(c)` & `(18, 12, 9)` witness):
  ```bash
  python3 stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-padic-symbolic-preflight --json
  ```
- **Presentation Boundary & Hard `*Analyzer` Lock:** Domain objects return typed records only; CLI formatting lives in `cli_lab_*.py` (`131` subcommands, `97 / 100` `*Analyzer` classes hard-locked at `100`). Do not add new `*Analyzer` classes when extending `wall1_lab/`.

## 3. Active Pointers (Full Registry Archived)

- **Wall 1 Capability Registry & `DE-0280..DE-0344` Pre-Screen Rules:** [wall1_capability_registry_and_prescreen_archive.md](./references/wall1_capability_registry_and_prescreen_archive.md).
- **Post-`#615` Baby Problems A to C, `W1C-M1..M3`, & Wall 2 `Seam2B` Guardrails:** [`collatz-barrier-breaking-math`](../collatz-barrier-breaking-math/SKILL.md).
- **Wall 3 `Q1` Gate, `13 / 23` Sunset Ledger, & `6`-Model OOP Index:** [`collatz-disjoint-set-lab`](../collatz-disjoint-set-lab/SKILL.md).
- **Anti-Treadmill `Pattern #18`, `rust_sieve`, & Dead-End Chronicle (`DE-0001..DE-0453`):** [`collatz-anti-treadmill`](../collatz-anti-treadmill/SKILL.md).

## 4. Co-Evolution Gate (Definition of Done)

Every change touching `collatz_cbr/wall1_lab/` or promoting a Wall 1/3 Lean theorem must satisfy:
1. Clear **Section 1.1** (Wall 1/2) or **`collatz-disjoint-set-lab` Section 2** (Wall 3 `Q1`) before Lean promotion.
2. Update the archived capability registry when adding public probes, helpers, CLI subcommands, or Lean oracles.
3. Pass `unittest` across `/usr/bin/python3`, `.venv/bin/python`, and Anaconda Python (including AST zero-loop, zero-comprehension, zero-private-import, and APAF footer checks).
4. Append sequential `DE-XXXX` entries identically to both `DEAD_ENDS_AND_TREADMILL_CATALOGUE.md` mirrors for every `KILLED` core probe.
5. Keep `tools/README.md` accurate if public CLI commands or extras change.

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-12-26 -->
