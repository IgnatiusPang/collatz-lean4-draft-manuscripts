# `collatz-lean4-draft-manuscripts`

Machine-checked Lean 4 (`v4.36.0`) formalisation extracts and exact Python/SymPy/HiGHS numerical verification suites distilled from `collatz-lean4-verified` (see [`references.md`](references.md)). These formalisations establish partial cycle-exclusion, renormalisation-barrier, logarithmic-to-natural density bridge, $p$-adic prime growth, transfer-matrix CRT exclusion, and dual-LP backward-tree reachability bounds (they do **not** claim a proof of the full Collatz conjecture), compiled with zero `sorry`, zero `admit`, and zero `native_decide` / `Lean.ofReduceBool`, depending only on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalisation & Verification Suites

| Folder | Scope | Lean 4 Modules | Verification Suite |
| :--- | :--- | :--- | :--- |
| [`stern-brocot-delta2-cycles/`](stern-brocot-delta2-cycles/) | Universal $\mathbb{Z}[a,b]$ Stern–Brocot cocycles, balanced classifications, $\Delta(w) = 2$ transition, effective Brox (`brox2000`) renormalised cascade (`C01`), positive-entropy asynchronous cycle-exception decay (`C05A`), `p`-adic prime growth (`R2.1`), `(2, q)`-adic transfer matrices & CRT exclusion (`R2.2`), Birman–Williams Lorenz braid & torus-knot rigidity, and Side B `FI-005` adjacent-shift barrier vs `I1-b` ternary lattice witness | `stern-brocot-delta2-cycles/lean4/` (`41` modules, `zero sorry`, `zero admit`, `zero ofReduceBool`, `183` `#print axioms` checks) | `stern-brocot-delta2-cycles/simulations/` (SymPy + Brox cascade + positive-entropy + `p`-adic + transfer-matrix + Lorenz braid verifiers + 300 DPI figures + kernel auditor) |
| [`post-tao-density-bridge/`](post-tao-density-bridge/) | Post-Tao (`B01`) logarithmic-to-natural density dyadic-shell comparison, Cesàro obstruction counterexample, Padé $\kappa = 14$ geometric cycle parameter explosion, `R2.3` Rényi $H_2 \le H_1$ `condEntropy3` flattening, Korec $\log_4 3 < 4/5$, and universal base-2/3 carry asymmetry | `post-tao-density-bridge/lean4/` (`14` modules, `zero sorry`, `zero admit`, `zero ofReduceBool`, `46` `#print axioms` checks) | `post-tao-density-bridge/simulations/` (exact dyadic-shell & `condEntropy3`/carry verifiers + kernel auditor) |
| [`krasikov-lagarias-reachability/`](krasikov-lagarias-reachability/) | Krasikov–Lagarias (`D02`) mod-$3^k$ backward-tree identities, radix-2 `BitTrie ℕ` Mellin dual-LP theorem, pure-kernel `rfl` lower bounds $\pi(X) \ge c X^{\alpha}$ certified through $k = 9$ ($\alpha = 0.81$), plus `R2.4` `ZMod (3^k)` DFT/Parseval, exact `α ∈ [1, 2]` spectral barrier, and symbolic $\forall k$ lifting | `krasikov-lagarias-reachability/lean4/` (`8` modules, `zero sorry`, `zero admit`, `zero ofReduceBool`, `58` `#print axioms` checks) | `krasikov-lagarias-reachability/simulations/` (AST loop-free HiGHS dual-LP solver + `ZMod` spectral verifier + kernel auditor) |
| [`invariant-discovery-lab/`](invariant-discovery-lab/) | Part B 5-Foil invariant discovery lab (`F1`–`F5`), `rust_sieve v0.3` 4-gate sieve + anti-treadmill `sniper` engine, universal `∀` 3-step carry rate (`≥ 5/3`), parametric `∀ (U, V)` mixed-radix congruence, `∀ d` boundary-tree impossibility barrier, Archimedean–carry–zero-bit bridge (`00`-islands & `(2k - 1)` sharp ceiling), orbit-injective Hamming-ball divergence (`m → ∞`), `F3` & `F6` completeness barriers, dual base-2/base-3 carry conservation, generalised `3n + d` real-cycle envelopes, scheme-theoretic `{0, 1}[X]` Frey–carry polynomial curve, metabelian `(2, 3)`-Mahler worldsheet rigidity, and persistent ledgers ([`FAILED_INVARIANT_REGISTRY.md`](invariant-discovery-lab/FAILED_INVARIANT_REGISTRY.md), [`SNIPER_VERIFICATION_REPORT.md`](invariant-discovery-lab/SNIPER_VERIFICATION_REPORT.md), [`AGENT_FAILED_INVARIANT_LEDGER.md`](invariant-discovery-lab/AGENT_FAILED_INVARIANT_LEDGER.md)) | `invariant-discovery-lab/lean4/` (`14` files / `13` library modules + `KernelVerification.lean`, `zero sorry`, `zero admit`, `zero ofReduceBool`, `108` `#print axioms` checks) | `invariant-discovery-lab/rust_sieve/` + `invariant-discovery-lab/simulations/` (`verify_invariant_lab.py`, `sympy_archimedean_carry_bridge.py`, `sympy_tracks_completeness_radix_affine.py`, `sympy_frey_mahler_functors.py`, `verify_lean4_kernel.py`) |

## Repository Conventions

Each Lean formalisation directory `<suite-slug>/` is organised into two self-contained subdirectories:
1. `lean4/` — Machine-checked Lean 4 source files (`leanprover/lean4:v4.36.0`), `MANIFEST.md`, `KernelVerification.lean`, and `AXIOM_AUDIT_LOG.txt` recording exact kernel axiom footprints.
2. `simulations/` — Exact integer, SymPy, spectral, and LP verification scripts, diagnostic figure generators (where applicable), and automated Lean 4 kernel axiom auditors (all strictly zero imperative loops via AST audit).

## Citation

If you use these Lean 4 formalisations or verification suites, please cite [`CITATION.cff`](CITATION.cff) (Concept DOI `10.5281/zenodo.24750297`, `v1.0.0` Version DOI `10.5281/zenodo.24750298`, key `collatz-lean4-draft-manuscripts` in [`references.md`](references.md); derived from `collatz-lean4-verified`, DOI `10.5281/zenodo.24649155`).

## Licence & Attribution

Licensed under the **Apache License, Version 2.0** ([LICENSE](LICENSE)) (`SPDX-License-Identifier: Apache-2.0`). Any redistribution must retain the attribution notices in [`NOTICE`](NOTICE) and [`CITATION.cff`](CITATION.cff).

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-04 -->
