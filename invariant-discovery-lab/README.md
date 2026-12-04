# `invariant-discovery-lab/`

Registry-gated 5-Foil invariant discovery laboratory implementing **Part B** (`I1`–`I3`) with automated AST-canonicalised refutation logging (`FAILED_INVARIANT_REGISTRY.md`) and zero-imperative-loop verification scripts.

## Modules & Registry

- [`FAILED_INVARIANT_REGISTRY.md`](FAILED_INVARIANT_REGISTRY.md) & [`simulations/failed_invariants_registry.json`](simulations/failed_invariants_registry.json): Persistent ledger tracking refuted ansatz classes (`FI-001`..`FI-008`), canonical structural signatures, killing foils (`F1`–`F5`), minimal counterexamples, and Lean 4 barrier targets.
- [`simulations/registry_gate.py`](simulations/registry_gate.py): Pre-flight gate (`check_preflight`), structural AST canonicaliser (`canonical_signature`), idempotent refutation logger (`record_refutation`), and 5-Foil oracle.
- [`simulations/scan_shift_lattice.py`](simulations/scan_shift_lattice.py): **Family I1**, blocks `FI-005`, tests pairwise differences, verifies orbit-collapse (`I1-a`), and solves exact ternary lattice short vectors $\sum_{j=0}^{N-1} c_j Q_j \in (0, \mathcal{D})$ ($c_j \in \{-1, 0, 1\}$, `I1-b`).
- [`simulations/scan_carry_asymmetry.py`](simulations/scan_carry_asymmetry.py): **Family I2**, filters naive `popcount` monotonicity and verifies binary carry-deficit (`I2-a`) and `3n + 1` vs `3n - 1` valuation complementarity (`I2-b`).
- [`simulations/scan_prime_order_conflict.py`](simulations/scan_prime_order_conflict.py): **Family I3**, SymPy factorisation of $\mathcal{D} = 2^S - 3^A$, `(2, q)`-adic transfer matrix cocycle verification, and CRT multi-prime ghost blocking (`I3-a`).
- [`simulations/verify_invariant_lab.py`](simulations/verify_invariant_lab.py), [`simulations/verify_lean4_kernel.py`](simulations/verify_lean4_kernel.py), [`simulations/sympy_archimedean_carry_bridge.py`](simulations/sympy_archimedean_carry_bridge.py), [`simulations/sympy_tracks_completeness_radix_affine.py`](simulations/sympy_tracks_completeness_radix_affine.py), [`simulations/sympy_frey_mahler_functors.py`](simulations/sympy_frey_mahler_functors.py), [`simulations/sympy_multiroot_spectral_rigidity.py`](simulations/sympy_multiroot_spectral_rigidity.py), [`simulations/sympy_newman_quotient_rigidity.py`](simulations/sympy_newman_quotient_rigidity.py), & [`simulations/sympy_szego_frobenius_biradix.py`](simulations/sympy_szego_frobenius_biradix.py): Consolidated Python runner, SymPy bridge, Track 1–3, Pillar 1/3, multi-root spectral, Newman quotient, and Szegő-Mahler / bi-radix Frobenius / Hankel provers, AST loop-free auditor, and Lean 4 kernel axiom verifier (`159` declarations across `22` `.lean` files).
- [`rust_sieve/`](rust_sieve/Cargo.toml) (`v0.4.0`) & [`lean4/InvariantFilterSoundness/`](lean4/InvariantFilterSoundness/Soundness.lean): Rayon-parallelised, strictly loop-free `ExactRat` 4-gate sieve (`R`, `E`, `F`, `L`), exact 5-Foil semantic failure profiler (`profile.rs`), anti-treadmill `sniper` falsification engine (`sniper.rs`), Tier-3 adversarial LP/SDP phantom gate (`phantom_gate.rs`, `sos_dual.rs`: `F8`/`F9`, Boolean defect, bi-radix Hankel, AsymptoticDegreeLeak, exact rational Farkas & `L D L^T` dual certificates, `export-lean-cert`), and Lean-certified soundness + universal `∀` carry-rate / `∀ d` boundary-barrier / Archimedean carry-island, injective Hamming-ball pinch, Track 1 `F6` balanced-interior completeness, Track 2 dual-radix carry conservation, Track 3 generalised `3n + d`, Pillar 1 Frey-carry polynomial curve, Pillar 3 metabelian `(2, 3)`-Mahler worldsheet rigidity, multi-root spectral / Parseval / Böhm-Sontacchi / `F7` barrier, `{0, 1}[X]` Newman quotient & unit-circle pole elimination, Szegő-Mahler sparsity (`W6`), bi-radix Frobenius & Hankel determinant rigidity, `F8` phantom-gate / Farkas-Positivstellensatz soundness, Kronecker Hankel-rank / `(σ_2, σ_3)` difference-Galois rigidity (`SchafkeSingerDifferenceGalois` vs Foil `F2` rank `5`), Campaign 4 Pillar 3 cutting-plane CG rank-1 integrality / `ZMod D` bi-radix periodicity / 3-gate sniper soundness (`CuttingPlaneMahlerIntegralityGate`), and Campaign 5 Track 5A closed-loop multi-root `(2, 3)`-Mahler / Sherali-Adams RLT integrality / non-negative carry rigidity (`ClosedLoopMahlerCarryRigidity`) proofs ([`MANIFEST.md`](lean4/MANIFEST.md)).
- [`MASS_FAILED_INVARIANT_REGISTRY.md`](MASS_FAILED_INVARIANT_REGISTRY.md), [`WAVE2_LEADERBOARD.md`](WAVE2_LEADERBOARD.md), [`SNIPER_VERIFICATION_REPORT.md`](SNIPER_VERIFICATION_REPORT.md), & [`AGENT_FAILED_INVARIANT_LEDGER.md`](AGENT_FAILED_INVARIANT_LEDGER.md): Generated mass-sieve taxonomy, independent Wave-2 basis leaderboard, surgical sniper falsification report (`C_min(3k) >= 5k`, `∀ (U, V)` congruence, `∀ d` depth-`d` CRT barrier `M > 288^d · D`), and persistent append-only `AF-*` ledger populated by `collatz_invariant_sieve phantom-gate --record`, `check <batch.json> --record`, and `sniper`.

## CLI Commands (`rust_sieve` & Lean 4 Verification)

```bash
# Full Rayon mass sweep (`26,880` candidates -> taxonomy, semantic index & independent Wave-2 basis)
cargo run --release --manifest-path invariant-discovery-lab/rust_sieve/Cargo.toml

# Anti-treadmill sniper falsification (Targets A/B/C -> SNIPER_VERIFICATION_REPORT.md & AF-*)
cargo run --release --manifest-path invariant-discovery-lab/rust_sieve/Cargo.toml -- sniper

# Run 4-gate Tier-3 adversarial phantom-model falsification (F8/F9/Boolean/Hankel/DegreeLeak)
cargo run --release --manifest-path invariant-discovery-lab/rust_sieve/Cargo.toml -- phantom-gate --record

# Query consolidated failure taxonomy (`FI-*`, `MR-*`, `AF-*`) without loading 18 MB JSON
cargo run --release --manifest-path invariant-discovery-lab/rust_sieve/Cargo.toml -- query-profile --foil F3

# Screen ad-hoc candidate JSON batch and append new certified refutations (`AF-*`)
cargo run --release --manifest-path invariant-discovery-lab/rust_sieve/Cargo.toml -- check <batch.json> --record

# Rebuild & audit all 22 Lean 4 files (159 declarations, zero sorryAx, zero ofReduceBool)
python3 invariant-discovery-lab/simulations/verify_lean4_kernel.py --rebuild
```

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-04 -->
