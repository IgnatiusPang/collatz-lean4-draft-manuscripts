---
name: collatz-tier3-phantom-sdp-gate
description: >-
  4-Gate Adversarial LP/SDP Phantom-Model Falsification and Exact Rational Dual Extraction
  protocol for Collatz cycle and Syracuse polynomial bounds. Detects F8/F9 convex phantom
  models and AsymptoticDegreeLeak via loop-free ExactRat Farkas/LDL^T checks before Lean 4 formalisation.
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-12-04 -->
<!-- apaf_approved: true -->
<!-- apaf_version: "1.0.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# Collatz Tier-3 Adversarial LP/SDP Phantom Gate (`collatz-tier3-phantom-sdp-gate`)

This skill enforces the **4-Gate Adversarial LP/SDP Protocol** alongside [`collatz-anti-treadmill`](../collatz-anti-treadmill/SKILL.md) before any Tier-2/Tier-3 Collatz or Syracuse polynomial invariant is promoted to Lean 4. Every candidate axiom set $\mathcal{A}$ must survive exact `BigRational` (`ExactRat`) phantom-model adversary screening without triggering **Barrier `F8`** (fractional `[0, 1]` Newman phantoms), **Barrier `F9`** (fractional base-$3$ trit relaxation), or **`AsymptoticDegreeLeak`**.

## 1. Input Specification Schema (`PhantomGateSpec` JSON)

Prepare a candidate specification JSON matching `../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/src/phantom_gate.rs`:

- `name` (`string`): Short identifier for the candidate word or axiom test.
- `word` (`[usize]`): Odd-step halving exponents $[k_0, \dots, k_{m-1}]$ with $k_t \ge 1$.
- `degree_schedule` (`[usize]`): Increasing degree bounds $D$ (e.g. `[6, 15, 30]` or `[8, 16, 32, 64]`).
- `radix_2_constraints` (`bool`): Enforce coupled base-$2$ step equations $(X + 1)F_t(X) + 1 - X^{k_t}F_{t+1}(X) = (2 - X)(\mathrm{geomPoly}(k_t) + X^{k_t}R_t(X))$ with $F_t(0) = 1$.
- `archimedean_bitcap` (`bool`): Pin per-step Archimedean bit-length caps $\deg F_t = L_t - 1 = \lfloor \log_2 x_t \rfloor$ and $F_t[L_t - 1] = 1$ (valid on genuine orbits such as `x_0 = 27` and cycle `[2]`).
- `open_orbit_x0` (`Option<u64>`): Optional positive odd start integer for finite open-orbit positive-control validation.
- `boolean_quadratic_ties` (`bool`): Evaluate exact Boolean defect $\sum_i (c_i^2 - c_i)$ against `{0, 1}` stiffness.
- `radix_3_binary_trit_gluing` (`bool`): Enable dual base-$3$ $(3 - Y) C_t^{(3)}(Y)$ constraints with binary-encoded trits $d_j = b_{j,0} + b_{j,1}$, $b_{j,0} \ge b_{j,1}$, and gluing $F_t(2) = g_t(3)$ (blocks `F9`).
- `hankel_psd` (`bool`): Include Hankel determinant / Gram PSD dual metadata (`sdp_dual_proposal`).
- `truncate_at_degree` (`bool`, optional, default `false`): Restrict polynomial check to degree $\le D$ rather than full polynomial identity.
- `sdp_dual_proposal` (`Option<SosDualCertificate>`): Optional Clarabel/Python rationalised SOS/`LDL^T` dual proposal for exact verification.

## 2. Mandatory 4-Gate Execution Procedure

1. **Gate 1 - Phantom-Model Adversary (`phantom-gate --record`):**
   ```bash
   cargo run --release --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- \
     phantom-gate <spec.json> --record
   ```
   - Solves exact `ExactRat` RREF + Bland Phase-I Simplex over `[0, 1]`.
   - **`PhantomFeasible`:** Halt immediately! The candidate axiom set admits a fractional `[0, 1]` phantom (`F8` or `F9`) with negative Boolean defect. Passing `--record` logs `AF-*` idempotently into `../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/output/agent_failed_ledger.json` and regenerates [`AGENT_FAILED_INVARIANT_LEDGER.md`](../../../../collatz-lean4-draft-hidden/invariant-discovery-lab/AGENT_FAILED_INVARIANT_LEDGER.md). Do NOT attempt a Side A Lean 4 closure; lift the witness into a Side B barrier instead.

2. **Gate 2 - Dual Positivstellensatz / SOS Proposer-Verifier (`verify-sos-dual`):**
   ```bash
   cargo run --release --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- \
     verify-sos-dual <cert.json>
   ```
   - Never trust floating-point `UNSAT`. Any Clarabel/interior-point dual or SOS Gram matrix must pass exact `ExactRat` Farkas verification (`u_upper >= 0`, `u_lower >= 0`, `A_eq^T y + u_upper - u_lower = 0`, `b_eq^T y + sum(u_upper) < 0`) and exact symmetric `LDL^T` PSD verification (`D_ii >= 0`, zero-pivot residual elimination). Perturbations (even $10^{-12}$) are rejected with `SieveError::InvalidParameter`.

3. **Gate 3 - Asymptotic Evader Scaling Audit (`scaling-audit`):**
   ```bash
   cargo run --release --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- \
     scaling-audit <spec.json>
   ```
   - Sweeps every degree in `degree_schedule` (`D in {6, 15, 30}` or convergent evaders).
   - **`AsymptoticDegreeLeak`:** Halt! An earlier degree returned `DualUnsatCertified` while a larger degree flipped to `PhantomFeasible` (or dual gap collapsed to zero, mirroring Grigoriev-Schoenebeck fixed-degree SOS leaks). Do not formalise Side A without stronger discrete/bi-radix constraints.

4. **Gate 4 - Lean 4 Certificate Export & Graduated Boss Ladder (`export-lean-cert`):**
   ```bash
   cargo run --release --manifest-path ../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/Cargo.toml -- \
     export-lean-cert <cert.json>
   ```
   - Only on `DualUnsatCertified` cleanly across `scaling-audit`: emit exact `\mathbb{Q}` Lean 4 dual bindings compatible with `InvariantFilterSoundness.farkas_positivstellensatz_dual_exclusion_soundness`.
   - Benchmark across the Rung 3A-3C ladder (`Rung 3A` sub-Golden slice $S/m \in (2 - \varepsilon_0, 2)$, `Rung 3B` bi-radix quadratic `UNSAT` on `wEvader37` with binary-encoded trits, `Rung 3C` exponential exception decay $O(2^{-\eta S})$).

## 3. Hard Coding & Hygiene Rules

- Rust sources in `../collatz-lean4-draft-hidden/invariant-discovery-lab/rust_sieve/src/` must remain strictly loop-free (zero `for`, `while`, `loop`, `unsafe`).
- Never emit em dashes (`U+2014`) in documentation or generated markdown ledgers; use British spelling.

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-12-04 -->
