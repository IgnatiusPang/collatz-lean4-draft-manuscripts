# Post-Tao Logarithmic-to-Natural Density Bridge, Derivation Ladder & Remark 1.16 Closure

This directory documents the **complete research derivation, progressive threshold ladder, and experimental falsification history** leading from Terence Tao's logarithmic-density theorem (`tao2019` / `tao2022` in [`../references.md`](../references.md)) to the unconditional natural-density-one upgrade of **Remark 1.16** (`HasNatDensityOne` for every diverging threshold $f : \mathbb{N} \to \mathbb{R}$).

It complements the minimal, standalone `Mathlib`-only proof repository [`tao2022-remark116-natural-density`](../references.md) (`Concept DOI 10.5281/zenodo.24926983`) by preserving all `70` `.lean` files (`69` library modules + [`lean4/KernelVerification.lean`](lean4/KernelVerification.lean); `192/192` `#print axioms`-verified declarations under `leanprover/lean4:v4.36.0`, zero `sorryAx`, zero `Lean.ofReduceBool`), all loop-free Python falsification/verification scripts (`simulations/`), the exact $s = 1 \dots 14$ Rust mutual-information DP (`rust_syr_mi/`), and the seven falsified hypotheses recorded in [`DEAD_ENDS_TIER3B.md`](DEAD_ENDS_TIER3B.md).

> **Scope note:** This suite formalises partial cycle-exclusion bridges, unconditional natural-density-one threshold theorems, and formal obstructions. It does **not** claim a proof of the full Collatz conjecture.

---

## Derivation Ladder Towards Tao (2022) Remark 1.16 (`Korec -> Arbitrary Diverging Thresholds`)

Every step along the derivation path was tested numerically (or falsified first) before being machine-checked in Lean 4:

| Stage | Key Modules | Threshold / Result Proved | Link to [`DEAD_ENDS_TIER3B.md`](DEAD_ENDS_TIER3B.md) |
| :--- | :--- | :--- | :--- |
| **1. Obstruction & Foundations** | `DyadicShellNaturalDensity`, `GeomCycleParameterExplosion`, `CondEntropyCarryFlattening` | Exact harmonic shell comparison, Cesàro obstruction `sparseDyadicUnion` (`logDensity → 0` yet `natDensity ≥ 1/2`), Rényi $H_2 \le H_1$, and `κ = 14 → 13` cycle parameter explosion | Quantifies the exact dyadic-shell gap between `tao2019` Theorem 1.3 and natural density `1` |
| **2. Renewal & Pre-Exhaustion Core** | `TaoSyracuseRenewalCore`, `TwoThreeAdicResonanceDecoupling`, `SyracusePreExhaustionCoalescence`, `MultiLegKorecPreExhaustionRelay` | $N$-step `ZMod (3^N)` memory erasure, pre-exhaustion $O(k^N 2^{-k/2})$ decoupling, and Terras stopping-time natural density `1` | [`DE-0024`](#de-0024), [`DE-0025`](#de-0025), [`DE-0032`](#de-0032): avoided post-exhaustion active TV and unweighted $L^2$ operator norms |
| **3. Polynomial -> Sub-Polynomial -> Stretched Exponential -> Quasi-Polylog** | `SubpolynomialNaturalDensityRelay`, `LogPowerSubexpNaturalDensityRelay`, `QuasiPolylogCheckpointRelay` | Progressive unconditional natural-density-`1` thresholds breaking Korec's $n^{0.7925}$ barrier: $n^\varepsilon$ ($\forall \varepsilon > 0$), $n^{(\log\log n)^{-1/32}}$, $\exp((\log n)^{63/64})$, and $\exp(2^{30}(\log\log n)^2)$ | Multi-leg Chernoff relays bypassing fixed-horizon `2^S` bottlenecks |
| **4. Linear & Exact Ergodic Stopping-Time Laws** | `LinearStoppingTimeQuasiPolylog`, `ErgodicStoppingWindowCore`, `ExactErgodicStoppingTimeLaw` | Unconditional $\exp(C_\varepsilon (\log\log n)^2)$ density `1` inside the exact ergodic time $\lfloor (2 / (2 - \log_2 3) + \varepsilon)\log_2 n\rfloor$ | Established sharp finite-window pre-exhaustion drift concentration |
| **5. Dynamical Tauberian & Subcritical $L^p$ Green Bridges** | `DynamicalTauberianWeightAbsorption`, `TimeBoundedTauberianAndLogWeight`, `SubcriticalLpGreenTauberianBridge` | Weight-absorption hierarchy ($O(\sqrt{K}(\log K)^2)$ log-to-natural upgrade) and exact subcritical $L^p$ phase transition $\Phi(p) = 3^{p-1}/(2^p - 1) < 1$ on $p \in (1, 2)$ | [`DE-0036`](#de-0036), [`DE-0037`](#de-0037): falsified worst-case $L^\infty$ clumping, forcing averaged Green densities |
| **6. $L \log L$ Orlicz Criteria, KL Regularity & Rust DP** | `Tao2022InterfaceBridge`, `SyracuseKLRegularity`, `OrliczGreenTauberianBridge`, `SyracuseMutualInfoCriteria`, `TwistedSyracuseCharacteristic`, `rust_syr_mi/` | `u log(1 + u)` Orlicz Green Tauberian upgrade for arbitrary diverging $f$, uniform 3-adic KL bound ($\log 3 + 6 C_2$), discrete Gaussian Gibbs bound, and $\pi_F$-weighted Fourier reduction tested up to $s = 14$ | [`DE-0026`](#de-0026), [`DE-0038`](#de-0038): added `log 3` mod-3 guard and $\pi_F(w)^{-1}$ collision weighting |
| **7. Campaign 16 Remark 1.16 Closure (`< 800` lines / file)** | `TwistedPrefixGoodInjectivity` .. `TwistedMultiscaleL1Decay`, `Track31WeightedDFTCore`, `PreExhaustionCosetDriftWeight`, `PreExhaustionOrliczShellBridge`, `Tier3BTwistedTaoClosure` | Complex Section 6 `liftDiffC` $O((j+1)^{-2})$ decay, pointwise $\ell^2 / \pi_F \le \ell^1$ Track 3.1 DFT decay, joint `(s, a)` drift-weight ceiling `≤ 30000`, Orlicz uniform integrability, `tier3b_twisted_tao_arbitrary_threshold_closure`, and `tao_remark_1_16_natural_density_upgrade` | Consumes `TaoTheorem13Harmonic` + `AllLevelTwistedFourierDecay` cleanly; discharged unconditionally in standalone `tao2022-remark116-natural-density` |

---

## Directory Layout

- [`lean4/`](lean4/): Lean 4 (`v4.36.0`) Lake workspace (`CollatzAnalytic/`, `PostTaoBridge/`, [`lean4/KernelVerification.lean`](lean4/KernelVerification.lean), [`lean4/MANIFEST.md`](lean4/MANIFEST.md), [`lean4/AXIOM_AUDIT_LOG.txt`](lean4/AXIOM_AUDIT_LOG.txt)).
- [`DEAD_ENDS_TIER3B.md`](DEAD_ENDS_TIER3B.md): Self-contained catalogue of the seven falsified Remark 1.16 / Tier 3B hypotheses (`DE-0024`, `DE-0025`, `DE-0026`, `DE-0032`, `DE-0036`, `DE-0037`, `DE-0038`) and the resulting proof pivots.
- [`rust_syr_mi/`](rust_syr_mi/): Exact $s = 1 \dots 14$ Rust dynamic-programming solver ([`rust_syr_mi/src/main.rs`](rust_syr_mi/src/main.rs)) computing slice mutual information $I(R_s; A_s)$ and central-slice metrics ([`rust_syr_mi/output/syr_mi_dp_s14_metrics.json`](rust_syr_mi/output/syr_mi_dp_s14_metrics.json)).
- [`simulations/`](simulations/): Strictly AST loop-free Python verification suites and falsification probes, including [`verify_campaign16_twisted_tao_closure.py`](simulations/verify_campaign16_twisted_tao_closure.py), [`verify_campaign15_unified_orlicz_bridge.py`](simulations/verify_campaign15_unified_orlicz_bridge.py), [`verify_tier3b_orlicz_identities.py`](simulations/verify_tier3b_orlicz_identities.py), [`verify_campaign14_lp_green_tauberian.py`](simulations/verify_campaign14_lp_green_tauberian.py), [`verify_de0024_fourier_barriers.py`](simulations/verify_de0024_fourier_barriers.py), [`verify_four_pairs_discovery_audit.py`](simulations/verify_four_pairs_discovery_audit.py), and kernel axiom auditor [`verify_lean4_kernel.py`](simulations/verify_lean4_kernel.py).

## Quick Reproduction

```bash
python3 simulations/verify_lean4_kernel.py --rebuild
python3 simulations/verify_campaign16_twisted_tao_closure.py
python3 simulations/verify_campaign15_unified_orlicz_bridge.py
python3 simulations/verify_tier3b_orlicz_identities.py
python3 simulations/verify_campaign14_lp_green_tauberian.py
python3 simulations/verify_de0024_fourier_barriers.py
python3 simulations/verify_four_pairs_discovery_audit.py
```

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-07 -->
