# Post-Tao Logarithmic-to-Natural Density Bridge, Derivation Ladder & Remark 1.16 Closure

This directory documents the **complete research derivation, progressive threshold ladder, and experimental falsification history** leading from Terence Tao's logarithmic-density theorem (`tao2019` / `tao2022` in [`../references.md`](../references.md)) to the unconditional natural-density-one upgrade of **Remark 1.16** (`HasNatDensityOne` for every diverging threshold $f : \mathbb{N} \to \mathbb{R}$).

It complements the minimal, standalone `Mathlib`-only proof repository [`tao2022-remark116-natural-density`](../references.md) (`Concept DOI 10.5281/zenodo.24926983`) by preserving all `107` `.lean` files (`92` `PostTaoBridge` modules + `14` `CollatzAnalytic` modules + [`lean4/KernelVerification.lean`](lean4/KernelVerification.lean); `58,118` lines, **`231/231`** `#print axioms`-verified declarations under `leanprover/lean4:v4.36.0`, zero `sorryAx`, zero `Lean.ofReduceBool`, including Track 84A `#220`--`#223`, post-`#623` `S2`/`S3a`/`S3b` `#224`--`#230`, and `N02-A` `#231`; combined workspace total **`859 = 628 + 231`**), all loop-free Python falsification/verification scripts (`simulations/`), the exact $s = 1 \dots 14$ Rust mutual-information DP (`rust_syr_mi/`), and the seven falsified hypotheses recorded in [`DEAD_ENDS_TIER3B.md`](DEAD_ENDS_TIER3B.md).

> **Scope note:** This suite formalises partial cycle-exclusion bridges, unconditional natural-density-one threshold theorems, and formal obstructions. It does **not** claim a proof of the full Collatz conjecture.

---

## How We Arrived at the Proof (Bypassing Full 2D Fine-Scale $\ell^1$ Mixing)

Rather than proving a sum-conditioned 2D analogue of Proposition 1.14 where joint $(A_n, R_n)$ fine-scale $\ell^1$ oscillation tends to `0` (as suggested in Remark 1.16 of `tao2019` and explored in Jaan Allikvere's July 2026 preprint), we tested and falsified seven plausible analytic dead ends numerically (`simulations/*.py` and `rust_syr_mi/` up to $s = 14$, recorded in [`DEAD_ENDS_TIER3B.md`](DEAD_ENDS_TIER3B.md)): unweighted $L^2$ renewal norms hitting `5/3` (`DE-0024`), blind-spot masking reaching `2.9989` (`DE-0025`), mod-`3` bias floors (`DE-0026`), post-exhaustion active dispersion circularity (`DE-0032`), worst-case $L^\infty$ clumping (`DE-0036`, `DE-0037`), and unweighted fixed-slice $L^2$ linear drift (`DE-0038`).

Those falsifications led to upgrading `TaoTheorem13Harmonic` directly to natural density `1` via:

1. **Uniform-in-$\theta$ Complex Step Decay & KL Regularity:** Under uniform twisted Proposition 1.17 (`AllLevelTwistedFourierDecay` in [`TwistedComplexZModFourier.lean`](lean4/PostTaoBridge/TwistedComplexZModFourier.lean)), proving $O((j + 1)^{-2})$ complex step decay in [`TwistedSection6StepDecay.lean`](lean4/PostTaoBridge/TwistedSection6StepDecay.lean) and uniform $3$-adic KL regularity in [`SyracuseKLRegularity.lean`](lean4/PostTaoBridge/SyracuseKLRegularity.lean).
2. **Pointwise $\ell^2 / \pi_F(w) \le \ell^1$ Cancellation & Slice $L \log L$ Orlicz Bound:** Cancelling $\pi_F(w)^{-1}$ pointwise before summing over $\mathbb{Z}/3^s\mathbb{Z}$ on the canonical drift slice in [`Track31WeightedDFTCore.lean`](lean4/PostTaoBridge/Track31WeightedDFTCore.lean) (paired with [`TwistedMultiscaleL1Decay.lean`](lean4/PostTaoBridge/TwistedMultiscaleL1Decay.lean)), yielding $O(1/\sqrt{s})$ weighted DFT collision decay and a uniform $O(1)$ slice $L \log L$ Orlicz bound.
3. **Pre-Exhaustion Drift-Weight Ceiling & Orlicz Shell Uniform Integrability:** Proving the joint `(s, a)` drift-weight ceiling (`≤ 30000`) in [`PreExhaustionCosetDriftWeight.lean`](lean4/PostTaoBridge/PreExhaustionCosetDriftWeight.lean) and sub-convex $L \log L$ Orlicz scaling in [`PreExhaustionOrliczShellBridge.lean`](lean4/PostTaoBridge/PreExhaustionOrliczShellBridge.lean) to establish Green uniform integrability in [`Tier3BTwistedTaoClosure.lean`](lean4/PostTaoBridge/Tier3BTwistedTaoClosure.lean).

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
| **7. Campaign 16 Remark 1.16 Closure & Quantitative Rate (`< 800` lines / file)** | `TwistedPrefixGoodInjectivity` .. `TwistedMultiscaleL1Decay`, `Track31WeightedDFTCore`, `PreExhaustionCosetDriftWeight`, `PreExhaustionOrliczShellBridge`, `Tier3BTwistedTaoClosure`, `QuantitativeOrliczNaturalDensity` | Complex Section 6 `liftDiffC` $O((j+1)^{-2})$ decay, pointwise $\ell^2 / \pi_F \le \ell^1$ Track 3.1 DFT decay, joint `(s, a)` drift-weight ceiling `≤ 30000`, Orlicz uniform integrability, `tao_remark_1_16_natural_density_upgrade`, and explicit $O(1/\log(1 + \delta^{-1/2}))$ quantitative transfer | Consumes `TaoTheorem13Harmonic` + `AllLevelTwistedFourierDecay` cleanly; discharged unconditionally in standalone `tao2022-remark116-natural-density` |
| **8. Track A1--A7 & Track 84A (`#220`--`#223`)** | `QuantitativeOrliczNaturalDensity`, `SharpCriticalLpTransfer`, `CriticalL2SubpolyEndpoint`, `ProjectiveLiftMultiScaleDecayBridge`, `KappaOnePlusEpsCycleCompression`, `UnconditionalNonperiodicOrbitHarmonicConvergenceCore` | Quantitative Orlicz, sharp critical $L^p$ ($p \in (1, 2)$), critical $p = 2$ sub-polynomial endpoint, projective `(s + 1)^(-1/500000)` decay, Witt simplex jets / `κ = 1 + ε` cycle compression, and unconditional harmonic convergence $\sum 1/y(n) < \infty$ for every non-periodic shortcut and Syracuse orbit | Closes Tier 3C Stage 1 unconditionally; see [`lean4/MANIFEST.md`](lean4/MANIFEST.md) |
| **9. Post-`#623` `S2`, `S3a`/`E02`, `S3b`, & `N02-A` (`#224`--`#231`)** | `TwoLogWuKernelCert`, `TwoLogWuKernelCore`, `TwoLogWuPadeKappa9`, `KappaOnePlusEpsCycleCompression`, `QuantitativeErgodicNaturalDensityRateCore`, `OddCModularTwistedTransferCore`, `OddCHalvingTupleTransferBase` | Wu `κ = 9` unification (`#224`--`#226`), unconditional explicit finite-`N` ergodic stopping-time natural-density rates (`#227`--`#228`, `≤ 3 * 2^(-(log_2 log_2 N)^2)` for `N ≥ 2^128`), odd-`c` (`3 ∤ c`) twisted-Fourier / KL regularity / weighted DFT / Orlicz / `L^2` / `L^p` / Stage V / signed-`ℤ` conditional natural-density-`1` transfer (`#229`--`#230`), and corrected `mod 2^m` odd-`c` halving-tuple Chernoff tail & pointwise `L^∞` fiber transfer (`#231`) | Standalone Side-A theorems; `1A-ii` / `N02-B` audits record `34` closure files / `19,235` lines (`24` hardcoded `3x+1`/Syracuse files) for full stopping-time porting |

---

## Directory Layout

- [`lean4/`](lean4/): Lean 4 (`v4.36.0`) Lake workspace (`CollatzAnalytic/`, `PostTaoBridge/`, [`lean4/KernelVerification.lean`](lean4/KernelVerification.lean), [`lean4/MANIFEST.md`](lean4/MANIFEST.md), [`lean4/AXIOM_AUDIT_LOG.txt`](lean4/AXIOM_AUDIT_LOG.txt)).
- [`PROOF_BLUEPRINT_TAO_REMARK_1_16.md`](PROOF_BLUEPRINT_TAO_REMARK_1_16.md): Human-readable mathematical paper blueprint, top-level specification audit, and 30-minute reviewer path covering both `post-tao-density-bridge` (`107` files, `231` declarations) and standalone `tao2022-remark116-natural-density` (`75` files, `24` milestone declarations).
- [`DEAD_ENDS_TIER3B.md`](DEAD_ENDS_TIER3B.md): Self-contained catalogue of the seven falsified Remark 1.16 / Tier 3B hypotheses (`DE-0024`, `DE-0025`, `DE-0026`, `DE-0032`, `DE-0036`, `DE-0037`, `DE-0038`) and the resulting proof pivots.
- [`rust_syr_mi/`](rust_syr_mi/): Exact $s = 1 \dots 14$ Rust dynamic-programming solver ([`rust_syr_mi/src/main.rs`](rust_syr_mi/src/main.rs)) computing slice mutual information $I(R_s; A_s)$ and central-slice metrics ([`rust_syr_mi/output/syr_mi_dp_s14_metrics.json`](rust_syr_mi/output/syr_mi_dp_s14_metrics.json)).
- [`simulations/`](simulations/): Strictly AST loop-free Python verification suites and falsification probes, including [`verify_campaign16_twisted_tao_closure.py`](simulations/verify_campaign16_twisted_tao_closure.py), [`verify_campaign15_unified_orlicz_bridge.py`](simulations/verify_campaign15_unified_orlicz_bridge.py), [`verify_tier3b_orlicz_identities.py`](simulations/verify_tier3b_orlicz_identities.py), [`verify_campaign14_lp_green_tauberian.py`](simulations/verify_campaign14_lp_green_tauberian.py), [`verify_de0024_fourier_barriers.py`](simulations/verify_de0024_fourier_barriers.py), [`verify_four_pairs_discovery_audit.py`](simulations/verify_four_pairs_discovery_audit.py), and kernel axiom auditor [`verify_lean4_kernel.py`](simulations/verify_lean4_kernel.py).

## Quick Reproduction

```bash
python3 simulations/verify_lean4_kernel.py --rebuild
python3 simulations/verify_quantitative_orlicz_rate.py
python3 simulations/verify_campaign16_twisted_tao_closure.py
python3 simulations/verify_campaign15_unified_orlicz_bridge.py
python3 simulations/verify_tier3b_orlicz_identities.py
python3 simulations/verify_campaign14_lp_green_tauberian.py
python3 simulations/verify_de0024_fourier_barriers.py
python3 simulations/verify_four_pairs_discovery_audit.py
```

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-23 -->
