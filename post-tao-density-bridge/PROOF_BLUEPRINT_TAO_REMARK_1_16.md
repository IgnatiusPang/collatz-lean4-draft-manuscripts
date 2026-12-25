# Proof Blueprint & Specification Audit: Unconditional Natural-Density-One Upgrade of Tao (2022) Remark 1.16

**Status:** Self-contained, Mathlib-only (`v4.36.0`), zero `sorryAx`, zero `Lean.ofReduceBool`  
**Standalone Companion Suite:** `tao2022-remark116-natural-density` (`75` `.lean` files, `24` audited milestone declarations in [lean4/MANIFEST.md](../../tao2022-remark116-natural-density/lean4/MANIFEST.md), Concept DOI in [`../references.md`](../references.md))  
**Derivation & Dead-End Archive:** [`post-tao-density-bridge/`](README.md) (`121` `.lean` files, `63,170` lines, **`240`** audited declarations in [`lean4/MANIFEST.md`](lean4/MANIFEST.md), including Track 84A `#220`--`#223` unconditional harmonic convergence, post-`#623` `S2`/`S3a`/`S3b` `#224`--`#230`, `N02-A` `#231`, `N02-B` `#232`--`#235`, `N02-C` `#236`--`#239`, and Track 3A `#240` unified 3-tier odd-`c` finite-`N` natural-density rate family, and `7` falsified routes in [`DEAD_ENDS_TIER3B.md`](DEAD_ENDS_TIER3B.md))  
**Upstream Citation:** `tao2019` (Terence Tao, *Forum of Mathematics, Pi*, 2022, Remark 1.16) in [`../references.md`](../references.md)

---

## 1. Top-Level Definitions & Specification Sanity Audit

Before examining the analytic proof, number theorists and Lean/Mathlib reviewers can audit the exact top-level definitions and theorem signature directly in `tao2022-remark116-natural-density` (and their matching counterparts in `post-tao-density-bridge`):

- `CollatzLean/SyracuseCore.lean`:
  - `collatzStep (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1`
  - `iterCollatz : Nat -> Nat -> Nat` (iterates `collatzStep` `k` times starting at `n`)
  - `oddPart (n : Nat) : Nat` (strips all factors of `2` cleanly by well-founded halving)
  - `syracuseStep (n : Nat) : Nat := oddPart (3 * n + 1)`
  - `iterSyracuse : Nat -> Nat -> Nat` (iterates `syracuseStep` `t` times starting at `x`)
- `CollatzSynthesis/DensityAndOrbitMin.lean`:
  - `natCount (P : Nat -> Prop) [DecidablePred P] (N : Nat) : Nat := sum_{i in range N} if P (i + 1) then 1 else 0`
  - `HasNatDensityOne (P : Nat -> Prop) [DecidablePred P] : Prop := Filter.Tendsto (fun N : Nat => (natCount P N : Real) / (N : Real)) Filter.atTop (nhds 1)`
  - `collatzMin (n : Nat) : Nat := sInf { m : Nat | exists k : Nat, iterCollatz k n = m }`
- `CollatzSynthesis/UnconditionalNaturalDensityOne.lean`:
  - `syrOrbitMin (n : Nat) : Nat := sInf { m : Nat | exists t : Nat, iterSyracuse t n = m }`
  - `oddRelativeNatDensity (P : Nat -> Prop) [DecidablePred P] (N : Nat) : Real := |{ n in [1, N] : n % 2 = 1 /\ P n }| / |{ n in [1, N] : n % 2 = 1 }|`
  - **Main Theorem (`CollatzSynthesis.tao_remark_1_16_unconditional_natural_density_one`):**

```lean
theorem tao_remark_1_16_unconditional_natural_density_one (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => (collatzMin n : ℝ) < f n) ∧
      Filter.Tendsto (oddRelativeNatDensity (fun n => (syrOrbitMin n : ℝ) < f n))
        Filter.atTop (nhds 1)
```

### Specification Trap Checks (`Zero Traps Found`)

1. **`1`-Indexed Natural Density (`i + 1` in `Finset.range N`):** `natCount P N` sums over `n in {1, ..., N}` rather than `{0, ..., N - 1}`, preventing off-by-one ambiguity at `n = 0`. Notice `(natCount P N : Real) / N` matches standard asymptotic natural density on positive integers cleanly.
2. **Well-Definedness of `sInf` on `Nat` (`collatzMin_attained`):** Because `0` iterations recover `n` itself (`iterCollatz 0 n = n`, `iterSyracuse 0 n = n`), both orbit image sets are unconditionally non-empty, so `sInf` returns the genuine minimum natural number attained along the trajectory (`collatzMin_attained` and `collatzMin_le_iter`), never defaulting to `0` by empty-set convention.
3. **Exact Equivalence Between Unshortcut Collatz and Odd Syracuse Minima (`syrOrbitMin_eq_collatzMin`):** Every unshortcut step on an even integer divides by `2` until reaching an odd Syracuse state (`t22Uncond_collatz_eq_pow2_mul_iterSyracuse`), and conversely `iterSyracuse` embeds cleanly into `iterCollatz` (`iterSyracuse_embeds`), proving `syrOrbitMin n = collatzMin n` unconditionally for all odd `n >= 1`.
4. **Foundational Axiom Footprint:** Running `#print axioms CollatzSynthesis.tao_remark_1_16_unconditional_natural_density_one` prints strictly `[propext, Classical.choice, Quot.sound]` (`AXIOM_AUDIT_LOG.txt`), with zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`), and zero `maxHeartbeats` overrides.

---

## 2. Why Remark 1.16's 2D Fine-Scale `l^1` Route Was Bypassed

Terence Tao's `tao2019` Theorem 1.3 proves **logarithmic density `1`**: for every diverging `f(n) -> +infty`, the exceptional set `E_f = { n >= 1 : Col_min(n) >= f(n) }` satisfies

$$\lim_{N \to \infty} \frac{1}{\log N} \sum_{\substack{1 \le n \le N \\ n \in E_f}} \frac{1}{n} = 0.$$

Remark 1.16 notes that natural density `1` cannot follow black-box from logarithmic density `1` alone: sparse unions of full dyadic intervals (formalised explicitly as `sparseDyadicUnion` in [`DyadicShellNaturalDensity.lean`](lean4/PostTaoBridge/DyadicShellNaturalDensity.lean), where logarithmic density tends to `0` while upper natural density remains `>= 1/2`) obstruct pure Tauberian upgrades unless weighted by dynamical structure.

Tao suggested deriving a sum-conditioned 2D fine-scale `l^1` mixing theorem analogous to Proposition 1.14. During our pre-Lean quantitative probing (`simulations/*.py` and exact `s = 1..14` Rust DP in `rust_syr_mi/`), seven candidate approaches were falsified and catalogued in [`DEAD_ENDS_TIER3B.md`](DEAD_ENDS_TIER3B.md):

- **`DE-0024` & `DE-0025`:** Single-step unweighted `L^2` transfer operators on `(Z / 3^m Z)^x` fail to contract (`||T_{m+1}||_{2 -> 2}^2 -> 5/3 > 1`, climbing to `2.9989` even after blind-spot masking), and pointwise `L^infty` decay hits a slow Cramér speed limit `(0.9465)^m / sqrt(m + 1)`.
- **`DE-0026`:** White-moat `l^1` limits cannot approach uniform `(Z / 3^t Z)^x` due to the intrinsic mod-`3` bias `C(v) equiv (-1)^{2t - v_{t-1}} (mod 3)` (`5/3 > 3/2`).
- **`DE-0032`:** Post-exhaustion active-conditioned `l^1` mixing stalls numerically and separates `3x + 1` from `3x - 1` / `3x + 5` only circularly via finite cycle absence.
- **`DE-0036`, `DE-0037`, `DE-0038`:** Pointwise `L^infty` preimage uniformity fails (`max / avg` climbs like `sqrt(s)` via `1 -> 1` sticky prefixes, reaching `1024x` on two-leg arithmetic progressions), and unweighted fixed-slice `L^2` collision energy grows linearly at `+0.092 / step` up to `s = 14`.

Instead of forcing 2D fine-scale `l^1` mixing or unweighted `L^2` bounds, our proof combines **twisted pair-sum renewal (`TwistedProposition117`)** with **pointwise marginal-cancelled DFT decay (`Track31WeightedDFTCore`)** and **`L log L` Orlicz Green uniform integrability (`PreExhaustionOrliczBridge`)**.

---

## 3. Five-Stage Classical-to-Lean Proof Blueprint

| Proof Stage | Classical Analytic Step | Standalone Theorem (`tao2022-remark116-natural-density`) | Derivation Archive (`post-tao-density-bridge`) |
| :--- | :--- | :--- | :--- |
| **Stage I: Harmonic Baseline** | Chernoff local limit, Prop 1.17 `3`-adic renewal decay, Section 6 fine-scale `l^1` oscillation, & Tao Theorem 1.3 | `tao_lemma_2_2_tail`, `tao_lemma_2_2_pointwise`, `tao_proposition_1_17`, `syracIterDist_fine_scale_osc_decay`, `tao_theorem_1_3_harmonic` | `ChernoffExpTail`, `Section7Proposition117Main`, `Section6FineScaleDecay`, `TaoTheorem13Harmonic` |
| **Stage II: Uniform-in-`theta` Twisted Renewal & KL** | Factor unit-modulus `exp(i * theta * (a_1 + a_2))` out of constant-sum Section 7 pairs to obtain `O((j + 1)^(-2))` twisted step decay & uniform `KL <= log 3 + 6 * C_2` | `tao_twisted_proposition_1_17`, `unconditional_twisted_liftDiffC_l1_inv_sq_decay`, `syracIterDist_kl_regularity` | [`TwistedProposition117.lean`](lean4/PostTaoBridge/), [`TwistedSection6StepDecay.lean`](lean4/PostTaoBridge/TwistedSection6StepDecay.lean), [`SyracuseKLRegularity.lean`](lean4/PostTaoBridge/SyracuseKLRegularity.lean) |
| **Stage III: Pointwise `l^2 / pi_F <= l^1` & Slice Orlicz** | Cancel `pi_F(w)^{-1}` pointwise via `||sliceDFT|| <= pi_F(w)` before summing mod `3^s`, obtaining `O(M_F / sqrt(s))` collision energy & uniform `O(1)` slice `L log L` Orlicz norm | `unconditional_track_3_1_weighted_dft_collision_bound`, `unconditional_modular_slice_orlicz_bound` | [`Track31WeightedDFTCore.lean`](lean4/PostTaoBridge/Track31WeightedDFTCore.lean), [`TwistedMultiscaleL1Decay.lean`](lean4/PostTaoBridge/TwistedMultiscaleL1Decay.lean) |
| **Stage IV: Pre-Exhaustion Orlicz UI -> Natural Density `1`** | Over `s in [floor(K/10), floor(3K/10)]`, `2`-adic peeling injectivity + uniform `(s, a)` drift-weight ceiling `<= 30000` transfer `O(1)` slice Orlicz norm to Green UI, upgrading log density `0` to natural density `1` | `drift_weight_sum_uniform_bound`, `unconditional_green_uniform_integrability`, `unconditional_collatz_natural_density_one`, `tao_remark_1_16_unconditional_natural_density_one` | [`PreExhaustionCosetDriftWeight.lean`](lean4/PostTaoBridge/PreExhaustionCosetDriftWeight.lean), [`PreExhaustionOrliczShellBridge.lean`](lean4/PostTaoBridge/PreExhaustionOrliczShellBridge.lean), [`Tier3BTwistedTaoClosure.lean`](lean4/PostTaoBridge/Tier3BTwistedTaoClosure.lean) |
| **Stage V: Quantitative Critical-`L^p` & `p = 2` Sub-Polynomial Endpoint** | Propagate double-exponential `exp(exp(c * A))` step decay and stationary `L^2` (`22 * (s + 1)^5`) bounds into uniform `L^p` (`p < 2`) narrow-slice control and `p = 2 - eps(delta)` optimisation, yielding `O_p(delta^(1 - 1/p))` (`p in (1, 2)`) and `C_0 * delta^(1/2) * exp(C_1 * log(2 + delta^-1) / log(2 + log(2 + delta^-1))) + eps` | `tao_twisted_proposition_1_17_double_exp`, `stationary_l2_poly_bound`, `unconditional_critical_lp_full_dyadic_shell_transfer_bound`, `unconditional_critical_lp_asymptotic_shell_density_bound`, `unconditional_critical_l2_subpoly_asymptotic_shell_density_bound` | [`StationaryL2PolyBound.lean`](lean4/PostTaoBridge/StationaryL2PolyBound.lean), [`DoubleExpStationaryLp.lean`](lean4/PostTaoBridge/DoubleExpStationaryLp.lean), [`SharpCriticalLpTransfer.lean`](lean4/PostTaoBridge/SharpCriticalLpTransfer.lean), [`CriticalL2SubpolyEndpoint.lean`](lean4/PostTaoBridge/CriticalL2SubpolyEndpoint.lean) |

### Key Technical Mechanisms in Detail

1. **Why Twisting Proposition 1.17 Works Without Rewriting Section 7:**
   In Tao's Section 7 pair-counting argument, each coupled pair updates `(a_1, a_2) -> (a_1', a_2')` at fixed sum `a_1 + a_2`. Multiplying the shift character by `exp(i * theta * (a_1 + a_2))` preserves triangle geometry identically (`|exp(i * theta * (a_1 + a_2))| = 1`), so `tao_twisted_proposition_7_1` and `tao_twisted_proposition_1_17` inherit the exact `theta`-independent geometric decay rate `whiteBeta^R + P(whiteCount < R)`.

2. **Pointwise Cancellation Before Summing (`DE-0038` Pivot):**
   Because `|(sliceDFT M (fun a => if a in F then p a w else 0) r)| <= sum_{a in F} p a w = pi_F(w)` pointwise at every residue `w in Z / 3^s Z`, dividing the Parseval sum `(1/M) * sum_r ||sliceDFT||^2` by `pi_F(w)` cancels the singular denominator **before** summing over `w`, converting the unweighted quadratic divergence (`DE-0038`) into an `l^1` twisted Fourier norm controlled by `O(M_F / sqrt(s))` (`unconditional_track_3_1_weighted_dft_collision_bound`). Coupling this with `syracIterDist_kl_regularity` gives the uniform `O(1)` modular slice `L log L` Orlicz bound (`unconditional_modular_slice_orlicz_bound`).

3. **Pre-Exhaustion Window & Orlicz Uniform Integrability:**
   For `K >= 2000`, restricting to odd integers `n in [2^K, 2^(K+1))` and pre-exhaustion step indices `s in [floor(K/10), floor(3K/10)]` avoids all post-exhaustion carry feedback (`DE-0032`): `syrHalvingTuple s` is injective on fibers of fixed sum (`InjOn`), and linear drift speed `(2 - log_2 3) > 2/5` bounds the cumulative Green drift weight pointwise by `driftweight <= 30000` (`drift_weight_sum_uniform_bound`). Sub-convexity of `Psi(u) = u * log(1 + u)` then transfers the `O(1)` modular slice Orlicz bound to Green uniform integrability (`unconditional_green_uniform_integrability`), collapsing dyadic-shell exceptional densities `2^{-K} |E_f cap [2^K, 2^(K+1))| -> 0` for `monotoneNatEnvelope f <= f`, and finally extending via `2^a`-fibres to `HasNatDensityOne` (`unconditional_collatz_natural_density_one`) and odd Syracuse relative density (`unconditional_syracuse_odd_natural_density_one`).

4. **Quantitative Critical-$L^p$ & $p = 2$ Sub-Polynomial Dyadic Transfer (Stage V):**
   By pushing the twisted renewal modulus rate to explicit double-exponential polynomial order `exp(exp(c * A)) / (j + 1)^A` (`tao_twisted_proposition_1_17_double_exp`) and coupling it via Hölder interpolation with a stationary `L^2` polynomial bound `22 * (s + 1)^5` (`stationary_l2_poly_bound`), the stationary measure `syracIterDist s s` stays uniformly bounded in `L^{q_1}` for every `q_1 in (1, 2)` (`DoubleExpStationaryLp.lean`). Combining DFT inversion envelopes (`TwistedDifferenceLpEnvelope.lean`) with elementary Negative-Binomial Gaussian lower and tail bounds (`NegBinGaussianWindow.lean`) yields unconditional polynomial dyadic-shell transfer `O_p(delta^(1 - 1/p))` for all `p in (1, 2)` (`unconditional_critical_lp_asymptotic_shell_density_bound`), and optimising `p = 2 - eps(delta)` as `delta -> 0^+` delivers the critical `p = 2` sub-polynomial endpoint `C_0 * delta^(1/2) * exp(C_1 * log(2 + delta^-1) / log(2 + log(2 + delta^-1))) + eps` (`unconditional_critical_l2_subpoly_asymptotic_shell_density_bound`).

---

## 4. Fast 30-Minute Reviewer Audit Path

For mathematicians and Lean/Mathlib contributors reviewing the standalone package `tao2022-remark116-natural-density`:

1. **Build & Check Axiom Hygiene (`~2` mins after cache fetch):**
   ```bash
   cd lean4 && lake exe cache get && lake build
   cd .. && python3 simulations/verify_lean4_kernel.py --rebuild
   ```
2. **Audit the Top-Level Spec (`5` mins):** Inspect `SyracuseCore.lean`, `DensityAndOrbitMin.lean`, `KernelVerification.lean` (`24` audited declarations), and `AXIOM_AUDIT_LOG.txt`.
3. **Audit the Novel Twisted, Orlicz, & Critical-$L^p$ Bridge (`20` mins):** Inspect the core closure modules in `lean4/CollatzAnalytic/` and `lean4/CollatzSynthesis/`: `TwistedProposition117.lean`, `TwistedSection6StepDecay.lean`, `TwistedZModKLCore.lean`, `TwistedMultiscaleDFT.lean`, `ModularSliceOrliczBound.lean`, `PreExhaustionDriftWeight.lean`, `PreExhaustionOrliczBridge.lean`, `UnconditionalNaturalDensityOne.lean`, `SharpCriticalLpTransfer.lean`, and `CriticalL2SubpolyEndpoint.lean`.

<!-- APAF Bioinformatics | PROOF_BLUEPRINT_TAO_REMARK_1_16.md | Approved | 2026-12-23 -->
