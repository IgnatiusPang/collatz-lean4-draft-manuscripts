# Formal and Computational Collatz Barrier Atlas (`DE-0001` to `DE-0247`, `AF-0001` to `AF-0007`)

**Release:** `v1.33.0` (Zenodo Concept DOI `10.5281/zenodo.24750297`)  
**Companion Manuscript:** [`WALL1_UNCONDITIONAL_MELLIN_CLEARANCE_AND_BARRIER_ATLAS.pdf`](WALL1_UNCONDITIONAL_MELLIN_CLEARANCE_AND_BARRIER_ATLAS.pdf) ([TeX source](WALL1_UNCONDITIONAL_MELLIN_CLEARANCE_AND_BARRIER_ATLAS.tex))  
**Undergraduate Guide:** [`COLLATZ_PROOF_GUIDE_FOR_HUMANS.pdf`](COLLATZ_PROOF_GUIDE_FOR_HUMANS.pdf) ([TeX source](COLLATZ_PROOF_GUIDE_FOR_HUMANS.tex))  
**Historical Tier-3A Snapshot (`v1.9.0`, `DE-0001`--`DE-0043`):** [`../ENTROPY_BOUNDARY_AND_DEAD_ENDS_TIER3A.md`](../ENTROPY_BOUNDARY_AND_DEAD_ENDS_TIER3A.md)  
**Verified Lean `v4.36.0` Frontier:** `817` audited declarations across `686` files (`594` in `stern-brocot-delta2-cycles/lean4/` + `223` in `post-tao-density-bridge/lean4/`), zero `sorryAx`, zero `Lean.ofReduceBool`.

> **Scope note:** This atlas catalogues **verified impossibility barriers, falsified heuristics, and anti-treadmill rules** so future work does not repeat dead ends. It does **not** claim a proof of the full Collatz conjecture.

---

## 1. Taxonomic Distribution of All `247` Barrier Atlas Entries

Combining the `15` foundational dead-end traps (`Trap #1`--`Trap #15`, corresponding to `DE-0001`--`DE-0015`) with the `232` numbered entries (`DE-0016`--`DE-0247`) produces exactly **`247` Barrier Atlas entries**, classified programmatically by `generate_wall1_manuscript_figures.py` into nine families (matching Figure 3A of the companion manuscript):

| Barrier Family | Entries | Representative IDs | Primary Structural Kill Mechanism |
| :--- | ---: | :--- | :--- |
| **Fourier, Mellin & Spectral** | 84 | `DE-0024`, `DE-0217`--`DE-0219`, `DE-0237`--`DE-0245` | Parseval $\sqrt{N}$ floor ($0.47498 L$), $r = 3^m$ spikes, top-shell CS ($6.82\%$ gap), flat top-octave Haar energy (`50.0%`--`53.5%`) |
| **Horizon & Meta-Treadmill** | 45 | `DE-0042`--`DE-0043`, `DE-0220`, `DE-0246`--`DE-0247` | Pattern `#8` horizon tautologies, finite-$m$ / $L/B$ regime limits, `Regime-II` excursion gaps |
| **`p`-Adic, Carry & CRT** | 39 | `Trap #2`, `Trap #5`, `DE-0241`--`DE-0242`, `AF-0002`--`AF-0004` | Shift collapse mod $q \mid (2^S - 3^m)$, mod-$2^k$ unit flatness, characteristic-`2` sign erasure |
| **Two-Log, `abc` & `S`-Units** | 25 | `Trap #1`, `DE-0168`, `DE-0243`, `DE-0247` | Squarefree $D_{65} = 2^{65} - 3^{41}$, variable arity $m \asymp S$, $\theta_2 + \theta_3 \to 2$ tautology |
| **Lattices, Padé & Mahler** | 15 | `DE-0022`, `DE-0240`, `DE-0244`--`DE-0246` | Minkowski $X^{1/d}$ saturation, nontrivial Howgrave-Graham $2^{B-2} + 1/4$ divergence |
| **Convex LP/SDP & Moments** | 14 | `Trap #10`, `Trap #14`, `AF-0005`--`AF-0006` | Interior $\mathbb{Z}_{(6)}$ phantoms (`wEvader65`), `AsymptoticDegreeLeak`, open-orbit moment mixtures |
| **Pseudorandomness & Entropy** | 10 | `DE-0238`--`DE-0241`, `DE-0245` | Poisson match (`obs / exp = 0.99943`), `LZ76`/Shannon MI & KKL flatness |
| **Ballot, Peeling & Transport** | 9 | `DE-0235`--`DE-0236`, `DE-0243` | Physical window atom peaks $> 1$ (`1.807` Cramér, `2.265` ballot), $W_1$ growth (`6.41`) |
| **Sturmian & Word Combinatorics** | 6 | `Trap #7`, `DE-0043` | Full $2^L$ subword realisation, pigeonhole capacity $1/d < H_2(1/\log_2 3) \approx 0.94996$ |
| **Total (`DE` Entries)** | **247** | `Trap #1`--`Trap #15` + `DE-0016`--`DE-0247` | **Plus `7` Rust-sieve refutations (`AF-0001`--`AF-0007`)** |

---

## 2. The Seven Rust-Sieve Certified Refutations (`AF-0001`--`AF-0007`)

| Ledger ID | Family | Refuted Candidate | Gate / Witness |
| :--- | :--- | :--- | :--- |
| `AF-0001` | `W2_RENORM_QUOTIENT` | `w3b_refuted_vu2_floor_ge_5121` | `F-Gate` (`F3`) |
| `AF-0002` | `W2_SYRACUSE_CARRY` | `w3a_refuted_weighted_carry_3c_sub_2v2_ge_2` | `F-Gate` (`F4`, `F5`) |
| `AF-0003` | `CARRY_DIGIT_POTENTIAL` | `w3a_refuted_hybrid_bitlen_ternary_carry` | `F-Gate` (`F4`, `F5`) |
| `AF-0004` | `LOCAL_LOOKAHEAD_LYAPUNOV` | `w3c_refuted_5bit_debruijn_pair_gauge` | `L-Gate` (`F1`, `F2`, `F3`) |
| `AF-0005` | `PHANTOM_LP_GATE` | `s5_m3_convex_newman_f8_convex_newman_phantom` | `PhantomGate` (`F8`) |
| `AF-0006` | `POINCARE_MOMENT_GATE` | `open_orbit_convex_mixture_moment_stationarity` | `OpenMixtureMomentGate` |
| `AF-0007` | `THREE_ADIC_FOURIER_GATE` | `single_wave_lowfreq_pi_over_3_unweighted_l2_renewal` | `ThreeAdicFourierGate` |

---

## 3. Machine-Checked Lean 4 Barrier Anchors

Several key obstructions are proved unconditionally inside `stern-brocot-delta2-cycles/lean4/`:

- **`#563` (`CarryActiveDensityBallotBridge.lean`, L550):** `foil_minus_linear_third_carryActive_density_and_five_cycle_sharpness` proves the $1/3$ carry-active floor is sharp (`3x - 1` cycle at $x_0 = 5$ attains exact density $1/3$).
- **`#567` (`TranscendentalCarryActiveFloorCore.lean`, L667):** `sign_asymmetric_transcendental_carryActive_floor_and_foil_cycle_separation` proves sign-asymmetric separation between $+1$ and $-1$.
- **`#568` (`MirrorShellReciprocityAndTopObstructionCore.lean`, L517):** `mirror_shell_reciprocity_three_adic_band_and_top_shell_obstruction` localises the top-shell obstruction.
- **`#590` (`TwinGeometricMeanAndJensenDiagonalBarrierCore.lean`, L450):** `transducer_pythagorean_twin_gap_k_and_jensen_barrier_core` formalises the single-path Jensen diagonal lower bound.
- **`#591` (`CosetGeometricMeanComplexDiamondAndAbsCosBarrierCore.lean`, L230):** `coset_cyclotomic_complex_diamond_and_abs_cos_barrier_core` formalises the unsigned $|\cos|$ Cauchy--Schwarz barrier.
- **`#592` (`TransferOperatorCosetAMGMAndSpikeBarrierCore.lean`, L128):** `transfer_operator_coset_amgm_and_spike_barrier_core` formalises the $r = 3^m$ Archimedean unwrapping spike and global $L^4$ barrier $1 + (2p - 1)^4 > 1$.
- **`#593` (`MellinConductorShellAndTopShellBarrierCore.lean`, L58, L85, L93, L104):** `top_shell_mellin_cs_eq`, `dyadic_clone_three_pow_cong`, and `hamming_partial_unwrapping_cong` pin down the exact final `6.82%` top-shell Cauchy--Schwarz divergence.

---

## 4. Exact Macroscopic `Side A` Separators vs. the `21B` Poisson Wall

Across `27` post-`#593` zero-Lean falsification sprints (`DE-0219`--`DE-0247`), three exact macroscopic `Side A` laws separate non-periodic $3x + 1$ orbits from modified maps and rational ghosts, while Wu-horizon positivity (`DE-0247`) extinguishes every `Foil 1c` cycle ($3x + 5$: `213, 297, 484`; $3x + 13$: `191, 240`). Yet at $L = 21B$, genuine non-periodic $3x + 1$ prefixes match uniform Poisson statistics (`215` vs. `215.13`, `obs / exp = 0.99943` at $B = 14, L = 2B$).

| Separator / Barrier | DE Entry | Reproduction Command | Status |
| :--- | :--- | :--- | :--- |
| Ternary zero-carry Kummer conservation | `DE-0241` | `cbr.py lab burgess-kummer-complexity` | Exact `Side A` (`100%` rejects `3x-1`, `3x+5/13`, `5x+1`) |
| Syracuse quadratic reciprocity | `DE-0242` | `cbr.py lab odd-jacobi-newton` | Exact `Side A` (`100.0%` on `3x+1` vs. `10.6%`--`55.2%`) |
| `2`-adic Padé & `(x_0, c)` weighted lattice | `DE-0244`--`DE-0245` | `cbr.py lab chang-pade-coalescence`, `cbr.py lab haar-lattice-entropy` | Exact `Side A` (`100%` separates `Foil 3` ghosts by $t = B + 4$) |
| $v_3(r)$-stratified peeling vs. atom peaks | `DE-0235`--`DE-0236` | `cbr.py lab peeling-mellin`, `cbr.py lab renorm-discrepancy` | Cuts CS `11.131 -> 1.285` (`8.66x`), still $> 1.0$ |
| Wu-horizon super-polynomial record floor | `DE-0247` | `cbr.py lab wu-horizon-record` | Kills `Foil 1c` ($\le 484 < 600$); open target $\mu_{+1}(L) > \frac{C_9}{3}(L+1)^{10} + 1$ |

---

## 5. Complete `27` Post-`#593` `wall1_lab` CLI Sprint Index

Every sprint probe runs directly from `stern-brocot-delta2-cycles/tools/` via `.venv/bin/python cbr.py lab <subcommand>`:

1. `post-l2-sprint` (`DE-0219`--`DE-0220`: unsigned $0.47498 N$ Parseval floor, adjoint $T^*$ $L^1$)
2. `bilinear-decoupling` (`DE-0221`--`DE-0222`: 2-block bilinear spike disjointness)
3. `convergent-sprint` (`DE-0223`: `{2, 3}` convergent-chord & monotone Lyapunov)
4. `ridout-halo` (Ridout-avoided rational unwrapping halo excision)
5. `dual-3adic` (dual `3`-adic transfer & Mellin-`3` factorisation)
6. `halo-gauss` (full $m_{\mathrm{hi}} = B$ halo & Gauss-sum cross-spectrum)
7. `msb-shadow` (Mod-6/`A2` van der Corput & MSB KL/JS tripling)
8. `bilin-walsh` ($D$-step bilinear unrolling & Walsh-Hadamard)
9. `orbit-postnikov` (closed `3`-power orbit, Postnikov Hölder, Bernstein)
10. `v3-syracuse` ($v_3$-Lyapunov, Binomial-Markov shell, dual `abc`)
11. `affine-spectral` (affine-group spectral gap & Shmerkin $L^q$)
12. `modp-backward` (signed inter-shell Mellin, $\mathbb{F}_p$ affine walk, `#579` tree)
13. `sobolev-sumprod` (Ruelle-Sobolev, `2`-adic sum-product, Krasikov mod-$3^a$)
14. `vdc-vanderput` (van der Corput/Type-II, van der Put/KL/$W_1$, resultant)
15. `peeling-mellin` (`DE-0235`: 1-branch peeling, top-Mellin Hölder/Burgess, shadow floor)
16. `renorm-discrepancy` (`DE-0236`: $v_3$-renorm peeling, dyadic Erdős-Turán, repulsion)
17. `toeplitz-sieve-slice` (`DE-0237`: Selberg-$\Lambda^2$ Toeplitz, Montgomery large sieve)
18. `saddle-gowers-ultrametric` (`DE-0238`: saddle-circle fixed-Hamming, Gowers $U^3$)
19. `target-benford-circuit` (`DE-0239`: multi-horizon target-shell, Benford-Furstenberg)
20. `mahler-incidence-syracuse` (`DE-0240`: `2`-adic Mahler/KKL, 2D incidence)
21. `burgess-kummer-complexity` (`DE-0241`: Burgess dilation, Kummer carry, $\mathbb{F}_2$ complexity)
22. `odd-jacobi-newton` (`DE-0242`: odd-char sign-asymmetry, Syracuse Jacobi, Hensel-Newton)
23. `signed-transport-zsigmondy` (`DE-0243`: optimal transport $W_1$, Zsigmondy collision)
24. `chang-pade-coalescence` (`DE-0244`: Chang-Riesz/Croot-Sisask, `2`-adic Padé, coalescence)
25. `haar-lattice-entropy` (`DE-0245`: Haar/Zak phase-space, word-only lattice, `LZ76`/MI)
26. `cascade-bhargava-supercrit` (`DE-0246`: $m$-stratified cascade, Bhargava-Coppersmith LLL)
27. `wu-horizon-record` (`DE-0247`: Wu-horizon super-polynomial record floor & `Foil 1c` extinction)

*(Core Lean-companion probes `mellin-coset`, `transfer-coset`, `coset-diamond`, `twin-transducer`, `three-regime`, `vertical-base3`, `farey-loud`, `carry-unwrap`, `ballot-trapezoid`, `bohr-3block`, `bohr-l2`, `quiet-slabs`, `det-val`, `multi-cut`, `ghost-scan`, `det-rank`, `foil-screen`, `symbolic`, `upward-chain`, `quotient-chain`, and `base32` are also registered under `cbr.py lab`.)*

<!-- APAF Bioinformatics | WALL1_BARRIER_ATLAS_DE0001_DE0247.md | Approved | 2026-12-19 -->
