# Mass Certified Failed-Invariant Registry (`invariant-discovery-lab/rust_sieve`)

Rayon-parallelised, strictly loop-free Rust mass-screening ledger verified against Lean 4 soundness certificates in [`lean4/InvariantFilterSoundness/Soundness.lean`](lean4/InvariantFilterSoundness/Soundness.lean).

## Execution Telemetry

- **Imported Prior Registry (`R-Gate`):** `8` signatures (`FI-001`..`FI-008`)
- **Total Candidates Screened:** `26880`
- **Pre-Flight Blocked (`R-Gate` Clones):** `8`
- **Newly Certified Refutations:** `25043` (stored in `rust_sieve/output/mass_failed_invariants_registry.json`)
- **Unique Semantic Failure Classes (`observable_affine_hash`):** `10016` (`15027` disguised/threshold variants collapsed)
- **Quarantined Empirical Warnings (Not Blacklisted):** `1746`
- **Genuine Multi-Foil Survivors:** `83` raw -> `10` independent basis classes
- **Parallel Wall-Clock Time:** `769 ms`

## Gate & Certificate Breakdown

| Gate | Refutations |
| :--- | :--- |
| `E-Gate` | `304` |
| `F-Gate` | `24727` |
| `L-Gate` | `12` |

| Lean-Certified Certificate Class | Count |
| :--- | :--- |
| `ConcreteFoilCounterexample` | `24727` |
| `ConvexHullAffineObstruction` | `6` |
| `ExactTwinCollision` | `298` |
| `NonnegStateCycleObstruction` | `12` |

## 5-Foil Behavioural Failure Profile ("What Fails and Why It Fails")

| 5-Foil Failure Signature | Refuted Candidates | Unique Semantic Classes | Minimal Counterexample | Mechanistic Root Cause |
| :--- | ---: | ---: | :--- | :--- |
| `F3` | `8897` | `8468` | [F3] distinct positive orbit {1*D, ..., N*D} has max Q_j = N*D | Asynchronous Z_{(6)} block alternation (F3) pushes all fixed-span cyclic quotients above sub-modulus bound. |
| `F4|F5` | `8301` | `1285` | [F5] odd integer n = 3 (small_odd_3) | Fails under Mersenne trailing-1 carry cascades (F4) and sparse high-glide odd steps (F5). |
| `F1|F2|F3` | `7106` | `8` | [F1] F1_3x_minus_1 x0=1 (S=2, A=2) | Fixed or single-modulus congruence blinded by Euler-totient cycles (F3) and F1/F2 affine cycles; dynamic q / D CRT required. |
| `F5` | `349` | `67` | [F5] odd integer n = 3 (small_odd_3) | Violated on genuine odd/high-glide 3x+1 trajectories (F5). |
| `E-Gate:F2|F3` | `106` | `106` | [F2] F2_3x_plus_5_x0_5 | Feature collision with Z_{(6)} ghosts (F3); lacks multi-prime CRT integrality. |
| `E-Gate:F1|F2|F3` | `80` | `80` | [F1] F1_3x_minus_1_x0_1 | Vocabulary collapses identically across genuine 3x+1 and both F1 (3x-1) & F3 Z_{(6)} foils. |
| `E-Gate:F1|F4|F5` | `73` | `13` | [F5] odd integer n = 3 (small_odd_3) | Sign-blind feature collision with 3x-1 (F1); lacks +1 binary carry sign sensitivity. |
| `F4` | `60` | `25` | [F4] odd integer n = 5461 | Fails under Korec/Mersenne odd-run carry cascades (F4). |
| `E-Gate:F1` | `35` | `6` | [F1] F1_3x_minus_1 x0=1 | Sign-blind feature collision with 3x-1 (F1); lacks +1 binary carry sign sensitivity. |
| `F1|F4|F5` | `14` | `12` | [F5] odd integer n = 3 (small_odd_3) | Omits dynamical 3n+1 carry terms, colliding on 3x+1 and 3x-1 (F1). |
| `E-Gate:F1|F2` | `10` | `10` | [F1] F1_3x_minus_1_x0_1 | Sign-blind feature collision with 3x-1 (F1); lacks +1 binary carry sign sensitivity. |
| `L-Gate:F1|F2|F3` | `7` | `6` | [F1] F1_3x_minus_1 x0=1 (S=2, A=2) | Local k-bit De Bruijn graph contains non-negative closed cycles mirroring F1/F3 trajectories. |
| `L-Gate:F1` | `4` | `3` | [F1] F1_3x_minus_1 x0=1 (S=2, A=2) | Local k-bit De Bruijn graph contains non-negative closed cycles mirroring F1/F3 trajectories. |
| `L-Gate:F1|F3` | `1` | `1` | [F1] F1_3x_minus_1 x0=1 (S=2, A=2) | Local k-bit De Bruijn graph contains non-negative closed cycles mirroring F1/F3 trajectories. |

## Representative Certified Refutations Across Gates

| Mass ID | Family | Ansatz Class | Certificate Type & Scope | Sig (8 hex) | Autopsy |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `MR-00001` | `VOCAB_PROJECTION` | `vocab_phi_len` | ExactTwinCollision (`ALL_FUNCTIONS_OF_PHI`) | `2df5159b` | Vocabulary Phi maps genuine collatz_x0_7_S_11 and adversarial foil F1_3x_minus_1_x0_17 to identical vector; no predicate over Phi can distinguish them. |
| `MR-00002` | `VOCAB_PROJECTION` | `vocab_phi_ones` | ExactTwinCollision (`ALL_FUNCTIONS_OF_PHI`) | `3568cd9a` | Vocabulary Phi maps genuine collatz_x0_3_S_5 and adversarial foil F1_3x_minus_1_x0_5 to identical vector; no predicate over Phi can distinguish them. |
| `MR-00003` | `VOCAB_PROJECTION` | `vocab_phi_len_mod6` | ExactTwinCollision (`ALL_FUNCTIONS_OF_PHI`) | `df662292` | Vocabulary Phi maps genuine valid_win_highq65 and adversarial foil F1_3x_minus_1_x0_17 to identical vector; no predicate over Phi can distinguish them. |
| `MR-00004` | `VOCAB_PROJECTION` | `vocab_phi_ones_mod6` | ExactTwinCollision (`ALL_FUNCTIONS_OF_PHI`) | `b0f01144` | Vocabulary Phi maps genuine valid_win_slope78 and adversarial foil F1_3x_minus_1_x0_17 to identical vector; no predicate over Phi can distinguish them. |
| `MR-00005` | `VOCAB_PROJECTION` | `vocab_phi_slope_bin16` | ExactTwinCollision (`ALL_FUNCTIONS_OF_PHI`) | `904d4be8` | Vocabulary Phi maps genuine valid_win_highq65 and adversarial foil F1_3x_minus_1_x0_17 to identical vector; no predicate over Phi can distinguish them. |
| `MR-00006` | `VOCAB_PROJECTION` | `vocab_phi_sign_blind_bal` | ExactTwinCollision (`ALL_FUNCTIONS_OF_PHI`) | `8f707366` | Vocabulary Phi maps genuine collatz_x0_27_S_41 and adversarial foil F1_3x_minus_1_x0_17 to identical vector; no predicate over Phi can distinguish them. |
| `MR-00007` | `VOCAB_PROJECTION` | `vocab_phi_myhill_delta` | ExactTwinCollision (`ALL_FUNCTIONS_OF_PHI`) | `bcfea5eb` | Vocabulary Phi maps genuine collatz_x0_27_S_41 and adversarial foil F1_3x_minus_1_x0_17 to identical vector; no predicate over Phi can distinguish them. |
| `MR-00008` | `VOCAB_PROJECTION` | `vocab_phi_max_zero_run` | ExactTwinCollision (`ALL_FUNCTIONS_OF_PHI`) | `dea6fec9` | Vocabulary Phi maps genuine collatz_x0_9_S_13 and adversarial foil F1_3x_minus_1_x0_17 to identical vector; no predicate over Phi can distinguish them. |
| `MR-00197` | `SHIFT_LATTICE_STENCIL` | `stencil_-3_-1_k1` | ConcreteFoilCounterexample | `65c5336a` | Stencil combination either vanishes or fails to drop below k*D across every block rotation of an asynchronous F3 ghost. |
| `MR-00198` | `SHIFT_LATTICE_STENCIL` | `stencil_-3_-2_k1` | ConcreteFoilCounterexample | `c7076650` | Stencil combination either vanishes or fails to drop below k*D across every block rotation of an asynchronous F3 ghost. |
| `MR-00199` | `SHIFT_LATTICE_STENCIL` | `stencil_-3_-3_k1` | ConcreteFoilCounterexample | `cabd8dee` | Stencil combination either vanishes or fails to drop below k*D across every block rotation of an asynchronous F3 ghost. |
| `MR-00200` | `SHIFT_LATTICE_STENCIL` | `stencil_-3_-4_k1` | ConcreteFoilCounterexample | `3979c982` | Stencil combination either vanishes or fails to drop below k*D across every block rotation of an asynchronous F3 ghost. |
| `MR-00201` | `SHIFT_LATTICE_STENCIL` | `stencil_-2_-1_k1` | ConcreteFoilCounterexample | `b7029afd` | Stencil combination either vanishes or fails to drop below k*D across every block rotation of an asynchronous F3 ghost. |
| `MR-00202` | `SHIFT_LATTICE_STENCIL` | `stencil_-2_-2_k1` | ConcreteFoilCounterexample | `3aa710b7` | Stencil combination either vanishes or fails to drop below k*D across every block rotation of an asynchronous F3 ghost. |
| `MR-00203` | `SHIFT_LATTICE_STENCIL` | `stencil_-2_-3_k1` | ConcreteFoilCounterexample | `c24377ed` | Stencil combination either vanishes or fails to drop below k*D across every block rotation of an asynchronous F3 ghost. |
| `MR-00204` | `SHIFT_LATTICE_STENCIL` | `stencil_-2_-4_k1` | ConcreteFoilCounterexample | `3fa157f9` | Stencil combination either vanishes or fails to drop below k*D across every block rotation of an asynchronous F3 ghost. |
| `MR-01047` | `LOCAL_LOOKAHEAD_LYAPUNOV` | `lookahead_w3_s0_-10_s1_4` | NonnegStateCycleObstruction (`ALL_GAUGE_POTENTIALS`) | `bb2b5a7d` | De Bruijn 3-bit state graph admits non-negative closed cycle with exact rational sum 3/10 >= 0; by Farkas/chainSum telescoping, NO gauge potential phi can make all edges strictly negative. |
| `MR-01048` | `LOCAL_LOOKAHEAD_LYAPUNOV` | `lookahead_w3_s0_-10_s1_6` | NonnegStateCycleObstruction (`ALL_GAUGE_POTENTIALS`) | `2199d846` | De Bruijn 3-bit state graph admits non-negative closed cycle with exact rational sum 1/2 >= 0; by Farkas/chainSum telescoping, NO gauge potential phi can make all edges strictly negative. |
| `MR-01049` | `LOCAL_LOOKAHEAD_LYAPUNOV` | `lookahead_w3_s0_-8_s1_4` | NonnegStateCycleObstruction (`ALL_GAUGE_POTENTIALS`) | `50c57249` | De Bruijn 3-bit state graph admits non-negative closed cycle with exact rational sum 3/10 >= 0; by Farkas/chainSum telescoping, NO gauge potential phi can make all edges strictly negative. |
| `MR-01050` | `LOCAL_LOOKAHEAD_LYAPUNOV` | `lookahead_w3_s0_-8_s1_6` | NonnegStateCycleObstruction (`ALL_GAUGE_POTENTIALS`) | `132c722b` | De Bruijn 3-bit state graph admits non-negative closed cycle with exact rational sum 1/2 >= 0; by Farkas/chainSum telescoping, NO gauge potential phi can make all edges strictly negative. |
| `MR-01051` | `LOCAL_LOOKAHEAD_LYAPUNOV` | `lookahead_w4_s0_-10_s1_4` | NonnegStateCycleObstruction (`ALL_GAUGE_POTENTIALS`) | `ab068081` | De Bruijn 4-bit state graph admits non-negative closed cycle with exact rational sum 3/5 >= 0; by Farkas/chainSum telescoping, NO gauge potential phi can make all edges strictly negative. |
| `MR-01052` | `LOCAL_LOOKAHEAD_LYAPUNOV` | `lookahead_w4_s0_-10_s1_6` | NonnegStateCycleObstruction (`ALL_GAUGE_POTENTIALS`) | `682f4211` | De Bruijn 4-bit state graph admits non-negative closed cycle with exact rational sum 3/5 >= 0; by Farkas/chainSum telescoping, NO gauge potential phi can make all edges strictly negative. |
| `MR-01053` | `LOCAL_LOOKAHEAD_LYAPUNOV` | `lookahead_w4_s0_-8_s1_4` | NonnegStateCycleObstruction (`ALL_GAUGE_POTENTIALS`) | `dc711650` | De Bruijn 4-bit state graph admits non-negative closed cycle with exact rational sum 3/5 >= 0; by Farkas/chainSum telescoping, NO gauge potential phi can make all edges strictly negative. |
| `MR-01054` | `LOCAL_LOOKAHEAD_LYAPUNOV` | `lookahead_w4_s0_-8_s1_6` | NonnegStateCycleObstruction (`ALL_GAUGE_POTENTIALS`) | `b87cd430` | De Bruijn 4-bit state graph admits non-negative closed cycle with exact rational sum 3/5 >= 0; by Farkas/chainSum telescoping, NO gauge potential phi can make all edges strictly negative. |

## Genuine Candidates Surviving All 4 Gates

| Family | Ansatz Class | Sig (8 hex) | Survival Diagnostic |
| :--- | :--- | :--- | :--- |
| `VOCAB_PROJECTION` | `vocab_phi_plus1_carry_sign__multi_prime_crt` | `ed6cdafa` | No exact twin collision or d<=3 convex-hull overlap across 14 valid vs 8 foil points. |
| `CARRY_DIGIT_POTENTIAL` | `carry_exact_plus1_carry_deficit` | `34fd72d7` | Exact +1 carry deficit s_2(n)+s_2(n+1)-s_2(3n+1) >= 0 holds across all 2656 Tier-1/Tier-2 probes and separates F1. |
| `MODULUS_CONGRUENCE` | `congruence_full_multi_prime_crt_D` | `b8d1bf8c` | Multi-prime CRT cocycle obstruction blocks every F3 Z_{(6)} ghost via primes q / D. |
| `W2_RENORM_QUOTIENT` | `w2_boundary_floor_V_to_U_1_0_ge_224` | `f35ecd00` | Universal compressed boundary congruence floor q >= 224 holds for ALL mixed {11010,110}^N cycles and closes 585/592 subcritical slices. |
| `W2_RENORM_QUOTIENT` | `w2_boundary_floor_U_to_V_0_1_ge_160` | `22f7cb71` | Universal compressed boundary congruence floor q >= 160 holds for ALL mixed {11010,110}^N cycles and closes 580/592 subcritical slices. |
| `W2_RENORM_QUOTIENT` | `w2_coprime_pigeonhole_mult_1_1` | `c7fe3642` | Universal coprime rotation-injectivity pigeonhole floor max Q_j >= N*D closes 324/362 coprime subcritical slices. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp-1_v3n-1_cr0_ge_-2` | `14ff1788` | Tight sign-mixed carry-valuation inequality >= -2 holds across all 2641 Tier-2 probes with 280 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp-1_v3n-1_cr1_ge_-1` | `64865d39` | Tight sign-mixed carry-valuation inequality >= -1 holds across all 2641 Tier-2 probes with 181 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp-1_v3n0_cr-1_eq_-1` | `5fe03580` | Exact universal Syracuse carry-valuation identity == -1 verified across all 2641 Tier-2 odd/Mersenne/sparse probes. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp-1_v3n0_cr-1_ge_-1` | `75360d5d` | Tight sign-mixed carry-valuation inequality >= -1 holds across all 2641 Tier-2 probes with 2641 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp-1_v3n0_cr0_ge_0` | `8e0bba21` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 438 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp-1_v3n0_cr1_ge_1` | `086b53b2` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 438 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp-1_v3n1_cr-1_ge_0` | `90cf0b65` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 1310 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp-1_v3n1_cr0_ge_1` | `1bab9e56` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 257 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp0_v3n-2_cr1_ge_-2` | `39a263b6` | Tight sign-mixed carry-valuation inequality >= -2 holds across all 2641 Tier-2 probes with 280 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp0_v3n-1_cr0_ge_-1` | `152f36d1` | Tight sign-mixed carry-valuation inequality >= -1 holds across all 2641 Tier-2 probes with 280 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp0_v3n-1_cr1_ge_0` | `99391eac` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 181 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp0_v3n-1_cr2_ge_1` | `c346450b` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 181 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp0_v3n0_cr-1_ge_0` | `f88ea158` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 1331 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp0_v3n0_cr0_ge_1` | `91aee515` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 181 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp1_v3n-1_cr0_ge_0` | `15395823` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 280 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp1_v3n-1_cr1_ge_1` | `f3fd56bb` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 181 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp1_v3n0_cr-1_ge_1` | `deeb60d5` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 1331 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc0_vnp0_v3n-1_cr1_ge_-1` | `4a51db36` | Tight sign-mixed carry-valuation inequality >= -1 holds across all 2641 Tier-2 probes with 280 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc0_vnp0_v3n-1_cr2_ge_0` | `15d44359` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 181 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc0_vnp1_v3n-2_cr2_ge_-1` | `aaf48ede` | Tight sign-mixed carry-valuation inequality >= -1 holds across all 2641 Tier-2 probes with 280 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc0_vnp1_v3n-1_cr1_ge_0` | `0f23ab2f` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 280 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc0_vnp1_v3n-1_cr2_ge_1` | `76f5310a` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 181 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc1_vnp-1_v3n-2_cr2_ge_-1` | `f6482132` | Tight sign-mixed carry-valuation inequality >= -1 holds across all 2641 Tier-2 probes with 56 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc1_vnp-1_v3n-1_cr1_ge_0` | `030d20fa` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 110 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc1_vnp-1_v3n-1_cr2_ge_1` | `58c00643` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 108 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc1_vnp-1_v3n0_cr1_ge_1` | `6c438e52` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 54 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc1_vnp-1_v3n1_cr0_ge_1` | `d2cc78e3` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 54 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc1_vnp0_v3n-2_cr2_ge_0` | `28ff29ad` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 56 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc1_vnp0_v3n-1_cr1_ge_1` | `47cbc457` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 56 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc1_vnp0_v3n1_cr-1_ge_-3` | `ea1257f7` | Tight sign-mixed carry-valuation inequality >= -3 holds across all 2641 Tier-2 probes with 1 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc1_vnp1_v3n-2_cr2_ge_1` | `f5061bdc` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 56 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc1_vnp1_v3n1_cr-1_ge_-1` | `b11fea42` | Tight sign-mixed carry-valuation inequality >= -1 holds across all 2641 Tier-2 probes with 2 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc2_vnp-1_v3n-2_cr1_ge_-2` | `ff3d7d06` | Tight sign-mixed carry-valuation inequality >= -2 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc2_vnp-1_v3n-1_cr0_ge_-1` | `6db999f5` | Tight sign-mixed carry-valuation inequality >= -1 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc2_vnp-1_v3n0_cr-1_ge_0` | `ddc624a1` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc2_vnp0_v3n-2_cr1_ge_-1` | `4987e62c` | Tight sign-mixed carry-valuation inequality >= -1 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc2_vnp0_v3n-1_cr0_ge_0` | `139beed3` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc2_vnp0_v3n0_cr-1_ge_1` | `549af635` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc2_vnp1_v3n-2_cr1_ge_0` | `f4930bd5` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc2_vnp1_v3n-1_cr0_ge_1` | `d4356142` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc-2_vnp1_v3n0_cr1_ge_1` | `bb1a908d` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 2641 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc-1_vnp0_v3n-1_cr2_ge_1` | `23cd18c4` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 110 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc-1_vnp0_v3n0_cr1_ge_1` | `747c1677` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 54 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc-1_vnp0_v3n1_cr0_ge_-4` | `79cd6155` | Tight sign-mixed carry-valuation inequality >= -4 holds across all 2641 Tier-2 probes with 1 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc-1_vnp1_v3n1_cr0_ge_-2` | `4424f268` | Tight sign-mixed carry-valuation inequality >= -2 holds across all 2641 Tier-2 probes with 1 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc0_vnp-1_v3n-2_cr2_ge_-2` | `f033c464` | Tight sign-mixed carry-valuation inequality >= -2 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc0_vnp-1_v3n-1_cr1_ge_-1` | `85cdbe81` | Tight sign-mixed carry-valuation inequality >= -1 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc0_vnp-1_v3n-1_cr2_ge_1` | `84c89f19` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 54 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc0_vnp-1_v3n0_cr0_ge_0` | `ffe4817d` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 107 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc0_vnp-1_v3n0_cr1_ge_1` | `6b20550a` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 54 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc0_vnp-1_v3n1_cr0_ge_1` | `9a9a63bf` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 79 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc0_vnp0_v3n-2_cr2_ge_-1` | `d76cafd2` | Tight sign-mixed carry-valuation inequality >= -1 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc0_vnp0_v3n-1_cr1_ge_0` | `54a3f18a` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc0_vnp1_v3n-2_cr2_ge_0` | `78571050` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc0_vnp1_v3n-1_cr1_ge_1` | `81e82b40` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc1_vnp-1_v3n-1_cr1_ge_1` | `e01513b2` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 2 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc1_vnp-1_v3n1_cr-1_ge_-3` | `7465a929` | Tight sign-mixed carry-valuation inequality >= -3 holds across all 2641 Tier-2 probes with 1 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc1_vnp0_v3n-2_cr2_ge_1` | `41e5c4f1` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 2 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc1_vnp0_v3n1_cr-1_ge_-1` | `145295fa` | Tight sign-mixed carry-valuation inequality >= -1 holds across all 2641 Tier-2 probes with 1 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc1_vnp1_v3n1_cr-1_ge_1` | `de208bbe` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 2 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc2_vnp-1_v3n-1_cr0_ge_0` | `7d0e3c76` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc2_vnp-1_v3n0_cr-1_ge_1` | `d7cf9d95` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc2_vnp0_v3n-2_cr1_ge_0` | `69acd958` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc2_vnp0_v3n-1_cr0_ge_1` | `60755549` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn2_wc-2_vnp0_v3n0_cr1_ge_1` | `6b13908c` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 107 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn2_wc-1_vnp-1_v3n0_cr1_ge_1` | `97ab1d11` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 54 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn2_wc-1_vnp-1_v3n1_cr0_ge_-4` | `342a0028` | Tight sign-mixed carry-valuation inequality >= -4 holds across all 2641 Tier-2 probes with 1 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn2_wc-1_vnp0_v3n1_cr0_ge_-2` | `1cd19336` | Tight sign-mixed carry-valuation inequality >= -2 holds across all 2641 Tier-2 probes with 1 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn2_wc-1_vnp1_v3n1_cr0_ge_0` | `c4b95e31` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 1 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn2_wc0_vnp-1_v3n-1_cr1_ge_0` | `b61ebaca` | Tight sign-mixed carry-valuation inequality >= 0 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn2_wc0_vnp-1_v3n0_cr0_ge_1` | `747afe53` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn2_wc0_vnp0_v3n-1_cr1_ge_1` | `63da4cdf` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn2_wc0_vnp1_v3n1_cr-1_ge_-4` | `1052599d` | Tight sign-mixed carry-valuation inequality >= -4 holds across all 2641 Tier-2 probes with 2 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn2_wc1_vnp-1_v3n1_cr-1_ge_-1` | `9587dbae` | Tight sign-mixed carry-valuation inequality >= -1 holds across all 2641 Tier-2 probes with 1 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn2_wc1_vnp0_v3n1_cr-1_ge_1` | `17887a69` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 1 tight equality witnesses. |
| `W2_SYRACUSE_CARRY` | `w2_carry_wn2_wc2_vnp-1_v3n-1_cr0_ge_1` | `de0d0cc8` | Tight sign-mixed carry-valuation inequality >= 1 holds across all 2641 Tier-2 probes with 28 tight equality witnesses. |
| `W2_PRIME_CRT` | `w2_dynamic_divisor_crt_P_dvd_D` | `9a9bf18c` | Dynamic divisor-coupled CRT across all primes q >= 5 dividing D(w) bypasses fixed-prime Euler-totient barrier and blocks 243/243 F3 Z_{(6)} + Tier-2 slice ghosts. |

## Quarantined Heuristic Warnings (Sample of 12, Preserved for Non-Linear / Asymptotic Review)

| Family | Ansatz Class | Sig (8 hex) | Multi-Scale Empirical Diagnostic |
| :--- | :--- | :--- | :--- |
| `W2_RENORM_QUOTIENT` | `w2_boundary_floor_V_to_U_1_0_ge_100` | `f35ecd00` | Subsumed slack boundary floor (100 < sharp universal floor 224). |
| `W2_RENORM_QUOTIENT` | `w2_boundary_floor_V_to_U_1_0_ge_101` | `f35ecd00` | Subsumed slack boundary floor (101 < sharp universal floor 224). |
| `W2_RENORM_QUOTIENT` | `w2_boundary_floor_V_to_U_1_0_ge_102` | `f35ecd00` | Subsumed slack boundary floor (102 < sharp universal floor 224). |
| `W2_RENORM_QUOTIENT` | `w2_boundary_floor_V_to_U_1_0_ge_103` | `f35ecd00` | Subsumed slack boundary floor (103 < sharp universal floor 224). |
| `W2_RENORM_QUOTIENT` | `w2_boundary_floor_V_to_U_1_0_ge_104` | `f35ecd00` | Subsumed slack boundary floor (104 < sharp universal floor 224). |
| `W2_RENORM_QUOTIENT` | `w2_boundary_floor_V_to_U_1_0_ge_105` | `f35ecd00` | Subsumed slack boundary floor (105 < sharp universal floor 224). |
| `W2_RENORM_QUOTIENT` | `w2_boundary_floor_V_to_U_1_0_ge_106` | `f35ecd00` | Subsumed slack boundary floor (106 < sharp universal floor 224). |
| `W2_RENORM_QUOTIENT` | `w2_boundary_floor_V_to_U_1_0_ge_107` | `f35ecd00` | Subsumed slack boundary floor (107 < sharp universal floor 224). |
| `W2_RENORM_QUOTIENT` | `w2_boundary_floor_V_to_U_1_0_ge_108` | `f35ecd00` | Subsumed slack boundary floor (108 < sharp universal floor 224). |
| `W2_RENORM_QUOTIENT` | `w2_boundary_floor_V_to_U_1_0_ge_109` | `f35ecd00` | Subsumed slack boundary floor (109 < sharp universal floor 224). |
| `W2_RENORM_QUOTIENT` | `w2_boundary_floor_V_to_U_1_0_ge_110` | `f35ecd00` | Subsumed slack boundary floor (110 < sharp universal floor 224). |
| `W2_RENORM_QUOTIENT` | `w2_boundary_floor_V_to_U_1_0_ge_111` | `f35ecd00` | Subsumed slack boundary floor (111 < sharp universal floor 224). |

<!-- APAF Bioinformatics | MASS_FAILED_INVARIANT_REGISTRY.md | Approved | 2026-12-03 -->
