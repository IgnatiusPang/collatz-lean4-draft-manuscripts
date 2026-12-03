# Wave-2 Statistical Survivor Leaderboard (`rust_sieve v0.2`)

Pre-conditioned Wave-2 screening funnel across `26880` total candidates (`769 ms` parallel Rayon wall-clock time). Conical and semantic collapsing distilled `83` raw survivors into `10` algebraically independent basis classes (`73` subsumed/excluded).

## Family Hit-Frequency Statistics

| Family | Candidates Screened | Tier-2 Survivors | Empirical Hit Rate |
| :--- | ---: | ---: | ---: |
| `CARRY_DIGIT_POTENTIAL` | `300` | `1` | `0.3333%` |
| `LOCAL_LOOKAHEAD_LYAPUNOV` | `12` | `0` | `0.0000%` |
| `MODULUS_CONGRUENCE` | `204` | `1` | `0.4902%` |
| `SHIFT_LATTICE_STENCIL` | `351` | `0` | `0.0000%` |
| `VOCAB_PROJECTION` | `197` | `1` | `0.5076%` |
| `W2_PRIME_CRT` | `6904` | `1` | `0.0145%` |
| `W2_RENORM_QUOTIENT` | `9021` | `3` | `0.0333%` |
| `W2_SYRACUSE_CARRY` | `10140` | `76` | `0.7495%` |

## Independent Survivor Basis (Disguised Duplicates & Conical Corollaries Collapsed)

| Basis # | Family | Ansatz Class | Equiv Class Size | MDL | Tier-2 Probes | Score | Claim Hash | Collatz Target | Lean 4 Promotion |
| ---: | :--- | :--- | ---: | ---: | ---: | ---: | :--- | :--- | :--- |
| `1` | `W2_RENORM_QUOTIENT` | `w2_boundary_floor_V_to_U_1_0_ge_224` | `1` | `2` | `592` | `1.5294` | `66bb464c7e9d5ec0` | Problem I: Cycle Exclusion ({11010,110}^N compressed quotient) | Phase 3 Target: RenormQuotientBoundaryFloor.lean |
| `2` | `W2_RENORM_QUOTIENT` | `w2_boundary_floor_U_to_V_0_1_ge_160` | `1` | `2` | `592` | `1.5229` | `7cd6709e92e84162` | Problem I: Cycle Exclusion ({11010,110}^N compressed quotient) | Phase 3 Target: RenormQuotientBoundaryFloor.lean |
| `3` | `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc0_vnp0_v3n-1_cr1_ge_-1` | `2` | `3` | `2641` | `1.4828` | `b6082207792c88ba` | Problem II: Syracuse Carry Conservation & Halving Budget | Phase 3 Target: SyracuseCarryConservation.lean |
| `4` | `W2_RENORM_QUOTIENT` | `w2_coprime_pigeonhole_mult_1_1` | `1` | `2` | `362` | `1.4577` | `8a1eb8f2223b0534` | Problem I: Cycle Exclusion (coprime rotation pigeonhole) | Phase 3 Target: RenormQuotientBoundaryFloor.lean |
| `5` | `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp-1_v3n0_cr-1_eq_-1` | `1` | `5` | `2641` | `1.3429` | `cd5a5d066427101e` | Problem II: Syracuse Carry Conservation & Halving Budget | Phase 3 Target: SyracuseCarryConservation.lean |
| `6` | `CARRY_DIGIT_POTENTIAL` | `carry_exact_plus1_carry_deficit` | `1` | `3` | `2641` | `1.2759` | `976a76bd4a2bcfe5` | Problem II: +1 Binary Carry Deficit | Validated in PostTaoBridge.CondEntropyCarryFlattening |
| `7` | `W2_PRIME_CRT` | `w2_dynamic_divisor_crt_P_dvd_D` | `2` | `2` | `243` | `1.2692` | `a649e42a481f47e8` | Problem I: Dynamic Divisor-Coupled CRT Cycle Exclusion | Phase 3 Target: FixedPrimeSetBarrier.lean |
| `8` | `VOCAB_PROJECTION` | `vocab_phi_plus1_carry_sign__multi_prime_crt` | `1` | `3` | `8` | `1.1379` | `5f57bab1cb3e2721` | Meta-Criterion: Sign-Sensitive + Multi-Prime Vocabulary | Meta-Verified in Soundness.lean |
| `9` | `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc0_vnp-1_v3n0_cr0_ge_0` | `2` | `3` | `2641` | `0.8621` | `fddfb724f80c5dce` | Problem II: Syracuse Carry Conservation & Halving Budget | Derived Algebraic Corollary (subsumed by W2-B1 + W2-B2) |
| `10` | `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc1_vnp-1_v3n-1_cr1_ge_0` | `2` | `5` | `2641` | `0.7143` | `e8bd0eb16decbeb4` | Problem II: Syracuse Carry Conservation & Halving Budget | Derived Algebraic Corollary (subsumed by W2-B1 + W2-B2) |

## Collapsed Corollaries & Extended-F4 Exclusions (Sample of 15 / 73)

| Raw Rank | Family | Ansatz Class | Claim Hash | Subsumption / Exclusion Proof |
| ---: | :--- | :--- | :--- | :--- |
| `8` | `MODULUS_CONGRUENCE` | `congruence_full_multi_prime_crt_D` | `a649e42a481f47e8` | Exact semantic claim equivalent of w2_dynamic_divisor_crt_P_dvd_D |
| `10` | `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp-1_v3n-1_cr0_ge_-2` | `b6082207792c88ba` | Disguised W2-B1-shifted equivalent of w2_carry_wn0_wc0_vnp0_v3n-1_cr1_ge_-1 |
| `12` | `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp0_v3n0_cr0_ge_1` | `a821681669209bce` | Conical corollary of W2-B1 + odd positivity |
| `13` | `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc0_vnp0_v3n-1_cr2_ge_0` | `bdf1129a7ad55cdc` | Conical corollary of W2-B2 + odd positivity |
| `14` | `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc0_vnp1_v3n-1_cr1_ge_0` | `e3faeaf50dfd7f51` | Conical corollary of W2-B2 + odd positivity |
| `15` | `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc1_vnp-1_v3n0_cr1_ge_1` | `6c24371508f29eb8` | Conical corollary of 1/2*B_halv(s2_T>=v2) + odd positivity |
| `16` | `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc1_vnp-1_v3n1_cr0_ge_1` | `cb5ee85e9aa6cee6` | Conical corollary of 1/2*B_halv(s2_T>=v2) + odd positivity |
| `17` | `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc1_vnp0_v3n-1_cr1_ge_1` | `9177d0f1c5d34be4` | Conical corollary of W2-B2 + odd positivity |
| `18` | `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc1_vnp0_v3n1_cr-1_ge_-3` | `94bf74f96b5d59c2` | Excluded from basis: falsified on extended F4 sparse alternating probe n = 44739243 |
| `19` | `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc2_vnp0_v3n-1_cr0_ge_0` | `9e23a4babe6e1e54` | Conical corollary of W2-B2 + B_halv(s2_T>=v2) + odd positivity |
| `20` | `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc2_vnp0_v3n0_cr-1_ge_1` | `311d0a6ce91a9909` | Conical corollary of B_halv(s2_T>=v2) + odd positivity |
| `21` | `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc-1_vnp0_v3n0_cr1_ge_1` | `2e7c97c1b60557b3` | Conical corollary of 1/2*B_halv(s2_T>=v2) + odd positivity |
| `22` | `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc-1_vnp0_v3n1_cr0_ge_-4` | `571e95301e7ad287` | Excluded from basis: falsified on extended F4 sparse alternating probe n = 44739243 |
| `23` | `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc0_vnp-1_v3n0_cr1_ge_1` | `2e7c97c1b60557b3` | Conical corollary of B_halv(s2_T>=v2) + odd positivity |
| `24` | `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc0_vnp-1_v3n1_cr0_ge_1` | `1b073b562ffcedc4` | Conical corollary of B_halv(s2_T>=v2) + odd positivity |

## Ranked Survivor Leaderboard (Top 15 Raw by `(1 + gain) / (1 + 0.15 * MDL)`)

| Rank | Family | Ansatz Class | Tier-2 Probes | MDL | Gain | Score | Collatz Target | Lean 4 Promotion |
| ---: | :--- | :--- | ---: | ---: | ---: | ---: | :--- | :--- |
| `1` | `W2_RENORM_QUOTIENT` | `w2_boundary_floor_V_to_U_1_0_ge_224` | `592` | `2` | `0.9882` | `1.5294` | Problem I: Cycle Exclusion ({11010,110}^N compressed quotient) | Phase 3 Target: RenormQuotientBoundaryFloor.lean |
| `2` | `W2_RENORM_QUOTIENT` | `w2_boundary_floor_U_to_V_0_1_ge_160` | `592` | `2` | `0.9797` | `1.5229` | Problem I: Cycle Exclusion ({11010,110}^N compressed quotient) | Phase 3 Target: RenormQuotientBoundaryFloor.lean |
| `3` | `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc0_vnp0_v3n-1_cr1_ge_-1` | `2641` | `3` | `1.1500` | `1.4828` | Problem II: Syracuse Carry Conservation & Halving Budget | Phase 3 Target: SyracuseCarryConservation.lean |
| `4` | `W2_RENORM_QUOTIENT` | `w2_coprime_pigeonhole_mult_1_1` | `362` | `2` | `0.8950` | `1.4577` | Problem I: Cycle Exclusion (coprime rotation pigeonhole) | Phase 3 Target: RenormQuotientBoundaryFloor.lean |
| `5` | `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp-1_v3n0_cr-1_eq_-1` | `2641` | `5` | `1.3500` | `1.3429` | Problem II: Syracuse Carry Conservation & Halving Budget | Phase 3 Target: SyracuseCarryConservation.lean |
| `6` | `CARRY_DIGIT_POTENTIAL` | `carry_exact_plus1_carry_deficit` | `2641` | `3` | `0.8500` | `1.2759` | Problem II: +1 Binary Carry Deficit | Validated in PostTaoBridge.CondEntropyCarryFlattening |
| `7` | `W2_PRIME_CRT` | `w2_dynamic_divisor_crt_P_dvd_D` | `243` | `2` | `0.6500` | `1.2692` | Problem I: Dynamic Divisor-Coupled CRT Cycle Exclusion | Phase 3 Target: FixedPrimeSetBarrier.lean |
| `8` | `MODULUS_CONGRUENCE` | `congruence_full_multi_prime_crt_D` | `592` | `3` | `0.7000` | `1.1724` | Problem I: Multi-Prime CRT Cocycle | Validated in CollatzAnalytic.MultiPrimeTransferExclusion |
| `9` | `VOCAB_PROJECTION` | `vocab_phi_plus1_carry_sign__multi_prime_crt` | `8` | `3` | `0.6500` | `1.1379` | Meta-Criterion: Sign-Sensitive + Multi-Prime Vocabulary | Meta-Verified in Soundness.lean |
| `10` | `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp-1_v3n-1_cr0_ge_-2` | `2641` | `6` | `0.8500` | `0.9737` | Problem II: Syracuse Carry Conservation & Halving Budget | Phase 3 Target: SyracuseCarryConservation.lean |
| `11` | `W2_SYRACUSE_CARRY` | `w2_carry_wn1_wc0_vnp-1_v3n0_cr0_ge_0` | `2641` | `3` | `0.2500` | `0.8621` | Problem II: Syracuse Carry Conservation & Halving Budget | Derived Algebraic Corollary (subsumed by W2-B1 + W2-B2) |
| `12` | `W2_SYRACUSE_CARRY` | `w2_carry_wn-1_wc2_vnp0_v3n0_cr0_ge_1` | `2641` | `4` | `0.2500` | `0.7813` | Problem II: Syracuse Carry Conservation & Halving Budget | Derived Algebraic Corollary (subsumed by W2-B1 + W2-B2) |
| `13` | `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc0_vnp0_v3n-1_cr2_ge_0` | `2641` | `4` | `0.2500` | `0.7813` | Problem II: Syracuse Carry Conservation & Halving Budget | Derived Algebraic Corollary (subsumed by W2-B1 + W2-B2) |
| `14` | `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc0_vnp1_v3n-1_cr1_ge_0` | `2641` | `4` | `0.2500` | `0.7813` | Problem II: Syracuse Carry Conservation & Halving Budget | Derived Algebraic Corollary (subsumed by W2-B1 + W2-B2) |
| `15` | `W2_SYRACUSE_CARRY` | `w2_carry_wn0_wc1_vnp-1_v3n0_cr1_ge_1` | `2641` | `4` | `0.2500` | `0.7813` | Problem II: Syracuse Carry Conservation & Halving Budget | Derived Algebraic Corollary (subsumed by W2-B1 + W2-B2) |

<!-- APAF Bioinformatics | WAVE2_LEADERBOARD.md | Approved | 2026-12-03 -->
