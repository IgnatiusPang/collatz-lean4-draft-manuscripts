# Post-`#615` Formal and Computational Collatz Barrier Atlas (`DE-0248` to `DE-0289`)

**Date:** `2026-12-21`  
**Sequel to:** [`WALL1_BARRIER_ATLAS_DE0001_DE0247.md`](WALL1_BARRIER_ATLAS_DE0001_DE0247.md) (preserved untouched at `v1.33.0`)  
**Master Dead-End Catalogue:** [`../../../collatz_lean/notes/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md`](../../../collatz_lean/notes/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md) (synchronised byte-identically with `../collatz-lean4-draft-hidden/invariant-discovery-lab/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md`, `1,797` lines, `DE = 289`)  
**Verified Lean `v4.36.0` Frontier (Untouched):** `838` kernel-verified declarations (`615` in `stern-brocot-delta2-cycles/lean4/` + `223` in `post-tao-density-bridge/lean4/`), zero `sorryAx`, zero `Lean.ofReduceBool`.  
**Honest Closure Flag:** `collatz_conjecture_closed = False`.

> **Scope note:** This atlas synthesises all `42` post-`#594` / post-`#615` barrier and falsification entries (`DE-0248` to `DE-0289`), including the `11`-round rapid-triage campaign (`DE-0279` to `DE-0289`), the post-`#615` four-track probe (`DE-0275`), and three external-mine clean-room evaluations (`DE-0276` to `DE-0278`). Every probe certified `exact_viols = 0` on its exact algebraic identities, and **`0 / 11` rounds** survived full-scale multi-horizon and adversarial foil auditing.

---

## 1. Machine-Checked Lean 4 Frontier (`#594` to `#615`)

By `wu_horizon_record_floor_collatz_reduction` (`#594`) and `wu_horizon_aperiodic_strict_ballot_collatz_reduction` (`#596`), paired with `#550` and finite checks below $X_0$, the full Collatz conjecture reduces unconditionally to one aperiodic record-floor lower bound on the strict-ballot tree $\mathcal{C}_L^{\mathrm{aper}}$:

$$\exists L_0 \in \mathbb{N},\ \forall L \ge L_0,\ \forall w \in \mathcal{C}_L^{\mathrm{aper}},\quad 3 z_L^{+1}(w) > C_9 (L + 1)^{10}.$$

Key formal barrier anchors already proved unconditionally (`0` axioms) in `stern-brocot-delta2-cycles/lean4/`:

- **`#595` (`L4TwinParallelogramAndSingleSliceMellinCore.lean`):** Cleared `96.322%` ($\mu_B$) and `96.374%` ($H_{B,m}$) at $\delta = 0.06$, leaving an unsigned `g_4 = 0` Cauchy-Schwarz ceiling at `96.693%` (`90.92%` of headroom exhausted).
- **`#598` (`SubspaceNonDegeneracyAndSuperlogZeroRunCore.lean`):** `0`-axiom `2`-adic peeling non-degeneracy discharging $k(L)/\log L \to \infty$ under Schlickewei; leaves linear Regime-B short runs ($k \approx 0.241 L$, `h_min = 2`).
- **`#610` to `#613`:** Zero-dimension exceptional spectrum `E_L^{free}` ($2^{o(L)}$, `#610`), tilted ballot measures and fixed-$K$ short-interval translate equidistribution (`#611`), cross-adelic $\mathbb{R}/\mathbb{Z} \times \mathbb{Z}/3^k\mathbb{Z}$ equidistribution and the **universal Poisson translation-variance floor** $\mu(1 - \mu) \le \mathrm{winVar}$ (`#612`), and full odd-profinite $\mathbb{R}/\mathbb{Z} \times \mathbb{Z}/q\mathbb{Z}$ plus post-horizon future-parity equidistribution (`#613`).
- **`#614` (`UnconditionalZ3ProfiniteOutputAndReflectionBarrierCore.lean`):** Growing codimension $K(L) = \lfloor c_1 \log L / \log\log L \rfloor$ and odd modulus $Q(L) = \lfloor \exp(c_2 \log L / \log\log L) \rfloor$, coprime-to-`3` `z3Output` equidistribution, and the **origin-anchored Re/Im Fourier reflection barrier** ($1^L \in \mathcal{C}_L$ forces $-\sum_{r \neq 0} \operatorname{Im}\widehat{W}(r)\operatorname{Im}\widehat{\mu}(r) \ge \mu(1^L)/2 > 0$).
- **`#615` (`UnconditionalTreeExcisionLaplaceMalliavinAndSubshiftCore.lean`):** Exact `1^j 0 *` excision preserving `[1, 2^K - 1)`, **arbitrary-signed-real `50/50` Re/Im Parseval equipartition**, one-sided Tree Laplace free/pruned recursion and exact `t = B` bilinear tree split, all-shell Malliavin parity-wave identities, and `00`-free supercritical exponential boundary-spike decay ($\le C (39/40)^L$).

---

## 2. Taxonomic Summary of `DE-0248` to `DE-0289`

### 2.1 Pre-Triage Post-`#594` Campaigns (`DE-0248` to `DE-0274`, `27` Entries)

| Range | Target / Sub-Wall | Summary of Killed Mechanisms |
| :--- | :--- | :--- |
| `DE-0248`--`DE-0250` | Baby A / C / Krasikov | Real-Mellin Karp dual phantoms (`no_int = 1.1706`), fixed-fugacity `1^{S-1}0` blow-up (`w_1 = 1.8282`), `s = 2` Hasse jets & deg-`2,3` Hermite-Padé full rank |
| `DE-0251`--`DE-0256` | Baby A / B / C | Top-`3.63%` composite `a * 3^v` halo (`cs_off = 9.583`), Regime-B `h_min = 2` collapse (`log2_coll = +6.08..+17.80`), `d = 1..3` run-pair elimination vacuity, raw MITM singular values |
| `DE-0257` | Baby B (Pascal) | Coherent $D$-step Pascal physical supermartingale multi-streak re-entry leak (`Branch B`) |
| `DE-0258`--`DE-0266` | Sub-wall A / B / C | Mellin $L^p \times L^{p'}$ ceiling, actual-$\mathcal{C}_L$ unsigned Mellin CS divergence (`1.64 -> 13.84` by `L = 16`), sibling/mod-3/corridor overlap |
| `DE-0267`--`DE-0273` | Sub-wall A / B / C | Permanent boundary spikes `3^{m_0 - O(1)}` to `L = 801`, `P_L +- P_{L,alt}` spike amplification, `2 x 2` monoid commutators, `D = 1..4` real-Mellin prefix mirages, `r_j in {1, 2}` Bézout overlap, subcritical `theta < 1` degradation, `mod 18` bounce overlap |
| `DE-0274` | `#615` Companion | Arbitrary-signed-real `50/50` equipartition, Gaussian `3`-pole CS blow-up (`6.82 -> 61.39`), `t = B` unsigned split parity, `B = 16 -> 18` `bd_even` reversion, `000`-free persistent spikes |

### 2.2 Post-`#615` Four-Track, External Mines, & Rounds 1 to 11 (`DE-0275` to `DE-0289`, `15` Entries)

| DE ID | Batch / Module | Sub-Wall / Baby | Exact Identities Certified | Full-Scale Kill Mechanism |
| :--- | :--- | :--- | :--- | :--- |
| `DE-0275` | `post615` (`post615_rapid_triage_tracks.py`) | A/B/C | `exact_viols = 0`, `rho* = 0.0956425305` | Real Laplace lacks `+1` drift deficit; `k_00` pinch overlaps; excised rays full rank (`nullity = 0`); `J = -0.45` is `c mod 8 == 1` (`r = 1`) artefact |
| `DE-0276` | `external-mines` E1 (`external_mines_engines.py`) | B / B | `exact_viols = 0`, `mod4` identity OK | `openai/math` `179` `(1+i)`-adic `C_4 x C_{q_0}` ratios collapse at `q_0 = 3` and overlap `3x-1` at `q_0 = 15, 21` (`0.351` vs `0.356`) |
| `DE-0277` | `external-mines` E2 (`external_mines_engines.py`) | A / A | `exact_viols = 0` | `openai/math` `385d` Theorem 2.1 height `lhs/rhs` drops `0.249 -> 0.105` across `k = 14..36` and overlaps foils (`0.082..0.126`) |
| `DE-0278` | `external-mines` E3 (`external_mines_engines.py`) | A/C | `exact_viols = 0`, `B(B*)^T == I` | `lattices/` P3 dual Gaussian `cos` is Foil-1a symmetric (`err = 0.0`); `229b` `L^3` capacity tracks only Kesten-Stigum `d_eff lambda^2 = 1` |
| `DE-0279` | `round01` (`round01_inhomog_cvp_cone.py`) | C / C | `exact_viols = 0`, exact `Fraction` Babai | `+W/2` offset breaks reflection (`Foil 1a > 0`), yet champions (`0.48..1.33`) span foils (`0.58..1.03`); `R01-CONE-SIB` flips sign at `L = 13..16` |
| `DE-0280` | `round02` (`round02_carry_automaton_hmin2.py`) | C / A | `exact_viols = 0`, Mealy `Z_2 x Z_3` | `k = 4..8` Rauzy graphs overlap across `c` (DAGs at `k = 7, 8`); `CRT_eject = 0/256`; `k2_excess` tracks `pop2(|c|)` |
| `DE-0281` | `round03` (`round03_mahler_vanderput_2adic.py`) | B / B | `exact_viols = 0`, Kronecker/vdP/Newton | `M_top(f_L^{aper}) -> 2.000` random; single-channel gap collapses under `c^{-1} Z_L^{(c)}` (`4.33..4.43`); free-depth periodicity mirage |
| `DE-0282` | `round04` (`round04_nonlinear_gauss_bilinear.py`) | B / B | `exact_viols = 0`, FFT/cyclo `< 3.61e-16` | Pure `z^2`/`z_1 z_2` Foil-1a identical; complex-chirped `50/50` equipartition holds; `10x` `|B|` collapses under `c = -1`; `z_L y_L` matches Rayleigh noise |
| `DE-0283` | `round05` (`round05_ostrowski_carry_lock.py`) | C / A | `exact_viols = 0`, Christoffel through `q_7 = 306` | `uniform_q1` scales as `par / c = +0.260`; `q41`/`q53` match at `B = 81..87`; `+1.00 * L` carry offset is `2^L y_L == 0` triviality; tree slopes shrink |
| `DE-0284` | `round06` (`round06_mitm_groebner_snf.py`) | C / C | `exact_viols = 0`, `groebner`/Sylvester/SNF | Linear SNF universally `diag(1, 2^L, ...)`; exact-lock `tau/L` random (`0.0275` vs `0.0269`); `pos_root_frac` is `c`-polarity; Veronese drop is `w_0 = w_1 = 1` |
| `DE-0285` | `round07` (`round07_runlength_transfer_supermartingale.py`) | A / A | `exact_viols = 0`, 4-state `T(x,y,z_2,z_3,z_4)` | Pure-`z_3` cannot stabilise (`p_typ(no000) = 0.6184 < log_3 2`); adaptive tilts relocate pile-up to `h = H_0 + 2`; `I_W == 0.5*(mu(-W) - mu(W))` |
| `DE-0286` | `round08` (`round08_padic_lte_runpairs.py`) | C / A | `exact_viols = 0`, LTE `p in {5..19}` | `qtilde_j = q_j / c` invariance; `Foil 3` `c = 9` clones raw Legendre `1.0`; champions & deep `B = 81..86` foils overlap 100%; `C_L^{aper}` matches Haar-`Z_p` |
| `DE-0287` | `round09` (`round09_localtime_signed_flow_lp.py`) | C / A | `exact_viols = 0`, exact `Fraction` dual | Hybrid tube LPs stay `PhantomFeasible` (`~0.71` vs `m_min/L ~ 0.64`, `|pos - neg| <= 0.0053`, `cap_r: 0.28 -> 6.04`); exact-box `DualUnsat` is peak clipping |
| `DE-0288` | `round10` (`round10_biradix_cobham_hankel.py`) | C / C | `exact_viols = 0`, bit-sliced `GF(2)`/`GF(3)` | `sheet2 = sheet3 = 1.0000`; `Foil 3` shifts by `k_0 = v_3(c)`; `g3blk = 0` on `7/9` champions; `carry_mi` `KILLED_NULL`; `msb_mi` matches `Null R1`/`R2` |
| `DE-0289` | `round11` (`round11_complex_laplace_saddle.py`) | B / B | `exact_viols = 0`, `cauchy_err <= 2.87e-13` | `deform_over_lap` saves `< 0.001` vs vertical line & matches `Null_N2_shell`/single Dirac; pruned steps anti-contract (`q_c = 1.017..1.067 > 1`); `n_surv = 1` locks `mc = 1.000` |

---

## 3. Six Universal Post-`#615` Structural Obstructions & Anti-Mirage Laws

1. **Odd-`c` Multiplicative Scaling Covariance (`DE-0280`, `DE-0281`, `DE-0282`, `DE-0286`):** Every purely mod-$2^L$ or `Z_p` ($p \nmid c$) invariant transforms covariantly under odd $c$: $z_{\min}^{(c)}(W) \equiv c z_{\min}^{(+1)}(W) \pmod{2^{L+1}}$, $B_L^{(c)}(r, s) = B_L^{(+1)}(r c^2, s c)$, and $\tilde{q}_j = q_j / c$. Always test `c^{-1}` / `(r c^{-2}, s c^{-1})` rescaled foils and `Foil 3` (`c = 9, 27`, stripping $k_0 = v_3(c)$) before reading any `+1` vs `-1` gap.
2. **Generalised `50/50` Re/Im Equipartition, Main-Lobe Positivity, & Single-Survivor Phase Lock (`#615`, `DE-0282`, `DE-0289`):** Global `50/50` Parseval equipartition holds for **every** real or complex weight supported on $3 + 4\mathbb{Z}$ ($L \ge 3$). Moving off the real/imaginary axes onto complex Tree Laplace contours still fails: Fejér-vs-$e$ tightness saves `< 0.001` over the straight vertical line, pruned steps anti-contract (`q_c > 1`), real survivors keep `u_vert > 1`, and `n_surv = 1` locks `min_rel_mod_cont = 1.000`.
3. **Free-Depth Periodicity & Small-`L` / `neg > pos` Mirages (`DE-0279`, `DE-0281`, `DE-0284`, `DE-0286`, `DE-0288`):** At free depths $L \in \{6, 9, 11, 14\}$, `mod 2^{L-1}` periodicity and symmetric `1^K` excision produce artificial spikes/zeros unless matched against free-depth-preserving random nulls. At $L \le 14$, small-integer divisibility depletion and low-sample fluctuations repeatedly generated `SURVIVED` tags that reversed at $L = 15..18$ (and `R10-COBHAM-GF3-BLOCK-HANKEL` beat `rand_odd` while `neg_ap > pos_ap`; now surfaced directly via `TriageScoreRow.foil1a_margin_last`).
4. **Archimedean, Carry-Rearrangement, Resultant-Volume, & MSB Trivial Offsets (`DE-0283`, `DE-0284`, `DE-0288`):** Always subtract trivial structural baselines: centred Ostrowski carries (plus `par / c` and `B < 65` vs `B > 65` `zq` controls), `+1.00 * L` bottom-bit carries from `2^L y_L == 0 mod 2^L`, `~3.00 * L` strict-ballot resultant volume, forced `w_0 = w_1 = 1` Veronese prefix drops, and height-parity-matched `Null R1`/`R2` baselines for MSB bi-radix MI.
5. **Subcritical Pile-Up Relocation & Capacity-Diluted `F8` Phantoms (`DE-0285`, `DE-0287`):** No `r >= 3`-only penalty can stabilise `0000`-free (`p_typ(no000) = 0.618420 < log_3 2 = 0.630930`), height-adaptive tilts relocate pile-up to `h = H_0 + 2` at higher RN cost, and time-free compressed hybrid tube LPs stay `PhantomFeasible` (`~0.71`) as upper-band capacity dilution grows (`cap_r: 0.28 -> 6.04`). Always verify duals strictly in `Fraction` arithmetic and classify non-integer upper-bin flows as `PhantomFeasible`.
6. **What Remains Genuinely Open:** Closing the post-`#615` core still requires a fundamentally new exact algebraic cancellation that operates **globally** across either (a) linearly many (`~0.24 L`) short carry-coupled steps (`h_min = 2`) simultaneously without relying on time-free compressed capacities or local congruence tags, or (b) composite `a * 3^v` signed phases breaking both odd-`c` covariance and real-axis main-lobe positivity without passing through unsigned norms.

---

## 4. Formal Round 12 Lean 4 Promotion Go/No-Go Verdict

- **Positive Closure (`Side A`):** **NO-GO.** `0 / 11` rapid-triage rounds survived full-scale auditing; `collatz_conjecture_closed = False`.
- **New Lean Barrier Modules (`Side B`):** **NO-GO** (`collatz-anti-treadmill` Pattern `#9`). `#612`, `#614`, and `#615` already anchor the universal averaging, reflection, and `50/50` Parseval barriers inside the `838`-declaration (`615 + 223`) kernel-audited Lean 4 suite.
- **Reusable Infrastructure Retained:** All `13` post-`#615` / external-mine / Round 1 to 11 modules are now consolidated under `wall1_lab/round_triage_common.py` (`BaseRoundTriageAnalyzer`, `BaseSymbolicTriageEngine`, `POST615_ROUND_REGISTRY`), strictly zero-loop and `< 800` lines per file, providing `0`-violation algebraic verification and exact-dual utilities for future genuinely outside mathematical proposals.

<!-- APAF Bioinformatics | WALL1_POST615_BARRIER_ATLAS_DE0248_DE0289.md | Approved | 2026-12-21 -->
