---
name: collatz-disjoint-set-lab
description: >-
  Reusable zero-loop OOP workbench, 5-check Wall 3 Q1 paper-gate, ansatz-family sunset ledger,
  and < 2 s Stage-0 instant falsifier for the Wall 3 disjoint-set, p-adic Kirchhoff, and
  Krasikov-Lagarias Bellman view of Collatz. Enforces four-regime phase discrimination
  ((3, 1) and (5, s_*(5)) unfrozen vs. (3, 2) and (5, 1) frozen) and Pattern #18 sunset rules.
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-12-26 -->
<!-- apaf_approved: true -->
<!-- apaf_version: "2.3.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# Collatz Disjoint-Set & Wall 3 `Q1` Lab (`collatz-disjoint-set-lab`)

Use this skill alongside [`collatz-anti-treadmill`](../collatz-anti-treadmill/SKILL.md) and [`collatz-wall1-lab`](../collatz-wall1-lab/SKILL.md) for all Wall 3 disjoint-set, $p$-adic Kirchhoff, Krasikov-Lagarias Bellman, and `Q1` ($\rho_*(3, 1) = 1$) investigations. Full `#389..#671` module table and CLI index: [wall3_module_and_cli_index.md](./references/wall3_module_and_cli_index.md).

> [!WARNING]
> **Post-R15 `Pattern #18` Pause Rule:** **`13 / 18`** registered Wall 3 `Q1` ansatz families are **`RETIRED`** (`DE-0386..DE-0444`), and **`5`** sit at `1` kill each (`W3-R6A` `DE-0436`, `W3-R7A` `DE-0438`, `W3-R11` `DE-0441`, `W3-R15A` `DE-0445`, `W3-R15B` `DE-0446`). Do **not** open another incremental Wall 3 `Q1` or $\delta_B$ patch family. Re-open Wall 3 only for a qualitatively external paper-first mechanism that drops strictly below pointwise AM-GM, eliminates the $2^{(1 - \alpha) S}$ upper-$S$ tail non-circularly, or controls singular $w_B$ without `TV` or `KL`. Round `R15` retired/falsified `R15-A` (induced `S_0` Doob return kernel `P_{S_0}`, `DE-0445`), `R15-B` (`2`-point top-digit coupling `D_B^{top}`, `DE-0446`), and `R15-C` (`h_min = 2` integer-tube collision spectra, `DE-0447`), while banking **`PT #261`** (`OddCSmoothBiRadixCrtCore.lean`, `261/261` verified; `SB #672/#673` queued behind `con-ron`).

## 1. Deduplication & Retired `DE-0136..DE-0417` Guardrails

1. **Already proved unconditionally (do not re-prove):** `K_r` nilpotency, odd-`c` conjugacy, `#389` parity, and `DE-0136` corner growth (`#623..#628`); macro-chain and signed-weight step algebra (`#629..#633`); `mod 2^b` KL LP collapse (`#634`); Fekete spectral collapse and 4-way equivalence (`#638`); power scaling, strictness defect, Haar log-ratio, Doob `h`-transform, tower nilpotency, adjoint `M_B^{rev}`, Donsker-Varadhan zero-gap, truncated-geometric free-energy dichotomy, full-wrap policy independence, odometer valuation isometry, ultrametric Coifman-Fefferman, `hbase` discharge of `#668` Theorem `4c`, `(CV_0)/(WD_eps) => Q1` (`#653..#669`); rank-1 odometer pullback conjugacy, mod-$p^{M-1}$ shear, pure-Jensen no-go, Kahane-Peyriere duality, and `tau` gap lower bounds (`#670`, verified non-closing); and all-$\alpha \in (0, 1]$ uniform `[2/7, 11/7]` Tree-Doubling, concrete 2-branch cover $3(2^\alpha - 1) 2^{-6\alpha}$, sharpened parametric Coifman-Fefferman (`q > 1`, $\alpha_0^{\mathrm{sharp}} = 2^{-q'} C_{\mathrm{RH}}^{-1/(q - 1)}$, exact layer-cake exponent $q_0 < -\log(1 - \alpha_0) / \log(2 / c_{\mathrm{lo}})$), sharp $\theta = 1$ Jensen defect floor, and zero-constant `#657 + #658` shell conservation (`#671`, verified non-closing). Lean `#672` remains deferred.
2. **Pre-`Q1` retired routes (`DE-0107..DE-0385`):** Lower-boundary truncated Krasikov LPs (`DE-0107`), `c_0 / w^beta` for $\beta < 0.81$ (`DE-0109..DE-0111`), Stage 3 $Q_{B-1}$ Hamming/Cordoba ratios (`DE-0332`), 1-step negative-moment contractions and Wiener `L^1` bounds (`DE-0333`), finite-`m` `T_min^(m)` bumps (`DE-0334`), finite-cutoff dual-weighted truncation (`DE-0337`), macro/subshift starvation amplification (`DE-0339..DE-0340`), `mod 2^b` KL LP refinement (`DE-0345`), `Q_B` `L^2`-mixing escape (`DE-0349`), capped escape `< 0.84` (`DE-0352`), and `DE-0376..DE-0385` (pointwise $\alpha$-antitonicity, $\kappa_B$ collapse, top-`3` locality, `1`-step telescoping, pointwise two-shift dominance, additive digit-pair potentials, naive unique ergodicity, `Phi_B_opt`, factor-free Holder, singular finite-`B` eigenmeasures).
3. **Retired & active Wall 3 `Q1` ansatz families (`wall3_q1_family_ledger.json`, `Pattern #18`, `13 / 18` `RETIRED`, `5` active at `1` kill):**
   - `W3-Q1-Sinkhorn-BottomLifting-FixedHorizon` (`RETIRED`, `DE-0386..DE-0391`): Sinkhorn collapse, bottom-digit lifting, `m = B` horizon saturation, `q_spread` circularity (`#660` Thm 6), fixed-constant $\rho_B$ monotonicity vacuity, and Kakutani sibling geometric overclaim.
   - `W3-Q1-ParentRatio-SiblingDecoupling` (`RETIRED`, `DE-0392..DE-0395`): `W(r_star) * avg_parent_ratio(r_star) -> 1` `Pattern #8` tautology, 2-sibling and stride/cousin Laplace decoupling failures, and unrestricted `sup_r TV -> 0` corner hijack.
   - `W3-Q1-TrackM2-TruncatedLinf` (`RETIRED`, `DE-0396..DE-0401`, `DE-0403`): sub-Kakutani single-path dominance, `eta = 0.20` `chi_3` non-decay, two-scale bad-set avoidance, fixed-`B` TV rebound, exact Cramer-Kakutani obstruction on $h_A^{(\eta)}$, `chi_p`-cancelled global $L^\infty$ failure, and isolated `N = 1` boundary-$s_{\mathrm{cut}}$ pinning on $D_A(\eta, \tau_*)$.
   - `W3-Q1-SwapGraph-ParityBias` (`RETIRED`, `DE-0402`, `DE-0404`, `DE-0405`): bounded `L_0 <= 3` swap-graph fragmentation, fixed-radius `3 * ord_p(2)` spectral decay with $\alpha$-blindness vs. frozen `p3_a2`, and `(A + s) mod ord_p(2)` parity bias wash-out by `A = 8`.
   - `W3-Q1-KC1b-L2-BadSet-Covering` (`RETIRED`, `DE-0406..DE-0407`): fixed-`K` multiplicity domains admit $y_*$-funnel/half-plane bad witnesses (`DE-0406`) and $L^2(\mathrm{Haar})$ Chebyshev cannot exclude measure-$p^{-A}$ residue `r_star` (`DE-0407`).
   - `W3-Q1-Primal-Thermodynamic-PolicyDV` (`RETIRED`, `DE-0408..DE-0409`): fixed-`k`/scalar-tilt raw DV bounds widen below $\rho_B$ (`DE-0408`), and $\pi_{B-1}$-invariant Sinkhorn circulations on $G_{\sigma_B^*}$ explode linearly to `22.44..26.76` KL (`DE-0409`).
   - `W3-Q1-MolchanLiu-LaplaceCascade` (`RETIRED`, `DE-0410`, `DE-0411`): backed non-closing `#668`, while single-step Zech high-conductor dispersion (`DE-0410`) and internal `(WD_eps)` transfer routes `M-1..M-3` (`DE-0411`) hit quantitative barriers.
   - `W3-Q1-UltrametricMuckenhoupt-OdometerCondVanishing` (`RETIRED`, `DE-0412`, `DE-0413`): banked unconditional non-closing `#669`, while `K-K1b` killed `E-1..E-3` (`DE-0412`) and outside-machinery falsifiers killed `C1-S1`, `C2-H1`, and `C3-P1` (`DE-0413`).
   - `W3-Q1-SymbolicPullbackElevation-JohnNirenberg` (`RETIRED`, `DE-0414`, `DE-0415`): Overnight B2 Attack I banked non-closing `#670`, while `W3-A2` (multi-step pullback AM-GM/Holder/Gram/`K`-packet elevation even with sharp prefactor $\eta^q (1 - \eta)^\delta$, `DE-0414`) and `W3-B2`/`W3-B3` (growing deep-cylinder $\mathrm{BMO}^-$ and finite-$M$ empty-set $\alpha_{\mathrm{eff}}(n) = 1.0$, `DE-0415`) failed `K-B2b`.
   - `W3-Strictness-AllAlphaCF-ShellLogDefect` (`RETIRED`, `DE-0416`, `DE-0417`): Overnight B3 Attack II banked non-closing `#671`, while `S1-B1` (martingale cross-term $X_M < 0$, mod-$p$ `#651` Parseval aliasing, and `ExactPrefixGood` $2^{(1 - \alpha) S}$ tail loss, `DE-0416`) and `S2-B` cap / `S2-C1` / `S2-C2` (linearly growing shell log-shift, `TV -> 1` per `DE-0385`, `KL(w_B || Haar)` `> 2x` `#664`'s cap, and flat $\mathbb{E}_{w_B}[\log(1 + R_B^{-1})]$ per `DE-0383`, `DE-0417`) failed `K-B3b`.
   - `W3-EXT-A`/`W3-EXT-B`/`W3-R6B` (`RETIRED`, `DE-0428..DE-0431`, `DE-0437/0439/0440`): coupled-sibling non-AM-GM, ultrametric `W_1`/Hellmann-Feynman circularity, and Doob-`k` susceptibility/Green-Kubo/Poisson-martingale limits (non-closing `SB #672` blueprint retained).
   - **Active (`1` kill each; `1` more retires):** `W3-R6A` (`DE-0436`, finite-`k` `L^{(k)}`), `W3-R7A` (`DE-0438`, van der Put/Mahler), `W3-R11` (`DE-0441`, tropical Max-Min MPG; `SB #673` blueprint + `R14` `DE-0444` addendum), `W3-R15A` (`DE-0445`, induced `S_0` Doob return kernel `P_{S_0}` double-exponential Doeblin collapse & singular `pi_{S_0}`), `W3-R15B` (`DE-0446`, `2`-point top-digit `D_B^{top}` `-1`-corner spikes & non-summable `~1/B` bulk decay).

## 2. Mandatory 5-Check Wall 3 `Q1` Paper-Gate & Four-Regime Foil Matrix

Wall 3 is $c$-blind (`klBellmanRadius_odd_c_eq_one`), so Wall 1's `3x - 1` gate does **not** apply. Screen every Wall 3 `Q1` proposal **before writing sweep code**:

| Regime | `(p, alpha)` | Phase | Proven Status | Gate Role |
| :--- | :--- | :--- | :--- | :--- |
| `p3_a1` | `(3, 1.0)` | unfrozen (left root) | open (`Q1`) | Target: mechanism must succeed |
| `p5_twin` | `(5, 0.65091864)` | unfrozen (left root) | open | Positive control: must also succeed |
| `p3_a2` | `(3, 2.0)` | frozen (right root) | $\rho_* < 1$ (`#650`) | Negative control: must fail (catches $\alpha$-blindness) |
| `p5_a1` | `(5, 1.0)` | frozen (right root) | $\mu < 39/40$ (`#666`) | Negative control: must fail |

**Five required checks enforced by `audit_disjoint_set_gate.py --mode q1-paper-gate`:**
1. **`family_sunset_ok` (`Pattern #18`):** `ansatz_family` must not be `RETIRED`, `< 2` consecutive kills, and `< 3` total kills (unless `override_counterexample` names a verified counterexample).
2. **`four_regime_ok`:** non-empty rationale for all four regimes plus `separates_alpha_at_fixed_prime: true` (blocks `DE-0404`).
3. **`operator_invariance_ok`:** if `restricts_domain: true`, requires `closed_operator_transfer_proved: true` and explicit `transfer_rationale`.
4. **`cramer_and_isolated_path_ok`:** explicit analytical survival against Cramer-Kakutani corner growth (`DE-0400`) and isolated `N = 1` boundary-$s_{\mathrm{cut}}$ paths (`DE-0396`, `DE-0403`).
5. **`non_tautology_and_linf_ok`:** not a `Pattern #8` tautology (`DE-0389`, `DE-0392`), and no global $L^\infty$ decay claim without explicit `r_max` control (`DE-0394`, `DE-0401`).

```bash
# Self-test all 3 gate modes (stage3, q1-paper-gate, q1-audit)
python3 .agents/skills/collatz-disjoint-set-lab/scripts/audit_disjoint_set_gate.py --self-test

# Pre-code Wall 3 Q1 paper-gate against live sunset ledger
python3 .agents/skills/collatz-disjoint-set-lab/scripts/audit_disjoint_set_gate.py \
  --mode q1-paper-gate --spec <scratch>/q1_candidate_spec.json

# Post-sweep 4-regime empirical audit
python3 .agents/skills/collatz-disjoint-set-lab/scripts/audit_disjoint_set_gate.py \
  --mode q1-audit --input <scratch>/q1_audit_output.json
```

## 3. Shared Primitives, 5-Model Symbolic-First OOP Suite, & `< 2 s` Stage-0 Instant Falsifier

Reuse `stern-brocot-delta2-cycles/tools/collatz_cbr/wall1_lab/disjoint_q1_primitives.py` (zero-loop, Python `3.9.6`-safe, `HAS_NUMPY`-guarded with pure-stdlib fallback; no `*Analyzer` suffix) instead of duplicating `kirchhoff_lam`, `coprime_mod_p`, `exact_cycle_sum_step_frac`, `pow2_cycle_np`, `solve_roll_cycle_np`, `q1_fwd_step_np`, `q1_trans_step_np`, `dirichlet_char_table_np`, `syracuse_rs_dp_np`, `enum_kesten_paths`, `eval_swap_graph_shell_np`, or `cramer_kakutani_profile`.

**Mandatory 6-Model Symbolic-First Wall 3 OOP Suite (no brute-force sweeps without SymPy pre-proof):** Run the SymPy-first, exact-`Fraction`, `RamBudgetSpec`-guarded OOP suite spanning six cohesive `< 600`-line modules:
1. `disjoint_padic_transfer_base.py`: `PadicTransferModel` ABC, `FourRegimeVerifier`, `PadicRegimeSpec`, `RamBudgetSpec`, and shared public helpers `ord_p_2` and `exact_h0_seed_frac`.
2. `disjoint_odometer_ifs_models.py`: `OdometerPullbackSymbolicModel` (cyclic resolvent, `p`-adic pullback derivatives, `rfft`/`irfft`) and `KestenSelfSimilarIFSModel` (`s_sim(p, alpha)` and Kahane-Peyriere `alpha_crit(p)`).
3. `disjoint_strictness_defect_model.py`: `StrictnessDefectSymbolicModel` (`rpowDefectPhi`, `lambda_p(alpha)` log-derivatives, Doob `delta_B`, `#671` `S2-A` `sharp_jensen_defect_floor`, and `#671` `S2-B` `exact_shell_conservation_657_658_frac` with zero `mpmath` dependency).
4. `disjoint_symbolic_elevation_model.py`: `Rank1OdometerElevationModel` (`#670` `W3-C1` rank-1 pullback/shear, `W3-C2a` pure-Jensen `K_r`, `W3-B1` Kahane-Peyriere duality and `s_kp_exponent`, `W3-A3` `tau` gaps).
5. `disjoint_all_alpha_cf_model.py`: `AllAlphaCoifmanFeffermanModel` (`#671` `S1-A` all-$\alpha$ `[2/7, 11/7]` Tree-Doubling & `p3_two_branch_cmin`, `S1-B2` `cf_alpha_sharp`, `cf_layer_cake_q_star`, and RAM-guarded `empirical_rh_q_np`).
6. `disjoint_tropical_double_shift_model.py` (`419`L): `TropicalDoubleShiftSymbolicModel` (`SB #672` Hellmann-Feynman/Green-Kubo/Poisson-martingale, `SB #673` exact rational Karp Max-Min MPG certificates & non-Wieferich check, and `R14` `1/p`-core `×2`-shift `S_0` cores: `p=3` `{2,8}`, `p=5` `{3,8,18,23}`, `p=7` `{4,32,39}`).

```bash
# 6-model symbolic-first OOP preflight (< 3 s, model_count: 6, collatz_conjecture_closed: false)
python3 stern-brocot-delta2-cycles/tools/cbr.py lab disjoint-padic-symbolic-preflight --json
```

Before allocating any $\ge 3^{15}$ or $5^{10}$ array, also run `Wall3Q1FastScreener().run_stage0_preflight(eta=0.35, tau_star=0.25, max_ram_mb=2048.0, planned_prime=3, planned_power=15)` to check Cramer-Kakutani corner exponent $g(\eta)$, isolated `N = 1` / `s_min = s_cut` weight vs. `tau_*`, `(3, 1)` vs. `(3, 2)` $\alpha$-blindness, small-horizon 4-regime `min_h` separation, and `estimate_q1_array_ram_mb`.

## 4. Promotion, Sunset Cap, & Dead-End Logging Protocol

- **Live frontier (`2026-12-26`, `v1.43.0` post-R15):** `932 = 671 (SB) + 261 (PT)` Lean `v4.36.0` principal declarations across `1,001 = 842 (SB) + 159 (PT)` `.lean` files (`492,395 = 407,027 + 85,368` lines), `lab_cmds = 131`, `97 / 100` `*Analyzer` classes (hard-locked at `100`), `6`-model SymPy OOP preflight (`model_count: 6`), `DE-0001..DE-0447`, `AF-0001..AF-0007`, `13 / 18` Wall 3 `Q1` families `RETIRED` (`5` active at `1` kill: `W3-R6A`, `W3-R7A`, `W3-R11`, `W3-R15A`, `W3-R15B`), `W1C-B5A/B5B`/`N1-A/B`/`W1C-EXT-A/B` and `W2-B6A` `RETIRED`, `W1C-R15C` (`DE-0447`, `1` kill), `SB #668..#671` and `PT #249..#261` verified (`SB #672/#673` blueprints `ApprovedForLean`, deferred behind `con-ron`), `collatz_conjecture_closed = false`.
- **Lean promotion gate:** Only promote a universal structural theorem after passing `q1-paper-gate`, `disjoint-padic-symbolic-preflight`, `Wall3Q1FastScreener`, `q1-audit` (or Stage 3 `5`-Foil gate), `proof_lab paper-gate` (where applicable), and `rust_sieve treadmill-audit` (`ApprovedForLean`).
- **Sunset enforcement:** Log every failed probe sequentially as `DE-XXXX` identically in both `DEAD_ENDS_AND_TREADMILL_CATALOGUE.md` mirrors (`diff -u` exit `0`) and update `references/wall3_q1_family_ledger.json`. `current_consecutive_zero_lean_rounds = 0` (reset by non-closing `#670` and `#671`; strategy fork triggers at `>= 3` consecutive zero-Lean rounds).

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-12-26 -->
