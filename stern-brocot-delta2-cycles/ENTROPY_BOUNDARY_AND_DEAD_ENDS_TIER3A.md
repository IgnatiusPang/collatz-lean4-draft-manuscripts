# Tier-3A (`No Non-Trivial Cycles`) Machine-Checked Progress, Entropy Boundary (`DE-0043`), & Terminal Freeze

**Status:** **Frozen at `v1.9.0` (`86` `.lean` files, `259/259` audited declarations, zero `sorryAx`, zero `Lean.ofReduceBool`)**  
**Manifest & Verifiers:** [`lean4/MANIFEST.md`](lean4/MANIFEST.md), [`lean4/AXIOM_AUDIT_LOG.txt`](lean4/AXIOM_AUDIT_LOG.txt), [`simulations/verify_lean4_kernel.py`](simulations/verify_lean4_kernel.py)  
**Anti-Treadmill Red-List & Audit Gate:** [`../.agents/skills/collatz-anti-treadmill/SKILL.md`](../.agents/skills/collatz-anti-treadmill/SKILL.md) (`v1.6.0`), `DEAD_ENDS_AND_TREADMILL_CATALOGUE.md` (`DE-0001..DE-0043`), and `rust_sieve treadmill-audit` (`v0.9.0`)  
**External Citations:** `bohm-sontacchi1978`, `rhin1987`, `brox2000`, `barina2025`, `birman-williams1983`, `tao2019`, `lagarias1985` in [`../references.md`](../references.md)

---

## 1. Unconditional Positive Cycle-Exclusion Stack (`86` Files, `259` Declarations)

All modules below compile cleanly from source in `lean4/` (`leanprover/lean4:v4.36.0`) using exclusively `[propext, Classical.choice, Quot.sound]`:

| Mathematical Advance | Core Module(s) | Key Machine-Checked Theorem(s) |
| :--- | :--- | :--- |
| **Trajectory-Free Böhm–Sontacchi Equivalence (`bohm-sontacchi1978`)** | [`CoupledUnitPinchAndShiftIntegrality.lean`](lean4/CollatzAnalytic/CoupledUnitPinchAndShiftIntegrality.lean) | `tier3a_iff_single_wordC_divisibility_trivial`: full cycle non-existence `↔` `(2^S - 3^m) ∣ C(w) -> C(w) in {2^S - 3^m, 2(2^S - 3^m)}`, plus `5 * 3^m < 9 * x_min * (2^S - 3^m)`, `13 * S < 18 * x_min`, and `x_min % 32 != 3` |
| **Effective Two-Logarithm Sharpness (`kappa = 13`)** | [`TwoLogPadeBeukersSharp.lean`](lean4/CollatzAnalytic/TwoLogPadeBeukersSharp.lean) | `linear_form_two_log_kappa13_unconditional` & `shortcut_cycle_kappa13_and_parametric_min_cap`: unconditional Beukers–Rhin Padé measure locking `x_min <= C_13 * S^14` |
| **Unconditional Laurent `p`-Adic Two-Log Bounds** | [`PadicTwoLogUnconditional.lean`](lean4/CollatzAnalytic/PadicTwoLogUnconditional.lean) | `unconditional_hasPadicTwoLogBound`, `unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop`: `P^+(2^S - 3^A) -> infty` |
| **Lacunary Repulsion, `O(S^2)` Slices, & Both-Sided KL** | [`LacunaryDichotomyAndPinskerDeficit.lean`](lean4/CollatzAnalytic/LacunaryDichotomyAndPinskerDeficit.lean) | `one_sided_quadratic_slope_lacunary_repulsion`, `nonconvergent_slice_subquadratic_min_and_barina_cutoff` (`5 * x_min < 2 * S^2` forcing `S >= 76,830,710,680` above `barina2025`), `cycle_climb_descent_skew_and_both_sided_pinsker_deficit` |
| **Lorenz Braid & Torus-Unknot Classification (`birman-williams1983`)** | [`LorenzBraidKnotRigidity.lean`](lean4/CollatzAnalytic/LorenzBraidKnotRigidity.lean) | `lorenz_writhe_plus_defects_partition`, `unknot_unique_torus_braid_collatz_cycle` (`W = z * m ↔ x_0 in {1, 2}`), `f1_three_n_minus_one_torus_braid_foil_sharpness` |
| **Universal `Z[a,b]` Stern–Brocot Cocycles & Effective Brox (`brox2000`)** | [`AffineSternBrocotCocycle.lean`](lean4/CollatzAnalytic/AffineSternBrocotCocycle.lean), [`RenormalizedBroxCascade.lean`](lean4/CollatzAnalytic/RenormalizedBroxCascade.lean), [`MultiBlockTandemRunFiniteness.lean`](lean4/CollatzAnalytic/MultiBlockTandemRunFiniteness.lean) | `gen_async_sternBrocot_divisibility_floor`, `renormalized_sternBrocot_brox_cycle_bound`, `universal_multiblock_tandem_run_cycle_bound` (`r <= 1.046 log_2(S / L)`) |
| **Christoffel, Single-Swap, Run-Transposition, & `W = o(S^{1/14})` Defects** | [`ChristoffelClosedFormModD.lean`](lean4/CollatzAnalytic/ChristoffelClosedFormModD.lean), [`AdjacentSwapEffectiveFiniteness.lean`](lean4/CollatzAnalytic/AdjacentSwapEffectiveFiniteness.lean), [`RunTranspositionEffectiveFiniteness.lean`](lean4/CollatzAnalytic/RunTranspositionEffectiveFiniteness.lean), [`LocalizedChristoffelDefectFiniteness.lean`](lean4/CollatzAnalytic/LocalizedChristoffelDefectFiniteness.lean) | Exact single-monomial congruence mod `D`, unconditional finiteness (`S_0 = 2^420` for adjacent swaps, `∀ a/b >= 1` run transpositions, polynomial-width localised defects under `2^S < 2 * 3^A`) |
| **Polynomial-Box Forward-Syracuse Lock & Linear Sturmian Defect Exclusion (`Campaign 17`)** | [`SyracusePolyBoxDiscrepancyLock.lean`](lean4/CollatzAnalytic/SyracusePolyBoxDiscrepancyLock.lean), [`LinearDefectPolyBoxExclusion.lean`](lean4/CollatzAnalytic/LinearDefectPolyBoxExclusion.lean) | `forwardSyrZMod_rotate_step_congr`, `poly_box_divisibility_forces_integer_cycle`, `poly_box_two_sided_log_discrepancy_and_no_repeat` (`cyclicFactorComplexity w (Nat.log 2 (2 * B) + 1) = S`), `parametric_linear_sturmian_defect_poly_box_finiteness` (`d * H_2(2 * eta) < 1`), `kappa13_and_subquadratic_linear_defect_corollaries` (`k <= floor(S / 240)` for `O(S^14)` and `k <= floor(S / 19)` for `O(S^2)`) |

---

## 2. Why Campaign 17 Reaches the Exact Entropy Boundary (`DE-0043`)

Every box-distinctness exclusion theorem across Campaigns `15`–`17` operates by bounding the minimum word length $n_0$ needed to distinguish all $S$ cyclic shifts of the cycle parity word $w \in \{0, 1\}^S$ inside a height box `[3, C_0 S^d]`. In [`SyracusePolyBoxDiscrepancyLock.lean`](lean4/CollatzAnalytic/SyracusePolyBoxDiscrepancyLock.lean), `poly_box_two_sided_log_discrepancy_and_no_repeat` sharpens $n_0$ all the way down to the `7 * Δ`-free integer distinctness limit:

$$n_0 = \lfloor \log_2(2 B) \rfloor + 1 = d \log_2 S + O(1), \qquad \mathrm{cyclicFactorComplexity}(w, n_0) = S.$$

That mechanism hits an **exact Shannon-entropy ceiling**:

1. **Information-Theoretic Limit of Subword Counting (`<= 1/d` bits/step):**
   Requiring a word class $\mathcal{F} \subseteq \{0, 1\}^S$ to possess at most $o(S)$ distinct factors of length $n_0 \approx d \log_2 S$ restricts $\mathcal{F}$ to topological entropy at most

   $$\frac{\log_2 |\mathcal{F}_{n_0}|}{n_0} < \frac{\log_2 S}{d \log_2 S} = \frac{1}{d} \text{ bits/step}.$$

   Even for an optimal non-convergent or Roth-optimal exponent $d = 2$ (let alone generic Beukers–Rhin $d = 14$, giving $1/14 \approx 0.0714$), no subword-counting pigeonhole argument inside `[3, C_0 S^d]` can ever cross **$1/2 = 0.500$ bits/step**.

2. **The Raney Valley Chasm (`H_2(log_3 2) = 0.94996` bits/step, `DE-0027` & `DE-0040`):**
   - By **Raney's Cycle Lemma**, every balanced `(S, m)` word with $3^m < 2^S$ admits at least one cyclic valley rotation $w'$ satisfying $2^{e'_j} \le 3^j$ for all $0 \le j < m$, hence automatically forcing $\mathcal{C}(w') \le m \cdot 3^{m-1} < S \cdot 2^S$ across at least

     $$\frac{1}{S}\binom{S}{m} = 2^{H_2(\log_3 2)\, S - O(\log S)} \qquad \bigl(H_2(\log_3 2) \approx 0.94996\bigr)$$

     distinct cyclic valley words (`DE-0027`).
   - Even with prefix discrepancy clamped tightly to $\Delta(w) \le 2$, balanced scrambled 6-block words over `{11010, 10110, 11100, 10011, 01101, 01011}` (`DE-0040`) carry entropy $(\log_2 6)/5 \approx 0.5170 > 0.500$ and **100% saturate** `cyclicFactorComplexity(w, n_0) = S` at $n_0 = 30$ across $S \in \{240, 480, 960\}$ while staying `21.7%–23.2%` Hamming distance away from all `317` two-piece mechanical templates.

---

## 3. Six-Toolkit Obstruction Matrix Across `[1/d, 0.94996]` (`0 / 18` Probes Survived)

Every positive-entropy Tier-3A probe tested (`DE-0016` through `DE-0042` in `DEAD_ENDS_AND_TREADMILL_CATALOGUE.md`) failed foil falsification against `F1` ($3x - 1$), `250` primitive `F2` ($3x + c$) cycles, and `F3` ($\mathbb{Z}_{(6)}$ ghost `wEvader65`):

| Classical Toolkit | Exact Wall / Kill Mechanism | Recorded Dead Ends |
| :--- | :--- | :--- |
| **Baker / Subspace Diophantine Forms** | Effective linear forms require $O(1)$ or $o(\log S)$ terms; cycles have $m = \Theta(S)$ coupled $\{2, 3\}$-units, and Dirichlet convergents enforce $\kappa \ge 1$ (`Wall 1`) | `DE-0021`, `DE-0034` |
| **Subword Distinctness / Strip Pigeonhole** | Factor complexity `<= S` at $n_0 \approx d \log_2 S$ caps strictly at entropy $1/d \le 1/2 < 0.94996$ | `DE-0040`, `DE-0043` |
| **Fourier / Fejér Exponential Sums** | Per-frequency cancellation hits random-walk Rayleigh $\sqrt{M}$ (`Trap #13`), and signed sum bounds collapse circularly into cycle absence (`Pattern #8`) | `DE-0017` |
| **Subset-Sum LLL / Knapsack Lattices** | Since $D = 2^S - 3^m < 2^S$, subset-sum density is $d_{\mathrm{LLL}} > 1.026 > 0.9408$ universally; Raney valley pruning stalls at $0.94996 > 0.9408$ | `DE-0023`, `DE-0027`, `DE-0031` |
| **Convex LP / SDP & Moment Hierarchies** | Finite-degree relaxations preserve rational $\mathbb{Z}_{(6)}$ phantoms (`F8`) and underdetermined open-orbit stationary mixtures (`AF-0005`, `AF-0006`) up to box exit | `DE-0016`, `AF-0005`, `AF-0006` |
| **Local `(2, 3)`-Adic, Kummer, & Excursion Locks** | Kummer carry sums telescope to exact coboundaries (`0` on all cycles); half-critical CRT and `mod 3` congruences hold on `116/116` primitive $c \equiv 1 \pmod 3$ cycles (`F2`); pre-exhaustion natural-density bounds still leave $\Omega(\sqrt{X})$ Mersenne climb survivors vs $m < S$ cycle states | `DE-0020`, `DE-0028`–`DE-0030`, `DE-0033`, `DE-0035`, `DE-0041`, `DE-0042` |

---

## 4. Terminal Hard Tier-3A Lean Freeze (`v1.9.0`)

Because pushing `d * H_2(2 * eta) < 1` (`eta = 1/240 -> 1/115`), carving sub-entropy subclasses below `0.94996` (`Pattern #11`), extending Regime-I box-conditional exclusions (`Pattern #12`), or repackaging `SharpenedFrontierCycleWitness` (`Pattern #13`) cannot narrow the `[1/d, 0.94996]` Raney valley chasm, **`stern-brocot-delta2-cycles/lean4/` is frozen at `v1.9.0` (`259/259` declarations across `86` files)**.

No further Tier-3A Lean campaigns will be initiated unless a genuinely new post-Subspace-Theorem arithmetic invariant first passes automated `rust_sieve treadmill-audit` (`v0.9.0+`) and separates `F1`, all `250` primitive `3x + c` cycles (`F2`), `wEvader65` (`F3`), and full-entropy `0.94996` Raney valley words in Rust and Python.

<!-- APAF Bioinformatics | ENTROPY_BOUNDARY_AND_DEAD_ENDS_TIER3A.md | Approved | 2026-12-08 -->
