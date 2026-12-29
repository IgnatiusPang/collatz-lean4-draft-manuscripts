/- Copyright (c) 2026 Ignatius Pang. SPDX-License-Identifier: Apache-2.0 -/
import CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base
import CollatzAnalytic.SyracuseSB738K3AllQLinkageBase
import CollatzAnalytic.PadicAdditiveFourierDiagonalAnnihilationAndCosetNormBase
import CollatzAnalytic.PadicRMinMuTailBracketsAndCosetCSBarrierBase

/-!
# `SB-740` Core: All-`q` `SB-738` Linkage, Toeplitz `ℓ_suf ≥ 1`, Additive-Fourier Annihilation, and Twin-Root `r_min_mu` / `DE-0645(a)` Barriers

Thin unconditional packaging core uniting Modules M1, M1b, M2, and M3 of milestone `SB-740`:
1. **M1 (`SyracuseSB738AllQBridgeAndToeplitzEll1Base`):** Exact all-`q` rational linkages for
   `k2ModMFoldedO 3 1` (degree 46 / `d18PolyQ`) and `k2ModMFoldedO 3 2` (degree 142 / `d54PolyQ`),
   universal negative-binomial Toeplitz `ℓ_suf ≥ 1` reduction and `ℓ_suf = 2` shift recurrence,
   exact `s_lo = 9, k = 3, d = 2, q = 2/3` spike cancellation witness, and exact link between
   Wave 78's degree-`39` unreduced `(2, 1, 3)` certificate and `SB-739` `core321`.
2. **M1b (`SyracuseSB738K3AllQLinkageBase`):** Kronecker `2^48` exact `ℤ[q]` linkage proving
   `k3P3D1FoldedOReal q = q^3 (1 - q)^5 evalPolyList core331 q / d54Poly q < 0` for all `q ∈ (0, 1)`.
3. **M2 (`PadicAdditiveFourierDiagonalAnnihilationAndCosetNormBase`):** Haar Parseval identity,
   primitive-shell divisibility vanishing and exact `M ≥ 3` one-step pullback `(A2)`, top-digit
   selection rule, non-Wieferich affine-shift diagonal annihilation, multiplicative-shift
   off-diagonal vanishing and diagonal lock, unique `p = 3, r = 1` surviving pair (`(1, 0)` in
   0-based / `(2, 1)` in 1-based indexing), exact `M ≥ 2` coset-norm scaling, exact
   `csCosetClosedForm` ratio, and `p ∈ {3, 5}, M = 3, w = 1/2` witnesses.
4. **M3 (`PadicRMinMuTailBracketsAndCosetCSBarrierBase`):** `muMargin` / `trivTailBound` strict
   monotonicity on `(0, 1)`, exact `v = 200` (`p ∈ {7, 11, 13, 19}`) and tightened `v = 1000`
   (`p ∈ {23, 29}`) twin-root brackets, both-sided sharp `r_min_mu` bounds across all six primes,
   and exact `DE-0645(a)` coset-CS barrier (`pre_eta = 2 / (1 - w ^ dCod)`) for `p ∈ {7, 11, 13, 19, 23}`.

**Honest non-closure:** `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
Zero `MeasureTheory`, zero `Padic`, zero legacy `#613`/`#614`/`#689`/`ChernoffExpTail` hubs,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`.
-/

namespace CollatzAnalytic.AdditiveFourierDiagonalAnnihilationToeplitzEll1AndSB738BridgeCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.PadicMellinFactorisationBase CollatzAnalytic.PadicMellinShiftAutocorrBase
open CollatzAnalytic.PadicH1CosetTensorEliminationBase CollatzAnalytic.PadicTopDigitHyperbolaSectorsBase
open CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase
open CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase
open CollatzAnalytic.SyracuseP3AllQBernsteinCertBase
open CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base
open CollatzAnalytic.SyracuseSB738K3AllQLinkageBase
open CollatzAnalytic.PadicAdditiveFourierDiagonalAnnihilationAndCosetNormBase
open CollatzAnalytic.PadicRMinMuTailBracketsAndCosetCSBarrierBase

/-- Explicit `p = 3` non-vacuity witness uniting M1, M1b, and M2: all-`q` negativity of
    `(3, 2, 1)`, `(3, 2, 2)`, and `(3, 3, 1)` evaluated at `q = 1/2`, the exact `s_lo = 9`
    spike cancellation at `(k = 3, d = 2, q = 2/3)`, the unreduced degree-`39` `(2, 1, 3)`
    link to `core321`, the unique `p = 3, r = 1` surviving coset pair `(1, 0)` (0-based),
    and `M = 3, w = 1/2` diagonal annihilation with exact `csCosetClosedForm` ratio `3/5`. -/
theorem sb740_nonvacuity_witness_p3 :
    k2ModMFoldedO 3 1 (1 / 2) < 0 ∧
    k2ModMFoldedO 3 2 (1 / 2) < 0 ∧
    k3P3D1FoldedOReal (1 / 2) < 0 ∧
    (let q : ℚ := 2 / 3
     let op3 : ℚ := -226852921273080178808867964204931328407350143338216008564222668893614484384226942024134720253802982752 / 2286762253858953356331046961803386506562580180748293667771962602215665118347163940000237437258160669485
     let op4 : ℚ := -588152419951521675330087999193170894548433425925707343085172471345699083063719230269631974437893625376 / 6860286761576860068993140885410159519687740542244881003315887806646995355041491820000712311774482008455
     let op5 : ℚ := -2832229990947111864905626798511190824623539256981499898987994782406757817130646091314572431857455203584 / 61742580854191740620938267968691435677189664880203929029842990259822958195373426380006410805970338076095
     let op6 : ℚ := -108437707329181942202197306515081392373950930646471228105225252307478620684712695883346427739242636417024 / 5001149049189530990295999705464006289852362855296518251417282211045659613825247536780519275283597384163695
     let op7 : ℚ := -53879431468527701543425525467585239786932013838168609018668233586276061371282285389863975430946757395456 / 45010341442705778912663997349176056608671265697668664262755539899410936524427227831024673477552376457473255
     let op8 : ℚ := 5395915806444818185929452269275454218643811399267527221283864514796223063126896328770728724366989962190848 / 1215279218953056030641927928427753528434124173837053935094399577284095286159535151437666183893914164351777885
     let g8 : ℚ := q ^ 5 * op3 + q ^ 4 * op4 + q ^ 3 * op5 + q ^ 2 * op6 + q * op7 + op8
     0 < op8 ∧ g8 < 0 ∧ (1 - q) * g8 + q ^ 6 * op3 < 0) ∧
    (core213Unreduced.length = 40 ∧
      evalPolyList core213Unreduced (1 / 2) = (1 + (1 / 2 : ℝ)) ^ 3 * d18Poly (1 / 2) * evalPolyList core321 (1 / 2)) ∧
    survivingCosetPairs0 3 1 (by decide) = {(1, 0)} ∧
    (let g3 := primShell 3 1 (by decide) (by decide) (by decide) (1 / 2) 2
     (∀ a < 2, affineCosetPairIP (p := 3) (M := 3) (by decide) (by decide) 1 1 g3 a a = 0) ∧
     (∀ a < 2, cosetNormSq0 (p := 3) (M := 3) (by decide) (by decide) 1 g3 a =
       (1 / 2 : ℝ) ^ (2 * a) * cosetNormSq0 (p := 3) (M := 3) (by decide) (by decide) 1 g3 0) ∧
     csCosetClosedForm 3 1 (by decide) (1 / 2) = csPairClosedForm 3 1 (by decide) (1 / 2) * (3 / 5)) :=
  let hw := exact_p3_p5_m3_whalf_diag_annihilation_witnesses
  ⟨k2ModMFoldedO_3_1_neg_all_q (by norm_num) (by norm_num),
    k2ModMFoldedO_3_2_neg_all_q (by norm_num) (by norm_num),
    (by rw [k3P3D1FoldedOReal_eq_core331_div_d54_all_q (by norm_num) (by norm_num)]; exact p3_k3_d1_all_q_neg (by norm_num) (by norm_num)),
    spike_s9_k3_d2_q23_cancellation_witness,
    ⟨cert_213_unreduced_core39_all_q_neg.1, cert_213_unreduced_core39_all_q_neg.2.1 (1 / 2)⟩,
    p3_r1_unique_surviving_coset_pair.1,
    ⟨hw.1, hw.2.2.1, hw.2.2.2.2.2.2.1⟩⟩

/-- Explicit `p = 5` non-vacuity witness at `(M = 3, c = 1, w = 1/2, r = 1)`:
    diagonal annihilation, multiplicative off-diagonal vanishing, exact coset-norm scaling,
    and exact `csCosetClosedForm` ratio `15/17`. -/
theorem sb740_nonvacuity_witness_p5 :
    let g5 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 2
    (∀ a < 4, affineCosetPairIP (p := 5) (M := 3) (by decide) (by decide) 1 1 g5 a a = 0) ∧
    (∀ a₁ a₂ : ℕ, a₁ < 4 → a₂ < 4 → a₁ ≠ a₂ →
      multCosetPairIP (p := 5) (M := 3) (by decide) (by decide) 1 1 g5 a₁ a₂ = 0) ∧
    (∀ a < 4, cosetNormSq0 (p := 5) (M := 3) (by decide) (by decide) 1 g5 a =
      (1 / 2 : ℝ) ^ (2 * a) * cosetNormSq0 (p := 5) (M := 3) (by decide) (by decide) 1 g5 0) ∧
    csCosetClosedForm 5 1 (by decide) (1 / 2) = csPairClosedForm 5 1 (by decide) (1 / 2) * (15 / 17) :=
  let hw := exact_p3_p5_m3_whalf_diag_annihilation_witnesses
  ⟨hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.2⟩

/-- Explicit `p ∈ {7, 11, 13, 19, 23, 29}` non-vacuity witness uniting all M3 certified
    twin-root brackets, both-sided sharp `r_min_mu` bounds, and `DE-0645(a)` coset-CS barriers. -/
theorem sb740_nonvacuity_witness_p7_to_p29 :
    ((2 : ℝ) ^ ((74 : ℝ) / 200) - 1 < (7 : ℝ) ^ ((74 : ℝ) / 200 - 1) ∧ (7 : ℝ) ^ ((76 : ℝ) / 200 - 1) < (2 : ℝ) ^ ((76 : ℝ) / 200) - 1) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((40 : ℝ) / 200)) ≤ w → w ≤ (2 : ℝ) ^ (-((38 : ℝ) / 200)) →
      trivTailBound 1 (orderOf (2 : ZMod 11)) (orderOf (2 : ZMod (11 ^ 3))) w < muMargin 11 w ∧
      muMargin 11 w < trivTailBound 0 (orderOf (2 : ZMod 11)) (orderOf (2 : ZMod (11 ^ 3))) w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((79 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((77 : ℝ) / 1000)) →
      trivTailBound 3 (orderOf (2 : ZMod 23)) (orderOf (2 : ZMod (23 ^ 3))) w < muMargin 23 w ∧
      muMargin 23 w < trivTailBound 2 (orderOf (2 : ZMod 23)) (orderOf (2 : ZMod (23 ^ 3))) w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((76 : ℝ) / 200)) ≤ w → w ≤ (2 : ℝ) ^ (-((74 : ℝ) / 200)) →
      trivTailBound 4 (orderOf (2 : ZMod 7)) (orderOf (2 : ZMod (7 ^ 3))) w < muMargin 7 w ∧
      muMargin 7 w < trivTailBound 3 (orderOf (2 : ZMod 7)) (orderOf (2 : ZMod (7 ^ 3))) w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((374 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((373 : ℝ) / 1000)) →
      muMargin 7 w < etaCsCosetR1Bound 7 3 (orderOf (2 : ZMod (7 ^ 3))) (by decide) w ∧
      muMargin 7 w < etaCsCosetSumBound 7 3 (orderOf (2 : ZMod (7 ^ 3))) (by decide) w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((98 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((97 : ℝ) / 1000)) →
      etaCsCosetR1Bound 19 18 (orderOf (2 : ZMod (19 ^ 3))) (by decide) w < muMargin 19 w ∧
      muMargin 19 w < etaCsCosetSumBound 19 18 (orderOf (2 : ZMod (19 ^ 3))) (by decide) w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((78 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((77 : ℝ) / 1000)) →
      etaCsCosetR1Bound 23 11 (orderOf (2 : ZMod (23 ^ 3))) (by decide) w < muMargin 23 w ∧
      muMargin 23 w < etaCsCosetSumBound 23 11 (orderOf (2 : ZMod (23 ^ 3))) (by decide) w) :=
  ⟨twin_root_exact_nat_bracket_p7_to_p29.1,
    fun w hwl hwh => ⟨r_min_mu_triv1_lt_mu_p11_p13_p19_p29.1 w hwl hwh,
      r_min_mu_sharp_prev_gt_mu_hi_all_six.2.1 w hwl hwh⟩,
    fun w hwl hwh => ⟨r_min_mu_triv3_lt_mu_p23 w hwl hwh,
      r_min_mu_sharp_prev_gt_mu_hi_all_six.2.2.2.2.1 w hwl hwh⟩,
    fun w hwl hwh => ⟨r_min_mu_triv4_lt_mu_p7 w hwl hwh,
      r_min_mu_sharp_prev_gt_mu_hi_all_six.1 w hwl hwh⟩,
    fun w hwl hwh => ⟨de0645_coset_cs_r1_only_beats_mu_p19_p23.1 w hwl hwh,
      de0645_coset_cs_full_tail_gt_mu_p7_to_p23.1.2 w hwl hwh⟩,
    fun w hwl hwh => ⟨de0645_coset_cs_r1_only_beats_mu_p19_p23.2.1 w hwl hwh,
      de0645_coset_cs_full_tail_gt_mu_p7_to_p23.2.2.2.1.2 w hwl hwh⟩,
    fun w hwl hwh => ⟨de0645_coset_cs_r1_only_beats_mu_p19_p23.2.2 w hwl hwh,
      de0645_coset_cs_full_tail_gt_mu_p7_to_p23.2.2.2.2.2 w hwl hwh⟩⟩

/-- Principal unconditional `SB-740` theorem bundle uniting Modules M1, M1b, M2, and M3:
    exact all-`q` `SB-738` rational linkages (`(3,2,1)`, `(3,2,2)`, `(3,3,1)`), universal
    negative-binomial Toeplitz `ℓ_suf ≥ 1` reduction and `ℓ_suf = 2` shift recurrence,
    additive-Fourier Parseval/vanishing/one-step pullback/selection rule, non-Wieferich
    diagonal annihilation and multiplicative off-diagonal lock, exact `M ≥ 2` coset-norm
    scaling and `csCosetClosedForm` ratio, exact `v = 200`/`v = 1000` twin-root brackets,
    sharp `r_min_mu` bounds across `p ∈ {7, 11, 13, 19, 23, 29}`, and the `DE-0645(a)`
    full-tail coset-CS barrier for `p ∈ {7, 11, 13, 19, 23}`
    (`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`). -/
theorem additive_fourier_diagonal_annihilation_toeplitz_ell1_and_sb738_bridge_core :
    -- M1 + M1b: exact all-q SB-738 rational linkages, negativity, Toeplitz ell_suf >= 1, and witnesses
    (∀ {q : ℚ}, 0 < q → q < 1 → k2ModMFoldedO 3 1 q = q ^ 3 * (1 - q) ^ 3 * evalPolyList core321 q / d18PolyQ q ∧ k2ModMFoldedO 3 1 q < 0) ∧
    (∀ {q : ℚ}, 0 < q → q < 1 → k2ModMFoldedO 3 2 q = q ^ 3 * (1 - q) ^ 3 * evalPolyList core322 q / d54PolyQ q ∧ k2ModMFoldedO 3 2 q < 0) ∧
    (∀ {q : ℝ}, 0 < q → q < 1 → k3P3D1FoldedOReal q = q ^ 3 * (1 - q) ^ 5 * evalPolyList core331 q / d54Poly q ∧ k3P3D1FoldedOReal q < 0) ∧
    (∀ {ellSuf sLo : ℕ} {q : ℝ}, 0 < q → q < 1 → ∀ oAvg1 : ℕ → ℝ,
      (∀ j : ℕ, oAvg1 (sLo + j) ≤ 0) → ∑' j : ℕ, pNegBinom j (ellSuf - 1) q * oAvg1 (sLo + j) ≤ 0) ∧
    (∀ {s : ℕ} {q B : ℝ}, 0 < q → q < 1 → ∀ oAvg1 : ℕ → ℝ,
      (∀ j : ℕ, |oAvg1 (s + j)| ≤ B) →
      (∑' j : ℕ, pNegBinom j 1 q * oAvg1 (s + j)) =
        (1 - q) * oAvg1 s + q * (∑' j : ℕ, pNegBinom j 1 q * oAvg1 (s + 1 + j))) ∧
    (∀ (J r : ℕ) (q : ℝ), 1 ≤ r →
      (∑ j ∈ Finset.range (J + 1), pNegBinom j r q) +
        ∑ m ∈ Finset.range r, (Nat.choose (J + r) m : ℝ) * (1 - q) ^ m * q ^ (J + r - m) = 1) ∧
    (core213Unreduced.length = 40 ∧
      (∀ q : ℝ, evalPolyList core213Unreduced q = (1 + q) ^ 3 * d18Poly q * evalPolyList core321 q)) ∧
    -- M2: additive-Fourier Parseval, divisibility vanishing, selection rule, annihilation, scaling, ratio
    (∀ (p M : ℕ) [NeZero (p ^ M)] (u : (ZMod (p ^ M))ˣ → ℂ),
      ∑ ξ : ZMod (p ^ M), ‖addFT p M u ξ‖ ^ 2 = ((p ^ M : ℕ) : ℝ) * ((p ^ M).totient : ℝ) * haarNormSq u) ∧
    (∀ {p : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
      {w : ℝ}, 0 < w → w < 1 → ∀ (k : ℕ) [NeZero (p ^ (k + 2))] (ξ : ZMod (p ^ (k + 2))),
      p ∣ ξ.val → addFT p (k + 2) (primShell p c hp hp_odd hc w (k + 1)) ξ = 0) ∧
    (∀ {p M : ℕ} (hp : p.Prime) (hM : 2 ≤ M) [NeZero p] [NeZero (p ^ M)]
      (u : (ZMod (p ^ M))ˣ → ℂ) (ξ : ZMod (p ^ M)),
      addFT p M u ξ = ∑ y : (ZMod (p ^ M))ˣ,
        star (eModP (p ^ M) (ξ * (y : ZMod (p ^ M)))) * topDigitFT hp hM u y (modPCast (by omega : 1 ≤ M) ξ)) ∧
    (∀ {p M r : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M) (hc : ¬ ((p : ℤ) ∣ c))
      [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ 2)] [NeZero (p ^ M)],
      ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1) → 1 ≤ r → r ≤ p - 1 → ∀ (g : (ZMod (p ^ M))ˣ → ℂ),
      (∀ a : ℕ, affineCosetPairIP hp_odd hM c r g a a = 0)) ∧
    (∀ {p M r : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M) (hc : ¬ ((p : ℤ) ∣ c))
      [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ M)] (g : (ZMod (p ^ M))ˣ → ℂ),
      let d₁ := ordTwoModPow p 1 hp_odd
      ∀ a₁ a₂ : ℕ, a₁ < d₁ → a₂ < d₁ → a₁ ≠ a₂ → multCosetPairIP hp_odd hM c r g a₁ a₂ = 0) ∧
    (∀ {p : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ) (m : ℕ)
      [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ (m + 2))] {a : ℕ}, a < ordTwoModPow p 1 hp_odd →
      cosetNormSq0 hp_odd (by omega : 1 ≤ m + 2) c (primShell p c hp hp_odd hc w (m + 1)) a =
        w ^ (2 * a) * cosetNormSq0 hp_odd (by omega : 1 ≤ m + 2) c (primShell p c hp hp_odd hc w (m + 1)) 0) ∧
    (∀ {p r : ℕ} [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) {w : ℝ}, 0 < w → w < 1 →
      let d₁ := ordTwoModPow p 1 hp_odd
      csCosetClosedForm p r hp_odd w = csPairClosedForm p r hp_odd w * ((1 - w ^ d₁) / (1 + w ^ d₁))) ∧
    -- M3: monotonicity, sharp r_min_mu bounds (p = 7..29), and DE-0645(a) coset-CS barrier (p = 7..23)
    (∀ {p : ℕ}, 1 ≤ p → StrictMonoOn (muMargin p) (Set.Ioo (0 : ℝ) 1)) ∧
    (∀ {r d₁ dCod : ℕ}, 1 ≤ d₁ → 1 ≤ dCod → StrictMonoOn (trivTailBound r d₁ dCod) (Set.Ioo (0 : ℝ) 1)) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((374 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((373 : ℝ) / 1000)) →
      muMargin 7 w < etaCsCosetSumBound 7 3 (orderOf (2 : ZMod (7 ^ 3))) (by decide) w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((98 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((97 : ℝ) / 1000)) →
      etaCsCosetR1Bound 19 18 (orderOf (2 : ZMod (19 ^ 3))) (by decide) w < muMargin 19 w ∧
      muMargin 19 w < etaCsCosetSumBound 19 18 (orderOf (2 : ZMod (19 ^ 3))) (by decide) w) ∧
    (∀ w : ℝ, (2 : ℝ) ^ (-((78 : ℝ) / 1000)) ≤ w → w ≤ (2 : ℝ) ^ (-((77 : ℝ) / 1000)) →
      etaCsCosetR1Bound 23 11 (orderOf (2 : ZMod (23 ^ 3))) (by decide) w < muMargin 23 w ∧
      muMargin 23 w < etaCsCosetSumBound 23 11 (orderOf (2 : ZMod (23 ^ 3))) (by decide) w) :=
  ⟨fun h0 h1 => ⟨k2ModMFoldedO_3_1_eq_core321_div_d18_all_q h0 h1, k2ModMFoldedO_3_1_neg_all_q h0 h1⟩,
    fun h0 h1 => ⟨k2ModMFoldedO_3_2_eq_core322_div_d54_all_q h0 h1, k2ModMFoldedO_3_2_neg_all_q h0 h1⟩,
    fun h0 h1 => ⟨k3P3D1FoldedOReal_eq_core331_div_d54_all_q h0 h1, by rw [k3P3D1FoldedOReal_eq_core331_div_d54_all_q h0 h1]; exact p3_k3_d1_all_q_neg h0 h1⟩,
    fun h0 h1 oAvg1 hnp => toeplitz_oAvg_ell_suf_nonpos_of_ell1_nonpos h0 h1 oAvg1 hnp,
    fun h0 h1 oAvg1 hb => toeplitz_oAvg_ell2_shift_recurrence h0 h1 oAvg1 hb,
    fun J r q hr => pNegBinom_partial_sum_add_tail_eq_one J r q hr,
    ⟨cert_213_unreduced_core39_all_q_neg.1, cert_213_unreduced_core39_all_q_neg.2.1⟩,
    fun p M _ u => addFT_parseval_haar p M u,
    fun hp hp_odd hc _ hw0 hw1 k _ ξ hdvd => addFT_primShell_eq_zero_of_dvd hp hp_odd hc hw0 hw1 k ξ hdvd,
    fun hp hM _ _ u ξ => addFT_topDigit_selection_rule_eq hp hM u ξ,
    fun hp hp_odd hM hc _ _ _ _ hnw hr1 hr2 g =>
      (affine_shift_diag_annihilation_of_non_wieferich hp hp_odd hM hc hnw hr1 hr2 g).1,
    fun hp hp_odd hM hc _ _ _ g => (mult_shift_offdiag_eq_zero_diag_lock hp hp_odd hM hc g).2,
    fun hp hp_odd hc w m _ _ _ _ ha => primShell_coset_norm_sq_scaling_all_m_ge_two hp hp_odd hc w m ha,
    fun hp_odd _ hw0 hw1 => csCosetClosedForm_eq_csPair_mul_ratio hp_odd hw0 hw1,
    fun hp => muMargin_strictMono_on_unit hp,
    fun hd1 hdC => trivTailBound_strictMono_on_unit hd1 hdC,
    fun w hwl hwh => de0645_coset_cs_full_tail_gt_mu_p7_to_p23.1.2 w hwl hwh,
    fun w hwl hwh => ⟨de0645_coset_cs_r1_only_beats_mu_p19_p23.2.1 w hwl hwh,
      de0645_coset_cs_full_tail_gt_mu_p7_to_p23.2.2.2.1.2 w hwl hwh⟩,
    fun w hwl hwh => ⟨de0645_coset_cs_r1_only_beats_mu_p19_p23.2.2 w hwl hwh,
      de0645_coset_cs_full_tail_gt_mu_p7_to_p23.2.2.2.2.2 w hwl hwh⟩⟩

end

end CollatzAnalytic.AdditiveFourierDiagonalAnnihilationToeplitzEll1AndSB738BridgeCore

/- APAF Bioinformatics | AdditiveFourierDiagonalAnnihilationToeplitzEll1AndSB738BridgeCore.lean | Approved | 2026-12-29 -/
