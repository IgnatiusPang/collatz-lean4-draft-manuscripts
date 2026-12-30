/- Copyright (c) 2026 Ignatius Pang. SPDX-License-Identifier: Apache-2.0 -/
import CollatzAnalytic.SyracuseP3AllQBernsteinCertBase
import CollatzAnalytic.SyracuseOrbitRayleighAndTransientNilpotencyBase
import CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase

/-!
# `SB-739` Core: All-`q` Bernstein Certificates, Orbit-Rayleigh Identity, and Primitive-Shell Recursion
Thin unconditional packaging core uniting Modules 1, 2, and 3 of milestone `SB-739`:
1. **M1 (`SyracuseP3AllQBernsteinCertBase`):** Mobius-Bernstein soundness, `d18Poly_pos`/`d54Poly_pos`,
   single-leaf all-`q ∈ (0, 1)` negativity for `(3, 2, 1)`, `(3, 2, 2)`, `(3, 3, 1)`, and exact `q = 1/2`
   values including `(k2ModMFoldedO 3 1 (1/2) : ℝ) = -34280/203889`. Scope note: all-`q` operator-to-polynomial
   rational identities remain symbolically verified in Wave 77 (`sb739_exact_symbolic_checks.json`).
2. **M2 (`SyracuseOrbitRayleighAndTransientNilpotencyBase`):** exact orbit-Rayleigh and `SB-734` lag-energy
   linkage (explicit `hV`, `hgn`), universal mod-`p^m` nilpotency upper bounds, geometric-tail sharpness for
   `(1 - w)^(m - 1) > 1/2`, all-`w` exact Jordan index `2` at `m = 2`, and `p = 3, c = 1, w = 1/2` certs `m = 1..4`.
3. **M3 (`PadicPrimitiveShellRecursionAndSectorDiagonalityBase`):** exact `M ≥ 3` commutation `K_p(π^* v) = π^*(K_p v)`,
   primitive-shell recursion `g_{M+3} = K_p g_{M+2}`, martingale `π_* H_{M+2} = H_{M+1}`, orthogonal `L^2`
   decomposition, exact `(5, 1, 1/2)` `M = 2` discrepancy (`27496/13981` at `r = 13`, `L^2` gap `4505/13981`,
   `DE-0643(b)`), and top-digit Fourier sector diagonality (`S_{k₁, k₂}(u) = 0`).
**Honest non-closure:** `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace CollatzAnalytic.P3AllQBernsteinOrbitRayleighAndPrimitiveShellCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.PadicMellinFactorisationBase CollatzAnalytic.PadicMellinShiftAutocorrBase
open CollatzAnalytic.PostAmenableFullSpaceAndLagEnergyBase CollatzAnalytic.PadicTopDigitHyperbolaSectorsBase
open CollatzAnalytic.PadicKpSectorTransitionAndResonantFibreBase
open CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase
open CollatzAnalytic.SyracuseP3AllQBernsteinCertBase CollatzAnalytic.SyracuseOrbitRayleighAndTransientNilpotencyBase
open CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase

/-- Explicit non-vacuity witness at `p = 3` (`c = 1`): all-`q` negativity evaluated at
    `q = 1/2`, exact `q = 1/2` rational values, exact `m = 1..4` transient nilpotency
    differences, geometric-tail sharpness at `(m = 2, w = 1/4)`, `M = 3` primitive-shell
    recursion, and `M = 2` orthogonal `L^2` decomposition. -/
theorem sb739_nonvacuity_witness_p3 :
    (1 / 2 : ℝ) ^ 3 * (1 - 1 / 2) ^ 3 * evalPolyList core321 (1 / 2) / d18Poly (1 / 2) < 0 ∧
    (1 / 2 : ℝ) ^ 3 * (1 - 1 / 2) ^ 3 * evalPolyList core322 (1 / 2) / d54Poly (1 / 2) < 0 ∧
    (1 / 2 : ℝ) ^ 3 * (1 - 1 / 2) ^ 5 * evalPolyList core331 (1 / 2) / d54Poly (1 / 2) < 0 ∧
    (k2ModMFoldedO 3 1 (1 / 2) : ℝ) = -34280 / 203889 ∧
    (let uDiff (m x0 : ℕ) [NeZero (3 ^ m)] : ℝ :=
       let δ : (ZMod (3 ^ m))ˣ → ℝ := fun z => if z.val.val = x0 then 1 else 0
       ((koopmanModPM 3 1 m (by decide) (by decide) (by decide) (1 / 2))^[m - 1] δ) 1 -
         ((koopmanModPM 3 1 m (by decide) (by decide) (by decide) (1 / 2))^[m - 1] δ) (twoUnit 3 m (by decide))
     uDiff 1 1 = 1 ∧ uDiff 2 2 = 8 / 21 ∧ uDiff 3 17 = 302 / 1533 ∧
       uDiff 4 26 = 166685101496 / 1672180312771) ∧
    (let v : (ZMod (3 ^ 2))ˣ → ℝ := fun r => (if r = 1 then 1 else 0) - (if r = twoUnit 3 2 (by decide) then 1 else 0)
     (∑ r, v r = 0) ∧ (markovModPM 3 1 2 (by decide) (by decide) (by decide) (1 / 4))^[1] v ≠ 0) ∧
    (let _ : NeZero (3 ^ 2) := ⟨by decide⟩
     let _ : NeZero (3 ^ 3) := ⟨by decide⟩
     primShell 3 1 (by decide) (by decide) (by decide) (1 / 2) 2 =
       kpOp 3 1 2 (by decide) (by decide) (by decide) (1 / 2)
         (primShell 3 1 (by decide) (by decide) (by decide) (1 / 2) 1)) ∧
    (let _ : NeZero (3 ^ 3) := ⟨by decide⟩
     haarNormSq (fun r => statH 3 1 (by decide) (by decide) (by decide) (1 / 2) 2 r - 1) =
       ∑ k ∈ Finset.range 3,
         let _ : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero _ (by decide)⟩
         haarNormSq (primShell 3 1 (by decide) (by decide) (by decide) (1 / 2) k)) :=
  ⟨p3_k2_d1_all_q_neg (by norm_num) (by norm_num),
    p3_k2_d2_all_q_neg (by norm_num) (by norm_num),
    p3_k3_d1_all_q_neg (by norm_num) (by norm_num),
    p3_bernstein_q_half_exact_values.2.2.2,
    markovMod3_exact_index_m_1to4_at_half,
    markovModPM_pow_m_sub_1_nonzero_geom_tail (p := 3) (m := 2) (c := 1)
      (by decide) (by decide) (by decide) (by decide) (w := 1 / 4) (by norm_num) (by norm_num) (by norm_num),
    primShell_recursion_eq_kpOp_of_ge_three (p := 3) (c := 1)
      (by decide) (by decide) (by decide) (w := 1 / 2) (by norm_num) (by norm_num) 0,
    statH_haarNormSq_eq_sum_primShell (p := 3) (c := 1)
      (by decide) (by decide) (by decide) (w := 1 / 2) (by norm_num) (by norm_num) 2⟩

/-- Explicit non-vacuity witness at `p = 5` (`c = 1`, `w = 1/2`): exact `M = 2` discrepancy
    (`27496/13981` at `r = 13`, `L^2` gap `4505/13981`), exact sector-lag off-diagonality
    for `(k₁, k₂) = (1, 2)` at `m = 2`, exact index `2` Markov nilpotency, and `M = 3`
    primitive-shell recursion. -/
theorem sb739_nonvacuity_witness_p5 (u : (ZMod (5 ^ 2))ˣ → ℂ) :
    (let h1 := statH1 5 1 (by decide) (by decide) (by decide) (1 / 2)
     let g1 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 0
     let g2 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 1
     let k5_1 := kpOp 5 1 1 (by decide) (by decide) (by decide) (1 / 2) (fun _ => 1)
     let diff : (ZMod (5 ^ 2))ˣ → ℂ := fun z => k5_1 z - fibrePullback 5 1 h1 z
     (∀ z, g2 z - kpOp 5 1 1 (by decide) (by decide) (by decide) (1 / 2) g1 z = diff z) ∧
     (∃ r : (ZMod (5 ^ 2))ˣ, r.val.val = 13 ∧ diff r = (-(27496 / 13981 : ℝ) : ℂ) ∧ ‖diff r‖ = 27496 / 13981) ∧
     (∀ r : (ZMod (5 ^ 2))ˣ, ‖diff r‖ ≤ 27496 / 13981) ∧
     haarNormSq diff = 4505 / 13981) ∧
    (∀ k : ℕ, ordTwoModPow 5 1 (by decide) ∣ k →
      haarInner (constSectorProj (p := 5) (m := 2) (by decide) (by decide) 1 u)
        (shiftedTildeOp 5 1 2 k (constSectorProj (p := 5) (m := 2) (by decide) (by decide) 2 u)) = 0) ∧
    (let v : (ZMod (5 ^ 2))ˣ → ℝ := fun r => (if r = 1 then 1 else 0) - (if r = twoUnit 5 2 (by decide) then 1 else 0)
     (∀ z, ∑ r, z r = 0 → (markovModPM 5 1 2 (by decide) (by decide) (by decide) (1 / 2))^[2] z = 0) ∧
     (markovModPM 5 1 2 (by decide) (by decide) (by decide) (1 / 2))^[1] v ≠ 0) ∧
    (let _ : NeZero (5 ^ 2) := ⟨by decide⟩
     let _ : NeZero (5 ^ 3) := ⟨by decide⟩
     primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 2 =
       kpOp 5 1 2 (by decide) (by decide) (by decide) (1 / 2)
         (primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 1)) :=
  ⟨m2_discrepancy_p5_whalf_c1_exact,
    (sb734_sector_lag_offdiag_eq_zero (p := 5) (m := 2) (c := 1) (by decide) (by decide) (by decide)
      (k₁ := 1) (k₂ := 2) (by decide) (by decide) (by decide) (1 / 2) u).1,
    markovModP2_exact_index_two_all_w (p := 5) (c := 1) (by decide) (by decide) (by decide)
      (w := 1 / 2) (by norm_num) (by norm_num),
    primShell_recursion_eq_kpOp_of_ge_three (p := 5) (c := 1)
      (by decide) (by decide) (by decide) (w := 1 / 2) (by norm_num) (by norm_num) 0⟩

/-- Explicit non-vacuity witness at `p = 7` (`c = 2`, `w = 2/5`): exact sector-lag
    off-diagonality for `(k₁, k₂) = (1, 2)` at `m = 2`, exact index `2` Markov nilpotency,
    `M = 3` primitive-shell recursion, and `M = 1` orthogonal `L^2` decomposition. -/
theorem sb739_nonvacuity_witness_p7 (u : (ZMod (7 ^ 2))ˣ → ℂ) :
    (∀ k : ℕ, ordTwoModPow 7 1 (by decide) ∣ k →
      haarInner (constSectorProj (p := 7) (m := 2) (by decide) (by decide) 1 u)
        (shiftedTildeOp 7 2 2 k (constSectorProj (p := 7) (m := 2) (by decide) (by decide) 2 u)) = 0) ∧
    (let v : (ZMod (7 ^ 2))ˣ → ℝ := fun r => (if r = 1 then 1 else 0) - (if r = twoUnit 7 2 (by decide) then 1 else 0)
     (∀ z, ∑ r, z r = 0 → (markovModPM 7 2 2 (by decide) (by decide) (by decide) (2 / 5))^[2] z = 0) ∧
     (markovModPM 7 2 2 (by decide) (by decide) (by decide) (2 / 5))^[1] v ≠ 0) ∧
    (let _ : NeZero (7 ^ 2) := ⟨by decide⟩
     let _ : NeZero (7 ^ 3) := ⟨by decide⟩
     primShell 7 2 (by decide) (by decide) (by decide) (2 / 5) 2 =
       kpOp 7 2 2 (by decide) (by decide) (by decide) (2 / 5)
         (primShell 7 2 (by decide) (by decide) (by decide) (2 / 5) 1)) ∧
    (let _ : NeZero (7 ^ 2) := ⟨by decide⟩
     haarNormSq (fun r => statH 7 2 (by decide) (by decide) (by decide) (2 / 5) 1 r - 1) =
       ∑ k ∈ Finset.range 2,
         let _ : NeZero (7 ^ (k + 1)) := ⟨pow_ne_zero _ (by decide)⟩
         haarNormSq (primShell 7 2 (by decide) (by decide) (by decide) (2 / 5) k)) :=
  ⟨(sb734_sector_lag_offdiag_eq_zero (p := 7) (m := 2) (c := 2) (by decide) (by decide) (by decide)
      (k₁ := 1) (k₂ := 2) (by decide) (by decide) (by decide) (2 / 5) u).1,
    markovModP2_exact_index_two_all_w (p := 7) (c := 2) (by decide) (by decide) (by decide)
      (w := 2 / 5) (by norm_num) (by norm_num),
    primShell_recursion_eq_kpOp_of_ge_three (p := 7) (c := 2)
      (by decide) (by decide) (by decide) (w := 2 / 5) (by norm_num) (by norm_num) 0,
    statH_haarNormSq_eq_sum_primShell (p := 7) (c := 2)
      (by decide) (by decide) (by decide) (w := 2 / 5) (by norm_num) (by norm_num) 1⟩

/-- Principal unconditional `SB-739` theorem bundle uniting Modules 1, 2, and 3:
    single-leaf all-`q` Bernstein negativity certificates for `(3, 2, 1)`, `(3, 2, 2)`,
    and `(3, 3, 1)` with exact `q = 1/2` evaluations; exact orbit-Rayleigh and `SB-734`
    lag-energy identities (with explicit `hV`, `hgn`), universal fixed-mod-`p^m` nilpotency
    and sharpness; and `M ≥ 3` commutation, primitive-shell recursion, martingale fibre
    average, orthogonal `L^2` decomposition, exact `(5, 1, 1/2)` `M = 2` discrepancy witness,
    and top-digit Fourier sector diagonality (`collatz_conjecture_closed = false`,
    `wall3_q1_closed_ours = false`). -/
theorem p3_all_q_bernstein_orbit_rayleigh_and_primitive_shell_core :
    -- Module 1: single-leaf all-q Bernstein negativity & exact q = 1/2 values
    (∀ {q : ℝ}, 0 < q → q < 1 → q ^ 3 * (1 - q) ^ 3 * evalPolyList core321 q / d18Poly q < 0) ∧
    (∀ {q : ℝ}, 0 < q → q < 1 → q ^ 3 * (1 - q) ^ 3 * evalPolyList core322 q / d54Poly q < 0) ∧
    (∀ {q : ℝ}, 0 < q → q < 1 → q ^ 3 * (1 - q) ^ 5 * evalPolyList core331 q / d54Poly q < 0) ∧
    ((1 / 2 : ℝ) ^ 3 * (1 - 1 / 2) ^ 3 * evalPolyList core321 (1 / 2) / d18Poly (1 / 2) = -34280 / 203889 ∧
      (1 / 2 : ℝ) ^ 3 * (1 - 1 / 2) ^ 3 * evalPolyList core322 (1 / 2) / d54Poly (1 / 2) =
        -1436361215449050080 / 6477844264020761961 ∧
      (1 / 2 : ℝ) ^ 3 * (1 - 1 / 2) ^ 5 * evalPolyList core331 (1 / 2) / d54Poly (1 / 2) =
        -238913910653905160 / 2159281421340253987 ∧
      (k2ModMFoldedO 3 1 (1 / 2) : ℝ) = -34280 / 203889) ∧
    -- Module 2: orbit-Rayleigh linkage and fixed-mod-p^m transient nilpotency
    (∀ {p : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
      {w : ℝ} (_hw0 : 0 < w) (_hw1 : w < 1) (j k : ℕ)
      [NeZero (p ^ 1)] [NeZero (p ^ (1 + j + k))] [NeZero (p ^ (1 + j + k + 1))]
      (_hV : inVM p (1 + j + k) (primOrbitG p c hp hp_odd hc w j k))
      (_hgn : 0 < haarNormSq (primOrbitG p c hp hp_odd hc w j k)),
      let d₁ := ordTwoModPow p 1 hp_odd; let dCod := ordTwoModPow p (1 + j + k + 1) hp_odd
      let g := primOrbitG p c hp hp_odd hc w j k; let gNext := primOrbitG p c hp hp_odd hc w j (k + 1)
      haarNormSq gNext / haarNormSq g = r2Factor p w * (1 + 2 / (1 - w ^ dCod) *
        ∑ r ∈ Finset.Icc 1 (dCod / d₁), w ^ (r * d₁) * (shiftAutocorrRho p c (1 + j + k) (r * d₁) g).re)) ∧
    (∀ {p : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
      {w : ℝ} (_hw0 : 0 < w) (_hw1 : w < 1) (j k : ℕ)
      [NeZero (p ^ 1)] [NeZero (p ^ (1 + j + k))] [NeZero (p ^ (1 + j + k + 1))]
      (_hV : inVM p (1 + j + k) (primOrbitG p c hp hp_odd hc w j k))
      (_hgn : 0 < haarNormSq (primOrbitG p c hp hp_odd hc w j k)),
      let d₁ := ordTwoModPow p 1 hp_odd; let dCod := ordTwoModPow p (1 + j + k + 1) hp_odd; let qCod := dCod / d₁
      let g := primOrbitG p c hp hp_odd hc w j k; let gNext := primOrbitG p c hp hp_odd hc w j (k + 1)
      haarNormSq gNext - r2Factor p w * haarNormSq g = 2 * r2Factor p w * haarNormSq g / (1 - w ^ dCod) *
          ∑ r ∈ Finset.Icc 1 qCod, w ^ (r * d₁) * (shiftAutocorrRho p c (1 + j + k) (r * d₁) g).re ∧
      |haarNormSq gNext - r2Factor p w * ((1 + w ^ dCod) / (1 - w ^ dCod)) * haarNormSq g| ≤
        2 * r2Factor p w * haarNormSq g / (1 - w ^ dCod) *
          Real.sqrt (w ^ (2 * d₁) * (1 - w ^ (2 * (qCod - 1) * d₁)) / (1 - w ^ (2 * d₁))) *
          Real.sqrt (∑ r ∈ Finset.Ico 1 qCod, ‖shiftAutocorrRho p c (1 + j + k) (r * d₁) g‖ ^ 2)) ∧
    (∀ {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
      [NeZero (p ^ m)] (f : (ZMod (p ^ m))ˣ → ℝ),
      ∃ a : ℝ, (koopmanModPM p c m hp hp_odd hc w)^[m] f = constMod p m a) ∧
    (∀ {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
      [NeZero (p ^ m)] {v : (ZMod (p ^ m))ˣ → ℝ}, ∑ r, v r = 0 →
      (markovModPM p c m hp hp_odd hc w)^[m] v = 0) ∧
    (∀ {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (_hm : 1 ≤ m)
      {w : ℝ} (_hw0 : 0 < w) (_hw1 : w < 1) (_htail : (1 / 2 : ℝ) < (1 - w) ^ (m - 1)) [NeZero (p ^ m)],
      let v : (ZMod (p ^ m))ˣ → ℝ := fun r => (if r = 1 then 1 else 0) - (if r = twoUnit p m hp_odd then 1 else 0)
      (∑ r, v r = 0) ∧ (markovModPM p c m hp hp_odd hc w)^[m - 1] v ≠ 0) ∧
    (∀ {p : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
      {w : ℝ} (_hw0 : 0 < w) (_hw1 : w < 1) [NeZero (p ^ 2)],
      let v : (ZMod (p ^ 2))ˣ → ℝ := fun r => (if r = 1 then 1 else 0) - (if r = twoUnit p 2 hp_odd then 1 else 0)
      (∀ z, ∑ r, z r = 0 → (markovModPM p c 2 hp hp_odd hc w)^[2] z = 0) ∧
      (markovModPM p c 2 hp hp_odd hc w)^[1] v ≠ 0) ∧
    (let uDiff (m x0 : ℕ) [NeZero (3 ^ m)] : ℝ :=
       let δ : (ZMod (3 ^ m))ˣ → ℝ := fun z => if z.val.val = x0 then 1 else 0
       ((koopmanModPM 3 1 m (by decide) (by decide) (by decide) (1 / 2))^[m - 1] δ) 1 -
         ((koopmanModPM 3 1 m (by decide) (by decide) (by decide) (1 / 2))^[m - 1] δ) (twoUnit 3 m (by decide))
     uDiff 1 1 = 1 ∧ uDiff 2 2 = 8 / 21 ∧ uDiff 3 17 = 302 / 1533 ∧
       uDiff 4 26 = 166685101496 / 1672180312771) ∧
    -- Module 3: M >= 3 primitive-shell recursion, martingale fibre average, L^2 decomposition,
    --           exact (5, 1, 1/2) M = 2 discrepancy, and top-digit Fourier sector diagonality
    (∀ {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (_hm : 1 ≤ m) (hc : ¬ ((p : ℤ) ∣ c))
      {w : ℝ} (_hw0 : 0 < w) (_hw1 : w < 1) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] [NeZero (p ^ (m + 2))]
      (v : (ZMod (p ^ m))ˣ → ℂ) (z : (ZMod (p ^ (m + 2)))ˣ),
      kpOp p c (m + 1) hp hp_odd hc w (fibrePullback p m v) z =
        fibrePullback p (m + 1) (kpOp p c m hp hp_odd hc w v) z) ∧
    (∀ {p : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
      {w : ℝ} (_hw0 : 0 < w) (_hw1 : w < 1) (M : ℕ),
      let _ : NeZero (p ^ (M + 2)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      let _ : NeZero (p ^ (M + 3)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      primShell p c hp hp_odd hc w (M + 2) =
        kpOp p c (M + 2) hp hp_odd hc w (primShell p c hp hp_odd hc w (M + 1))) ∧
    (∀ {p : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
      {w : ℝ} (_hw0 : 0 < w) (_hw1 : w < 1) (M : ℕ),
      let _ : NeZero (p ^ (M + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      let _ : NeZero (p ^ (M + 2)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      fibreAvg p (M + 1) (statH p c hp hp_odd hc w (M + 1)) = statH p c hp hp_odd hc w M) ∧
    (∀ {p : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
      {w : ℝ} (_hw0 : 0 < w) (_hw1 : w < 1) (M : ℕ),
      let _ : NeZero (p ^ (M + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
      haarNormSq (fun r => statH p c hp hp_odd hc w M r - 1) =
        ∑ k ∈ Finset.range (M + 1),
          let _ : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
          haarNormSq (primShell p c hp hp_odd hc w k)) ∧
    (let h1 := statH1 5 1 (by decide) (by decide) (by decide) (1 / 2)
     let g1 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 0
     let g2 := primShell 5 1 (by decide) (by decide) (by decide) (1 / 2) 1
     let k5_1 := kpOp 5 1 1 (by decide) (by decide) (by decide) (1 / 2) (fun _ => 1)
     let diff : (ZMod (5 ^ 2))ˣ → ℂ := fun z => k5_1 z - fibrePullback 5 1 h1 z
     (∀ z, g2 z - kpOp 5 1 1 (by decide) (by decide) (by decide) (1 / 2) g1 z = diff z) ∧
     (∃ r : (ZMod (5 ^ 2))ˣ, r.val.val = 13 ∧ diff r = (-(27496 / 13981 : ℝ) : ℂ) ∧ ‖diff r‖ = 27496 / 13981) ∧
     (∀ r : (ZMod (5 ^ 2))ˣ, ‖diff r‖ ≤ 27496 / 13981) ∧
     haarNormSq diff = 4505 / 13981) ∧
    (∀ {p m k : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 2 ≤ m)
      [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)]
      (_hk : ordTwoModPow p 1 hp_odd ∣ k) (y : (ZMod (p ^ m))ˣ) (j : ZMod p),
      shiftArg p c m k (addTopDigit hp hm y j) =
        shiftArg p c m k y + ((j.val * p ^ (m - 1) : ℕ) : ZMod (p ^ m))) ∧
    (∀ {p m k : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 2 ≤ m)
      [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)]
      (_hk : ordTwoModPow p 1 hp_odd ∣ k) (g : (ZMod (p ^ m))ˣ → ℂ) (y : (ZMod (p ^ m))ˣ) (mode : ZMod p),
      topDigitFT hp hm (shiftedTildeOp p c m k g) y mode =
        if h : IsUnit (shiftArg p c m k y) then topDigitFT hp hm g h.unit mode else 0) ∧
    (∀ {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 2 ≤ m)
      [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
      {k₁ k₂ : ℕ} (_hk₁ : k₁ ∈ Finset.Icc 1 ((p - 1) / 2)) (_hk₂ : k₂ ∈ Finset.Icc 1 ((p - 1) / 2))
      (_hne : k₁ ≠ k₂) (w : ℝ) (u : (ZMod (p ^ m))ˣ → ℂ),
      (∀ k : ℕ, ordTwoModPow p 1 hp_odd ∣ k →
        haarInner (constSectorProj hp hm k₁ u) (shiftedTildeOp p c m k (constSectorProj hp hm k₂ u)) = 0) ∧
      (let d₁ := ordTwoModPow p 1 hp_odd; let dCod := ordTwoModPow p (m + 1) hp_odd
       (2 * cTwoConst p w / (1 - w ^ dCod)) *
         ∑ r ∈ Finset.Icc 1 (dCod / d₁), w ^ (r * d₁) *
           ((haarInner (constSectorProj hp hm k₁ u) (shiftedTildeOp p c m (r * d₁) (constSectorProj hp hm k₂ u)) +
             haarInner (constSectorProj hp hm k₂ u) (shiftedTildeOp p c m (r * d₁) (constSectorProj hp hm k₁ u))).re / 2) = 0)) :=
  ⟨fun h0 h1 => p3_k2_d1_all_q_neg h0 h1,
    fun h0 h1 => p3_k2_d2_all_q_neg h0 h1,
    fun h0 h1 => p3_k3_d1_all_q_neg h0 h1,
    p3_bernstein_q_half_exact_values,
    fun hp hp_odd hc _ hw0 hw1 j k _ _ _ hV hgn =>
      orbit_rayleigh_exact_identity hp hp_odd hc hw0 hw1 j k hV hgn,
    fun hp hp_odd hc _ hw0 hw1 j k _ _ _ hV hgn =>
      orbit_rayleigh_eq_sb734_lag_energy hp hp_odd hc hw0 hw1 j k hV hgn,
    fun hp hp_odd hc w _ f => koopmanModPM_pow_m_const hp hp_odd hc w f,
    fun hp hp_odd hc w _ _ hv => markovModPM_pow_m_zero_on_zero_sum hp hp_odd hc w hv,
    fun hp hp_odd hc hm _ hw0 hw1 htail _ =>
      markovModPM_pow_m_sub_1_nonzero_geom_tail hp hp_odd hc hm hw0 hw1 htail,
    fun hp hp_odd hc _ hw0 hw1 _ => markovModP2_exact_index_two_all_w hp hp_odd hc hw0 hw1,
    markovMod3_exact_index_m_1to4_at_half,
    fun hp hp_odd hm hc _ hw0 hw1 _ _ _ v z =>
      kpOp_comm_fibrePullback_of_ge_two hp hp_odd hm hc hw0 hw1 v z,
    fun hp hp_odd hc _ hw0 hw1 M =>
      primShell_recursion_eq_kpOp_of_ge_three hp hp_odd hc hw0 hw1 M,
    fun hp hp_odd hc _ hw0 hw1 M => fibreAvg_statH_eq_prev hp hp_odd hc hw0 hw1 M,
    fun hp hp_odd hc _ hw0 hw1 M => statH_haarNormSq_eq_sum_primShell hp hp_odd hc hw0 hw1 M,
    m2_discrepancy_p5_whalf_c1_exact,
    fun hp hp_odd hm _ _ _ hk y j => shiftArg_addTopDigit_comm_of_dvd hp hp_odd hm hk y j,
    fun hp hp_odd hm _ _ _ hk g y mode => topDigitFT_shiftedTildeOp_eq hp hp_odd hm hk g y mode,
    fun hp hp_odd hm _ _ _ _ _ _ hk₁ hk₂ hne w u =>
      sb734_sector_lag_offdiag_eq_zero hp hp_odd hm hk₁ hk₂ hne w u⟩

end

end CollatzAnalytic.P3AllQBernsteinOrbitRayleighAndPrimitiveShellCore

/- APAF Bioinformatics | P3AllQBernsteinOrbitRayleighAndPrimitiveShellCore.lean | Approved | 2026-12-29 -/
