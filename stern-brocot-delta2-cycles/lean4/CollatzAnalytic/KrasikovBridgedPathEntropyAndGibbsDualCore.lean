/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovBridgedPathEntropyAndGibbsDualBase
import CollatzAnalytic.KrasikovSubexpMinToQ1Bridge

/-!
# Top-Digit Cyclic-Shift Symmetry, Backward-Policy Gibbs Lower Bound, & Sion Dual (`SB #709` Core)

Unconditional, non-closing Side-A algebraic and variational theorems
(`collatz_conjecture_closed = false`; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; zero legacy `#613`/`#614`/`#689`/`#686` direct imports; zero private helper clones):

1. **Part B.1 (Top-Digit Cyclic-Shift Symmetry on `ZMod (p^k)`, `k ≥ 2`):**
   If `2^b * v ≡ 1 (mod p)` and `v_inv * v ≡ 1 (mod p)`, then lifting `v` to `v + t * p^k` shifts
   the Syracuse child `(2^b * v - 1) / p` by `t * v_inv * p^{k-1} (mod p^k)`, a branch-independent
   cyclic permutation of the top digit preserving coprimality and the lower `k - 1` digits.
2. **Part B.2 (Finite-Memory `mod p^k` Backward-Policy Gibbs Lower Bound & Sion Minimax Dual):**
   For any finite transition kernel `P_loc(v, w)` with row sums `S(v) > 0`, any policy `pi(w | v)`
   supported on `supp v`, any potential `V : R_k → ℝ`, and any `g : ℝ` satisfying
   `g + V(v) ≤ log S(v) - KL(pi(· | v) ‖ P_norm(v, ·)) + ∑_w pi(w | v) V(shift τ w)` for all
   `v, τ`: prove Sion weak duality and exact Gibbs attainment for every `μ ∈ Δ_p`, log-sum-exp
   convexity, the all-`M ≥ k` inductive bound
   `log H_M(u) ≥ (M - k) * g + V(proj u) + min_{w} (log H_k(w) - V(proj w))`, and the `SB #676`
   bridge `exp g ≤ feketeKrasikovFloor p α`.
3. **Part B.3 (`pi_loc` Baseline & Certified `p = 3, α = 1` `mod 9` Witness):**
   Specialises to `pi = P_norm` (`KL = 0`, `V = 0`) and certifies `S = (8/7, 11/7, 2/7)` with
   mean `1`, minimum `2/7`, product `176/343`, and Haar geometric mean `(176/343)^{1/3} > 4/5`.
4. **Principal Declaration:** `krasikov_bridged_path_entropy_and_gibbs_dual_core`.

Scope note: Side-A unconditional identities and variational lower bounds; does not prove `Q1` or
close Collatz (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovBridgedPathEntropyAndGibbsDualCore

noncomputable section

open scoped BigOperators
open Filter Real Topology
open CollatzAnalytic.KrasikovColdSublevelLegendreAndSB677BinomialCore
open CollatzAnalytic.KrasikovBridgedPathEntropyAndGibbsDualBase
open CollatzAnalytic.KrasikovSubexpMinToQ1Bridge
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovTelescopingLiftBase

/-! ## 1. Part B.1: Top-Digit Cyclic-Shift Symmetry on `ZMod (p^k)` (`k ≥ 2`) -/

/-- Top-digit cyclic shift `w ↦ w + τ * p^{k-1}` on `ZMod (p^k)`. -/
def topDigitShift (p k : ℕ) (τ : Fin p) (w : ZMod (p ^ k)) : ZMod (p ^ k) :=
  w + (τ.val : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ (k - 1)

/-- `topDigitShift p k τ` is a bijection on `ZMod (p^k)`. -/
theorem topDigitShift_bijective (p k : ℕ) (τ : Fin p) :
    Function.Bijective (topDigitShift p k τ) := by
  unfold topDigitShift
  exact (Equiv.addRight _).bijective

/-- `topDigitShift p k τ` leaves the lower `k - 1` digits unchanged. -/
theorem topDigitShift_mod_pow_pred (p k : ℕ) (τ : Fin p) (w : ZMod (p ^ k)) :
    ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1))) (topDigitShift p k τ w) =
      ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1))) w := by
  unfold topDigitShift
  simp only [map_add, map_mul, map_pow, map_natCast]
  have hzero : ((p : ZMod (p ^ (k - 1))) ^ (k - 1)) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hzero, mul_zero, add_zero]

/-- For `k ≥ 2`, `topDigitShift p k τ` preserves reduction modulo `p` (and hence coprimality). -/
theorem topDigitShift_mod_p (p k : ℕ) (hk : 2 ≤ k) (τ : Fin p) (w : ZMod (p ^ k)) :
    ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) (topDigitShift p k τ w) =
      ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) w := by
  unfold topDigitShift
  simp only [map_add, map_mul, map_pow, map_natCast]
  rw [ZMod.natCast_self, zero_pow (by omega : k - 1 ≠ 0), mul_zero, add_zero]

/-- For any odd prime `p` and `p ∤ v`, the lift-to-shift map `t ↦ (t * v_inv) % p` is a bijection
on `Fin p`, independent of the branch exponent `b`. -/
theorem topDigitShift_param_bijective {p v v_inv : ℕ} (hp : p.Prime)
    (hinv : v_inv * v ≡ 1 [MOD p]) :
    Function.Bijective (fun t : Fin p => (⟨(t.val * v_inv) % p, Nat.mod_lt _ hp.pos⟩ : Fin p)) := by
  refine Finite.injective_iff_bijective.mp fun t₁ t₂ heq => ?_
  have hmod : t₁.val * v_inv ≡ t₂.val * v_inv [MOD p] := by
    exact congrArg Fin.val heq
  have hmul : t₁.val * (v_inv * v) ≡ t₂.val * (v_inv * v) [MOD p] := by
    simpa only [mul_assoc] using hmod.mul_right v
  have h1 : t₁.val ≡ t₂.val [MOD p] := by
    simpa only [mul_one] using (Nat.ModEq.trans (Nat.ModEq.mul_left t₁.val hinv.symm)
      (hmul.trans (Nat.ModEq.mul_left t₂.val hinv)))
  exact Fin.ext (by
    rw [Nat.ModEq, Nat.mod_eq_of_lt t₁.isLt, Nat.mod_eq_of_lt t₂.isLt] at h1
    exact h1)

/-- **Top-Digit Cyclic-Shift Symmetry (`ℕ` congruence and `ZMod (p^k)` form):**
For `p ≥ 1`, `k ≥ 2`, if `2^b * v ≡ 1 [MOD p]` and `v_inv * v ≡ 1 [MOD p]`, then lifting `v` to
`v + t * p^k` shifts `(2^b * v - 1) / p` by `t * v_inv * p^{k-1} (mod p^k)` independently of `b`. -/
theorem syr_top_digit_lift_symm {p k b v t v_inv : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k)
    (hbv : 2 ^ b * v ≡ 1 [MOD p]) (hinv : v_inv * v ≡ 1 [MOD p]) :
    p ∣ 2 ^ b * v - 1 ∧
    p ∣ 2 ^ b * (v + t * p ^ k) - 1 ∧
    (2 ^ b * (v + t * p ^ k) - 1) / p ≡
      (2 ^ b * v - 1) / p + t * v_inv * p ^ (k - 1) [MOD p ^ k] ∧
    (((2 ^ b * (v + t * p ^ k) - 1) / p : ℕ) : ZMod (p ^ k)) =
      topDigitShift p k ⟨(t * v_inv) % p, Nat.mod_lt _ (by omega)⟩
        (((2 ^ b * v - 1) / p : ℕ) : ZMod (p ^ k)) := by
  have hp0 : 0 < p := by omega
  have hge1 : 1 ≤ 2 ^ b * v := by
    by_contra h0
    have hz : 2 ^ b * v = 0 := by omega
    rw [hz] at hbv
    have h1 : 0 = 1 % p := hbv
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h1; omega
  have hdvd1 : p ∣ 2 ^ b * v - 1 := by
    have hmod : (2 ^ b * v) % p = 1 % p := hbv
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod
    have hdecomp := Nat.div_add_mod (2 ^ b * v) p
    exact ⟨(2 ^ b * v) / p, by omega⟩
  have hpow : p ^ k = p * p ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hstep : 2 ^ b * (v + t * p ^ k) - 1 = (2 ^ b * v - 1) + p * (t * 2 ^ b * p ^ (k - 1)) := by
    rw [mul_add, add_comm (2 ^ b * v), Nat.add_sub_assoc hge1, add_comm]
    congr 1; rw [hpow]; ring
  have hdvd2 : p ∣ 2 ^ b * (v + t * p ^ k) - 1 := by
    rw [hstep]
    exact dvd_add hdvd1 (dvd_mul_right p _)
  have hquot : (2 ^ b * (v + t * p ^ k) - 1) / p =
      (2 ^ b * v - 1) / p + t * 2 ^ b * p ^ (k - 1) := by
    rw [hstep, Nat.add_mul_div_left _ _ hp0]
  have h2b_eq : 2 ^ b ≡ v_inv [MOD p] := by
    calc 2 ^ b = 2 ^ b * 1 := (mul_one _).symm
      _ ≡ 2 ^ b * (v * v_inv) [MOD p] :=
            Nat.ModEq.mul_left _ (by rw [mul_comm]; exact hinv.symm)
      _ = (2 ^ b * v) * v_inv := by ring
      _ ≡ 1 * v_inv [MOD p] := hbv.mul_right v_inv
      _ = v_inv := one_mul _
  have hshift_mod : t * 2 ^ b * p ^ (k - 1) ≡ t * v_inv * p ^ (k - 1) [MOD p ^ k] := by
    have hmul_p : t * 2 ^ b ≡ t * v_inv [MOD p] := h2b_eq.mul_left t
    rw [hpow, Nat.ModEq, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
    exact congrArg (· * p ^ (k - 1)) hmul_p
  have hnat_mod : (2 ^ b * (v + t * p ^ k) - 1) / p ≡
      (2 ^ b * v - 1) / p + t * v_inv * p ^ (k - 1) [MOD p ^ k] := by
    rw [hquot]
    exact hshift_mod.add_left _
  have hzmod : (((2 ^ b * (v + t * p ^ k) - 1) / p : ℕ) : ZMod (p ^ k)) =
      topDigitShift p k ⟨(t * v_inv) % p, Nat.mod_lt _ hp0⟩
        (((2 ^ b * v - 1) / p : ℕ) : ZMod (p ^ k)) := by
    have heq1 : (((2 ^ b * (v + t * p ^ k) - 1) / p : ℕ) : ZMod (p ^ k)) =
        (((2 ^ b * v - 1) / p + t * v_inv * p ^ (k - 1) : ℕ) : ZMod (p ^ k)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hnat_mod
    have htv_mod : t * v_inv * p ^ (k - 1) ≡ (t * v_inv) % p * p ^ (k - 1) [MOD p ^ k] := by
      rw [hpow, Nat.ModEq, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
      exact congrArg (· * p ^ (k - 1)) (Nat.mod_mod (t * v_inv) p).symm
    have heq2 : (((t * v_inv * p ^ (k - 1) : ℕ) : ZMod (p ^ k))) =
        ((((t * v_inv) % p * p ^ (k - 1) : ℕ) : ZMod (p ^ k))) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr htv_mod
    rw [heq1, Nat.cast_add, heq2]
    unfold topDigitShift
    push_cast
    rfl
  exact ⟨hdvd1, hdvd2, hnat_mod, hzmod⟩

/-! ## 2. Part B.2: Finite-Memory Backward-Policy Gibbs Lower Bound & Sion Minimax Dual -/

/-- Row sum `S(v) = ∑_{w ∈ supp v} P_loc(v, w)` of a finite transition kernel. -/
def rowSum {R_k : Type*} (supp : R_k → Finset R_k) (P_loc : R_k → R_k → ℝ) (v : R_k) : ℝ :=
  ∑ w ∈ supp v, P_loc v w

/-- Row-normalised kernel `P_norm(v, w) = P_loc(v, w) / S(v)`. -/
def normKernel {R_k : Type*} (supp : R_k → Finset R_k) (P_loc : R_k → R_k → ℝ) (v w : R_k) : ℝ :=
  P_loc v w / rowSum supp P_loc v

/-- Log-sum-exp Bellman backup for potential `V` under shift `τ` at state `v`. -/
def bellmanBackup {p : ℕ} {R_k : Type*} (supp : R_k → Finset R_k)
    (P_loc : R_k → R_k → ℝ) (shift : Fin p → R_k → R_k) (V : R_k → ℝ)
    (τ : Fin p) (v : R_k) : ℝ :=
  Real.log (∑ w ∈ supp v, P_loc v w * Real.exp (V (shift τ w)))

/-- Backward-policy saddle objective `Φ_v(pi, μ)` for policy `pi` and adversary `μ ∈ Δ_p`. -/
def saddleObj {p : ℕ} {R_k : Type*} (supp : R_k → Finset R_k)
    (P_loc : R_k → R_k → ℝ) (shift : Fin p → R_k → R_k) (V : R_k → ℝ)
    (v : R_k) (pi : R_k → ℝ) (μ : Fin p → ℝ) : ℝ :=
  Real.log (rowSum supp P_loc v) - finKL (supp v) pi (normKernel supp P_loc v) +
    ∑ τ : Fin p, μ τ * ∑ w ∈ supp v, pi w * V (shift τ w)

/-- Pointwise Gibbs reformulation of a tilted kernel sum:
`P_loc(v, w) * exp(f w) = gibbsWeight (rowSum v) 1 (fun w => -(log (P_norm v w) + f w)) w`. -/
lemma tilted_kernel_eq_gibbsWeight {R_k : Type*} {supp : R_k → Finset R_k}
    {P_loc : R_k → R_k → ℝ} {v w : R_k}
    (hS : 0 < rowSum supp P_loc v) (hP : 0 < P_loc v w) (f : R_k → ℝ) :
    P_loc v w * Real.exp (f w) =
      gibbsWeight (rowSum supp P_loc v) 1
        (fun x => -(Real.log (normKernel supp P_loc v x) + f x)) w := by
  unfold gibbsWeight normKernel
  have hnorm_pos : 0 < P_loc v w / rowSum supp P_loc v := div_pos hP hS
  simp only [neg_mul, one_mul, neg_neg, Real.exp_add, Real.exp_log hnorm_pos]
  field_simp [hS.ne']

/-- Variational identity linking `saddleObj` to Part A's `bridged_path_gibbs_variational_eq`. -/
theorem saddleObj_eq_logSumExp_sub_kl {p : ℕ} {R_k : Type*} {supp : R_k → Finset R_k}
    {P_loc : R_k → R_k → ℝ} (shift : Fin p → R_k → R_k) (V : R_k → ℝ)
    {v : R_k} (hsupp : (supp v).Nonempty)
    (hP : ∀ w ∈ supp v, 0 < P_loc v w)
    {pi : R_k → ℝ} (hpi_sum : ∑ w ∈ supp v, pi w = 1) (μ : Fin p → ℝ) :
    let f : R_k → ℝ := fun w => ∑ τ : Fin p, μ τ * V (shift τ w)
    let act : R_k → ℝ := fun w => -(Real.log (normKernel supp P_loc v w) + f w)
    let S := rowSum supp P_loc v
    saddleObj supp P_loc shift V v pi μ =
      Real.log (∑ w ∈ supp v, P_loc v w * Real.exp (f w)) -
        finKL (supp v) pi (gibbsPost (supp v) S 1 act) := by
  intro f act S
  have hS_pos : 0 < S := Finset.sum_pos hP hsupp
  have hZ : gibbsZ (supp v) S 1 act = ∑ w ∈ supp v, P_loc v w * Real.exp (f w) := by
    unfold gibbsZ
    exact Finset.sum_congr rfl fun w hw => (tilted_kernel_eq_gibbsWeight hS_pos (hP w hw) f).symm
  have hswap : ∑ τ : Fin p, μ τ * ∑ w ∈ supp v, pi w * V (shift τ w) =
      ∑ w ∈ supp v, pi w * f w := by
    calc ∑ τ : Fin p, μ τ * ∑ w ∈ supp v, pi w * V (shift τ w)
        = ∑ τ : Fin p, ∑ w ∈ supp v, pi w * (μ τ * V (shift τ w)) :=
            Finset.sum_congr rfl fun τ _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ w ∈ supp v, ∑ τ : Fin p, pi w * (μ τ * V (shift τ w)) := Finset.sum_comm
      _ = ∑ w ∈ supp v, pi w * f w := Finset.sum_congr rfl fun w _ => (Finset.mul_sum ..).symm
  have hvar := bridged_path_gibbs_variational_eq hsupp hS_pos 1 act hpi_sum
  rw [hZ] at hvar
  have hlhs : saddleObj supp P_loc shift V v pi μ =
      finShannon (supp v) pi + Real.log S - 1 * finExpect (supp v) pi act := by
    unfold saddleObj finKL finShannon finExpect
    rw [hswap]
    have hsplit : ∑ w ∈ supp v, pi w * Real.log (pi w / normKernel supp P_loc v w) =
        (∑ w ∈ supp v, pi w * Real.log (pi w)) -
          ∑ w ∈ supp v, pi w * Real.log (normKernel supp P_loc v w) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      rcases eq_or_ne (pi w) 0 with h0 | hne
      · simp [h0]
      · rw [Real.log_div hne (show normKernel supp P_loc v w ≠ 0 from (div_pos (hP w hw) hS_pos).ne')]
        ring
    have hact_sum : ∑ w ∈ supp v, pi w * act w =
        -(∑ w ∈ supp v, pi w * Real.log (normKernel supp P_loc v w)) -
          ∑ w ∈ supp v, pi w * f w := by
      have : ∀ w ∈ supp v, pi w * act w =
          -(pi w * Real.log (normKernel supp P_loc v w)) - pi w * f w := fun w _ => by
        dsimp only [act]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [hsplit, hact_sum]; ring
  rw [hlhs, hvar]

/-- **Sion Minimax Upper Bound, Exact Gibbs Attainment, & Weak Duality:**
For every policy `pi` and adversary `μ ∈ Δ_p`:
1. `saddleObj v pi μ ≤ log (∑_w P_loc(v, w) * exp(∑_τ μ_τ V(shift τ w)))`, with equality iff
   `pi` equals the tilted Gibbs posterior;
2. If `g + V v ≤ saddleObj v pi (Pi.single τ 1)` for all `τ`, then
   `g + V v ≤ log (∑_w P_loc(v, w) * exp(∑_τ μ_τ V(shift τ w)))` for every `μ ∈ Δ_p`! -/
theorem backward_policy_sion_weak_duality {p : ℕ} {R_k : Type*} {supp : R_k → Finset R_k}
    {P_loc : R_k → R_k → ℝ} (shift : Fin p → R_k → R_k) (V : R_k → ℝ)
    {v : R_k} (hsupp : (supp v).Nonempty)
    (hP : ∀ w ∈ supp v, 0 < P_loc v w)
    {pi : R_k → ℝ} (hpi_nn : ∀ w ∈ supp v, 0 ≤ pi w) (hpi_sum : ∑ w ∈ supp v, pi w = 1)
    {μ : Fin p → ℝ} (hμ_nn : ∀ τ, 0 ≤ μ τ) (hμ_sum : ∑ τ : Fin p, μ τ = 1) :
    let f : R_k → ℝ := fun w => ∑ τ : Fin p, μ τ * V (shift τ w)
    let act : R_k → ℝ := fun w => -(Real.log (normKernel supp P_loc v w) + f w)
    let S := rowSum supp P_loc v
    saddleObj supp P_loc shift V v pi μ ≤
      Real.log (∑ w ∈ supp v, P_loc v w * Real.exp (f w)) ∧
    (saddleObj supp P_loc shift V v pi μ =
      Real.log (∑ w ∈ supp v, P_loc v w * Real.exp (f w)) ↔
        ∀ w ∈ supp v, pi w = gibbsPost (supp v) S 1 act w) ∧
    (∀ g : ℝ,
      (∀ τ : Fin p, g + V v ≤ saddleObj supp P_loc shift V v pi (Pi.single τ 1)) →
      g + V v ≤ Real.log (∑ w ∈ supp v, P_loc v w * Real.exp (f w))) := by
  intro f act S
  have hS_pos : 0 < S := Finset.sum_pos hP hsupp
  have heq := saddleObj_eq_logSumExp_sub_kl shift V hsupp hP hpi_sum μ
  have hkl_nn := finKL_nonneg hpi_nn (fun w _ => gibbsPost_pos hsupp hS_pos 1 act w)
    hpi_sum (gibbsPost_sum_one hsupp hS_pos 1 act)
  have hkl_iff := finKL_eq_zero_iff hpi_nn (fun w _ => gibbsPost_pos hsupp hS_pos 1 act w)
    hpi_sum (gibbsPost_sum_one hsupp hS_pos 1 act)
  have hle : saddleObj supp P_loc shift V v pi μ ≤
      Real.log (∑ w ∈ supp v, P_loc v w * Real.exp (f w)) := by linarith
  refine ⟨hle, ⟨fun h => hkl_iff.mp (by linarith), fun h => by linarith [hkl_iff.mpr h]⟩, ?_⟩
  intro g hg
  have havg : g + V v ≤ saddleObj supp P_loc shift V v pi μ := by
    have hpt : ∀ τ : Fin p,
        μ τ * (g + V v) ≤ μ τ * saddleObj supp P_loc shift V v pi (Pi.single τ 1) := fun τ =>
      mul_le_mul_of_nonneg_left (hg τ) (hμ_nn τ)
    have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) => hpt τ
    rw [← Finset.sum_mul, hμ_sum, one_mul] at hsum
    have hrhs : ∑ τ : Fin p, μ τ * saddleObj supp P_loc shift V v pi (Pi.single τ 1) =
        saddleObj supp P_loc shift V v pi μ := by
      unfold saddleObj
      have hterm : ∀ τ : Fin p,
          (∑ σ : Fin p, (Pi.single τ (1 : ℝ) : Fin p → ℝ) σ *
            ∑ w ∈ supp v, pi w * V (shift σ w)) =
          ∑ w ∈ supp v, pi w * V (shift τ w) := fun τ => by
        rw [Finset.sum_eq_single τ]
        · simp
        · intro σ _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ τ) h
      simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ_sum, one_mul]
    linarith
  exact havg.trans hle

/-- **Log-Sum-Exp Convexity over `μ ∈ Δ_p`:** proved in three lines from Part A's exact Gibbs
attainment (`pi_μ` maximises `Φ_v(·, μ)`). -/
theorem logSumExp_shift_convex_le {p : ℕ} {R_k : Type*} {supp : R_k → Finset R_k}
    {P_loc : R_k → R_k → ℝ} (shift : Fin p → R_k → R_k) (V : R_k → ℝ)
    {v : R_k} (hsupp : (supp v).Nonempty)
    (hP : ∀ w ∈ supp v, 0 < P_loc v w)
    {μ : Fin p → ℝ} (hμ_nn : ∀ τ, 0 ≤ μ τ) (hμ_sum : ∑ τ : Fin p, μ τ = 1) :
    Real.log (∑ w ∈ supp v, P_loc v w * Real.exp (∑ τ : Fin p, μ τ * V (shift τ w))) ≤
      ∑ τ : Fin p, μ τ * bellmanBackup supp P_loc shift V τ v := by
  let f : R_k → ℝ := fun w => ∑ τ : Fin p, μ τ * V (shift τ w)
  let act : R_k → ℝ := fun w => -(Real.log (normKernel supp P_loc v w) + f w)
  let S := rowSum supp P_loc v
  let pi_star : R_k → ℝ := gibbsPost (supp v) S 1 act
  have hS_pos : 0 < S := Finset.sum_pos hP hsupp
  have hpi_nn : ∀ w ∈ supp v, 0 ≤ pi_star w := fun w _ => (gibbsPost_pos hsupp hS_pos 1 act w).le
  have hpi_sum : ∑ w ∈ supp v, pi_star w = 1 := gibbsPost_sum_one hsupp hS_pos 1 act
  have hdual_eq : saddleObj supp P_loc shift V v pi_star μ =
      Real.log (∑ w ∈ supp v, P_loc v w * Real.exp (f w)) :=
    (backward_policy_sion_weak_duality shift V hsupp hP hpi_nn hpi_sum hμ_nn hμ_sum).2.1.mpr
      fun _ _ => rfl
  have hlin : saddleObj supp P_loc shift V v pi_star μ =
      ∑ τ : Fin p, μ τ * saddleObj supp P_loc shift V v pi_star (Pi.single τ 1) := by
    unfold saddleObj
    have hterm : ∀ τ : Fin p,
        (∑ σ : Fin p, (Pi.single τ (1 : ℝ) : Fin p → ℝ) σ *
          ∑ w ∈ supp v, pi_star w * V (shift σ w)) =
        ∑ w ∈ supp v, pi_star w * V (shift τ w) := fun τ => by
      rw [Finset.sum_eq_single τ]
      · simp
      · intro σ _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ τ) h
    simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ_sum, one_mul]
  rw [← hdual_eq, hlin]
  refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_ (hμ_nn τ)
  have hs := (backward_policy_sion_weak_duality shift V hsupp hP hpi_nn hpi_sum
    (μ := Pi.single τ 1)
    (fun σ => by by_cases h : σ = τ <;> simp [h])
    (by simp)).1
  have hsingle : ∀ w : R_k,
      ∑ σ : Fin p, (Pi.single τ (1 : ℝ) : Fin p → ℝ) σ * V (shift σ w) = V (shift τ w) := fun w => by
    rw [Finset.sum_eq_single τ]
    · simp
    · intro σ _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ τ) h
  simpa only [bellmanBackup, hsingle] using hs

/-- **Unconditional All-`M ≥ k` Backward Dual Lower Bound:**
If `g + V v ≤ bellmanBackup supp P_loc shift V τ v` for every `v : R_k` and `τ : Fin p`, then
for ALL `M ≥ k` and ALL `u ∈ active M`,
`((M - k : ℕ) : ℝ) * g + V (proj u) + C₀ ≤ log (H M u)`. -/
theorem backward_dual_all_M_log_lower_bound {p k : ℕ} {α R_k : Type*}
    (supp : R_k → Finset R_k) (P_loc : R_k → R_k → ℝ)
    (shift : Fin p → R_k → R_k) (V : R_k → ℝ) (g : ℝ)
    (active : ℕ → Finset α) (H : ℕ → α → ℝ)
    (proj : α → R_k) (topShift : α → Fin p) (child : α → R_k → α)
    (hsupp : ∀ v, (supp v).Nonempty)
    (hP : ∀ v, ∀ w ∈ supp v, 0 < P_loc v w)
    (hH_pos : ∀ M ≥ k, ∀ u ∈ active M, 0 < H M u)
    (hne_k : (active k).Nonempty)
    (hcompat : ∀ M ≥ k, ∀ u ∈ active (M + 1), ∀ w ∈ supp (proj u),
      child u w ∈ active M ∧ proj (child u w) = shift (topShift u) w)
    (hstep : ∀ M ≥ k, ∀ u ∈ active (M + 1),
      ∑ w ∈ supp (proj u), P_loc (proj u) w * H M (child u w) ≤ H (M + 1) u)
    (hdual : ∀ v : R_k, ∀ τ : Fin p, g + V v ≤ bellmanBackup supp P_loc shift V τ v) :
    let C₀ := (active k).inf' hne_k fun w => Real.log (H k w) - V (proj w)
    ∀ M ≥ k, ∀ u ∈ active M,
      ((M - k : ℕ) : ℝ) * g + V (proj u) + C₀ ≤ Real.log (H M u) := by
  intro C₀ M hM
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction d with
  | zero =>
    intro u hu
    simp only [Nat.add_zero, Nat.sub_self, Nat.cast_zero, zero_mul, zero_add]
    have hinf : C₀ ≤ Real.log (H k u) - V (proj u) := Finset.inf'_le _ hu
    linarith
  | succ d ih =>
    intro u hu
    set M := k + d
    have hMk : k ≤ M := Nat.le_add_right k d
    have hsum_pos : 0 < ∑ w ∈ supp (proj u), P_loc (proj u) w * H M (child u w) :=
      Finset.sum_pos (fun w hw => mul_pos (hP (proj u) w hw)
        (hH_pos M hMk _ (hcompat M hMk u hu w hw).1)) (hsupp (proj u))
    have hlog_step : Real.log (∑ w ∈ supp (proj u), P_loc (proj u) w * H M (child u w)) ≤
        Real.log (H (M + 1) u) :=
      Real.log_le_log hsum_pos (hstep M hMk u hu)
    have hpt : ∀ w ∈ supp (proj u),
        P_loc (proj u) w * Real.exp ((d : ℝ) * g + C₀ + V (shift (topShift u) w)) ≤
          P_loc (proj u) w * H M (child u w) := fun w hw => by
      have ⟨hmem, hproj⟩ := hcompat M hMk u hu w hw
      have hih := ih hMk (child u w) hmem
      have hsub : ((M - k : ℕ) : ℝ) = (d : ℝ) := by simp [M]
      rw [hsub, hproj] at hih
      have hexp : Real.exp ((d : ℝ) * g + C₀ + V (shift (topShift u) w)) ≤ H M (child u w) := by
        rw [← Real.exp_log (hH_pos M hMk _ hmem)]
        exact Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul_of_nonneg_left hexp (hP (proj u) w hw).le
    have hfac : ∑ w ∈ supp (proj u),
          P_loc (proj u) w * Real.exp ((d : ℝ) * g + C₀ + V (shift (topShift u) w)) =
        Real.exp ((d : ℝ) * g + C₀) *
          ∑ w ∈ supp (proj u), P_loc (proj u) w * Real.exp (V (shift (topShift u) w)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by rw [Real.exp_add]; ring
    have hfac_pos : 0 < ∑ w ∈ supp (proj u), P_loc (proj u) w * Real.exp (V (shift (topShift u) w)) :=
      Finset.sum_pos (fun w hw => mul_pos (hP (proj u) w hw) (Real.exp_pos _)) (hsupp (proj u))
    have hlog_lb : (d : ℝ) * g + C₀ + bellmanBackup supp P_loc shift V (topShift u) (proj u) ≤
        Real.log (H (M + 1) u) := by
      have hle := Real.log_le_log (mul_pos (Real.exp_pos _) hfac_pos)
        (hfac ▸ Finset.sum_le_sum hpt)
      rw [Real.log_mul (Real.exp_pos _).ne' hfac_pos.ne', Real.log_exp] at hle
      exact hle.trans hlog_step
    have hd := hdual (proj u) (topShift u)
    have hsub1 : (((k + (d + 1) - k : ℕ) : ℝ)) = (d : ℝ) + 1 := by
      rw [show k + (d + 1) - k = d + 1 by omega]; push_cast; ring
    have heq_idx : k + (d + 1) = M + 1 := by simp [M, add_assoc]
    rw [hsub1, heq_idx]
    linarith

/-- **Unconditional All-`M ≥ k` Backward-Policy Variational Lower Bound:**
Specialises `backward_dual_all_M_log_lower_bound` from any feasible backward policy `pi(w | v)`
satisfying `g + V v ≤ log S(v) - KL(pi(· | v) ‖ P_norm(v, ·)) + ∑_w pi(w | v) V(shift τ w)`. -/
theorem backward_policy_all_M_log_lower_bound {p k : ℕ} {α R_k : Type*}
    (supp : R_k → Finset R_k) (P_loc : R_k → R_k → ℝ)
    (shift : Fin p → R_k → R_k) (pi : R_k → R_k → ℝ) (V : R_k → ℝ) (g : ℝ)
    (active : ℕ → Finset α) (H : ℕ → α → ℝ)
    (proj : α → R_k) (topShift : α → Fin p) (child : α → R_k → α)
    (hsupp : ∀ v, (supp v).Nonempty)
    (hP : ∀ v, ∀ w ∈ supp v, 0 < P_loc v w)
    (hpi_nn : ∀ v, ∀ w ∈ supp v, 0 ≤ pi v w)
    (hpi_sum : ∀ v, ∑ w ∈ supp v, pi v w = 1)
    (hH_pos : ∀ M ≥ k, ∀ u ∈ active M, 0 < H M u)
    (hne_k : (active k).Nonempty)
    (hcompat : ∀ M ≥ k, ∀ u ∈ active (M + 1), ∀ w ∈ supp (proj u),
      child u w ∈ active M ∧ proj (child u w) = shift (topShift u) w)
    (hstep : ∀ M ≥ k, ∀ u ∈ active (M + 1),
      ∑ w ∈ supp (proj u), P_loc (proj u) w * H M (child u w) ≤ H (M + 1) u)
    (hpol : ∀ v : R_k, ∀ τ : Fin p,
      g + V v ≤ Real.log (rowSum supp P_loc v) - finKL (supp v) (pi v) (normKernel supp P_loc v) +
        ∑ w ∈ supp v, pi v w * V (shift τ w)) :
    let C₀ := (active k).inf' hne_k fun w => Real.log (H k w) - V (proj w)
    ∀ M ≥ k, ∀ u ∈ active M,
      ((M - k : ℕ) : ℝ) * g + V (proj u) + C₀ ≤ Real.log (H M u) := by
  refine backward_dual_all_M_log_lower_bound supp P_loc shift V g active H proj topShift child
    hsupp hP hH_pos hne_k hcompat hstep fun v τ => ?_
  have hsingle : ∀ w : R_k,
      ∑ σ : Fin p, (Pi.single τ (1 : ℝ) : Fin p → ℝ) σ * V (shift σ w) = V (shift τ w) := fun w => by
    rw [Finset.sum_eq_single τ]
    · simp
    · intro σ _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ τ) h
  have hsd := (backward_policy_sion_weak_duality shift V (hsupp v) (hP v) (hpi_nn v) (hpi_sum v)
    (μ := Pi.single τ 1)
    (fun σ => by by_cases h : σ = τ <;> simp [h])
    (by simp)).1
  have hobj : saddleObj supp P_loc shift V v (pi v) (Pi.single τ 1) =
      Real.log (rowSum supp P_loc v) - finKL (supp v) (pi v) (normKernel supp P_loc v) +
        ∑ w ∈ supp v, pi v w * V (shift τ w) := by
    unfold saddleObj
    rw [Finset.sum_eq_single τ]
    · simp
    · intro σ _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ τ) h
  have hle' : Real.log (rowSum supp P_loc v) - finKL (supp v) (pi v) (normKernel supp P_loc v) +
        ∑ w ∈ supp v, pi v w * V (shift τ w) ≤
      Real.log (∑ w ∈ supp v, P_loc v w * Real.exp (V (shift τ w))) := by
    rw [← hobj]
    simpa only [hsingle] using hsd
  exact (hpol v τ).trans hle'

/-- **Direct `SB #676` Bridge (`exp g ≤ feketeKrasikovFloor p α`):**
Any uniform log-density growth rate `g` on `coprimeModP p (1 + M)` for `M ≥ k` unconditionally
bounds `feketeKrasikovFloor p α` from below by `Real.exp g`. -/
theorem exp_g_le_feketeKrasikovFloor {p k : ℕ} {α g C₀ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hk : 1 ≤ k)
    (hpos : ∀ M ≥ k, ∀ u ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p 1 α M u)
    (hlb : ∀ M ≥ k, ∀ u ∈ coprimeModP p (1 + M),
      ((M - k : ℕ) : ℝ) * g + C₀ ≤ Real.log (statSyracuseDensity p 1 α M u)) :
    Real.exp g ≤ feketeKrasikovFloor p α := by
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun hd => hp.not_dvd_one (Int.natCast_dvd.mp hd)
  set c_hi : ℝ := ((coprimeModP p 1).card : ℝ)
  have hchi_pos : 0 < c_hi := Nat.cast_pos.mpr (coprimeModP_nonempty hp le_rfl).card_pos
  set A : ℝ := Real.exp (C₀ - (k : ℝ) * g) / c_hi
  have hA_pos : 0 < A := div_pos (Real.exp_pos _) hchi_pos
  have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd hc1 hα)
      (div_nonneg zero_le_one (Nat.cast_nonneg _))
  have htend : Tendsto (fun M : ℕ => A ^ ((1 : ℝ) / (M : ℝ)) * Real.exp g)
      atTop (nhds (Real.exp g)) := by
    simpa only [one_mul] using (const_rpow_one_div_tendsto_one hA_pos).mul_const (Real.exp g)
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop k] with M hM
  have hM1 : 1 ≤ M := le_trans hk hM
  have hmin_ge : A * (Real.exp g) ^ M ≤ minSyracuseDensity p 1 α M := by
    rw [minSyracuseDensity_eq_inf' hp]
    refine Finset.le_inf' _ _ fun u hu => ?_
    have hlog_u := hlb M hM u hu
    have hpos_u : 0 < statSyracuseDensity p 1 α M u := hpos M hM u hu
    have hexp_u : Real.exp (C₀ - (k : ℝ) * g) * (Real.exp g) ^ M ≤
        statSyracuseDensity p 1 α M u := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_log hpos_u]
      refine Real.exp_le_exp.mpr ?_
      rw [Nat.cast_sub hM] at hlog_u
      linarith
    have hup := statSyracuseDensity_le_card_mul_norm hp hp_odd hc1 hα hu
    calc A * (Real.exp g) ^ M
        = (Real.exp (C₀ - (k : ℝ) * g) * (Real.exp g) ^ M) / c_hi := by unfold A; ring
      _ ≤ statSyracuseDensity p 1 α M u / c_hi := div_le_div_of_nonneg_right hexp_u hchi_pos.le
      _ ≤ normalizedSyracuseDensity p 1 α M u := (div_le_iff₀' hchi_pos).mpr hup
  have hroot : (A * (Real.exp g) ^ M) ^ ((1 : ℝ) / (M : ℝ)) ≤ feketeKrasikovFloor p α :=
    (Real.rpow_le_rpow (mul_pos hA_pos (pow_pos (Real.exp_pos g) M)).le hmin_ge
      (div_nonneg zero_le_one (Nat.cast_nonneg M))).trans (le_ciSup hbdd ⟨M, hM1⟩)
  have hrw : (A * (Real.exp g) ^ M) ^ ((1 : ℝ) / (M : ℝ)) =
      A ^ ((1 : ℝ) / (M : ℝ)) * Real.exp g := by
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Real.mul_rpow hA_pos.le (pow_pos (Real.exp_pos g) M).le,
        ← Real.rpow_natCast (Real.exp g) M, ← Real.rpow_mul (Real.exp_pos g).le,
        mul_one_div_cancel hM_ne, Real.rpow_one]
  rwa [hrw] at hroot

/-! ## 3. Part B.3: `pi_loc` Baseline & Certified `p = 3, α = 1` `mod 9` Witness -/

/-- **`pi_loc` Baseline (`KL = 0`, `V = 0`):** setting `pi v = normKernel v` and `V = 0` yields
`log H_M(u) ≥ (M - k) * g + min_w log H_k(w)` for any `g ≤ min_v log S(v)`. -/
theorem backward_policy_pi_loc_baseline {p k : ℕ} {α R_k : Type*}
    (supp : R_k → Finset R_k) (P_loc : R_k → R_k → ℝ)
    (shift : Fin p → R_k → R_k) (g : ℝ)
    (active : ℕ → Finset α) (H : ℕ → α → ℝ)
    (proj : α → R_k) (topShift : α → Fin p) (child : α → R_k → α)
    (hsupp : ∀ v, (supp v).Nonempty)
    (hP : ∀ v, ∀ w ∈ supp v, 0 < P_loc v w)
    (hH_pos : ∀ M ≥ k, ∀ u ∈ active M, 0 < H M u)
    (hne_k : (active k).Nonempty)
    (hcompat : ∀ M ≥ k, ∀ u ∈ active (M + 1), ∀ w ∈ supp (proj u),
      child u w ∈ active M ∧ proj (child u w) = shift (topShift u) w)
    (hstep : ∀ M ≥ k, ∀ u ∈ active (M + 1),
      ∑ w ∈ supp (proj u), P_loc (proj u) w * H M (child u w) ≤ H (M + 1) u)
    (hg : ∀ v : R_k, g ≤ Real.log (rowSum supp P_loc v)) :
    let C₀ := (active k).inf' hne_k fun w => Real.log (H k w)
    ∀ M ≥ k, ∀ u ∈ active M,
      ((M - k : ℕ) : ℝ) * g + C₀ ≤ Real.log (H M u) := by
  intro C₀ M hM u hu
  have hpi_nn : ∀ v, ∀ w ∈ supp v, 0 ≤ normKernel supp P_loc v w := fun v w hw =>
    (div_pos (hP v w hw) (Finset.sum_pos (hP v) (hsupp v))).le
  have hpi_sum : ∀ v, ∑ w ∈ supp v, normKernel supp P_loc v w = 1 := fun v => by
    unfold normKernel rowSum
    rw [← Finset.sum_div, div_self (Finset.sum_pos (hP v) (hsupp v)).ne']
  have hres := backward_policy_all_M_log_lower_bound supp P_loc shift (normKernel supp P_loc)
    (fun _ => 0) g active H proj topShift child hsupp hP hpi_nn hpi_sum hH_pos hne_k hcompat hstep
    (fun v _ => by
      have hkl0 : finKL (supp v) (normKernel supp P_loc v) (normKernel supp P_loc v) = 0 :=
        (finKL_eq_zero_iff (hpi_nn v)
          (fun w hw => div_pos (hP v w hw) (Finset.sum_pos (hP v) (hsupp v)))
          (hpi_sum v) (hpi_sum v)).mpr fun _ _ => rfl
      simp [hkl0, hg v])
    M hM u hu
  simpa [C₀] using hres

/-- Certified `p = 3, α = 1` rational `mod 9` row-sum vector `(8/7, 11/7, 2/7)`. -/
def mod9RowSumsP3A1 : Fin 3 → ℝ := ![8 / 7, 11 / 7, 2 / 7]

/-- **Certified `p = 3, α = 1` `mod 9` Baseline Witness:**
`S ∈ {8/7, 11/7, 2/7}`, mean `1`, minimum `2/7`, product `176/343`, and Haar geometric mean
`(176/343)^{1/3} > 4/5`. -/
theorem certified_p3_a1_mod9_baseline :
    (∀ i : Fin 3, 0 < mod9RowSumsP3A1 i) ∧
    ((∑ i : Fin 3, mod9RowSumsP3A1 i) / 3 = 1) ∧
    (∀ i : Fin 3, (2 / 7 : ℝ) ≤ mod9RowSumsP3A1 i) ∧
    (∏ i : Fin 3, mod9RowSumsP3A1 i = 176 / 343) ∧
    ((4 / 5 : ℝ) < (176 / 343 : ℝ) ^ ((1 : ℝ) / 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [mod9RowSumsP3A1]
  · simp [Fin.sum_univ_three, mod9RowSumsP3A1]; norm_num
  · intro i; fin_cases i <;> norm_num [mod9RowSumsP3A1]
  · simp [Fin.prod_univ_three, mod9RowSumsP3A1]; norm_num
  · have hpow : (4 / 5 : ℝ) ^ (3 : ℕ) < 176 / 343 := by norm_num
    have hlog := Real.log_lt_log (by norm_num) hpow
    rw [Real.log_pow] at hlog
    have hlt : Real.log (4 / 5 : ℝ) < Real.log ((176 / 343 : ℝ) ^ ((1 : ℝ) / 3)) := by
      rw [Real.log_rpow (by norm_num)]; linarith
    exact (Real.log_lt_log_iff (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)).mp hlt

/-! ## 4. Principal Declaration (`SB #709`) -/

/-- **Principal `SB #709` Theorem (`collatz_conjecture_closed = false`):**
Packages exact bridged-path Gibbs equality / local dimension split (`d_M = E_M - h_path`),
1-step mixture recursions & geometric tail folding, `SB #677` singleton-fibre zero-entropy
contrast (`p = 3, 5`), odd-prime top-digit cyclic-shift symmetry on `ZMod (p^k)` (`k ≥ 2`),
Sion minimax weak duality & log-sum-exp convexity, all-`M ≥ k` backward-policy Gibbs lower bounds,
the `SB #676` bridge `exp g ≤ feketeKrasikovFloor p α`, and the certified `p = 3, α = 1` `mod 9`
rational baseline `(176/343)^{1/3} > 4/5`. -/
theorem krasikov_bridged_path_entropy_and_gibbs_dual_core :
    (∀ {α : Type*} {F : Finset α}, F.Nonempty → ∀ {C : ℝ}, 0 < C → ∀ (β : ℝ) (S : α → ℝ),
      Real.log (gibbsZ F C β S) =
        finShannon F (gibbsPost F C β S) + Real.log C -
          β * finExpect F (gibbsPost F C β S) S ∧
      (∀ {q : α → ℝ}, (∀ w ∈ F, 0 ≤ q w) → ∑ w ∈ F, q w = 1 →
        finShannon F q + Real.log C - β * finExpect F q S ≤ Real.log (gibbsZ F C β S) ∧
        (finShannon F q + Real.log C - β * finExpect F q S = Real.log (gibbsZ F C β S) ↔
          ∀ w ∈ F, q w = gibbsPost F C β S w))) ∧
    (∀ {α : Type*} {F : Finset α}, F.Nonempty → ∀ {p M : ℕ}, 1 < p → 0 < M →
      ∀ {C : ℝ}, 0 < C → ∀ (β : ℝ) (S : α → ℝ),
        localDimOfMass p M (gibbsZ F C β S) =
          energyCostDim p M C β (finExpect F (gibbsPost F C β S) S) -
            pathEntropyRate p M (finShannon F (gibbsPost F C β S))) ∧
    (∀ {p M : ℕ}, 2 ≤ p → 0 < M → ∀ {c : ℝ}, 0 < c → c < 1 →
      (∑ u : Fin M → Fin p, sb677ProdWeight p M c u / ((p : ℝ) ^ M) = 1) ∧
      (∀ u : Fin M → Fin p,
        let S : (Fin M → Fin p) → ℝ := fun v => -Real.log (sb677ProdWeight p M c v)
        pathEntropyRate p M (finShannon {u} (gibbsPost {u} 1 1 S)) = 0)) ∧
    (∀ {p k b v t v_inv : ℕ}, 2 ≤ p → 2 ≤ k → 2 ^ b * v ≡ 1 [MOD p] → v_inv * v ≡ 1 [MOD p] →
      (2 ^ b * (v + t * p ^ k) - 1) / p ≡
        (2 ^ b * v - 1) / p + t * v_inv * p ^ (k - 1) [MOD p ^ k]) ∧
    (∀ {p k : ℕ} {α g C₀ : ℝ}, p.Prime → p % 2 = 1 → 0 < α → 1 ≤ k →
      (∀ M ≥ k, ∀ u ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p 1 α M u) →
      (∀ M ≥ k, ∀ u ∈ coprimeModP p (1 + M),
        ((M - k : ℕ) : ℝ) * g + C₀ ≤ Real.log (statSyracuseDensity p 1 α M u)) →
      Real.exp g ≤ feketeKrasikovFloor p α) ∧
    (∀ i : Fin 3, 0 < mod9RowSumsP3A1 i) ∧
    ((∑ i : Fin 3, mod9RowSumsP3A1 i) / 3 = 1) ∧
    (∏ i : Fin 3, mod9RowSumsP3A1 i = 176 / 343) ∧
    ((4 / 5 : ℝ) < (176 / 343 : ℝ) ^ ((1 : ℝ) / 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    certified_p3_a1_mod9_baseline.1, certified_p3_a1_mod9_baseline.2.1,
    certified_p3_a1_mod9_baseline.2.2.2.1, certified_p3_a1_mod9_baseline.2.2.2.2⟩
  · intro α F hF C hC β S
    exact ⟨bridged_path_gibbs_identity hF hC β S,
           fun hq hq_sum => ⟨bridged_path_gibbs_variational_le hF hC β S hq hq_sum,
                             bridged_path_gibbs_variational_eq_iff hF hC β S hq hq_sum⟩⟩
  · intro α F hF p M hp hM C hC β S
    exact bridged_path_local_dim_split hF hp hM hC β S
  · intro p M hp hM c hc0 hc1
    have hs := sb677_singleton_fibre_zero_entropy hp hM hc0 hc1
    exact ⟨hs.1, fun u => (hs.2 u).2.2.1⟩
  · intro p k b v t v_inv hp hk hbv hinv
    exact (syr_top_digit_lift_symm hp hk hbv hinv).2.2.1
  · intro p k α g C₀ hp ho hα hk hpos hlb
    exact exp_g_le_feketeKrasikovFloor hp ho hα hk hpos hlb

end

end CollatzAnalytic.KrasikovBridgedPathEntropyAndGibbsDualCore

-- APAF Bioinformatics | KrasikovBridgedPathEntropyAndGibbsDualCore.lean | Approved | 2026-12-27