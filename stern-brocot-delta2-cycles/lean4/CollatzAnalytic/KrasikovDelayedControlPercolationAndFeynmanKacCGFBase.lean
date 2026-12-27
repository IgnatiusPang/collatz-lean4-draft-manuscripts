/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleCore

/-!
# `(B - 2)`-Step Delayed-Control Shift & Bellman Tower Degeneracy (`SB #700` Base, Part A)

Unconditional, non-closing Side-A theorems (`collatz_conjecture_closed = false`; zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub
imports; zero private helper clones), reusing `SB #682`, `SB #698`, and `SB #699`
(`entryKernelInf`, `entryKernelPolicy`, `entryKernelUnif`, `pUnifRow`, `modP2RowSum`,
`modP2RowSum_pos`, `entryKernelInf_rowSum_eq`, `entryBand_coarse_rect_kernel_policy_indep_and_B_inv`,
`rectCoarseKernel`, `dlog_mod_pk_bij`, `gPowMod`):

1. **Exact `(B - 2)`-Step Delayed-Control Shift Identity** for any odd prime `p`, `B ≥ 3`,
   coupled exponents `(j_ℓ, s_ℓ)` and arbitrary intermediate lifts `(t_1, ..., t_{B-3})`:
   - `u_m^{(t_0)} ≡ u_m^{(0)} (mod p^2)` identically for all `0 ≤ m ≤ B - 3`,
   - `u_{B-2}^{(t_0)} ≡ u_{B-2}^{(0)} + t_0 · p · 2^{-∑ j_ℓ} ≡ u_{B-2}^{(0)} + t_0 · p · 2^{S_net} (mod p^2)`.
2. **Exact Coarseness Promotion & Intermediate-Policy Independence** of the `(B - 2)`-step
   channel `C_B(u_0; t_0 → b mod p^2)`, **Bellman Tower Child Degeneracy** (`V_k(u_0, t_0)`
   constant across all `t_0` for `1 ≤ k ≤ B - 2`), and **Partition-Function `t_0`-Invariance**
   `Z_{B-2}(u_0, t_0)`.
-/

namespace CollatzAnalytic.KrasikovDelayedControlPercolationAndFeynmanKacCGFBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumCore
open CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleDlog
open CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleCore

/-! ## 1. Exact `(B - 2)`-Step Delayed-Control Shift Identity (Part A.1-A.2) -/

/-- Reusable odd-prime Fermat congruence: `2^((p - 1) * (s + 1)) * (x * p^e) ≡ x * p^e [ZMOD p^(e + 1)]`. -/
lemma two_pow_gs_mul_pow_modEq {p e s : ℕ} {x : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (2 : ℤ) ^ ((p - 1) * (s + 1)) * (x * (p : ℤ) ^ e) ≡ x * (p : ℤ) ^ e [ZMOD (p : ℤ) ^ (e + 1)] := by
  have hgs_p : (2 : ℤ) ^ ((p - 1) * (s + 1)) ≡ 1 [ZMOD (p : ℤ)] := by
    have : Fact p.Prime := ⟨hp⟩
    refine (ZMod.intCast_eq_intCast_iff _ _ _).mp ?_
    push_cast
    rw [pow_mul, ZMod.pow_card_sub_one_eq_one fun h0 => by
      have hp2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
      have := hp.two_le; omega, one_pow]
  rcases Int.modEq_iff_dvd.mp hgs_p with ⟨q, hq⟩
  refine Int.modEq_iff_dvd.mpr ⟨x * q, ?_⟩
  rw [pow_succ']
  calc x * (p : ℤ) ^ e - (2 : ℤ) ^ ((p - 1) * (s + 1)) * (x * (p : ℤ) ^ e)
      = (1 - (2 : ℤ) ^ ((p - 1) * (s + 1))) * (x * (p : ℤ) ^ e) := by ring
    _ = ((p : ℤ) * q) * (x * (p : ℤ) ^ e) := by rw [hq]
    _ = (p : ℤ) * (p : ℤ) ^ e * (x * q) := by ring

/-- Exact step-0 shift identity (`e = B - 1`): changing `t_0` to `0` shifts `u_1` by
`2^{j_0} * (u_1^{(t_0)} - u_1^{(0)}) ≡ t_0 * p^(B - 2) [ZMOD p^(B - 1)]`. -/
lemma delay_step0_shift {p B j s : ℕ} {u0 t0 u1_a u1_b : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 3 ≤ B)
    (ha : (p : ℤ) * ((2 : ℤ) ^ j * u1_a) + 1 ≡
      (2 : ℤ) ^ ((p - 1) * (s + 1)) * (u0 + t0 * (p : ℤ) ^ (B - 1)) [ZMOD (p : ℤ) ^ B])
    (hb : (p : ℤ) * ((2 : ℤ) ^ j * u1_b) + 1 ≡
      (2 : ℤ) ^ ((p - 1) * (s + 1)) * u0 [ZMOD (p : ℤ) ^ B]) :
    (2 : ℤ) ^ j * (u1_a - u1_b) ≡ t0 * (p : ℤ) ^ (B - 2) [ZMOD (p : ℤ) ^ (B - 1)] := by
  have hdiff : (p : ℤ) * ((2 : ℤ) ^ j * (u1_a - u1_b)) ≡
      (2 : ℤ) ^ ((p - 1) * (s + 1)) * (t0 * (p : ℤ) ^ (B - 1)) [ZMOD (p : ℤ) ^ B] := by
    have hsub := ha.sub hb
    have hL : (p : ℤ) * ((2 : ℤ) ^ j * u1_a) + 1 - ((p : ℤ) * ((2 : ℤ) ^ j * u1_b) + 1) =
        (p : ℤ) * ((2 : ℤ) ^ j * (u1_a - u1_b)) := by ring
    have hR : (2 : ℤ) ^ ((p - 1) * (s + 1)) * (u0 + t0 * (p : ℤ) ^ (B - 1)) -
        (2 : ℤ) ^ ((p - 1) * (s + 1)) * u0 =
        (2 : ℤ) ^ ((p - 1) * (s + 1)) * (t0 * (p : ℤ) ^ (B - 1)) := by ring
    rwa [hL, hR] at hsub
  have hg_mul := two_pow_gs_mul_pow_modEq (p := p) (e := B - 1) (s := s) (x := t0) hp hp_odd
  rw [show (B - 1) + 1 = B by omega] at hg_mul
  have hfull : (p : ℤ) * ((2 : ℤ) ^ j * (u1_a - u1_b)) ≡
      (p : ℤ) * (t0 * (p : ℤ) ^ (B - 2)) [ZMOD (p : ℤ) ^ B] := by
    have h1 := hdiff.trans hg_mul
    have hpB1 : (p : ℤ) * (t0 * (p : ℤ) ^ (B - 2)) = t0 * (p : ℤ) ^ (B - 1) := by
      rw [show (p : ℤ) ^ (B - 1) = (p : ℤ) * (p : ℤ) ^ (B - 2) by
        conv_lhs => rw [show B - 1 = (B - 2) + 1 by omega, pow_succ']]; ring
    rwa [hpB1]
  rcases Int.modEq_iff_dvd.mp hfull with ⟨q, hq⟩
  refine Int.modEq_iff_dvd.mpr ⟨q, ?_⟩
  have hpB : (p : ℤ) ^ B = (p : ℤ) * (p : ℤ) ^ (B - 1) := by
    conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ']
  rw [hpB] at hq
  exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by linarith)

/-- Clean step-coupled state record for a length-`m` coupled Syracuse path (`m ≤ B - 2`). -/
def ValidCoupledStep (p B : ℕ) (u_a t_a u_b t_b u_a' u_b' : ℤ) (j s : ℕ) : Prop :=
  (p : ℤ) * ((2 : ℤ) ^ j * u_a') + 1 ≡
    (2 : ℤ) ^ ((p - 1) * (s + 1)) * (u_a + t_a * (p : ℤ) ^ (B - 1)) [ZMOD (p : ℤ) ^ B] ∧
  (p : ℤ) * ((2 : ℤ) ^ j * u_b') + 1 ≡
    (2 : ℤ) ^ ((p - 1) * (s + 1)) * (u_b + t_b * (p : ℤ) ^ (B - 1)) [ZMOD (p : ℤ) ^ B]

/-- **Exact Delayed-Control Trajectory Theorem (`m = 1..B-2`):**
Along ANY coupled sequence of `m` steps (`1 ≤ m ≤ B - 2`) with initial lift `(t_0, 0)` and
**arbitrary different** intermediate lifts `(t_ℓ^a, t_ℓ^b)`:
1. `2^{∑ j_ℓ} * (u_m^a - u_m^b) ≡ t_0 * p^(B - 1 - m) [ZMOD p^(B - m)]`,
2. For all `m ≤ B - 3`: `u_m^a ≡ u_m^b [ZMOD p^2]` identically,
3. At `m = B - 2`: `u_{B-2}^a ≡ u_{B-2}^b + t_0 * p * 2^{-∑ j_ℓ} [ZMOD p^2]`
   (equivalently `u_{B-2}^a ≡ u_{B-2}^b + t_0 * p * 2^{S_net} [ZMOD p^2]`). -/
theorem delay_path_exact_shift {p B : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 3 ≤ B)
    (t0 : ℤ) :
    ∀ (m : ℕ) (u_a u_b : ℕ → ℤ) (t_a t_b : ℕ → ℤ) (j_seq s_seq : ℕ → ℕ),
      1 ≤ m → m ≤ B - 2 →
      u_a 0 = u_b 0 → t_a 0 = t0 → t_b 0 = 0 →
      (∀ ℓ < m, ValidCoupledStep p B (u_a ℓ) (t_a ℓ) (u_b ℓ) (t_b ℓ)
        (u_a (ℓ + 1)) (u_b (ℓ + 1)) (j_seq ℓ) (s_seq ℓ)) →
      (2 : ℤ) ^ (∑ ℓ ∈ Finset.range m, j_seq ℓ) * (u_a m - u_b m) ≡
        t0 * (p : ℤ) ^ (B - 1 - m) [ZMOD (p : ℤ) ^ (B - m)] := by
  intro m u_a u_b t_a t_b j_seq s_seq hm1 hmB hu0 hta0 htb0 hsteps
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hs0 := hsteps 0 (by omega)
      rw [Finset.sum_range_one, show B - 1 - 1 = B - 2 by omega]
      unfold ValidCoupledStep at hs0
      rw [hu0, hta0, htb0, zero_mul, add_zero] at hs0
      exact delay_step0_shift hp hp_odd hB hs0.1 hs0.2
    · have hk1 : 1 ≤ k := by omega
      have hprev := ih hk1 (by omega) (fun ℓ hℓ => hsteps ℓ (by omega))
      set sumJ := ∑ ℓ ∈ Finset.range k, j_seq ℓ
      have hsk := hsteps k (by omega)
      have hsub_step : (p : ℤ) * ((2 : ℤ) ^ (sumJ + j_seq k) * (u_a (k + 1) - u_b (k + 1))) ≡
          (2 : ℤ) ^ ((p - 1) * (s_seq k + 1)) *
            ((2 : ℤ) ^ sumJ * (u_a k - u_b k) +
              (2 : ℤ) ^ sumJ * (t_a k - t_b k) * (p : ℤ) ^ (B - 1)) [ZMOD (p : ℤ) ^ B] := by
        have hsub := (hsk.1.sub hsk.2).mul_left ((2 : ℤ) ^ sumJ)
        have hL : (2 : ℤ) ^ sumJ * ((p : ℤ) * ((2 : ℤ) ^ j_seq k * u_a (k + 1)) + 1 -
            ((p : ℤ) * ((2 : ℤ) ^ j_seq k * u_b (k + 1)) + 1)) =
            (p : ℤ) * ((2 : ℤ) ^ (sumJ + j_seq k) * (u_a (k + 1) - u_b (k + 1))) := by
          rw [pow_add]; ring
        have hR : (2 : ℤ) ^ sumJ * ((2 : ℤ) ^ ((p - 1) * (s_seq k + 1)) *
              (u_a k + t_a k * (p : ℤ) ^ (B - 1)) -
            (2 : ℤ) ^ ((p - 1) * (s_seq k + 1)) * (u_b k + t_b k * (p : ℤ) ^ (B - 1))) =
            (2 : ℤ) ^ ((p - 1) * (s_seq k + 1)) *
              ((2 : ℤ) ^ sumJ * (u_a k - u_b k) +
                (2 : ℤ) ^ sumJ * (t_a k - t_b k) * (p : ℤ) ^ (B - 1)) := by ring
        rwa [hL, hR] at hsub
      have hd_e1_B : (p : ℤ) ^ (B - k) ∣ (p : ℤ) ^ B := pow_dvd_pow (p : ℤ) (by omega)
      have hd_e1_B1 : (p : ℤ) ^ (B - k) ∣ (p : ℤ) ^ (B - 1) := pow_dvd_pow (p : ℤ) (by omega)
      have ht_zero : (2 : ℤ) ^ sumJ * (t_a k - t_b k) * (p : ℤ) ^ (B - 1) ≡
          0 [ZMOD (p : ℤ) ^ (B - k)] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd_e1_B1 _)
      have hg_mul := two_pow_gs_mul_pow_modEq (p := p) (e := B - 1 - k) (s := s_seq k) (x := t0) hp hp_odd
      rw [show (B - 1 - k) + 1 = B - k by omega] at hg_mul
      have hfull : (p : ℤ) * ((2 : ℤ) ^ (sumJ + j_seq k) * (u_a (k + 1) - u_b (k + 1))) ≡
          (p : ℤ) * (t0 * (p : ℤ) ^ (B - 1 - (k + 1))) [ZMOD (p : ℤ) ^ (B - k)] := by
        have hsum := hprev.add ht_zero
        rw [add_zero] at hsum
        have h1 := (hsub_step.of_dvd hd_e1_B).trans (hsum.mul_left _)
        have hpe : (p : ℤ) * (t0 * (p : ℤ) ^ (B - 1 - (k + 1))) = t0 * (p : ℤ) ^ (B - 1 - k) := by
          rw [show (p : ℤ) ^ (B - 1 - k) = (p : ℤ) * (p : ℤ) ^ (B - 1 - (k + 1)) by
            conv_lhs => rw [show B - 1 - k = (B - 1 - (k + 1)) + 1 by omega, pow_succ']]; ring
        rw [hpe]; exact h1.trans hg_mul
      rw [Finset.sum_range_succ, show B - (k + 1) = B - 1 - k by omega]
      rcases Int.modEq_iff_dvd.mp hfull with ⟨q, hq⟩
      refine Int.modEq_iff_dvd.mpr ⟨q, ?_⟩
      have hpk : (p : ℤ) ^ (B - k) = (p : ℤ) * (p : ℤ) ^ (B - 1 - k) := by
        conv_lhs => rw [show B - k = (B - 1 - k) + 1 by omega, pow_succ']
      rw [hpk] at hq
      exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by linarith)

/-- **Corollaries of `delay_path_exact_shift`:**
1. Exact `mod p^2` invariance `u_m^a ≡ u_m^b [ZMOD p^2]` for all `0 ≤ m ≤ B - 3`.
2. Exact `(B - 2)`-step shift `u_{B-2}^a ≡ u_{B-2}^b + t_0 * p * 2^{S_net} [ZMOD p^2]`,
   and `2^{∑ j_ℓ} * (u_{B-2}^a - u_{B-2}^b) ≡ t_0 * p [ZMOD p^2]`. -/
theorem delay_path_mod_p2_invariance_and_shift {p B : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 3 ≤ B)
    (t0 : ℤ) (u_a u_b t_a t_b : ℕ → ℤ) (j_seq s_seq : ℕ → ℕ)
    (hu0 : u_a 0 = u_b 0) (hta0 : t_a 0 = t0) (htb0 : t_b 0 = 0)
    (hsteps : ∀ ℓ < B - 2, ValidCoupledStep p B (u_a ℓ) (t_a ℓ) (u_b ℓ) (t_b ℓ)
      (u_a (ℓ + 1)) (u_b (ℓ + 1)) (j_seq ℓ) (s_seq ℓ))
    (hbound : ∀ ℓ < B - 2, j_seq ℓ ≤ (p - 1) * (s_seq ℓ + 1)) :
    (∀ m ≤ B - 3, u_a m ≡ u_b m [ZMOD (p : ℤ) ^ 2]) ∧
    (2 : ℤ) ^ (∑ ℓ ∈ Finset.range (B - 2), j_seq ℓ) * (u_a (B - 2) - u_b (B - 2)) ≡
      t0 * (p : ℤ) [ZMOD (p : ℤ) ^ 2] ∧
    u_a (B - 2) ≡ u_b (B - 2) +
      t0 * (p : ℤ) * (2 : ℤ) ^ (∑ ℓ ∈ Finset.range (B - 2), ((p - 1) * (s_seq ℓ + 1) - j_seq ℓ))
        [ZMOD (p : ℤ) ^ 2] := by
  have hinv : ∀ m ≤ B - 3, u_a m ≡ u_b m [ZMOD (p : ℤ) ^ 2] := fun m hm => by
    by_cases hm0 : m = 0
    · subst hm0; rw [hu0]
    · have hsh := (delay_path_exact_shift hp hp_odd hB t0 m u_a u_b t_a t_b j_seq s_seq
        (by omega) (by omega) hu0 hta0 htb0 (fun ℓ hℓ => hsteps ℓ (by omega))).of_dvd
        (pow_dvd_pow (p : ℤ) (by omega : 2 ≤ B - m))
      have hrhs : t0 * (p : ℤ) ^ (B - 1 - m) ≡ 0 [ZMOD (p : ℤ) ^ 2] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) (by omega)) _)
      have h0 : (2 : ℤ) ^ (∑ ℓ ∈ Finset.range m, j_seq ℓ) * (u_a m - u_b m) ≡
          0 [ZMOD (p : ℤ) ^ 2] := hsh.trans hrhs
      have hcop : IsCoprime ((2 : ℤ) ^ (∑ ℓ ∈ Finset.range m, j_seq ℓ)) ((p : ℤ) ^ 2) := by
        have h2p : Nat.Coprime 2 p :=
          Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
            have := Nat.mod_eq_zero_of_dvd hd; omega
        exact_mod_cast (h2p.pow_left _).pow_right 2
      have hdvd : (p : ℤ) ^ 2 ∣ u_a m - u_b m :=
        hcop.symm.dvd_of_dvd_mul_left (Int.modEq_zero_iff_dvd.mp h0)
      exact Int.modEq_iff_dvd.mpr (by simpa [sub_eq_add_neg] using hdvd.neg_right)
  have hfinal := delay_path_exact_shift hp hp_odd hB t0 (B - 2) u_a u_b t_a t_b j_seq s_seq
    (by omega) le_rfl hu0 hta0 htb0 hsteps
  have hfinal' : (2 : ℤ) ^ (∑ ℓ ∈ Finset.range (B - 2), j_seq ℓ) * (u_a (B - 2) - u_b (B - 2)) ≡
      t0 * (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    simpa [show B - 1 - (B - 2) = 1 by omega, show B - (B - 2) = 2 by omega] using hfinal
  set sumJ := ∑ ℓ ∈ Finset.range (B - 2), j_seq ℓ
  set sNet := ∑ ℓ ∈ Finset.range (B - 2), ((p - 1) * (s_seq ℓ + 1) - j_seq ℓ)
  have hsum_eq : sumJ + sNet = ∑ ℓ ∈ Finset.range (B - 2), (p - 1) * (s_seq ℓ + 1) := by
    simp only [sumJ, sNet, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ hℓ => Nat.add_sub_of_le (hbound ℓ (Finset.mem_range.mp hℓ))
  have hinv_p : (2 : ℤ) ^ sNet * (2 : ℤ) ^ sumJ ≡ 1 [ZMOD (p : ℤ)] := by
    have : Fact p.Prime := ⟨hp⟩
    refine (ZMod.intCast_eq_intCast_iff _ _ _).mp ?_
    push_cast; rw [← pow_add, add_comm, hsum_eq]
    have h2d : (2 : ZMod p) ^ (p - 1) = 1 :=
      ZMod.pow_card_sub_one_eq_one fun h0 => by
        have : p ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
        have := hp.two_le; omega
    have hprod : ∀ S : Finset ℕ, (2 : ZMod p) ^ (∑ ℓ ∈ S, (p - 1) * (s_seq ℓ + 1)) = 1 := fun S => by
      induction S using Finset.induction with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, pow_add, pow_mul, h2d, one_pow, one_mul, ih]
    exact hprod (Finset.range (B - 2))
  have hshift_snet : u_a (B - 2) ≡ u_b (B - 2) + t0 * (p : ℤ) * (2 : ℤ) ^ sNet [ZMOD (p : ℤ) ^ 2] := by
    rcases Int.modEq_iff_dvd.mp hinv_p with ⟨q, hq⟩
    have hm := hfinal'.mul_left ((2 : ℤ) ^ sNet)
    have h1 : (2 : ℤ) ^ sNet * ((2 : ℤ) ^ sumJ * (u_a (B - 2) - u_b (B - 2))) ≡
        u_a (B - 2) - u_b (B - 2) [ZMOD (p : ℤ) ^ 2] := by
      have hp_div : (p : ℤ) ∣ u_a (B - 2) - u_b (B - 2) := by
        have h0p : (2 : ℤ) ^ sumJ * (u_a (B - 2) - u_b (B - 2)) ≡ 0 [ZMOD (p : ℤ)] :=
          (hfinal'.of_dvd (dvd_pow_self (p : ℤ) (by decide))).trans
            (Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))
        have hcop : IsCoprime ((2 : ℤ) ^ sumJ) (p : ℤ) := by
          have h2p : Nat.Coprime 2 p :=
            Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
              have := Nat.mod_eq_zero_of_dvd hd; omega
          exact_mod_cast h2p.pow_left _
        exact hcop.symm.dvd_of_dvd_mul_left (Int.modEq_zero_iff_dvd.mp h0p)
      rcases hp_div with ⟨w, hw⟩
      refine Int.modEq_iff_dvd.mpr ⟨w * q, ?_⟩
      calc (u_a (B - 2) - u_b (B - 2)) -
            (2 : ℤ) ^ sNet * ((2 : ℤ) ^ sumJ * (u_a (B - 2) - u_b (B - 2)))
          = (1 - (2 : ℤ) ^ sNet * (2 : ℤ) ^ sumJ) * (u_a (B - 2) - u_b (B - 2)) := by ring
        _ = ((p : ℤ) * q) * ((p : ℤ) * w) := by rw [hq, hw]
        _ = (p : ℤ) ^ 2 * (w * q) := by ring
    have hdiff_eq : u_a (B - 2) - u_b (B - 2) ≡
        t0 * (p : ℤ) * (2 : ℤ) ^ sNet [ZMOD (p : ℤ) ^ 2] :=
      h1.symm.trans (hm.trans (by ring_nf; exact Int.ModEq.refl _))
    have hadd := hdiff_eq.add_right (u_b (B - 2))
    have hL : u_a (B - 2) - u_b (B - 2) + u_b (B - 2) = u_a (B - 2) := by ring
    have hR : t0 * (p : ℤ) * (2 : ℤ) ^ sNet + u_b (B - 2) =
        u_b (B - 2) + t0 * (p : ℤ) * (2 : ℤ) ^ sNet := by ring
    rwa [hL, hR] at hadd
  exact ⟨hinv, hfinal', hshift_snet⟩

/-! ## 2. Exact Coarseness Promotion, `C_B` Independence, Tower Degeneracy & `Z_{B-2}` (Part A.3) -/

/-- Policy row-normalised kernel `P_{σ, row}(u, u') = L_σ(u, u') / S_{p, w_e}(u mod p)`. -/
def pPolicyRow (p B : ℕ) (hp : 0 < p) (w_e : ℝ) (σ : Fin (p ^ (B - 2)) → Fin p)
    (u u' : Fin (p ^ (B - 2))) : ℝ :=
  entryKernelPolicy p B w_e σ u u' / modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp⟩

/-- `k`-coarseness in discrete-log coordinates: `f u` depends only on `u.val % p^(k - 1)`
(so `k = 1` means constant, `k = 2` means `mod p^2` residue class, ..., `k = B - 2` means
`mod p^(B - 2)` residue class). -/
def IsCoarseEntry (p B k : ℕ) (f : Fin (p ^ (B - 2)) → ℝ) : Prop :=
  ∀ u₁ u₂ : Fin (p ^ (B - 2)), u₁.val % p ^ (k - 1) = u₂.val % p ^ (k - 1) → f u₁ = f u₂

/-- Apply `L_∞` with explicit lift `t : Fin p`. -/
def applyLInfLift (p B : ℕ) (w_e : ℝ) (u : Fin (p ^ (B - 2))) (t : Fin p)
    (f : Fin (p ^ (B - 2)) → ℝ) : ℝ :=
  ∑ u' : Fin (p ^ (B - 2)),
    entryKernelInf p B w_e (u.val + t.val * p ^ (B - 2)) (gPowMod p (B - 1) u'.val) * f u'

/-- Apply `L_σ` to a vector `f`. -/
def applyLPolicy (p B : ℕ) (w_e : ℝ) (σ : Fin (p ^ (B - 2)) → Fin p)
    (f : Fin (p ^ (B - 2)) → ℝ) (u : Fin (p ^ (B - 2))) : ℝ :=
  ∑ u' : Fin (p ^ (B - 2)), entryKernelPolicy p B w_e σ u u' * f u'

/-- Apply `L_unif` to a vector `f`. -/
def applyLUnif (p B : ℕ) (w_e : ℝ) (f : Fin (p ^ (B - 2)) → ℝ) (u : Fin (p ^ (B - 2))) : ℝ :=
  ∑ u' : Fin (p ^ (B - 2)), entryKernelUnif p B w_e u u' * f u'

/-- Apply `P_{σ, row}` to a vector `f`. -/
def applyPPolicy (p B : ℕ) (hp : 0 < p) (w_e : ℝ) (σ : Fin (p ^ (B - 2)) → Fin p)
    (f : Fin (p ^ (B - 2)) → ℝ) (u : Fin (p ^ (B - 2))) : ℝ :=
  ∑ u' : Fin (p ^ (B - 2)), pPolicyRow p B hp w_e σ u u' * f u'

/-- Apply `P_{unif, row}` to a vector `f`. -/
def applyPUnif (p B : ℕ) (hp : 0 < p) (w_e : ℝ) (f : Fin (p ^ (B - 2)) → ℝ)
    (u : Fin (p ^ (B - 2))) : ℝ :=
  ∑ u' : Fin (p ^ (B - 2)), pUnifRow p B hp w_e u u' * f u'

/-- **Exact Single-Step Delayed-Control Coarseness Promotion Lemma (`1 ≤ k ≤ B - 2`):**
For every `k`-coarse vector `f` (`1 ≤ k ≤ B - 2`):
1. `applyLInfLift p B w_e u t f` is **identically independent of the lift `t : Fin p`**,
2. `applyLInfLift p B w_e u t f = applyLUnif p B w_e f u` for every `t : Fin p`,
3. `applyLPolicy p B w_e σ f = applyLUnif p B w_e f` and
   `applyPPolicy p B hp.pos w_e σ f = applyPUnif p B hp.pos w_e f` for every policy `σ`,
4. If `k + 1 ≤ B - 2`, then `IsCoarseEntry p B (k + 1) (applyLUnif p B w_e f)` and
   `IsCoarseEntry p B (k + 1) (applyPUnif p B hp.pos w_e f)`. -/
theorem coarse_step_lift_indep_and_promote {p B k : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hk : 1 ≤ k) (hkB : k ≤ B - 2) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (f : Fin (p ^ (B - 2)) → ℝ) (hf : IsCoarseEntry p B k f) :
    (∀ (u : Fin (p ^ (B - 2))) (t₁ t₂ : Fin p),
      applyLInfLift p B w_e u t₁ f = applyLInfLift p B w_e u t₂ f) ∧
    (∀ (u : Fin (p ^ (B - 2))) (t : Fin p),
      applyLInfLift p B w_e u t f = applyLUnif p B w_e f u) ∧
    (∀ (σ : Fin (p ^ (B - 2)) → Fin p), applyLPolicy p B w_e σ f = applyLUnif p B w_e f) ∧
    (∀ (σ : Fin (p ^ (B - 2)) → Fin p),
      applyPPolicy p B hp.pos w_e σ f = applyPUnif p B hp.pos w_e f) ∧
    IsCoarseEntry p B (k + 1) (applyLUnif p B w_e f) ∧
    IsCoarseEntry p B (k + 1) (applyPUnif p B hp.pos w_e f) := by
  have hB3 : 3 ≤ B := by omega
  have hval_eval : ∀ (u : Fin (p ^ (B - 2))) (t : Fin p),
      ∃ g : Fin (p ^ k) → ℝ,
        (∀ u₀ : Fin (p ^ (B - 2)), ∀ t₀ : Fin p,
          applyLInfLift p B w_e u₀ t₀ f = g ⟨u₀.val % p ^ k, Nat.mod_lt _ (pow_pos hp.pos k)⟩) ∧
        (∃ h : Fin (p ^ k) → ℝ,
          ∀ u₀ : Fin (p ^ (B - 2)), ∀ t₀ : Fin p,
            applyLInfLift p B w_e u₀ t₀ f / modP2RowSum p w_e ⟨u₀.val % p, Nat.mod_lt _ hp.pos⟩ =
              h ⟨u₀.val % p ^ k, Nat.mod_lt _ (pow_pos hp.pos k)⟩) := fun _ _ => by
    by_cases hk1 : k = 1
    · subst hk1
      have hf_const : ∀ u' : Fin (p ^ (B - 2)), f u' = f ⟨0, pow_pos hp.pos _⟩ := fun u' =>
        hf u' ⟨0, pow_pos hp.pos _⟩ (by simp [Nat.mod_one])
      refine ⟨fun a => modP2RowSum p w_e ⟨a.val % p, Nat.mod_lt _ hp.pos⟩ * f ⟨0, pow_pos hp.pos _⟩,
        ?_, fun _ => f ⟨0, pow_pos hp.pos _⟩, ?_⟩
      · intro u₀ t₀; unfold applyLInfLift; simp_rw [hf_const, ← Finset.sum_mul]
        rw [entryKernelInf_rowSum_eq hp hp_odd hprim hnw hB3 hw0 hw1]
        congr 2; ext
        have hmod : (u₀.val + t₀.val * p ^ (B - 2)) % p = u₀.val % p := by
          rcases dvd_pow_self p (by omega : B - 2 ≠ 0) with ⟨q, hq⟩
          rw [show t₀.val * p ^ (B - 2) = p * (t₀.val * q) by rw [hq]; ring,
              Nat.add_mul_mod_self_left]
        simp [pow_one, hmod]
      · intro u₀ t₀; unfold applyLInfLift; simp_rw [hf_const, ← Finset.sum_mul]
        rw [entryKernelInf_rowSum_eq hp hp_odd hprim hnw hB3 hw0 hw1]
        have hmod : (u₀.val + t₀.val * p ^ (B - 2)) % p = u₀.val % p := by
          rcases dvd_pow_self p (by omega : B - 2 ≠ 0) with ⟨q, hq⟩
          rw [show t₀.val * p ^ (B - 2) = p * (t₀.val * q) by rw [hq]; ring,
              Nat.add_mul_mod_self_left]
        rw [show (⟨(u₀.val + t₀.val * p ^ (B - 2)) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) =
            ⟨u₀.val % p, Nat.mod_lt _ hp.pos⟩ from Fin.ext hmod]
        exact mul_div_cancel_left₀ _ (modP2RowSum_pos _ hp hp_odd hprim hnw hw0 hw1).ne'
    · have hk2 : 2 ≤ k := by omega
      -- Choose representative for each class `b ∈ Fin (p^(k - 1))`
      let rep : Fin (p ^ (k - 1)) → Fin (p ^ (B - 2)) := fun b =>
        ⟨b.val, lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right hp.pos (by omega))⟩
      let hfn : Fin (p ^ k) → ℝ := fun a =>
        ∑ b : Fin (p ^ (k - 1)), rectCoarseKernel p k hp.pos w_e a b * f (rep b)
      let gfn : Fin (p ^ k) → ℝ := fun a =>
        modP2RowSum p w_e ⟨a.val % p, Nat.mod_lt _ hp.pos⟩ * hfn a
      have hdiv_eq : ∀ u₀ : Fin (p ^ (B - 2)), ∀ t₀ : Fin p,
          applyLInfLift p B w_e u₀ t₀ f / modP2RowSum p w_e ⟨u₀.val % p, Nat.mod_lt _ hp.pos⟩ =
            hfn ⟨u₀.val % p ^ k, Nat.mod_lt _ (pow_pos hp.pos k)⟩ := fun u₀ t₀ => by
        set a : Fin (p ^ k) := ⟨u₀.val % p ^ k, Nat.mod_lt _ (pow_pos hp.pos k)⟩
        have hamod : a.val % p = u₀.val % p := Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))
        have hSpos : 0 < modP2RowSum p w_e ⟨u₀.val % p, Nat.mod_lt _ hp.pos⟩ :=
          modP2RowSum_pos _ hp hp_odd hprim hnw hw0 hw1
        rw [div_eq_inv_mul]; unfold applyLInfLift
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun u' : Fin (p ^ (B - 2)) =>
              (⟨u'.val % p ^ (k - 1), Nat.mod_lt _ (pow_pos hp.pos _)⟩ : Fin (p ^ (k - 1))))
            (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hfilt : Finset.univ.filter (fun u' : Fin (p ^ (B - 2)) =>
              (⟨u'.val % p ^ (k - 1), Nat.mod_lt _ (pow_pos hp.pos _)⟩ : Fin (p ^ (k - 1))) = b) =
            Finset.univ.filter (fun u' : Fin (p ^ (B - 2)) => u'.val % p ^ (k - 1) = b.val) := by
          ext u'; simp [Fin.ext_iff]
        rw [hfilt]
        have hf_eq : ∀ u' ∈ Finset.univ.filter (fun u' : Fin (p ^ (B - 2)) =>
              u'.val % p ^ (k - 1) = b.val), f u' = f (rep b) := fun u' hu' =>
          hf u' (rep b) (by
            rw [(Finset.mem_filter.mp hu').2]
            exact (Nat.mod_eq_of_lt b.isLt).symm)
        rw [Finset.sum_congr rfl (fun u' hu' => by rw [hf_eq u' hu']), ← Finset.sum_mul, ← mul_assoc]
        congr 1
        have hrc := (entryBand_coarse_rect_kernel_policy_indep_and_B_inv
          hp hp_odd hprim hnw hk2 hkB hw0 hw1 (fun _ => t₀) a b u₀ rfl).1
        rw [show (⟨a.val % p, Nat.mod_lt _ hp.pos⟩ : Fin p) =
            ⟨u₀.val % p, Nat.mod_lt _ hp.pos⟩ from Fin.ext hamod] at hrc
        exact hrc
      refine ⟨gfn, fun u₀ t₀ => ?_, hfn, hdiv_eq⟩
      have hd := hdiv_eq u₀ t₀
      have hSpos : modP2RowSum p w_e ⟨u₀.val % p, Nat.mod_lt _ hp.pos⟩ ≠ 0 :=
        (modP2RowSum_pos _ hp hp_odd hprim hnw hw0 hw1).ne'
      have hamod : (u₀.val % p ^ k) % p = u₀.val % p := Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))
      dsimp only [gfn]
      rw [show (⟨(u₀.val % p ^ k) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) =
          ⟨u₀.val % p, Nat.mod_lt _ hp.pos⟩ from Fin.ext hamod]
      rw [← hd, mul_div_cancel₀ _ hSpos]
  obtain ⟨g, hg, h, hh⟩ := hval_eval ⟨0, pow_pos hp.pos _⟩ ⟨0, hp.pos⟩
  have hindep : ∀ (u : Fin (p ^ (B - 2))) (t₁ t₂ : Fin p),
      applyLInfLift p B w_e u t₁ f = applyLInfLift p B w_e u t₂ f := fun u t₁ t₂ => by
    rw [hg u t₁, hg u t₂]
  have hunif_eq : ∀ (u : Fin (p ^ (B - 2))) (t : Fin p),
      applyLInfLift p B w_e u t f = applyLUnif p B w_e f u := fun u t => by
    unfold applyLUnif entryKernelUnif
    have hrew : ∀ u' : Fin (p ^ (B - 2)),
        (p : ℝ)⁻¹ * (∑ t' : Fin p,
            entryKernelInf p B w_e (u.val + t'.val * p ^ (B - 2)) (gPowMod p (B - 1) u'.val)) * f u' =
          (p : ℝ)⁻¹ * ∑ t' : Fin p,
            entryKernelInf p B w_e (u.val + t'.val * p ^ (B - 2)) (gPowMod p (B - 1) u'.val) * f u' :=
      fun u' => by rw [mul_assoc, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun u' _ => hrew u'), ← Finset.mul_sum, Finset.sum_comm]
    have hsum : ∑ t' : Fin p, ∑ u' : Fin (p ^ (B - 2)),
          entryKernelInf p B w_e (u.val + t'.val * p ^ (B - 2)) (gPowMod p (B - 1) u'.val) * f u' =
        ∑ _t' : Fin p, applyLInfLift p B w_e u t f :=
      Finset.sum_congr rfl fun t' _ => hindep u t' t
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by exact_mod_cast hp.ne_zero)]
  have hpolL : ∀ σ, applyLPolicy p B w_e σ f = applyLUnif p B w_e f := fun σ =>
    funext fun u => hunif_eq u (σ u)
  have hpolP : ∀ σ, applyPPolicy p B hp.pos w_e σ f = applyPUnif p B hp.pos w_e f := fun σ =>
    funext fun u => by
      have h1 : applyPPolicy p B hp.pos w_e σ f u =
          applyLPolicy p B w_e σ f u / modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp.pos⟩ := by
        unfold applyPPolicy pPolicyRow applyLPolicy; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : applyPUnif p B hp.pos w_e f u =
          applyLUnif p B w_e f u / modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp.pos⟩ := by
        unfold applyPUnif pUnifRow applyLUnif; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, h2, hpolL σ]
  have hcL : IsCoarseEntry p B (k + 1) (applyLUnif p B w_e f) := fun u₁ u₂ heq => by
    rw [← hunif_eq u₁ ⟨0, hp.pos⟩, ← hunif_eq u₂ ⟨0, hp.pos⟩, hg u₁ ⟨0, hp.pos⟩, hg u₂ ⟨0, hp.pos⟩]
    congr 1; exact Fin.ext (by simpa using heq)
  have hcP : IsCoarseEntry p B (k + 1) (applyPUnif p B hp.pos w_e f) := fun u₁ u₂ heq => by
    have h2 : ∀ u, applyPUnif p B hp.pos w_e f u =
        applyLInfLift p B w_e u ⟨0, hp.pos⟩ f / modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp.pos⟩ :=
      fun u => by
        rw [hunif_eq u ⟨0, hp.pos⟩]; unfold applyPUnif pUnifRow applyLUnif
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2 u₁, h2 u₂, hh u₁ ⟨0, hp.pos⟩, hh u₂ ⟨0, hp.pos⟩]
    congr 1; exact Fin.ext (by simpa using heq)
  exact ⟨hindep, hunif_eq, hpolL, hpolP, hcL, hcP⟩

/-- Iterated `P_{σ, row}` applied `m` times to `f`. -/
def iterApplyP (p B : ℕ) (hp : 0 < p) (w_e : ℝ) (σ : Fin (p ^ (B - 2)) → Fin p) :
    ℕ → (Fin (p ^ (B - 2)) → ℝ) → (Fin (p ^ (B - 2)) → ℝ)
  | 0, f => f
  | m + 1, f => applyPPolicy p B hp w_e σ (iterApplyP p B hp w_e σ m f)

/-- Iterated `L_σ` applied `m` times to `f`. -/
def iterApplyL (p B : ℕ) (w_e : ℝ) (σ : Fin (p ^ (B - 2)) → Fin p) :
    ℕ → (Fin (p ^ (B - 2)) → ℝ) → (Fin (p ^ (B - 2)) → ℝ)
  | 0, f => f
  | m + 1, f => applyLPolicy p B w_e σ (iterApplyL p B w_e σ m f)

/-- Iterated `P_{unif, row}` applied `m` times to `f`. -/
def iterApplyPUnif (p B : ℕ) (hp : 0 < p) (w_e : ℝ) :
    ℕ → (Fin (p ^ (B - 2)) → ℝ) → (Fin (p ^ (B - 2)) → ℝ)
  | 0, f => f
  | m + 1, f => applyPUnif p B hp w_e (iterApplyPUnif p B hp w_e m f)

/-- Iterated `L_unif` applied `m` times to `f`. -/
def iterApplyLUnif (p B : ℕ) (w_e : ℝ) :
    ℕ → (Fin (p ^ (B - 2)) → ℝ) → (Fin (p ^ (B - 2)) → ℝ)
  | 0, f => f
  | m + 1, f => applyLUnif p B w_e (iterApplyLUnif p B w_e m f)

/-- **Exact `(B - 2)`-Step Channel `C_B(u_0; t_0 → r mod p^2)`:**
`C_B(u_0; t_0 → r) = (1 / S(u_0 mod p)) * (L_∞(u_0 + t_0 p^(B-2), ·) · (P_σ^{B-3} 1_{· ≡ r mod p}))`. -/
def delayedChannelCB (p B : ℕ) (hp : 0 < p) (w_e : ℝ) (σ : Fin (p ^ (B - 2)) → Fin p)
    (u0 : Fin (p ^ (B - 2))) (t0 r : Fin p) : ℝ :=
  applyLInfLift p B w_e u0 t0
    (iterApplyP p B hp w_e σ (B - 3) (fun u' => if u'.val % p = r.val then 1 else 0)) /
    modP2RowSum p w_e ⟨u0.val % p, Nat.mod_lt _ hp⟩

/-- **Exact Intermediate-Policy Independence of `C_B` (`B ≥ 3`):**
For ANY two policies `σ₁, σ₂`, `C_B` is **identically equal** everywhere! -/
theorem delayedChannelCB_policy_indep {p B : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (σ₁ σ₂ : Fin (p ^ (B - 2)) → Fin p)
    (u0 : Fin (p ^ (B - 2))) (t0 r : Fin p) :
    delayedChannelCB p B hp.pos w_e σ₁ u0 t0 r =
      delayedChannelCB p B hp.pos w_e σ₂ u0 t0 r := by
  have hind : ∀ (σ : Fin (p ^ (B - 2)) → Fin p) (m : ℕ), m ≤ B - 3 →
      let f0 : Fin (p ^ (B - 2)) → ℝ := fun u' => if u'.val % p = r.val then 1 else 0
      iterApplyP p B hp.pos w_e σ m f0 = iterApplyPUnif p B hp.pos w_e m f0 ∧
      (m < B - 3 → IsCoarseEntry p B (m + 2) (iterApplyPUnif p B hp.pos w_e m f0)) := by
    intro σ m hm f0
    induction m with
    | zero =>
      refine ⟨rfl, fun _ u₁ u₂ heq => ?_⟩
      simp only [iterApplyPUnif, f0, show (0 : ℕ) + 2 - 1 = 1 by decide, pow_one] at heq ⊢
      rw [heq]
    | succ k ih =>
      obtain ⟨heq_k, hcoarse_k⟩ := ih (by omega)
      have hc := hcoarse_k (by omega)
      have hstep := coarse_step_lift_indep_and_promote hp hp_odd hprim hnw
        (k := k + 2) (by omega) (by omega) hw0 hw1 _ hc
      refine ⟨?_, fun _ => hstep.2.2.2.2.2⟩
      simp only [iterApplyP, iterApplyPUnif, heq_k]
      exact hstep.2.2.2.1 σ
  unfold delayedChannelCB
  rw [(hind σ₁ (B - 3) le_rfl).1, (hind σ₂ (B - 3) le_rfl).1]

/-- Finite-horizon Bellman tower: `V_0 = 1`, `V_{k+1}(u) = min_{t : Fin p} (L_∞ V_k)(u + t p^(B-2))`. -/
def bellmanTower (p B : ℕ) (hp : 0 < p) (w_e : ℝ) : ℕ → Fin (p ^ (B - 2)) → ℝ
  | 0, _ => 1
  | k + 1, u =>
    Finset.univ.inf' ⟨⟨0, hp.pos⟩, Finset.mem_univ _⟩
      (fun t : Fin p => applyLInfLift p B w_e u t (bellmanTower p B hp w_e k))

/-- **Exact Bellman Tower Child Degeneracy (`1 ≤ k ≤ B - 2`):**
All `p` lifted children of every state `u ∈ E_{B-1}` are identically equal for every
`1 ≤ k ≤ B - 2`, and `V_k = L_unif^k 1`. -/
theorem bellmanTower_child_degeneracy {p B : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1) :
    ∀ k : ℕ, 1 ≤ k → k ≤ B - 2 →
      (∀ (u : Fin (p ^ (B - 2))) (t₁ t₂ : Fin p),
        applyLInfLift p B w_e u t₁ (bellmanTower p B hp.pos w_e (k - 1)) =
          applyLInfLift p B w_e u t₂ (bellmanTower p B hp.pos w_e (k - 1))) ∧
      bellmanTower p B hp.pos w_e k = iterApplyLUnif p B w_e k (fun _ => 1) := by
  have hind : ∀ m : ℕ, m ≤ B - 3 →
      bellmanTower p B hp.pos w_e m = iterApplyLUnif p B w_e m (fun _ => 1) ∧
      IsCoarseEntry p B (m + 1) (bellmanTower p B hp.pos w_e m) := by
    intro m hm
    induction m with
    | zero => exact ⟨rfl, fun _ _ _ => rfl⟩
    | succ r ih =>
      obtain ⟨heq_r, hc_r⟩ := ih (by omega)
      have hstep := coarse_step_lift_indep_and_promote hp hp_odd hprim hnw
        (k := r + 1) (by omega) (by omega) hw0 hw1 _ hc_r
      have hveq : bellmanTower p B hp.pos w_e (r + 1) =
          applyLUnif p B w_e (bellmanTower p B hp.pos w_e r) := funext fun u => by
        unfold bellmanTower
        have hall : ∀ t : Fin p,
            applyLInfLift p B w_e u t (bellmanTower p B hp.pos w_e r) =
              applyLUnif p B w_e (bellmanTower p B hp.pos w_e r) u := fun t => hstep.2.1 u t
        simp_rw [hall]
        exact Finset.inf'_const _ _
      exact ⟨by rw [hveq, heq_r]; rfl, by rw [hveq]; exact hstep.2.2.2.2.1⟩
  intro k hk1 hkB
  obtain ⟨heq_p, hc_p⟩ := hind (k - 1) (by omega)
  have hstep := coarse_step_lift_indep_and_promote hp hp_odd hprim hnw
    (k := k) hk1 hkB hw0 hw1 _ (by simpa [Nat.sub_add_cancel hk1] using hc_p)
  refine ⟨hstep.1, ?_⟩
  have hveq : bellmanTower p B hp.pos w_e k =
      applyLUnif p B w_e (bellmanTower p B hp.pos w_e (k - 1)) := funext fun u => by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    unfold bellmanTower
    simp_rw [hstep.2.1 u]
    exact Finset.inf'_const _ _
  conv_rhs => rw [show k = (k - 1) + 1 by omega]
  rw [hveq, heq_p]; rfl

/-- **`(B - 2)`-Step Feynman-Kac Partition Function `Z_{B-2}(u_0, t_0)` `t_0`-Invariance (`B ≥ 3`):**
For ANY intermediate policy `σ`, `Z_{B-2}(u_0, t_0) = (L_∞ L_σ^{B-3} 1)(u_0 + t_0 p^(B-2))`
is identically independent of `t_0`. -/
theorem partitionFn_Bm2_t0_invariant {p B : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (σ : Fin (p ^ (B - 2)) → Fin p)
    (u0 : Fin (p ^ (B - 2))) (t₁ t₂ : Fin p) :
    applyLInfLift p B w_e u0 t₁ (iterApplyL p B w_e σ (B - 3) (fun _ => 1)) =
      applyLInfLift p B w_e u0 t₂ (iterApplyL p B w_e σ (B - 3) (fun _ => 1)) := by
  have hind : ∀ m : ℕ, m ≤ B - 3 →
      iterApplyL p B w_e σ m (fun _ => 1) = iterApplyLUnif p B w_e m (fun _ => 1) ∧
      IsCoarseEntry p B (m + 1) (iterApplyL p B w_e σ m (fun _ => 1)) := by
    intro m hm
    induction m with
    | zero => exact ⟨rfl, fun _ _ _ => rfl⟩
    | succ r ih =>
      obtain ⟨heq_r, hc_r⟩ := ih (by omega)
      have hstep := coarse_step_lift_indep_and_promote hp hp_odd hprim hnw
        (k := r + 1) (by omega) (by omega) hw0 hw1 _ hc_r
      refine ⟨by simp only [iterApplyL, iterApplyLUnif, ← heq_r, hstep.2.2.1 σ], ?_⟩
      simp only [iterApplyL, hstep.2.2.1 σ]; exact hstep.2.2.2.2.1
  have hc := (hind (B - 3) le_rfl).2
  have hstep := coarse_step_lift_indep_and_promote hp hp_odd hprim hnw
    (k := B - 2) (by omega) le_rfl hw0 hw1 _ (by simpa [show B - 3 + 1 = B - 2 by omega] using hc)
  exact hstep.1 u0 t₁ t₂

end

end CollatzAnalytic.KrasikovDelayedControlPercolationAndFeynmanKacCGFBase

-- APAF Bioinformatics | KrasikovDelayedControlPercolationAndFeynmanKacCGFBase.lean | Approved | 2026-12-27
