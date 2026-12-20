/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.AllShellDiamondAndExpTiltBase

/-!
# Zero-Dimension Full-Dual-Group Spectrum & High-`p` Moment Collapse (`#610` Base 1B)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`) on the actual
unweighted Collatz strict-ballot tree `C_L`:
1. **Theorem 1A (`zero_dim_full_dual_group_exponential_decay`):** For every `η > 0`, there exist
   `c_dec > 0` and `L₀` such that for all `L ≥ L₀` and every odd shift `c : ℤ`, at least
   `2^L - 2^⌊η * L⌋₊` frequencies `r ∈ ZMod (2^L)` satisfy
   `‖ballotNu 0 0 L (c * r)‖ ≤ lambdaFree6 ^ ⌊c_dec * L⌋₊`.
2. **Theorem 1B (`subexp_exceptional_superpoly_decay_full_dual_group`):** Super-polynomial decay
   `(L + 1)^(-D)` outside `≤ 2^⌊η * L⌋₊` frequencies in `ZMod (2^L)`.
3. **Theorem 2 (`high_p_odd_shell_moment_collapse`):** For every `η > 0`, eventually for all
   `p ≥ p₀`, `∑_{r₀ odd < 2^L} ‖ballotNu 0 0 L r₀‖^p ≤ 2^(η * L)`.
-/

namespace CollatzAnalytic.AllShellZeroDimSpectrumAndMomentBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.FreeDepthUniqueLiftCardBase
open CollatzAnalytic.AllShellDiamondAndExpTiltBase

/-! ## 1. Elementary Polynomial-vs-Exponential Helpers -/

private lemma two_pow_ge_quad_div_two (n : ℕ) : n * (n - 1) ≤ 2 * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      cases n with
      | zero => simp
      | succ k =>
          have hlin : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt Nat.lt_two_pow_self
          rw [pow_succ']
          simp only [Nat.add_sub_cancel] at ih ⊢
          nlinarith only [ih, hlin]

private lemma two_pow_ge_cube_div_six (n : ℕ) : n * (n - 1) * (n - 2) ≤ 6 * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      cases n with
      | zero => simp
      | succ n1 =>
          cases n1 with
          | zero => simp
          | succ k =>
              have hq := two_pow_ge_quad_div_two (k + 2)
              have hk2 : 3 * (k + 2) * (k + 1) ≤ 6 * 2 ^ (k + 2) := by
                have hsub : k + 2 - 1 = k + 1 := by omega
                rw [hsub] at hq
                nlinarith only [hq]
              have hsub1 : k + 1 + 1 + 1 - 1 = k + 2 := by omega
              have hsub2 : k + 1 + 1 + 1 - 2 = k + 1 := by omega
              have hsub_ih : k + 1 + 1 - 2 = k := by omega
              have hsub_ih1 : k + 1 + 1 - 1 = k + 1 := by omega
              rw [hsub1, hsub2, pow_succ']
              simp only [hsub_ih1, hsub_ih] at ih
              have hlin : (k + 2 + 1) * (k + 2) * (k + 1) =
                  (k + 2) * (k + 1) * k + 3 * (k + 2) * (k + 1) := by ring
              calc (k + 1 + 1 + 1) * (k + 2) * (k + 1)
                  = (k + 2 + 1) * (k + 2) * (k + 1) := by ring
                _ = (k + 2) * (k + 1) * k + 3 * (k + 2) * (k + 1) := hlin
                _ ≤ 6 * 2 ^ (k + 2) + 6 * 2 ^ (k + 2) := by
                    refine Nat.add_le_add ?_ hk2
                    have : (k + 1 + 1) * (k + 1) * k = (k + 2) * (k + 1) * k := by ring
                    omega
                _ = 6 * (2 * 2 ^ (k + 2)) := by ring

private lemma exists_M_for_rate (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, 4 ≤ M ∧ 4096 * (M : ℝ) ^ 2 < (2 : ℝ) ^ (δ * (M : ℝ)) := by
  set δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ one_pos
  have hδ'_le1 : δ' ≤ 1 := min_le_right δ 1
  have hδ'_le : δ' ≤ δ := min_le_left δ 1
  set M : ℕ := Nat.ceil (1000000 / δ' ^ 4) + 16
  refine ⟨M, by omega, ?_⟩
  set t : ℕ := ⌊δ' * (M : ℝ)⌋₊
  have ht_le : (t : ℝ) ≤ δ * (M : ℝ) :=
    (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hδ'_le (Nat.cast_nonneg M))
  have ht_ge : δ' * (M : ℝ) - 1 ≤ (t : ℝ) := by
    have := Nat.lt_floor_add_one (δ' * (M : ℝ)); linarith
  have hM_ge : 1000000 / δ' ^ 4 ≤ (M : ℝ) := by
    have := Nat.le_ceil (1000000 / δ' ^ 4)
    have h1 : ((Nat.ceil (1000000 / δ' ^ 4) : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : _ ≤ M)
    linarith
  have hδM : (1000000 : ℝ) ≤ δ' ^ 4 * (M : ℝ) := by
    have := mul_le_mul_of_nonneg_left hM_ge (pow_pos hδ'_pos 4).le
    field_simp [hδ'_pos.ne'] at this ⊢; linarith
  have hδ3M : 1000000 ≤ δ' ^ 3 * (M : ℝ) := by
    have h4eq : δ' ^ 4 * (M : ℝ) = δ' * (δ' ^ 3 * (M : ℝ)) := by ring
    have hnn3 : 0 ≤ δ' ^ 3 * (M : ℝ) := by positivity
    nlinarith only [hδM, hδ'_le1, hδ'_pos, h4eq, hnn3]
  have hδ1M : 1000000 ≤ δ' * (M : ℝ) := by
    have hsq : δ' ^ 2 ≤ 1 := by nlinarith only [hδ'_le1, hδ'_pos]
    have h3eq : δ' ^ 3 * (M : ℝ) = δ' ^ 2 * (δ' * (M : ℝ)) := by ring
    have hnn1 : 0 ≤ δ' * (M : ℝ) := by positivity
    nlinarith only [hδ3M, hsq, h3eq, hnn1]
  have hbig_t : (100 : ℝ) ≤ (t : ℝ) := by linarith
  have ht2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  have h3 : (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) ≤ 6 * (2 : ℝ) ^ t := by
    have hs1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    have hs2 : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by
      rw [Nat.cast_sub ht2]; norm_num
    rw [← hs1, ← hs2]; exact_mod_cast two_pow_ge_cube_div_six t
  have h2t_ge : ((t : ℝ) ^ 3) / 12 ≤ (2 : ℝ) ^ t := by
    have hlin : (t : ℝ) ^ 3 / 2 ≤ (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) := by
      have : (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) = (t : ℝ) ^ 3 - 3 * (t : ℝ) ^ 2 + 2 * (t : ℝ) := by ring
      rw [this]; nlinarith only [hbig_t]
    linarith
  have h2t_le : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (δ * (M : ℝ)) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ht_le
  have ht_lo : (δ' * (M : ℝ)) / 2 ≤ (t : ℝ) := by linarith
  have hcube : (δ' * (M : ℝ)) ^ 3 / 8 ≤ (t : ℝ) ^ 3 := by
    have h1 : ((δ' * (M : ℝ)) / 2) ^ 3 ≤ (t : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) ht_lo 3
    linarith [show ((δ' * (M : ℝ)) / 2) ^ 3 = (δ' * (M : ℝ)) ^ 3 / 8 by ring]
  have hpoly : 4096 * (M : ℝ) ^ 2 < ((t : ℝ) ^ 3) / 12 := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have h1 : 1000000 * (M : ℝ) ^ 2 ≤ (δ' * (M : ℝ)) ^ 3 := by
      have : (δ' * (M : ℝ)) ^ 3 = (δ' ^ 3 * (M : ℝ)) * (M : ℝ) ^ 2 := by ring
      rw [this]; nlinarith only [hδ3M, hM_pos]
    nlinarith only [h1, hcube, hM_pos]
  exact hpoly.trans_le (h2t_ge.trans h2t_le)

private lemma poly_le_two_pow_mul {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ l : ℕ, L₀ ≤ l → C * ((l : ℝ) + 1) ≤ (2 : ℝ) ^ (δ * (l : ℝ)) := by
  set L₀ : ℕ := Nat.ceil (64 * (C + 1) / δ ^ 2) + Nat.ceil (4 / δ) + 16
  refine ⟨L₀, fun l hl => ?_⟩
  set t : ℕ := ⌊δ * (l : ℝ)⌋₊
  have ht_le : (t : ℝ) ≤ δ * (l : ℝ) := Nat.floor_le (by positivity)
  have ht_ge : δ * (l : ℝ) - 1 ≤ (t : ℝ) := by
    have := Nat.lt_floor_add_one (δ * (l : ℝ)); linarith
  have hl_4 : 4 / δ ≤ (l : ℝ) := by
    exact (Nat.le_ceil (4 / δ)).trans (by exact_mod_cast (by omega : Nat.ceil (4 / δ) ≤ l))
  have hdl_ge4 : 4 ≤ δ * (l : ℝ) := by
    have := mul_le_mul_of_nonneg_left hl_4 hδ.le
    field_simp [hδ.ne'] at this; linarith
  have ht_lo : δ * (l : ℝ) / 2 ≤ (t : ℝ) := by linarith
  have ht_ge2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  have hquad : (t : ℝ) * ((t : ℝ) - 1) ≤ 2 * (2 : ℝ) ^ t := by
    have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    rw [← hsub]; exact_mod_cast two_pow_ge_quad_div_two t
  have hsq : (t : ℝ) ^ 2 / 4 ≤ (2 : ℝ) ^ t := by nlinarith only [hquad, ht_lo, hdl_ge4]
  have hl_big : 64 * (C + 1) / δ ^ 2 ≤ (l : ℝ) := by
    exact (Nat.le_ceil (64 * (C + 1) / δ ^ 2)).trans
      (by exact_mod_cast (by omega : Nat.ceil (64 * (C + 1) / δ ^ 2) ≤ l))
  have hdl2 : 64 * (C + 1) ≤ δ ^ 2 * (l : ℝ) := by
    have := mul_le_mul_of_nonneg_left hl_big (pow_pos hδ 2).le
    field_simp [hδ.ne'] at this ⊢; linarith
  have hl1 : (l : ℝ) + 1 ≤ 2 * (l : ℝ) := by
    have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
    linarith
  have hstep : C * ((l : ℝ) + 1) ≤ (t : ℝ) ^ 2 / 4 := by
    have h1 : (δ * (l : ℝ)) ^ 2 / 16 ≤ (t : ℝ) ^ 2 / 4 := by
      have := pow_le_pow_left₀ (by positivity) ht_lo 2; linarith
    have h2 : (δ * (l : ℝ)) ^ 2 = (δ ^ 2 * (l : ℝ)) * (l : ℝ) := by ring
    nlinarith only [h1, h2, hdl2, hl1, hC, (show (0 : ℝ) ≤ (l : ℝ) by positivity)]
  have h2t_le : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (δ * (l : ℝ)) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ht_le
  exact (hstep.trans hsq).trans h2t_le

private lemma freeExceptionalSet_card_le_two_pow_delta {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 4 ≤ M ∧ ∃ L₀ : ℕ, 8 * M ≤ L₀ ∧ ∀ l : ℕ, L₀ ≤ l →
      ((freeExceptionalSet l (l / M)).card : ℝ) ≤ (2 : ℝ) ^ (δ * (l : ℝ)) := by
  obtain ⟨M, hM4, hM_lt⟩ := exists_M_for_rate (δ / 2) (by linarith)
  obtain ⟨L₁, hL₁⟩ := poly_le_two_pow_mul (C := (2 : ℝ) ^ 11) (δ := δ / 2) (by norm_num) (by linarith)
  refine ⟨M, hM4, max (8 * M) L₁, le_max_left _ _, fun l hl => ?_⟩
  have hlM : 8 * M ≤ l := le_trans (le_max_left _ _) hl
  have hl1 : L₁ ≤ l := le_trans (le_max_right _ _) hl
  have hK1 : 1 ≤ l / M := by
    have := Nat.div_le_div_right (c := M) hlM
    rw [Nat.mul_div_cancel _ (by omega : 0 < M)] at this; omega
  have hKL : 4 * (l / M) ≤ l := by
    have := Nat.div_mul_le_self l M; nlinarith only [this, hM4]
  have hexc := freeExceptionalSet_card_le_exp_tilt (by omega : 8 ≤ l) hK1 hKL
  have hdiv_ge : (l : ℝ) / (2 * (M : ℝ)) ≤ ((l / M : ℕ) : ℝ) := by
    have h1 : l ≤ M * (l / M) + M := by
      have := Nat.div_add_mod l M; have := Nat.mod_lt l (by omega : 0 < M); omega
    have h2 : l ≤ 2 * M * (l / M) := by nlinarith only [h1, hK1, hM4, hlM]
    have h3 : (l : ℝ) ≤ 2 * (M : ℝ) * ((l / M : ℕ) : ℝ) := by exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]; linarith
  have hratio_le : (l : ℝ) / ((l / M : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
    have hkp : (0 : ℝ) < ((l / M : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hkp]
    have h1 : (l : ℝ) / (2 * (M : ℝ)) * (2 * (M : ℝ)) ≤ ((l / M : ℕ) : ℝ) * (2 * (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hdiv_ge (by positivity)
    field_simp [show (M : ℝ) ≠ 0 by positivity] at h1; linarith
  have hbase_le : 1024 * (l : ℝ) ^ 2 / ((l / M : ℕ) : ℝ) ^ 2 ≤ 4096 * (M : ℝ) ^ 2 := by
    have heq : 1024 * (l : ℝ) ^ 2 / ((l / M : ℕ) : ℝ) ^ 2 =
        1024 * ((l : ℝ) / ((l / M : ℕ) : ℝ)) ^ 2 := by rw [div_pow]; ring
    rw [heq]
    have hsq := pow_le_pow_left₀ (by positivity) hratio_le 2
    nlinarith only [hsq]
  have hpow_le : (1024 * (l : ℝ) ^ 2 / ((l / M : ℕ) : ℝ) ^ 2) ^ (l / M) ≤
      (2 : ℝ) ^ (δ / 2 * (l : ℝ)) := by
    calc _ ≤ (4096 * (M : ℝ) ^ 2) ^ (l / M) := pow_le_pow_left₀ (by positivity) hbase_le _
      _ ≤ ((2 : ℝ) ^ (δ / 2 * (M : ℝ))) ^ (l / M) := pow_le_pow_left₀ (by positivity) hM_lt.le _
      _ = (2 : ℝ) ^ ((δ / 2 * (M : ℝ)) * ((l / M : ℕ) : ℝ)) := (Real.rpow_mul_natCast (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (δ / 2 * (l : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hdm : (M : ℝ) * ((l / M : ℕ) : ℝ) ≤ (l : ℝ) := by
            exact_mod_cast Nat.mul_div_le l M
          nlinarith only [hdm, hδ]
  have hpoly_le : (2 : ℝ) ^ 11 * (l : ℝ) ≤ (2 : ℝ) ^ (δ / 2 * (l : ℝ)) :=
    (mul_le_mul_of_nonneg_left (by linarith : (l : ℝ) ≤ (l : ℝ) + 1) (by norm_num)).trans (hL₁ l hl1)
  calc ((freeExceptionalSet l (l / M)).card : ℝ)
      ≤ (2 : ℝ) ^ 11 * (l : ℝ) * (1024 * (l : ℝ) ^ 2 / ((l / M : ℕ) : ℝ) ^ 2) ^ (l / M) := hexc
    _ ≤ (2 : ℝ) ^ (δ / 2 * (l : ℝ)) * (2 : ℝ) ^ (δ / 2 * (l : ℝ)) :=
        mul_le_mul hpoly_le hpow_le (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (δ * (l : ℝ)) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

private lemma card_odd_shift_preserve {L : ℕ} (c : ℤ) (hc : Odd c)
    (F₀ : Finset (ZMod (2 ^ L))) :
    ∃ Fc : Finset (ZMod (2 ^ L)), Fc.card = F₀.card ∧
      ∀ r ∈ Fc, (c : ZMod (2 ^ L)) * r ∈ F₀ := by
  have hcop : IsCoprime (c : ℤ) ((2 ^ L : ℕ) : ℤ) := by
    have hc2 : IsCoprime (c : ℤ) (2 : ℤ) := by
      rcases hc with ⟨k, rfl⟩; exact ⟨1, -k, by ring⟩
    exact IsCoprime.pow_right hc2
  have hu : IsUnit (c : ZMod (2 ^ L)) := by
    have hz : (2 : ZMod (2 ^ L)) ^ L = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ L)
    rcases hcop with ⟨u, v, huv⟩
    refine ⟨⟨(c : ZMod (2 ^ L)), (u : ZMod (2 ^ L)), ?_, ?_⟩, rfl⟩
    · have := congrArg (fun x : ℤ => (x : ZMod (2 ^ L))) huv
      push_cast at this; rw [hz, mul_zero, add_zero] at this; rwa [mul_comm]
    · have := congrArg (fun x : ℤ => (x : ZMod (2 ^ L))) huv
      push_cast at this; rw [hz, mul_zero, add_zero] at this; exact this
  rcases hu with ⟨cu, hcu⟩
  refine ⟨F₀.image (fun x => ((cu⁻¹ : (ZMod (2 ^ L))ˣ) : ZMod (2 ^ L)) * x), ?_, ?_⟩
  · refine Finset.card_image_of_injective F₀ fun a b hab => ?_
    have := congrArg (fun y => (cu : ZMod (2 ^ L)) * y) hab
    simpa [← mul_assoc] using this
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    rwa [← hcu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-! ## 2. Theorems 1A, 1B, & 2 -/

/-- **Theorem 1A (`0` Axioms, Zero-Dimension Full-Dual-Group Exponential Decay on `C_L`):**
For every `η > 0`, there exist `c_dec > 0` and `L₀` such that for all `L ≥ L₀` and every odd shift
`c : ℤ`, at least `2^L - 2^⌊η * L⌋₊` frequencies `r ∈ ZMod (2^L)` (odd and even combined) satisfy
`‖ballotNu 0 0 L (c * r)‖ ≤ lambdaFree6 ^ ⌊c_dec * L⌋₊`. -/
theorem zero_dim_full_dual_group_exponential_decay (η : ℝ) (hη : 0 < η) :
    ∃ c_dec : ℝ, 0 < c_dec ∧ ∃ L₀ : ℕ, 8 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      (∃ F : Finset (ZMod (2 ^ L)),
        2 ^ L - 2 ^ ⌊η * (L : ℝ)⌋₊ ≤ F.card ∧
        ∀ r ∈ F, ‖ballotNu 0 0 L r‖ ≤ lambdaFree6 ^ ⌊c_dec * (L : ℝ)⌋₊) ∧
      (∀ c : ℤ, Odd c →
        ∃ F : Finset (ZMod (2 ^ L)),
          2 ^ L - 2 ^ ⌊η * (L : ℝ)⌋₊ ≤ F.card ∧
          ∀ r ∈ F, ‖ballotNu 0 0 L ((c : ZMod (2 ^ L)) * r)‖ ≤ lambdaFree6 ^ ⌊c_dec * (L : ℝ)⌋₊) := by
  set η' : ℝ := min η 1
  have hη'_pos : 0 < η' := lt_min hη one_pos
  have hη'_le1 : η' ≤ 1 := min_le_right η 1
  have hη'_le : η' ≤ η := min_le_left η 1
  obtain ⟨M, hM4, L₁, hL₁, hdec⟩ := freeExceptionalSet_card_le_two_pow_delta (δ := η' / 4) (by linarith)
  obtain ⟨L₂, hL₂⟩ := poly_le_two_pow_mul (C := 1) (δ := η' / 4) one_pos (by linarith)
  set c_dec : ℝ := η' / (8 * (M : ℝ))
  have hc_pos : 0 < c_dec := by positivity
  set tailB : ℕ := Nat.ceil (4 * ((L₁ : ℝ) + 2) / η') + Nat.ceil (4 / η') + 8 * M
  set L₀ : ℕ := max 16 (max L₂ tailB)
  refine ⟨c_dec, hc_pos, L₀, le_trans (by decide : 8 ≤ 16) (le_max_left _ _), fun L hL => ?_⟩
  have hL_geL2 : L₂ ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
  have hL_geTail : tailB ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
  have hL_big : 4 * ((L₁ : ℝ) + 2) / η' ≤ (L : ℝ) := by
    have h1 : Nat.ceil (4 * ((L₁ : ℝ) + 2) / η') ≤ L := by dsimp only [tailB] at hL_geTail; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hlcut_ge : L₁ ≤ ⌊η' * (L : ℝ) / 4⌋₊ := by
    have h1 : ((L₁ : ℝ) + 2) ≤ η' * (L : ℝ) / 4 := by
      have := mul_le_mul_of_nonneg_left hL_big hη'_pos.le
      field_simp [hη'_pos.ne'] at this; linarith
    exact Nat.le_floor (by linarith)
  set lCut : ℕ := ⌊η' * (L : ℝ) / 4⌋₊
  have hlCut_le_L : lCut ≤ L := by
    have h1 : (lCut : ℝ) ≤ η' * (L : ℝ) / 4 := Nat.floor_le (by positivity)
    have h2 : (lCut : ℝ) ≤ (L : ℝ) := by
      nlinarith only [h1, hη'_le1, (show (0 : ℝ) ≤ (L : ℝ) by positivity)]
    exact_mod_cast h2
  set lowBad : Finset (ZMod (2 ^ L)) :=
    (Finset.range (2 ^ lCut)).image (fun q : ℕ => ((2 ^ (L - lCut) * q : ℕ) : ZMod (2 ^ L)))
  set shellBad : ℕ → Finset (ZMod (2 ^ L)) := fun l =>
    (freeExceptionalSet l (l / M)).image (fun x => ((2 ^ (L - l) * x.val : ℕ) : ZMod (2 ^ L)))
  set badSet : Finset (ZMod (2 ^ L)) := lowBad ∪ (Finset.Ioc lCut L).biUnion shellBad
  have hbad_card : badSet.card ≤ 2 ^ ⌊η * (L : ℝ)⌋₊ := by
    have hlow_card : (lowBad.card : ℝ) ≤ (2 : ℝ) ^ (η' * (L : ℝ) / 4) := by
      have hc : lowBad.card ≤ 2 ^ lCut :=
        Finset.card_image_le.trans_eq (Finset.card_range _)
      calc (lowBad.card : ℝ) ≤ (2 : ℝ) ^ lCut := by exact_mod_cast hc
        _ = (2 : ℝ) ^ (lCut : ℝ) := (Real.rpow_natCast 2 lCut).symm
        _ ≤ (2 : ℝ) ^ (η' * (L : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
    have hshell_card : ∀ l ∈ Finset.Ioc lCut L,
        ((shellBad l).card : ℝ) ≤ (2 : ℝ) ^ (η' * (L : ℝ) / 4) := by
      intro l hl
      have ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hl
      have hc : (shellBad l).card ≤ (freeExceptionalSet l (l / M)).card := Finset.card_image_le
      calc ((shellBad l).card : ℝ) ≤ ((freeExceptionalSet l (l / M)).card : ℝ) := by exact_mod_cast hc
        _ ≤ (2 : ℝ) ^ (η' / 4 * (l : ℝ)) := hdec l (by omega)
        _ ≤ (2 : ℝ) ^ (η' * (L : ℝ) / 4) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have : (l : ℝ) ≤ (L : ℝ) := by exact_mod_cast hhi
            nlinarith only [this, hη'_pos]
    have htot_r : (badSet.card : ℝ) ≤ ((L : ℝ) + 1) * (2 : ℝ) ^ (η' * (L : ℝ) / 4) := by
      have hnat : badSet.card ≤ lowBad.card + ∑ l ∈ Finset.Ioc lCut L, (shellBad l).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
      have hsum_le : ∑ l ∈ Finset.Ioc lCut L, ((shellBad l).card : ℝ) ≤
          (L : ℝ) * (2 : ℝ) ^ (η' * (L : ℝ) / 4) := by
        calc _ ≤ ∑ _ ∈ Finset.Ioc lCut L, (2 : ℝ) ^ (η' * (L : ℝ) / 4) := Finset.sum_le_sum hshell_card
          _ = ((Finset.Ioc lCut L).card : ℝ) * (2 : ℝ) ^ (η' * (L : ℝ) / 4) := by simp
          _ ≤ (L : ℝ) * (2 : ℝ) ^ (η' * (L : ℝ) / 4) := by
              have : (Finset.Ioc lCut L).card ≤ L := by rw [Nat.card_Ioc]; omega
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
      have hr : (badSet.card : ℝ) ≤
          (lowBad.card : ℝ) + ∑ l ∈ Finset.Ioc lCut L, ((shellBad l).card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hpoly : (L : ℝ) + 1 ≤ (2 : ℝ) ^ (η' * (L : ℝ) / 4) := by
      simpa only [one_mul, show η' / 4 * (L : ℝ) = η' * (L : ℝ) / 4 by ring] using hL₂ L hL_geL2
    have h1_le : η' * (L : ℝ) / 2 ≤ (⌊η * (L : ℝ)⌋₊ : ℝ) := by
      have h1 : 4 / η' ≤ (L : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp only [tailB] at hL_geTail; omega : Nat.ceil _ ≤ L))
      have hηL4 : 4 ≤ η' * (L : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hη'_pos.le
        field_simp [hη'_pos.ne'] at this; linarith
      have hfl := Nat.lt_floor_add_one (η * (L : ℝ))
      have : η' * (L : ℝ) ≤ η * (L : ℝ) := mul_le_mul_of_nonneg_right hη'_le (Nat.cast_nonneg L)
      linarith
    have hfinal_r : (badSet.card : ℝ) ≤ (2 : ℝ) ^ ⌊η * (L : ℝ)⌋₊ := by
      calc (badSet.card : ℝ)
          ≤ ((L : ℝ) + 1) * (2 : ℝ) ^ (η' * (L : ℝ) / 4) := htot_r
        _ ≤ (2 : ℝ) ^ (η' * (L : ℝ) / 4) * (2 : ℝ) ^ (η' * (L : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
        _ = (2 : ℝ) ^ (η' * (L : ℝ) / 2) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (⌊η * (L : ℝ)⌋₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1_le
        _ = (2 : ℝ) ^ ⌊η * (L : ℝ)⌋₊ := Real.rpow_natCast 2 _
    exact_mod_cast hfinal_r
  set F₀ : Finset (ZMod (2 ^ L)) := Finset.univ \ badSet
  have hF₀_card : 2 ^ L - 2 ^ ⌊η * (L : ℝ)⌋₊ ≤ F₀.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, ZMod.card]
    exact Nat.sub_le_sub_left hbad_card _
  have hF₀_bd : ∀ r ∈ F₀, ‖ballotNu 0 0 L r‖ ≤ lambdaFree6 ^ ⌊c_dec * (L : ℝ)⌋₊ := by
    intro r hr
    have hr_nbad : r ∉ badSet := (Finset.mem_sdiff.mp hr).2
    have hr_ne0 : r.val ≠ 0 := by
      intro hz
      have hr0 : r = 0 := by
        have : NeZero (2 ^ L) := ⟨by positivity⟩
        rw [← ZMod.natCast_zmod_val r, hz]; simp
      exact hr_nbad (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨0, Finset.mem_range.mpr (by positivity), by simp [hr0]⟩))
    obtain ⟨v, r₀, hr₀_odd, hfac⟩ := Nat.exists_eq_two_pow_mul_odd hr_ne0
    have hr_lt : r.val < 2 ^ L := ZMod.val_lt r
    have hv_lt : v < L := by
      by_contra hge; push Not at hge
      have h1 : 2 ^ L ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hge
      have h2 : 1 ≤ r₀ := by rcases hr₀_odd with ⟨q, rfl⟩; omega
      nlinarith only [hfac, hr_lt, h1, h2]
    set l : ℕ := L - v
    have hl_le_L : l ≤ L := by omega
    have hr₀_lt : r₀ < 2 ^ l := by
      have : 2 ^ v * r₀ < 2 ^ v * 2 ^ l := by
        rw [← pow_add, show v + l = L by omega, ← hfac]; exact hr_lt
      exact lt_of_mul_lt_mul_left this (by positivity)
    have hl_gt : lCut < l := by
      by_contra hle; push Not at hle
      have hmem : r ∈ lowBad := by
        refine Finset.mem_image.mpr ⟨2 ^ (lCut - l) * r₀, Finset.mem_range.mpr ?_, ?_⟩
        · have h1 : 2 ^ (lCut - l) * r₀ < 2 ^ (lCut - l) * 2 ^ l :=
            Nat.mul_lt_mul_of_pos_left hr₀_lt (by positivity)
          rwa [← pow_add, show (lCut - l) + l = lCut by omega] at h1
        · have heq_nat : 2 ^ (L - lCut) * (2 ^ (lCut - l) * r₀) = r.val := by
            rw [← mul_assoc, ← pow_add, show (L - lCut) + (lCut - l) = v by omega, ← hfac]
          rw [heq_nat, ZMod.natCast_zmod_val]
      exact hr_nbad (Finset.mem_union_left _ hmem)
    have hml_ge : l / M ≤ minLoudFree6 r₀ 0 0 l := by
      by_contra hlt; push Not at hlt
      have hmem_exc : (r₀ : ZMod (2 ^ l)) ∈ freeExceptionalSet l (l / M) :=
        Finset.mem_image.mpr ⟨r₀, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hr₀_lt, hr₀_odd, hlt.le⟩, rfl⟩
      have hmem_sh : r ∈ shellBad l := by
        refine Finset.mem_image.mpr ⟨(r₀ : ZMod (2 ^ l)), hmem_exc, ?_⟩
        have hv_r0 : (r₀ : ZMod (2 ^ l)).val = r₀ := by
          have : NeZero (2 ^ l) := ⟨by positivity⟩
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr₀_lt]
        rw [hv_r0, show L - l = v by omega, ← hfac, ZMod.natCast_zmod_val]
      exact hr_nbad (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨l, Finset.mem_Ioc.mpr ⟨hl_gt, hl_le_L⟩, hmem_sh⟩))
    have hc_le : ⌊c_dec * (L : ℝ)⌋₊ ≤ l / M := by
      have hfl1 : η' * (L : ℝ) / 4 - 1 ≤ (lCut : ℝ) := by
        have := Nat.lt_floor_add_one (η' * (L : ℝ) / 4); linarith
      have hl_ge_half : η' * (L : ℝ) / 8 ≤ (l : ℝ) := by
        have hL8 : 8 / η' ≤ (L : ℝ) := by
          have : (8 : ℝ) ≤ 4 * ((L₁ : ℝ) + 2) := by
            have : (0 : ℝ) ≤ (L₁ : ℝ) := Nat.cast_nonneg L₁; linarith
          exact (div_le_div_of_nonneg_right this hη'_pos.le).trans hL_big
        have hge8 : 8 ≤ η' * (L : ℝ) := by
          have := mul_le_mul_of_nonneg_left hL8 hη'_pos.le
          field_simp [hη'_pos.ne'] at this; linarith
        have : (lCut : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_gt.le
        linarith
      have hmul_le : (⌊c_dec * (L : ℝ)⌋₊ : ℝ) * (M : ℝ) ≤ (l : ℝ) := by
        have h1 : (⌊c_dec * (L : ℝ)⌋₊ : ℝ) ≤ c_dec * (L : ℝ) := Nat.floor_le (by positivity)
        have h2 : c_dec * (L : ℝ) * (M : ℝ) = η' * (L : ℝ) / 8 := by
          dsimp only [c_dec]; field_simp [show (M : ℝ) ≠ 0 by positivity]
        nlinarith only [h1, h2, hl_ge_half, (show (0 : ℝ) < (M : ℝ) by positivity)]
      have hmul_nat : ⌊c_dec * (L : ℝ)⌋₊ * M ≤ l := by exact_mod_cast hmul_le
      exact (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr hmul_nat
    have hbd := norm_ballotNu_conductor_shell_le_pow_minLoudFree6 hl_le_L r₀
    have hr_eq : ((2 ^ (L - l) * r₀ : ℕ) : ZMod (2 ^ L)) = r := by
      rw [show L - l = v by omega, ← hfac, ZMod.natCast_zmod_val]
    rw [hr_eq] at hbd
    have hlam0 : 0 ≤ lambdaFree6 := by unfold lambdaFree6; norm_num
    have hlam1 : lambdaFree6 ≤ 1 := by unfold lambdaFree6; norm_num
    exact hbd.trans (pow_le_pow_of_le_one hlam0 hlam1 (hc_le.trans hml_ge))
  refine ⟨⟨F₀, hF₀_card, hF₀_bd⟩, fun c hc => ?_⟩
  obtain ⟨Fc, hFc_card, hFc_mem⟩ := card_odd_shift_preserve c hc F₀
  exact ⟨Fc, hFc_card ▸ hF₀_card, fun r hr => hF₀_bd _ (hFc_mem r hr)⟩

/-- **Theorem 1B (`0` Axioms, Subexponential Exceptional Set & Super-Polynomial Decay):**
For every `η > 0` and `D : ℕ`, eventually at least `2^L - 2^⌊η * L⌋₊` frequencies in
`ZMod (2^L)` satisfy `‖ballotNu 0 0 L r‖ ≤ (L + 1)^(-D)`. -/
theorem subexp_exceptional_superpoly_decay_full_dual_group (η : ℝ) (hη : 0 < η) (D : ℕ) :
    ∃ L₀ : ℕ, 8 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ F : Finset (ZMod (2 ^ L)),
        2 ^ L - 2 ^ ⌊η * (L : ℝ)⌋₊ ≤ F.card ∧
        ∀ r ∈ F, ‖ballotNu 0 0 L r‖ ≤ ((L : ℝ) + 1) ^ (-(D : ℤ)) := by
  obtain ⟨c_dec, hc_pos, L₁, hL₁, hdec⟩ := zero_dim_full_dual_group_exponential_decay η hη
  set a : ℝ := c_dec / 12000
  have ha_pos : 0 < a := by positivity
  set tailC : ℕ := Nat.ceil ((2 : ℝ) ^ (2 * D + 1) * ((D + 1).factorial : ℝ) / a ^ (D + 1)) +
    Nat.ceil (2 / c_dec)
  set L₀ : ℕ := max L₁ (max 2 tailC)
  refine ⟨L₀, le_trans hL₁ (le_max_left _ _), fun L hL => ?_⟩
  have hL_ge1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL))
  have hL_geTail : tailC ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
  obtain ⟨F, hF_card, hF_bd⟩ := (hdec L hL_ge1).1
  refine ⟨F, hF_card, fun r hr => ?_⟩
  refine (hF_bd r hr).trans ?_
  have hlam_le_exp : lambdaFree6 ≤ Real.exp (-(1 / 12000 : ℝ)) := by
    unfold lambdaFree6; linarith [Real.add_one_le_exp (-(1 / 12000 : ℝ))]
  have hfloor_ge : c_dec * (L : ℝ) / 2 ≤ (⌊c_dec * (L : ℝ)⌋₊ : ℝ) := by
    have hL2 : 2 / c_dec ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp only [tailC] at hL_geTail; omega : Nat.ceil _ ≤ L))
    have hge2 : (2 : ℝ) ≤ c_dec * (L : ℝ) := by
      have := mul_le_mul_of_nonneg_left hL2 hc_pos.le
      field_simp [hc_pos.ne'] at this; linarith
    have := Nat.lt_floor_add_one (c_dec * (L : ℝ)); linarith
  have hpow_exp : lambdaFree6 ^ ⌊c_dec * (L : ℝ)⌋₊ ≤ Real.exp (-(a * (L : ℝ) / 2)) := by
    have hlam0 : 0 ≤ lambdaFree6 := by unfold lambdaFree6; norm_num
    calc lambdaFree6 ^ ⌊c_dec * (L : ℝ)⌋₊
        ≤ (Real.exp (-(1 / 12000 : ℝ))) ^ ⌊c_dec * (L : ℝ)⌋₊ :=
          pow_le_pow_left₀ hlam0 hlam_le_exp _
      _ = Real.exp (-(⌊c_dec * (L : ℝ)⌋₊ : ℝ) / 12000) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(a * (L : ℝ) / 2)) := Real.exp_le_exp.mpr (by dsimp only [a]; linarith)
  have hfact_bd : ((L : ℝ) + 1) ^ D ≤ Real.exp (a * (L : ℝ) / 2) := by
    have hD_pow : (a * (L : ℝ) / 2) ^ (D + 1) / ((D + 1).factorial : ℝ) ≤ Real.exp (a * (L : ℝ) / 2) :=
      Real.pow_div_factorial_le_exp (a * (L : ℝ) / 2) (by positivity) (D + 1)
    have hL_big : (2 : ℝ) ^ (2 * D + 1) * ((D + 1).factorial : ℝ) / a ^ (D + 1) ≤ (L : ℝ) := by
      have h1 : Nat.ceil ((2 : ℝ) ^ (2 * D + 1) * ((D + 1).factorial : ℝ) / a ^ (D + 1)) ≤ L := by
        dsimp only [tailC] at hL_geTail; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hnum : ((L : ℝ) + 1) ^ D ≤ (2 : ℝ) ^ D * (L : ℝ) ^ D := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) D
    have hmid : (2 : ℝ) ^ D * (L : ℝ) ^ D ≤ (a * (L : ℝ) / 2) ^ (D + 1) / ((D + 1).factorial : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((D + 1).factorial : ℝ))]
      have h1 : (2 : ℝ) ^ (2 * D + 1) * ((D + 1).factorial : ℝ) ≤ a ^ (D + 1) * (L : ℝ) := by
        have := mul_le_mul_of_nonneg_left hL_big (pow_pos ha_pos (D + 1)).le
        field_simp [ha_pos.ne'] at this ⊢; linarith
      have h2 : (a * (L : ℝ) / 2) ^ (D + 1) =
          (a ^ (D + 1) * (L : ℝ)) * (L : ℝ) ^ D / (2 : ℝ) ^ (D + 1) := by
        rw [div_pow, mul_pow, pow_succ' (L : ℝ) D]; ring
      rw [h2, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (D + 1))]
      have h2pow : (2 : ℝ) ^ D * (2 : ℝ) ^ (D + 1) = (2 : ℝ) ^ (2 * D + 1) := by
        rw [← pow_add, show D + (D + 1) = 2 * D + 1 by ring]
      calc (2 : ℝ) ^ D * (L : ℝ) ^ D * ((D + 1).factorial : ℝ) * (2 : ℝ) ^ (D + 1)
          = ((2 : ℝ) ^ D * (2 : ℝ) ^ (D + 1)) * ((D + 1).factorial : ℝ) * (L : ℝ) ^ D := by ring
        _ = ((2 : ℝ) ^ (2 * D + 1) * ((D + 1).factorial : ℝ)) * (L : ℝ) ^ D := by rw [h2pow]
        _ ≤ (a ^ (D + 1) * (L : ℝ)) * (L : ℝ) ^ D := mul_le_mul_of_nonneg_right h1 (by positivity)
    exact (hnum.trans hmid).trans hD_pow
  calc lambdaFree6 ^ ⌊c_dec * (L : ℝ)⌋₊
      ≤ Real.exp (-(a * (L : ℝ) / 2)) := hpow_exp
    _ = (Real.exp (a * (L : ℝ) / 2))⁻¹ := Real.exp_neg _
    _ ≤ (((L : ℝ) + 1) ^ D)⁻¹ := inv_anti₀ (by positivity) hfact_bd
    _ = ((L : ℝ) + 1) ^ (-(D : ℤ)) := by rw [zpow_neg, zpow_natCast]

/-- **Theorem 2 (`0` Axioms, High-`p` Odd-Shell Fourier Moment Collapse on `C_L`):**
For every `η > 0`, there exist `p₀, L₀ : ℕ` such that for all `L ≥ L₀` and `p ≥ p₀`,
`∑_{r₀ odd < 2^L} ‖ballotNu 0 0 L r₀‖^p ≤ 2^(η * L)`. -/
theorem high_p_odd_shell_moment_collapse (η : ℝ) (hη : 0 < η) :
    ∃ p₀ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ p : ℕ, p₀ ≤ p →
      ∑ r₀ ∈ (Finset.range (2 ^ L)).filter Odd,
        ‖ballotNu 0 0 L (r₀ : ZMod (2 ^ L))‖ ^ p ≤ (2 : ℝ) ^ (η * (L : ℝ)) := by
  obtain ⟨M, hM4, L₁, hL₁, hdec⟩ := freeExceptionalSet_card_le_two_pow_delta (δ := η / 2) (by linarith)
  set p₀ : ℕ := Nat.ceil (24000 * (M : ℝ) / min η 1) + 1
  refine ⟨p₀, max L₁ (max (2 * M) (Nat.ceil (4 / η))), fun L hL p hp => ?_⟩
  have hL_ge1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL_geM : 2 * M ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
  have hL_geEta : 4 / η ≤ (L : ℝ) :=
    (Nat.le_ceil (4 / η)).trans
      (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
  set oddSet : Finset ℕ := (Finset.range (2 ^ L)).filter Odd
  set badN : Finset ℕ := oddSet.filter (fun r => minLoudFree6 r 0 0 L ≤ L / M)
  set goodN : Finset ℕ := oddSet.filter (fun r => ¬ (minLoudFree6 r 0 0 L ≤ L / M))
  have hsplit : ∑ r ∈ oddSet, ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ^ p =
      ∑ r ∈ badN, ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ^ p +
      ∑ r ∈ goodN, ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ^ p :=
    (Finset.sum_filter_add_sum_filter_not oddSet
      (fun r => minLoudFree6 r 0 0 L ≤ L / M)
      (fun r => ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ^ p)).symm
  rw [hsplit]
  have hbad_card : (badN.card : ℝ) ≤ (2 : ℝ) ^ (η / 2 * (L : ℝ)) := by
    have hbij : badN.card = (freeExceptionalSet L (L / M)).card := by
      unfold freeExceptionalSet
      have hfilt_eq : badN = (Finset.range (2 ^ L)).filter (fun r => Odd r ∧ minLoudFree6 r 0 0 L ≤ L / M) := by
        ext r; simp [badN, oddSet, and_assoc]
      rw [hfilt_eq]
      exact (Finset.card_image_of_injOn (f := fun r : ℕ => (r : ZMod (2 ^ L))) fun a ha b hb hab => by
        have ha' : a < 2 ^ L := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb' : b < 2 ^ L := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have hv := congrArg ZMod.val hab
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hv).symm
    rw [hbij]; exact hdec L hL_ge1
  have hbad_sum : ∑ r ∈ badN, ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ^ p ≤ (2 : ℝ) ^ (η / 2 * (L : ℝ)) := by
    calc _ ≤ ∑ _ ∈ badN, (1 : ℝ) := Finset.sum_le_sum fun r _ =>
              pow_le_one₀ (norm_nonneg _) (norm_ballotNu_le_one (by simp) _)
      _ = (badN.card : ℝ) := by simp
      _ ≤ (2 : ℝ) ^ (η / 2 * (L : ℝ)) := hbad_card
  have hgood_sum : ∑ r ∈ goodN, ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ^ p ≤ 1 := by
    have hlam_p : (lambdaFree6 ^ (L / M)) ^ p ≤ ((2 : ℝ) ^ L)⁻¹ := by
      have hlam_e : lambdaFree6 ≤ Real.exp (-(1 / 12000 : ℝ)) := by
        unfold lambdaFree6; linarith [Real.add_one_le_exp (-(1 / 12000 : ℝ))]
      have hlam0 : 0 ≤ lambdaFree6 := by unfold lambdaFree6; norm_num
      have hK1 : 1 ≤ L / M := by
        have := Nat.div_le_div_right (c := M) hL_geM
        rw [Nat.mul_div_cancel _ (by omega : 0 < M)] at this; omega
      have hdiv_ge : (L : ℝ) / (2 * (M : ℝ)) ≤ ((L / M : ℕ) : ℝ) := by
        have h1 : L ≤ M * (L / M) + M := by
          have := Nat.div_add_mod L M; have := Nat.mod_lt L (by omega : 0 < M); omega
        have h2 : L ≤ 2 * M * (L / M) := by nlinarith only [h1, hK1, hM4]
        have h3 : (L : ℝ) ≤ 2 * (M : ℝ) * ((L / M : ℕ) : ℝ) := by exact_mod_cast h2
        rw [div_le_iff₀ (by positivity)]; linarith
      have hp_ge : 24000 * (M : ℝ) ≤ (p : ℝ) := by
        have h1 : 24000 * (M : ℝ) ≤ 24000 * (M : ℝ) / min η 1 := by
          rw [le_div_iff₀ (lt_min hη one_pos)]
          nlinarith only [min_le_right η 1, (show (0 : ℝ) < (M : ℝ) by positivity)]
        have h2 : 24000 * (M : ℝ) / min η 1 ≤ (p₀ : ℝ) := by
          have hp0_ge : Nat.ceil (24000 * (M : ℝ) / min η 1) ≤ p₀ := by dsimp only [p₀]; omega
          exact (Nat.le_ceil (24000 * (M : ℝ) / min η 1)).trans (by exact_mod_cast hp0_ge)
        exact h1.trans (h2.trans (by exact_mod_cast hp))
      have hexp_ge : (L : ℝ) ≤ ((L / M : ℕ) : ℝ) * (p : ℝ) / 12000 := by
        have hprod : ((L : ℝ) / (2 * (M : ℝ))) * (24000 * (M : ℝ)) ≤ ((L / M : ℕ) : ℝ) * (p : ℝ) :=
          mul_le_mul hdiv_ge hp_ge (by positivity) (by positivity)
        have hrw : ((L : ℝ) / (2 * (M : ℝ))) * (24000 * (M : ℝ)) = 12000 * (L : ℝ) := by
          field_simp [show (M : ℝ) ≠ 0 by positivity]; ring
        linarith
      calc (lambdaFree6 ^ (L / M)) ^ p
          = lambdaFree6 ^ (L / M * p) := (pow_mul _ _ _).symm
        _ ≤ (Real.exp (-(1 / 12000 : ℝ))) ^ (L / M * p) := pow_le_pow_left₀ hlam0 hlam_e _
        _ = Real.exp (-(((L / M : ℕ) : ℝ) * (p : ℝ) / 12000)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ Real.exp (-(L : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (L : ℝ))⁻¹ := Real.exp_neg _
        _ ≤ ((2 : ℝ) ^ L)⁻¹ := by
            refine inv_anti₀ (by positivity) ?_
            calc (2 : ℝ) ^ L ≤ (Real.exp 1) ^ L :=
                  pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) L
              _ = Real.exp (L : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    calc _ ≤ ∑ _ ∈ goodN, (lambdaFree6 ^ (L / M)) ^ p := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hml : L / M ≤ minLoudFree6 r 0 0 L := by
              have := (Finset.mem_filter.mp hr).2; omega
            have hbd := norm_ballotNu_le_freeDiamondU2_le_pow_minLoudFree6 L r
            have hlam0 : 0 ≤ lambdaFree6 := by unfold lambdaFree6; norm_num
            have hlam1 : lambdaFree6 ≤ 1 := by unfold lambdaFree6; norm_num
            exact pow_le_pow_left₀ (norm_nonneg _)
              ((hbd.1.trans hbd.2).trans (pow_le_pow_of_le_one hlam0 hlam1 hml)) p
      _ = (goodN.card : ℝ) * (lambdaFree6 ^ (L / M)) ^ p := by simp
      _ ≤ (2 : ℝ) ^ L * ((2 : ℝ) ^ L)⁻¹ := by
          have hc : (goodN.card : ℝ) ≤ (2 : ℝ) ^ L := by
            have : goodN.card ≤ (Finset.range (2 ^ L)).card :=
              Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
            rw [Finset.card_range] at this; exact_mod_cast this
          have hlam0 : 0 ≤ lambdaFree6 := by unfold lambdaFree6; norm_num
          exact mul_le_mul hc hlam_p (pow_nonneg (pow_nonneg hlam0 _) _) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hL_ge2 : (2 : ℝ) ≤ η / 2 * (L : ℝ) := by
    have := mul_le_mul_of_nonneg_left hL_geEta hη.le
    field_simp [hη.ne'] at this; linarith
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (η / 2 * (L : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  have h2_eq : (2 : ℝ) ^ (η / 2 * (L : ℝ)) + (2 : ℝ) ^ (η / 2 * (L : ℝ)) =
      (2 : ℝ) ^ (η / 2 * (L : ℝ) + 1) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
  calc ∑ r ∈ badN, ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ^ p +
          ∑ r ∈ goodN, ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ^ p
      ≤ (2 : ℝ) ^ (η / 2 * (L : ℝ)) + 1 := add_le_add hbad_sum hgood_sum
    _ ≤ (2 : ℝ) ^ (η / 2 * (L : ℝ)) + (2 : ℝ) ^ (η / 2 * (L : ℝ)) := by linarith
    _ = (2 : ℝ) ^ (η / 2 * (L : ℝ) + 1) := h2_eq
    _ ≤ (2 : ℝ) ^ (η * (L : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end

end CollatzAnalytic.AllShellZeroDimSpectrumAndMomentBase

/- APAF Bioinformatics | AllShellZeroDimSpectrumAndMomentBase.lean | Approved | 2026-12-20 -/
