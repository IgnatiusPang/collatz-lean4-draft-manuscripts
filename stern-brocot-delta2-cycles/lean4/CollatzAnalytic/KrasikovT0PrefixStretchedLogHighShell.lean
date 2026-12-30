/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7SubDoubleExpMDiv
import CollatzAnalytic.KrasikovT0PrefixFlatteningHighShell

/-!
# `CollatzAnalytic.KrasikovT0PrefixStretchedLogHighShell`

Upgrades `SB #723`'s high-shell `L¹` decay using `Section7SubDoubleExpMDiv`
(`M_div ≥ 16`, `exp(c₀ * A^(5/2)) * N^(-A)`):
- `p3_a1_pref_high_shell_twisted_l1_subdouble_exp_mdiv`:
  `∑ w, ‖highShellProj b d (p3TwistedDist 1 b d θ) w‖ ≤ exp(c₁ * p_deg^(5/2)) / b^p_deg`.
- `p3_a1_pref_high_shell_twisted_l1_stretched_log_mdiv`:
  `∑ w, ‖highShellProj b d (p3TwistedDist 1 b d θ) w‖ ≤ C * exp(-c * (log b)^(5/3))`.

Reuses `highShellProj`, `highShellProj_add`, `highShellProj_sum`,
`sum_highShellProj_norm_le_two`, and `zmodFTC_highShellProj`.

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`.
Zero `MeasureTheory`, zero `sorryAx`, zero `native_decide`/`Lean.ofReduceBool`,
zero `set_option maxHeartbeats`, and zero legacy hub imports (`#613`/`#614`/`#689`).
-/

namespace CollatzAnalytic.KrasikovT0PrefixStretchedLogHighShell

noncomputable section

open scoped BigOperators Classical
open Complex Real CollatzLean CollatzAnalytic CollatzSynthesis CollatzSynthesis.Tier3BClosure
open CollatzAnalytic.KrasikovT0PrefixFlatteningBase
open CollatzAnalytic.KrasikovT0PrefixFlatteningHighShell

/-! ## 1. `M_div` Gap Condition & Sub-Doubly-Exponential Constant Bound -/

private lemma sl_stdChar_mul_three_pow_proj {m n k : ℕ} (hadd : m + k = n) (a x : ZMod (3 ^ n)) :
    stdChar (3 ^ n) (a * ((3 ^ m : ℕ) : ZMod (3 ^ n)) * x) =
      stdChar (3 ^ k) (projMod3Pow n k (by omega) a * projMod3Pow n k (by omega) x) := by
  have := neZero_three_pow n; have := neZero_three_pow k
  have h3pow : 3 ^ n = 3 ^ k * 3 ^ m := by rw [← pow_add]; congr 1; omega
  have hval_r : (projMod3Pow n k (by omega) a * projMod3Pow n k (by omega) x).val = (a.val * x.val) % 3 ^ k := by
    rw [← map_mul, show projMod3Pow n k (by omega) (a * x) = (((a * x).val : ℕ) : ZMod (3 ^ k)) by
        simpa [ZMod.natCast_zmod_val] using map_natCast (projMod3Pow n k (by omega)) (a * x).val,
      ZMod.val_natCast, show (a * x).val = (a.val * x.val) % 3 ^ n by
        conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.val_natCast],
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega))]
  have hval_l : (a * ((3 ^ m : ℕ) : ZMod (3 ^ n)) * x).val = ((a.val * x.val) % 3 ^ k) * 3 ^ m := by
    have h1 : a * ((3 ^ m : ℕ) : ZMod (3 ^ n)) * x = (((a.val * x.val) * 3 ^ m : ℕ) : ZMod (3 ^ n)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val x]
      rw [Nat.cast_mul, Nat.cast_mul]; ring
    rw [h1, ZMod.val_natCast, congrArg ((a.val * x.val * 3 ^ m) % ·) h3pow, Nat.mul_mod_mul_right]
  unfold stdChar; congr 1
  rw [hval_l, hval_r, show ((3 ^ n : ℕ) : ℂ) = ((3 ^ k : ℕ) : ℂ) * ((3 ^ m : ℕ) : ℂ) by exact_mod_cast h3pow]
  push_cast; field_simp [pow_ne_zero m (by norm_num : (3 : ℂ) ≠ 0)]

lemma sl_gap_implies_40d_le_b {M_div b d : ℕ} (hM : 16 ≤ M_div)
    (hgap : (2 ^ (M_div - 7) * d) ^ M_div ≤ (b / 20) ^ (M_div - 7)) : 40 * d ≤ b := by
  by_cases hd0 : d = 0
  · omega
  · have h512 : 40 ≤ 2 ^ (M_div - 7) := le_trans (by decide : 40 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) (by omega))
    have h1 : (40 * d) ^ (M_div - 7) ≤ (b / 20) ^ (M_div - 7) :=
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right d h512) (M_div - 7)).trans
        ((Nat.pow_le_pow_right (Nat.mul_pos (pow_pos (by decide) _) (Nat.pos_of_ne_zero hd0))
          (by omega : M_div - 7 ≤ M_div)).trans hgap)
    have h2 := (Nat.pow_le_pow_iff_left (by omega : M_div - 7 ≠ 0)).mp h1; omega

private lemma sl_gap_cond_implies_stageK {M_div b d j₀ j₁ t : ℕ} (hM : 16 ≤ M_div) (hb : 60 ≤ b)
    (hgap : (2 ^ (M_div - 7) * d) ^ M_div ≤ (b / 20) ^ (M_div - 7))
    (hj₀ : j₀ = (19 * b) / 20) (hj₁ : j₁ = b - j₀) (ht : t < d) :
    1 ≤ j₁ + d - t ∧ d - t ≤ stageK (j₁ + d - t) ((Nat.log 2 (j₁ + d - t)) / M_div) ∧ 35 * j₀ ≥ 32 * (b + d) := by
  have h40d : 40 * d ≤ b := sl_gap_implies_40d_le_b hM hgap
  set N₁ := j₁ + d - t
  have hN1_ge : b / 20 ≤ N₁ := by omega
  have hN1_1 : 1 ≤ N₁ := by omega
  have hst : d - t ≤ stageK N₁ ((Nat.log 2 N₁) / M_div) := by
    set q := (Nat.log 2 N₁) / M_div
    have hlog_lt : Nat.log 2 N₁ + 1 ≤ M_div * (q + 1) := by
      have hlt : Nat.log 2 N₁ < q * M_div + M_div := Nat.lt_div_mul_add (by omega : 0 < M_div)
      have heq : M_div * (q + 1) = q * M_div + M_div := by ring
      omega
    have hN1_lt : N₁ < 2 ^ (M_div * (q + 1)) :=
      (Nat.lt_pow_succ_log_self (by decide) N₁).trans_le (Nat.pow_le_pow_right (by decide) hlog_lt)
    have hpow : (2 ^ (M_div - 7) * d) ^ M_div ≤ (2 ^ ((M_div - 7) * (q + 1))) ^ M_div := by
      calc (2 ^ (M_div - 7) * d) ^ M_div ≤ (b / 20) ^ (M_div - 7) := hgap
        _ ≤ N₁ ^ (M_div - 7) := Nat.pow_le_pow_left hN1_ge (M_div - 7)
        _ ≤ (2 ^ (M_div * (q + 1))) ^ (M_div - 7) := Nat.pow_le_pow_left hN1_lt.le (M_div - 7)
        _ = 2 ^ (M_div * (q + 1) * (M_div - 7)) := by rw [← pow_mul]
        _ = 2 ^ ((M_div - 7) * (q + 1) * M_div) := by congr 1; ring
        _ = (2 ^ ((M_div - 7) * (q + 1))) ^ M_div := by rw [← pow_mul]
    have h1 : 2 ^ (M_div - 7) * d ≤ 2 ^ (M_div - 7) * 2 ^ ((M_div - 7) * q) :=
      ((Nat.pow_le_pow_iff_left (by omega : M_div ≠ 0)).mp hpow).trans_eq (by rw [← pow_add]; congr 1; ring)
    exact (Nat.sub_le d t).trans ((Nat.le_of_mul_le_mul_left h1 (pow_pos (by decide : 0 < 2) (M_div - 7))).trans
      (stageK_mdiv_lower_bound hM hN1_1).1)
  exact ⟨hN1_1, hst, by omega⟩

private lemma sl_const_bound (p_deg : ℕ) (hp1 : 1 ≤ p_deg) (c₀ : ℝ) (hc0 : 0 < c₀) :
    let A := 4 * p_deg + 5; let r₁ : ℝ := 78125 / 82944; let r₂ : ℝ := (9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5
    let C_exp1 : ℝ := (2 * (1 + (p_deg : ℝ) / (1 - r₁))) ^ p_deg
    let C_exp2 : ℝ := (2 * (1 + (p_deg : ℝ) / (1 - r₂))) ^ p_deg
    let C_dec : ℝ := Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2))
    (40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec +
      (2 + 2 * (8 : ℝ) ^ p_deg * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2) ≤
      Real.exp ((243 * c₀ + 102) * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) := by
  intro A r₁ r₂ C_exp1 C_exp2 C_dec
  have hp_r1 : (1 : ℝ) ≤ (p_deg : ℝ) := by exact_mod_cast hp1
  have hp1_le_52 : (p_deg : ℝ) ≤ (p_deg : ℝ) ^ ((5 : ℝ) / 2) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hp_r1 (by norm_num : (1 : ℝ) ≤ 5 / 2)
  have hp2_le_52 : (p_deg : ℝ) ^ 2 ≤ (p_deg : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (p_deg : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hp_r1 (by norm_num : ((2 : ℕ) : ℝ) ≤ 5 / 2)
  have h1_le_52 : (1 : ℝ) ≤ (p_deg : ℝ) ^ ((5 : ℝ) / 2) := le_trans hp_r1 hp1_le_52
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow2_exp : ∀ k : ℕ, (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := fun k =>
    (pow_le_pow_left₀ (by norm_num) h2e k).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
  have hCdec : C_dec ≤ Real.exp (243 * c₀ * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have h9 : (9 : ℝ) ^ ((5 : ℝ) / 2) = 243 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have hA52 : (A : ℝ) ^ ((5 : ℝ) / 2) ≤ 243 * (p_deg : ℝ) ^ ((5 : ℝ) / 2) :=
      (Real.rpow_le_rpow (by positivity) (by dsimp [A]; push_cast; linarith : (A : ℝ) ≤ 9 * (p_deg : ℝ)) (by norm_num)).trans_eq
        (by rw [Real.mul_rpow (by norm_num) (by positivity), h9])
    nlinarith [mul_le_mul_of_nonneg_left hA52 hc0.le]
  have h40A : (40 : ℝ) ^ A ≤ Real.exp (54 * (p_deg : ℝ)) :=
    ((by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num : (40 : ℝ) ≤ 2 ^ 6) A : _ ≤ (2 : ℝ) ^ (6 * A)).trans
      (hpow2_exp (6 * A))).trans (Real.exp_le_exp.mpr (by dsimp [A]; push_cast; linarith))
  have h4pow : (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 ≤ Real.exp (16 * (p_deg : ℝ)) := by
    have h1 : (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 = (2 : ℝ) ^ (6 * p_deg + 10) := calc
      (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 = ((2 : ℝ) ^ 2) ^ (3 * (p_deg + 1)) * (2 : ℝ) ^ 4 := by norm_num
        _ = (2 : ℝ) ^ (6 * p_deg + 6) * (2 : ℝ) ^ 4 := by rw [← pow_mul, show 2 * (3 * (p_deg + 1)) = 6 * p_deg + 6 by ring]
        _ = (2 : ℝ) ^ (6 * p_deg + 10) := by rw [← pow_add]
    rw [h1]; exact (hpow2_exp (6 * p_deg + 10)).trans (Real.exp_le_exp.mpr (by push_cast; linarith))
  have hterm1 : (40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec ≤
      Real.exp ((243 * c₀ + 100) * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) := calc
    _ ≤ Real.exp (54 * (p_deg : ℝ)) * Real.exp (16 * (p_deg : ℝ)) * Real.exp (243 * c₀ * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) := by
        rw [mul_assoc ((40 : ℝ) ^ A)]; exact mul_le_mul (mul_le_mul h40A h4pow (by positivity) (by positivity)) hCdec (by positivity) (by positivity)
    _ = Real.exp (70 * (p_deg : ℝ) + 243 * c₀ * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hterm2 : (2 : ℝ) ≤ Real.exp ((243 * c₀ + 100) * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) :=
    h2e.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hterm3 : 2 * (8 : ℝ) ^ p_deg * C_exp1 ≤ Real.exp ((243 * c₀ + 100) * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) := by
    have h8 : (8 : ℝ) ^ p_deg ≤ Real.exp (3 * (p_deg : ℝ)) := by
      rw [show (8 : ℝ) ^ p_deg = (2 : ℝ) ^ (3 * p_deg) by rw [pow_mul]; norm_num]
      simpa [Nat.cast_mul] using hpow2_exp (3 * p_deg)
    have hC1 : C_exp1 ≤ Real.exp (38 * (p_deg : ℝ) ^ 2) := by
      have hrat : (p_deg : ℝ) / (1 - r₁) ≤ 18 * (p_deg : ℝ) := by
        rw [div_eq_mul_inv, ← one_div]; linarith [show 1 / (1 - r₁) ≤ 18 by dsimp [r₁]; norm_num]
      have hbase : 2 * (1 + (p_deg : ℝ) / (1 - r₁)) ≤ Real.exp (38 * (p_deg : ℝ)) :=
        (by linarith : 2 * (1 + (p_deg : ℝ) / (1 - r₁)) ≤ 38 * (p_deg : ℝ)).trans
          (by linarith [Real.add_one_le_exp (38 * (p_deg : ℝ))])
      exact (pow_le_pow_left₀ (by positivity) hbase p_deg).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
    calc _ ≤ Real.exp 1 * Real.exp (3 * (p_deg : ℝ)) * Real.exp (38 * (p_deg : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul h2e h8 (by positivity) (by positivity)) hC1 (by positivity) (by positivity)
      _ = Real.exp (1 + 3 * (p_deg : ℝ) + 38 * (p_deg : ℝ) ^ 2) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have hterm4 : 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2 ≤
      Real.exp ((243 * c₀ + 100) * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) := by
    have hpre : 2 * (5 / 4 : ℝ) ^ 4 ≤ Real.exp 3 := (by norm_num : 2 * (5 / 4 : ℝ) ^ 4 ≤ 2 ^ 3).trans (by simpa using hpow2_exp 3)
    have h10 : (10 : ℝ) ^ p_deg ≤ Real.exp (4 * (p_deg : ℝ)) :=
      ((by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num : (10 : ℝ) ≤ 2 ^ 4) p_deg : _ ≤ (2 : ℝ) ^ (4 * p_deg)).trans
        (by simpa [Nat.cast_mul] using hpow2_exp (4 * p_deg)))
    have hC2 : C_exp2 ≤ Real.exp (52 * (p_deg : ℝ) ^ 2) := by
      have hrat : (p_deg : ℝ) / (1 - r₂) ≤ 25 * (p_deg : ℝ) := by
        rw [div_eq_mul_inv, ← one_div]; linarith [show 1 / (1 - r₂) ≤ 25 by dsimp [r₂]; norm_num]
      have hbase : 2 * (1 + (p_deg : ℝ) / (1 - r₂)) ≤ Real.exp (52 * (p_deg : ℝ)) :=
        (by linarith : 2 * (1 + (p_deg : ℝ) / (1 - r₂)) ≤ 52 * (p_deg : ℝ)).trans
          (by linarith [Real.add_one_le_exp (52 * (p_deg : ℝ))])
      exact (pow_le_pow_left₀ (by positivity) hbase p_deg).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
    calc _ ≤ Real.exp 3 * Real.exp (4 * (p_deg : ℝ)) * Real.exp (52 * (p_deg : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul hpre h10 (by positivity) (by positivity)) hC2 (by positivity) (by positivity)
      _ = Real.exp (3 + 4 * (p_deg : ℝ) + 52 * (p_deg : ℝ) ^ 2) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have h4e : (4 : ℝ) ≤ Real.exp 2 := (by norm_num : (4 : ℝ) = 2 ^ 2) ▸
    (pow_le_pow_left₀ (by norm_num) h2e 2).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
  calc _ ≤ 4 * Real.exp ((243 * c₀ + 100) * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) := by linarith
    _ ≤ Real.exp 2 * Real.exp ((243 * c₀ + 100) * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) := mul_le_mul_of_nonneg_right h4e (by positivity)
    _ = Real.exp (2 + (243 * c₀ + 100) * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((243 * c₀ + 102) * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) := Real.exp_le_exp.mpr (by linarith)

/-! ## 2. Good-Prefix Parseval Split & Bad-Prefix Tail (`M_div` Form) -/

private def slGoodB (j₀ D₀ : ℕ) (l : List ℕ) : Prop :=
  PrefixGood D₀ l ∧ 7 * j₀ < 4 * l.sum ∧ 5 * l.sum < 11 * j₀

private def slPB (b d j₀ D₀ S_B : ℕ) (θ : ℝ) (u : ZMod (3 ^ (b + d))) : ℂ :=
  geomTupleExpect j₀ (fun l_B =>
    if slGoodB j₀ D₀ l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (b + d)) l_B = u then
      Complex.exp (((θ * (S_B : ℝ) : ℝ) : ℂ) * Complex.I) else 0)

private def slDGoodS (b d j₀ j₁ D₀ S_B : ℕ) (θ : ℝ) (w : ZMod (3 ^ (b + d))) : ℂ :=
  geomTupleExpect (j₀ + j₁) (fun l =>
    if syracIterOffset (halfMod3Pow (b + d)) l = w then
      (if slGoodB j₀ D₀ (l.take j₀) ∧ (l.take j₀).sum = S_B then
        Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) else 0)

private lemma sl_pb_parseval_bound {b d j₀ D₀ S_B : ℕ} (θ : ℝ)
    (hSB : 7 * j₀ < 4 * S_B ∧ 5 * S_B < 11 * j₀) (h3_le_2 : 3 ^ (b + d) ≤ 2 ^ S_B) :
    ∑ ξ : ZMod (3 ^ (b + d)), ‖zmodFTC (3 ^ (b + d)) (slPB b d j₀ D₀ S_B θ) ξ‖ ^ 2 ≤
      (j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1 := by
  have := neZero_three_pow (b + d); let P_B := slPB b d j₀ D₀ S_B θ
  have hPB_sum : ∑ u, ‖P_B u‖ ≤ 1 := by
    have hpt_le : ∀ u : ZMod (3 ^ (b + d)), ‖P_B u‖ ≤ geomRealTupleExpect j₀ (fun l_B =>
        if slGoodB j₀ D₀ l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (b + d)) l_B = u then (1 : ℝ) else 0) := fun u =>
      (norm_geomTupleExpect_le_real j₀ 1 (by norm_num) _ (fun _ _ _ => by split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])).trans_eq
        (geomRealTupleExpect_congr_len j₀ _ _ fun l_B _ _ => by
          by_cases hc : slGoodB j₀ D₀ l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (b + d)) l_B = u
          · simp only [hc]; exact norm_exp_twist _ _
          · simp [hc])
    refine (Finset.sum_le_sum fun u _ => hpt_le u).trans ?_
    rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ j₀ 1 (by norm_num) _ (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
    refine geomRealTupleExpect_le_const j₀ 1 (by norm_num) _ fun l_B _ _ =>
      ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num, ?_⟩
    by_cases hc : slGoodB j₀ D₀ l_B ∧ l_B.sum = S_B
    · rw [Finset.sum_eq_single (syracIterOffset (halfMod3Pow (b + d)) l_B)
        (fun _ _ hne => ite_eq_right_iff.mpr fun h => absurd h.2.2 (Ne.symm hne)) (by simp)]; simp [hc]
    · rw [Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hc]; exact zero_le_one
  have hPB_pt : ∀ u, ‖P_B u‖ ≤ ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) / (3 : ℝ) ^ (b + d) := fun u => by
    have hfac : P_B u = Complex.exp (((θ * (S_B : ℝ) : ℝ) : ℂ) * Complex.I) * geomTupleExpect j₀ (fun l_B =>
        if l_B.sum = S_B ∧ (PrefixGood D₀ l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (b + d)) l_B = u) then 1 else 0) := by
      dsimp [P_B, slPB]; rw [← geomTupleExpect_mul_left]
      refine geomTupleExpect_congr_len j₀ _ _ fun l_B _ => ?_
      by_cases h : l_B.sum = S_B <;> by_cases hg1 : PrefixGood D₀ l_B <;>
        by_cases ho : syracIterOffset (halfMod3Pow (b + d)) l_B = u <;> simp [slGoodB, h, hSB.1, hSB.2, hg1, ho]
    rw [hfac, norm_mul, norm_exp_twist, one_mul, geomTupleExpect_eq_finset_sum_of_sum_eq j₀ S_B S_B le_rfl,
      norm_mul, Complex.norm_natCast, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    let S_f := (boundedTuples S_B j₀).filter (fun l => PrefixGood D₀ l ∧ l.sum = S_B ∧ syracIterOffset (halfMod3Pow (b + d)) l = u)
    rw [show ((boundedTuples S_B j₀).filter (fun l => l.sum = S_B ∧ (PrefixGood D₀ l ∧ l.sum = S_B ∧
        syracIterOffset (halfMod3Pow (b + d)) l = u))).card = S_f.card by
      congr 1; exact Finset.filter_congr fun _ _ => by tauto]
    let Qn : ℕ := 3 ^ (b + d); let Mn : ℕ := j₀ * 2 ^ D₀ * 2 ^ S_B; let qmap : List ℕ → ℕ := fun l => syracIterScaledNat S_B l / Qn
    have hmap : ∀ l ∈ S_f, qmap l ∈ Finset.range (Mn / Qn + 1) := fun l hl => by
      rcases Finset.mem_filter.mp hl with ⟨hbd, hpg, hsum, _⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by
        rw [← hsum]; exact (syracIterScaledNat_le_of_prefixGood hpg).trans_eq (by rw [(mem_boundedTuples_iff.mp hbd).1, hsum]))))
    have hinj : Set.InjOn qmap S_f := fun l₁ hl₁ l₂ hl₂ heq => by
      rcases Finset.mem_filter.mp hl₁ with ⟨hbd1, _, hsum1, hoff1⟩; rcases Finset.mem_filter.mp hl₂ with ⟨hbd2, _, hsum2, hoff2⟩
      have hz1 : ((syracIterScaledNat S_B l₁ : ℕ) : ZMod Qn) = (2 : ZMod Qn) ^ S_B * u := by
        rw [show syracIterScaledNat S_B l₁ = syracIterScaledNat l₁.sum l₁ by rw [hsum1], syracIterScaledNat_zmod_eq (b + d) l₁, hsum1, hoff1]
      have hz2 : ((syracIterScaledNat S_B l₂ : ℕ) : ZMod Qn) = (2 : ZMod Qn) ^ S_B * u := by
        rw [show syracIterScaledNat S_B l₂ = syracIterScaledNat l₂.sum l₂ by rw [hsum2], syracIterScaledNat_zmod_eq (b + d) l₂, hsum2, hoff2]
      refine syracIterScaledNat_injective ((mem_boundedTuples_iff.mp hbd1).1.trans (mem_boundedTuples_iff.mp hbd2).1.symm)
        (hsum1.trans hsum2.symm) (fun a ha => ((mem_boundedTuples_iff.mp hbd1).2 a ha).1)
        (fun a ha => ((mem_boundedTuples_iff.mp hbd2).2 a ha).1) ?_
      rw [hsum1, hsum2]; calc syracIterScaledNat S_B l₁ = Qn * qmap l₁ + syracIterScaledNat S_B l₁ % Qn := (Nat.div_add_mod _ Qn).symm
        _ = Qn * qmap l₂ + syracIterScaledNat S_B l₂ % Qn := by rw [heq, ← ZMod.val_natCast, hz1, ← hz2, ZMod.val_natCast]
        _ = syracIterScaledNat S_B l₂ := Nat.div_add_mod _ Qn
    have hcard : (S_f.card : ℝ) ≤ (j₀ : ℝ) * (2 : ℝ) ^ D₀ * (2 : ℝ) ^ S_B / (3 : ℝ) ^ (b + d) + 1 := by
      have hc1 : (S_f.card : ℝ) ≤ ((Mn / Qn : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card_of_injOn qmap hmap hinj).trans_eq (Finset.card_range _)
      have hdiv : ((Mn / Qn : ℕ) : ℝ) ≤ (Mn : ℝ) / (Qn : ℝ) :=
        (le_div_iff₀ (by dsimp [Qn]; positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self Mn Qn)
      calc (S_f.card : ℝ) ≤ (Mn : ℝ) / (Qn : ℝ) + 1 := by linarith
        _ = _ := by dsimp [Mn, Qn]; push_cast; ring
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ S_B := by positivity
    rw [show (1 / 2 : ℝ) ^ S_B = ((2 : ℝ) ^ S_B)⁻¹ by simp [one_div]]
    calc (S_f.card : ℝ) * ((2 : ℝ) ^ S_B)⁻¹
        ≤ ((j₀ : ℝ) * (2 : ℝ) ^ D₀ * (2 : ℝ) ^ S_B / (3 : ℝ) ^ (b + d) + 1) * ((2 : ℝ) ^ S_B)⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (j₀ : ℝ) * (2 : ℝ) ^ D₀ / (3 : ℝ) ^ (b + d) + ((2 : ℝ) ^ S_B)⁻¹ := by field_simp [h2pos.ne']
      _ ≤ (j₀ : ℝ) * (2 : ℝ) ^ D₀ / (3 : ℝ) ^ (b + d) + ((3 : ℝ) ^ (b + d))⁻¹ := by
          linarith [(inv_le_inv₀ h2pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (b + d))).mpr (by exact_mod_cast h3_le_2)]
      _ = ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) / (3 : ℝ) ^ (b + d) := by ring
  rw [parseval_zmodFTC (3 ^ (b + d)) (Nat.one_le_pow _ _ (by decide)) P_B]
  have hsq : ∑ u, ‖P_B u‖ ^ 2 ≤ (((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) / (3 : ℝ) ^ (b + d)) * ∑ u, ‖P_B u‖ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u _ => by
      rw [sq, mul_comm ‖P_B u‖]; exact mul_le_mul_of_nonneg_right (hPB_pt u) (norm_nonneg _)
  calc ((3 ^ (b + d) : ℕ) : ℝ) * ∑ u, ‖P_B u‖ ^ 2
      ≤ (3 : ℝ) ^ (b + d) * ((((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) / (3 : ℝ) ^ (b + d)) * ∑ u, ‖P_B u‖) := by
        push_cast; exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) * ∑ u, ‖P_B u‖ := by field_simp [show (3 : ℝ) ^ (b + d) ≠ 0 by positivity]
    _ ≤ ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) * 1 := mul_le_mul_of_nonneg_left hPB_sum (by positivity)
    _ = _ := mul_one _

private lemma sl_goodS_ft_factor_bound {M_div b d j₀ j₁ D₀ S_B A : ℕ} {C_dec : ℝ}
    (hM : 16 ≤ M_div) (hb : 60 ≤ b) (hgap : (2 ^ (M_div - 7) * d) ^ M_div ≤ (b / 20) ^ (M_div - 7))
    (hj₀ : j₀ = (19 * b) / 20) (hj₁ : j₁ = b - j₀) (hCdec_pos : 0 < C_dec)
    (hdec : ∀ N m : ℕ, 1 ≤ N → N - m ≤ stageK N ((Nat.log 2 N) / M_div) →
      ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val → ∀ θ : ℝ, ‖syracTwistedCharAt θ N m ξ‖ ≤ C_dec * (N : ℝ) ^ (-(A : ℝ)))
    (θ : ℝ) (ξ : ZMod (3 ^ (b + d))) (hndvd : ¬ 3 ^ d ∣ ξ.val) :
    ‖zmodFTC (3 ^ (b + d)) (slDGoodS b d j₀ j₁ D₀ S_B θ) ξ‖ ≤
      ‖zmodFTC (3 ^ (b + d)) (slPB b d j₀ D₀ S_B θ) ξ‖ * (C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) := by
  have := neZero_three_pow (b + d); have hj_add : j₀ + j₁ = b := by omega
  have hξ_ne : ξ.val ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
  set t : ℕ := multiplicity 3 ξ.val
  have ht_lt : t < d := by by_contra hge; push Not at hge; exact hndvd ((Nat.pow_dvd_pow 3 hge).trans (pow_multiplicity_dvd 3 ξ.val))
  set ξ₀n : ℕ := ξ.val / 3 ^ t
  have hξ_eq_n : ξ.val = 3 ^ t * ξ₀n := (Nat.mul_div_cancel' (pow_multiplicity_dvd 3 ξ.val)).symm
  have hndvd_ξ0 : ¬ 3 ∣ ξ₀n := fun h3 => by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hle := (multiplicity_dvd_iff_le hξ_ne).mp (by rw [hξ_eq_n, pow_succ]; exact Nat.mul_dvd_mul_left (3 ^ t) h3); omega
  set N₁ : ℕ := j₁ + d - t
  have ⟨hN1_1, hgap_N1, _⟩ := sl_gap_cond_implies_stageK hM hb hgap hj₀ hj₁ ht_lt
  set ξ₀z : ZMod (3 ^ (b + d)) := (ξ₀n : ZMod (3 ^ (b + d)))
  set ξ₁ : ZMod (3 ^ N₁) := projMod3Pow (b + d) N₁ (by omega) (ξ₀z * (halfMod3Pow (b + d)) ^ S_B)
  have hndvd0z : ¬ 3 ∣ ξ₀z.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt ξ))]; exact hndvd_ξ0
  have hndvd1 : ¬ 3 ∣ ξ₁.val := fun h3 =>
    not_three_dvd_mul_halfMod3Pow (n := b + d) (L₀ := S_B) (by omega) hndvd0z (Nat.dvd_of_mod_eq_zero (by
      have hvm : ξ₁.val = (ξ₀z * (halfMod3Pow (b + d)) ^ S_B).val % 3 ^ N₁ := by
        have hcast : ξ₁ = (((ξ₀z * (halfMod3Pow (b + d)) ^ S_B).val : ℕ) : ZMod (3 ^ N₁)) := by
          dsimp only [ξ₁]; conv_lhs => rw [← ZMod.natCast_zmod_val (ξ₀z * (halfMod3Pow (b + d)) ^ S_B)]
          exact map_natCast _ _
        rw [hcast, ZMod.val_natCast]
      rw [← Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega : N₁ ≠ 0)), ← hvm]; exact Nat.dvd_iff_mod_eq_zero.mp h3))
  let Φg : List ℕ → ℂ := fun l => if slGoodB j₀ D₀ (l.take j₀) ∧ (l.take j₀).sum = S_B then
    Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0
  let ΦB : List ℕ → ℂ := fun l_B => if slGoodB j₀ D₀ l_B ∧ l_B.sum = S_B then
    Complex.exp (((θ * (S_B : ℝ) : ℝ) : ℂ) * Complex.I) else 0
  have hFT_eq : zmodFTC (3 ^ (b + d)) (slDGoodS b d j₀ j₁ D₀ S_B θ) ξ =
      zmodFTC (3 ^ (b + d)) (slPB b d j₀ D₀ S_B θ) ξ * syracTwistedCharAt θ N₁ j₁ ξ₁ := by
    rw [show slDGoodS b d j₀ j₁ D₀ S_B θ = fun w => geomTupleExpect (j₀ + j₁)
          (fun l => if syracIterOffset (halfMod3Pow (b + d)) l = w then Φg l else 0) from rfl,
      zmodFTC_geomComplexPushforward (3 ^ (b + d)) (j₀ + j₁) 1 (by norm_num) Φg
        (fun _ _ _ => by dsimp [Φg]; split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one]),
      show slPB b d j₀ D₀ S_B θ = fun u => geomTupleExpect j₀
          (fun l_B => if syracIterOffset (halfMod3Pow (b + d)) l_B = u then ΦB l_B else 0) from funext fun u =>
        geomTupleExpect_congr_len j₀ _ _ fun l_B _ => by
          dsimp [ΦB]; by_cases ho : syracIterOffset (halfMod3Pow (b + d)) l_B = u <;>
            by_cases hg : slGoodB j₀ D₀ l_B ∧ l_B.sum = S_B <;> simp [ho, hg],
      zmodFTC_geomComplexPushforward (3 ^ (b + d)) j₀ 1 (by norm_num) ΦB
        (fun _ _ _ => by dsimp [ΦB]; split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])]
    have hcon_eq : geomTupleExpect (j₀ + j₁) (fun l => Φg l * stdChar (3 ^ (b + d)) (ξ * syracIterOffset (halfMod3Pow (b + d)) l)) =
        geomTupleExpect (j₀ + j₁) (fun l =>
          (ΦB (l.take j₀) * stdChar (3 ^ (b + d)) (ξ * syracIterOffset (halfMod3Pow (b + d)) (l.take j₀))) *
          (Complex.exp (((θ * ((l.drop j₀).sum : ℝ) : ℝ) : ℂ) * Complex.I) *
            stdChar (3 ^ N₁) (ξ₁ * syracIterOffset (halfMod3Pow N₁) (l.drop j₀)))) := by
      refine geomTupleExpect_congr_len (j₀ + j₁) _ _ fun l hl => ?_
      have hlen_t : (l.take j₀).length = j₀ := List.length_take_of_le (by omega)
      by_cases hc : slGoodB j₀ D₀ (l.take j₀) ∧ (l.take j₀).sum = S_B
      · have hsum : l.sum = S_B + (l.drop j₀).sum := by conv_lhs => rw [← List.take_append_drop j₀ l]; rw [List.sum_append, hc.2]
        have hexp : Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((θ * (S_B : ℝ) : ℝ) : ℂ) * Complex.I) * Complex.exp (((θ * ((l.drop j₀).sum : ℝ) : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; rw [hsum]; push_cast; ring
        have hch : stdChar (3 ^ (b + d)) (ξ * syracIterOffset (halfMod3Pow (b + d)) l) =
            stdChar (3 ^ (b + d)) (ξ * syracIterOffset (halfMod3Pow (b + d)) (l.take j₀)) *
              stdChar (3 ^ N₁) (ξ₁ * syracIterOffset (halfMod3Pow N₁) (l.drop j₀)) := by
          conv_lhs => rw [← List.take_append_drop j₀ l, syracIterOffset_append, hlen_t, mul_add, stdChar_add (3 ^ (b + d))]
          apply congrArg (stdChar (3 ^ (b + d)) _ * ·)
          have hξ_fac : ξ = ((3 ^ t : ℕ) : ZMod (3 ^ (b + d))) * ξ₀z := by
            conv_lhs => rw [← ZMod.natCast_zmod_val ξ, hξ_eq_n, Nat.cast_mul]
          have hmul3 : ξ * ((3 : ZMod (3 ^ (b + d))) ^ j₀ * (halfMod3Pow (b + d)) ^ (l.take j₀).sum *
                syracIterOffset (halfMod3Pow (b + d)) (l.drop j₀)) =
              (ξ₀z * (halfMod3Pow (b + d)) ^ S_B) * ((3 ^ (j₀ + t) : ℕ) : ZMod (3 ^ (b + d))) *
                syracIterOffset (halfMod3Pow (b + d)) (l.drop j₀) := by
            have h3jt : ((3 ^ (j₀ + t) : ℕ) : ZMod (3 ^ (b + d))) =
                (3 : ZMod (3 ^ (b + d))) ^ j₀ * ((3 ^ t : ℕ) : ZMod (3 ^ (b + d))) := by
              rw [show 3 ^ (j₀ + t) = 3 ^ j₀ * 3 ^ t from pow_add 3 j₀ t, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            rw [hξ_fac, hc.2, h3jt]; ring
          rw [hmul3, sl_stdChar_mul_three_pow_proj (by omega : (j₀ + t) + N₁ = b + d), map_syracIterOffset, projMod3Pow_halfMod3Pow]
        simp only [Φg, ΦB, hc, and_self, ↓reduceIte, hexp, hch]; ring
      · simp [Φg, ΦB, hc]
    rw [hcon_eq, geomTupleExpect_append_mul j₀ j₁
      (fun l_B => ΦB l_B * stdChar (3 ^ (b + d)) (ξ * syracIterOffset (halfMod3Pow (b + d)) l_B))
      (fun _ l_C => Complex.exp (((θ * (l_C.sum : ℝ) : ℝ) : ℂ) * Complex.I) * stdChar (3 ^ N₁) (ξ₁ * syracIterOffset (halfMod3Pow N₁) l_C))]
    exact geomTupleExpect_mul_right j₀ (syracTwistedCharAt θ N₁ j₁ ξ₁) _
  rw [hFT_eq, norm_mul]
  refine mul_le_mul_of_nonneg_left ((hdec N₁ j₁ hN1_1 (by rwa [show N₁ - j₁ = d - t by omega]) ξ₁ hndvd1 θ).trans
    (mul_le_mul_of_nonneg_left ?_ hCdec_pos.le)) (norm_nonneg _)
  have hj1_pos : (0 : ℝ) < (j₁ : ℝ) := by exact_mod_cast (by omega : 0 < j₁)
  rw [Real.rpow_neg hj1_pos.le, Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hj1_pos.le (by exact_mod_cast (by omega : j₁ ≤ N₁)) A)

private lemma sl_goodS_l1_bound {M_div b d j₀ j₁ D_half D₀ S_B A : ℕ} {C_dec : ℝ}
    (hM : 16 ≤ M_div) (hb : 60 ≤ b) (hgap : (2 ^ (M_div - 7) * d) ^ M_div ≤ (b / 20) ^ (M_div - 7))
    (hj₀ : j₀ = (19 * b) / 20) (hj₁ : j₁ = b - j₀) (hD0 : D₀ = 2 * D_half) (hCdec_pos : 0 < C_dec)
    (hdec : ∀ N m : ℕ, 1 ≤ N → N - m ≤ stageK N ((Nat.log 2 N) / M_div) →
      ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val → ∀ θ : ℝ, ‖syracTwistedCharAt θ N m ξ‖ ≤ C_dec * (N : ℝ) ^ (-(A : ℝ))) (θ : ℝ) :
    ∑ w : ZMod (3 ^ (b + d)), ‖highShellProj b d (slDGoodS b d j₀ j₁ D₀ S_B θ) w‖ ≤
      (C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ D_half := by
  have := neZero_three_pow (b + d)
  by_cases hSB : 7 * j₀ < 4 * S_B ∧ 5 * S_B < 11 * j₀
  · have h35 : 35 * j₀ ≥ 32 * (b + d) := by
      by_cases hd0 : d = 0
      · omega
      · exact (sl_gap_cond_implies_stageK hM hb hgap hj₀ hj₁ (Nat.pos_of_ne_zero hd0)).2.2
    have h3_le_2 : 3 ^ (b + d) ≤ 2 ^ S_B := (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp <| calc
      (3 ^ (b + d)) ^ 5 = (3 ^ 5) ^ (b + d) := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (2 ^ 8) ^ (b + d) := Nat.pow_le_pow_left (by decide) _
        _ = 2 ^ (8 * (b + d)) := by rw [← pow_mul]
        _ ≤ 2 ^ (5 * S_B) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2 ^ S_B) ^ 5 := by rw [← pow_mul, mul_comm]
    have hparseval_PB := sl_pb_parseval_bound (b := b) (d := d) (j₀ := j₀) (D₀ := D₀) θ hSB h3_le_2
    have hcs : (∑ w, ‖highShellProj b d (slDGoodS b d j₀ j₁ D₀ S_B θ) w‖) ^ 2 ≤
        ((3 ^ (b + d) : ℕ) : ℝ) * ∑ w, ‖highShellProj b d (slDGoodS b d j₀ j₁ D₀ S_B θ) w‖ ^ 2 := by
      simpa [Finset.card_univ, ZMod.card] using Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (ZMod (3 ^ (b + d)))) (fun _ => (1 : ℝ)) (fun w => ‖highShellProj b d (slDGoodS b d j₀ j₁ D₀ S_B θ) w‖)
    rw [← parseval_zmodFTC (3 ^ (b + d)) (Nat.one_le_pow _ _ (by decide))] at hcs
    have hFT_sq : ∑ ξ, ‖zmodFTC (3 ^ (b + d)) (highShellProj b d (slDGoodS b d j₀ j₁ D₀ S_B θ)) ξ‖ ^ 2 ≤
        (C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) ^ 2 * ∑ ξ, ‖zmodFTC (3 ^ (b + d)) (slPB b d j₀ D₀ S_B θ) ξ‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ξ _ => ?_
      rw [zmodFTC_highShellProj b d _ ξ]; split_ifs with h3
      · simp; positivity
      · exact (pow_le_pow_left₀ (norm_nonneg _) (sl_goodS_ft_factor_bound hM hb hgap hj₀ hj₁ hCdec_pos hdec θ ξ h3) 2).trans_eq (by ring)
    have hPB_sq : (j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1 ≤ (((j₀ : ℝ) + 1) * (2 : ℝ) ^ D_half) ^ 2 := by
      rw [mul_pow, show ((2 : ℝ) ^ D_half) ^ 2 = (2 : ℝ) ^ D₀ by rw [← pow_mul, mul_comm, ← hD0]]
      have hsq1 : (j₀ : ℝ) + 1 ≤ ((j₀ : ℝ) + 1) ^ 2 := by nlinarith [show (1 : ℝ) ≤ (j₀ : ℝ) by exact_mod_cast (by omega : 1 ≤ j₀)]
      linarith [mul_le_mul_of_nonneg_right hsq1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) D₀), one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := D₀)]
    exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp <| calc
      _ ≤ ∑ ξ, ‖zmodFTC (3 ^ (b + d)) (highShellProj b d (slDGoodS b d j₀ j₁ D₀ S_B θ)) ξ‖ ^ 2 := hcs
      _ ≤ (C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) ^ 2 * ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) := hFT_sq.trans (mul_le_mul_of_nonneg_left hparseval_PB (by positivity))
      _ ≤ (C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) ^ 2 * (((j₀ : ℝ) + 1) * (2 : ℝ) ^ D_half) ^ 2 := mul_le_mul_of_nonneg_left hPB_sq (by positivity)
      _ = _ := by ring
  · have hz : ∀ w, slDGoodS b d j₀ j₁ D₀ S_B θ w = 0 := fun w =>
      (geomTupleExpect_congr_len _ _ (fun _ => (0 : ℂ)) fun l _ => by
        by_cases h1 : slGoodB j₀ D₀ (l.take j₀) ∧ (l.take j₀).sum = S_B
        · exact absurd ⟨by rw [← h1.2]; exact h1.1.2.1, by rw [← h1.2]; exact h1.1.2.2⟩ hSB
        · simp only [h1, ite_false, ite_self]).trans
      (by rw [show (fun _ : List ℕ => (0 : ℂ)) = fun _ => (0 : ℂ) * 1 by funext _; ring, geomTupleExpect_mul_left, zero_mul])
    have h0 : ∀ w, highShellProj b d (slDGoodS b d j₀ j₁ D₀ S_B θ) w = 0 := fun w => by unfold highShellProj marginal3C; simp [hz]
    simp only [h0, norm_zero, Finset.sum_const_zero]; positivity

private lemma sl_bad_l1_bound {b p_deg j₀ k_log D_half D₀ : ℕ}
    (hb : 60 ≤ b) (hj₀ : j₀ = (19 * b) / 20) (hk_log : k_log = Nat.log 2 (b + 1) + 1)
    (hD_half : D_half = 3 * (p_deg + 1) * k_log) (hD0 : D₀ = 2 * D_half) :
    let r₁ : ℝ := 78125 / 82944; let r₂ : ℝ := (9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5
    let C_exp1 : ℝ := (2 * (1 + (p_deg : ℝ) / (1 - r₁))) ^ p_deg
    let C_exp2 : ℝ := (2 * (1 + (p_deg : ℝ) / (1 - r₂))) ^ p_deg
    2 * geomRealTupleExpect j₀ (fun l => if ¬ slGoodB j₀ D₀ l then (1 : ℝ) else 0) ≤
      (2 + 2 * (8 : ℝ) ^ p_deg * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2) / ((b : ℝ) ^ p_deg) := by
  intro r₁ r₂ C_exp1 C_exp2
  have hC1 := de_poly_mul_geom_bound r₁ (by norm_num) (by norm_num) p_deg
  have hC2 := de_poly_mul_geom_bound r₂ (by norm_num) (by norm_num) p_deg
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hbs := geomRealTupleExpect_mono_of_bd j₀ 3 (by norm_num) (fun l => if ¬ slGoodB j₀ D₀ l then (1 : ℝ) else 0)
    (fun l => (if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) + ((if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) + if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0))
    (fun _ _ _ => by split_ifs <;> constructor <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)
    (fun l _ _ => by
      dsimp only [slGoodB]; by_cases h1 : PrefixGood D₀ l
      · by_cases h2 : 7 * j₀ < 4 * l.sum
        · by_cases h3 : 5 * l.sum < 11 * j₀
          · simp only [h1, h2, h3, and_self, not_true_eq_false, ↓reduceIte]; split_ifs <;> norm_num
          · simp only [show ¬ (PrefixGood D₀ l ∧ 7 * j₀ < 4 * l.sum ∧ 5 * l.sum < 11 * j₀) from fun h => h3 h.2.2,
              (by omega : 11 * j₀ ≤ 5 * l.sum), ↓reduceIte]; split_ifs <;> norm_num
        · simp only [show ¬ (PrefixGood D₀ l ∧ 7 * j₀ < 4 * l.sum ∧ 5 * l.sum < 11 * j₀) from fun h => h2 h.2.1,
            (by omega : 4 * l.sum ≤ 7 * j₀), ↓reduceIte]; split_ifs <;> norm_num
      · simp only [h1, false_and, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num)
  rw [geomRealTupleExpect_add_of_bd j₀ 2 (by norm_num) _ _ (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num),
    geomRealTupleExpect_add_of_bd j₀ 1 (by norm_num) _ _ (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)] at hbs
  have ht1 : 2 * geomRealTupleExpect j₀ (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) ≤ 2 / ((b : ℝ) ^ p_deg) := by
    have hblt : (b : ℝ) < (2 : ℝ) ^ k_log := by
      exact_mod_cast (by rw [hk_log]; exact (by omega : b < b + 1).trans (Nat.lt_pow_succ_log_self (by decide) (b + 1)) : b < 2 ^ k_log)
    have h34 : (3 / 4 : ℝ) ^ D₀ ≤ (1 / (b : ℝ)) ^ (p_deg + 1) := calc
      (3 / 4 : ℝ) ^ D₀ = (((3 / 4 : ℝ) ^ 3) ^ k_log) ^ (2 * (p_deg + 1)) := by rw [← pow_mul, ← pow_mul]; congr 1; rw [hD0, hD_half]; ring
      _ ≤ ((1 / 2 : ℝ) ^ k_log) ^ (2 * (p_deg + 1)) := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by norm_num : (3 / 4 : ℝ) ^ 3 ≤ 1 / 2) _) _
      _ ≤ (1 / (b : ℝ)) ^ (2 * (p_deg + 1)) := pow_le_pow_left₀ (by positivity) (by rw [one_div, inv_pow, one_div]; exact inv_anti₀ hb_pos hblt.le) _
      _ ≤ (1 / (b : ℝ)) ^ (p_deg + 1) := pow_le_pow_of_le_one (by positivity) ((div_le_one hb_pos).mpr (by exact_mod_cast (by omega : 1 ≤ b))) (by omega)
    calc _ ≤ 2 * ((j₀ : ℝ) * (3 / 4 : ℝ) ^ D₀) := mul_le_mul_of_nonneg_left (geomRealTupleExpect_prefixBad_union j₀ D₀) (by norm_num)
      _ ≤ 2 * ((b : ℝ) * (1 / (b : ℝ)) ^ (p_deg + 1)) := mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast (by omega : j₀ ≤ b)) h34 (by positivity) hb_pos.le) (by norm_num)
      _ = 2 / ((b : ℝ) ^ p_deg) := by rw [pow_succ', one_div, inv_pow]; field_simp [hb_pos.ne']
  have ht2 : 2 * geomRealTupleExpect j₀ (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) ≤
      (2 * (8 : ℝ) ^ p_deg * C_exp1) / ((b : ℝ) ^ p_deg) := by
    have hbp : (b : ℝ) ^ p_deg ≤ (8 : ℝ) ^ p_deg * ((j₀ / 4 + 1 : ℕ) : ℝ) ^ p_deg :=
      (pow_le_pow_left₀ hb_pos.le (by exact_mod_cast (by omega : b ≤ 8 * (j₀ / 4 + 1)) : (b : ℝ) ≤ 8 * ((j₀ / 4 + 1 : ℕ) : ℝ)) p_deg).trans_eq (mul_pow _ _ _)
    have hm : r₁ ^ (j₀ / 4) * (b : ℝ) ^ p_deg ≤ (8 : ℝ) ^ p_deg * C_exp1 :=
      (mul_le_mul_of_nonneg_left hbp (by positivity)).trans (by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hC1 (j₀ / 4) : r₁ ^ (j₀ / 4) * ((j₀ / 4 + 1 : ℕ) : ℝ) ^ p_deg ≤ C_exp1) (by positivity))
    calc _ ≤ 2 * r₁ ^ (j₀ / 4) := mul_le_mul_of_nonneg_left (geomRealTupleExpect_lower_chernoff_pow j₀) (by norm_num)
      _ ≤ 2 * (((8 : ℝ) ^ p_deg * C_exp1) / ((b : ℝ) ^ p_deg)) := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr hm) (by norm_num : (0 : ℝ) ≤ 2)
      _ = _ := by ring
  have ht3 : 2 * geomRealTupleExpect j₀ (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0) ≤
      (2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2) / ((b : ℝ) ^ p_deg) := by
    set q := j₀ / 5
    have huc : geomRealTupleExpect j₀ (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0) ≤ (5 / 4 : ℝ) ^ 4 * r₂ ^ q := calc
      _ ≤ (9 / 10 : ℝ) ^ ((11 * j₀ + 4) / 5) * (5 / 4 : ℝ) ^ j₀ := by simpa using geomRealTupleExpect_upper_chernoff_eleven_fifths j₀ 0
      _ ≤ (9 / 10 : ℝ) ^ (11 * q) * (5 / 4 : ℝ) ^ (5 * q + 4) :=
          mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
      _ = (5 / 4 : ℝ) ^ 4 * r₂ ^ q := by dsimp [r₂]; rw [pow_add, pow_mul, pow_mul, mul_pow]; ring
    have hbp : (b : ℝ) ^ p_deg ≤ (10 : ℝ) ^ p_deg * ((q + 1 : ℕ) : ℝ) ^ p_deg :=
      (pow_le_pow_left₀ hb_pos.le (by exact_mod_cast (by omega : b ≤ 10 * (q + 1)) : (b : ℝ) ≤ 10 * ((q + 1 : ℕ) : ℝ)) p_deg).trans_eq (mul_pow _ _ _)
    have hm : ((5 / 4 : ℝ) ^ 4 * r₂ ^ q) * (b : ℝ) ^ p_deg ≤ (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2 :=
      (mul_le_mul_of_nonneg_left hbp (by positivity)).trans (by
        calc ((5 / 4 : ℝ) ^ 4 * r₂ ^ q) * ((10 : ℝ) ^ p_deg * ((q + 1 : ℕ) : ℝ) ^ p_deg)
            = ((5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg) * (((q + 1 : ℕ) : ℝ) ^ p_deg * r₂ ^ q) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hC2 q) (by positivity))
    calc _ ≤ 2 * ((5 / 4 : ℝ) ^ 4 * r₂ ^ q) := mul_le_mul_of_nonneg_left huc (by norm_num)
      _ ≤ 2 * (((5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * C_exp2) / ((b : ℝ) ^ p_deg)) := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr hm) (by norm_num)
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left hbs (by norm_num : (0 : ℝ) ≤ 2)).trans (by rw [add_div, add_div]; linarith [ht1, ht2, ht3])

/-! ## 3. Uniform-in-`θ` Sub-Doubly-Exponential & Stretched-Log High-Shell `L¹` Decay -/

/-- **Sub-doubly-exponential uniform-in-`θ` high-shell `L¹` decay (`M_div ≥ 16`).** -/
theorem p3_a1_pref_high_shell_twisted_l1_subdouble_exp_mdiv (M_div : ℕ) (hM : 16 ≤ M_div) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ p_deg : ℕ, 1 ≤ p_deg → ∀ b d : ℕ, 60 ≤ b →
      (2 ^ (M_div - 7) * d) ^ M_div ≤ (b / 20) ^ (M_div - 7) → ∀ θ : ℝ,
      ∑ w : ZMod (3 ^ (b + d)), ‖highShellProj b d (p3TwistedDist 1 b d θ) w‖ ≤
        Real.exp (c₁ * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) / ((b : ℝ) ^ p_deg) := by
  obtain ⟨c₀, hc0_pos, hdec⟩ := CollatzAnalytic.tao_twisted_proposition_1_17_subdouble_exp_subgap_mdiv M_div hM
  refine ⟨243 * c₀ + 102, by positivity, fun p_deg hp1 b d hb hgap θ => ?_⟩
  have := neZero_three_pow (b + d); let A : ℕ := 4 * p_deg + 5; have hA1 : 1 ≤ A := by omega
  let C_dec : ℝ := Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2)); have hCdec_pos : 0 < C_dec := by positivity
  set j₀ : ℕ := (19 * b) / 20; set j₁ : ℕ := b - j₀; have hj_add : j₀ + j₁ = b := by omega
  set k_log : ℕ := Nat.log 2 (b + 1) + 1; set D_half : ℕ := 3 * (p_deg + 1) * k_log; set D₀ : ℕ := 2 * D_half
  let D_bad : ZMod (3 ^ (b + d)) → ℂ := fun w =>
    geomTupleExpect (j₀ + j₁) (fun l => if syracIterOffset (halfMod3Pow (b + d)) l = w then
      (if ¬ slGoodB j₀ D₀ (l.take j₀) then Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) else 0)
  have hp3_eq : p3TwistedDist 1 b d θ =
      fun w => (∑ S_B ∈ Finset.range (3 * j₀ + 1), slDGoodS b d j₀ j₁ D₀ S_B θ w) + D_bad w := funext fun w => by
    unfold p3TwistedDist; rw [Int.cast_one, show (1 : ZMod (3 ^ (b + d)))⁻¹ = 1 by simp, one_mul]
    conv_lhs => arg 1; rw [← hj_add]
    dsimp only [slDGoodS, D_bad]
    rw [← geomTupleExpect_finset_sum_of_bd (Finset.range (3 * j₀ + 1)) (j₀ + j₁) 1 (by norm_num) _
      (fun _ _ _ _ _ => by split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])]
    rw [← geomTupleExpect_add_of_bd (j₀ + j₁) 1 (by norm_num) _ _
      (fun l _ _ => by
        by_cases hw : syracIterOffset (halfMod3Pow (b + d)) l = w
        · by_cases hg : slGoodB j₀ D₀ (l.take j₀)
          · by_cases hs : (l.take j₀).sum ∈ Finset.range (3 * j₀ + 1)
            · rw [show (∑ S_B ∈ Finset.range (3 * j₀ + 1), if syracIterOffset (halfMod3Pow (b + d)) l = w then
                  if slGoodB j₀ D₀ (l.take j₀) ∧ (l.take j₀).sum = S_B then
                    Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0 else 0) =
                  Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) by
                rw [Finset.sum_eq_single (l.take j₀).sum (fun _ _ hne => by simp [hw, hg, Ne.symm hne]) (fun h => absurd hs h)]; simp [hw, hg], norm_exp_twist]
            · simp [hw, hg, hs]
          · simp [hw, hg]
        · simp [hw])
      (fun _ _ _ => by split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])]
    refine geomTupleExpect_congr_len (j₀ + j₁) _ _ fun l _ => ?_
    by_cases hw : syracIterOffset (halfMod3Pow (b + d)) l = w
    · by_cases hg : slGoodB j₀ D₀ (l.take j₀)
      · have hs : (l.take j₀).sum ∈ Finset.range (3 * j₀ + 1) := Finset.mem_range.mpr (by have := hg.2.2; omega)
        rw [Finset.sum_eq_single (l.take j₀).sum (fun _ _ hne => by simp [hw, hg, Ne.symm hne]) (fun h => absurd hs h)]; simp [hw, hg]
      · simp [hw, hg]
    · simp [hw]
  have hgood_tot : (∑ S_B ∈ Finset.range (3 * j₀ + 1), ∑ w, ‖highShellProj b d (slDGoodS b d j₀ j₁ D₀ S_B θ) w‖) ≤
      ((40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec) / ((b : ℝ) ^ p_deg) := by
    have h1 : (∑ S_B ∈ Finset.range (3 * j₀ + 1), ∑ w, ‖highShellProj b d (slDGoodS b d j₀ j₁ D₀ S_B θ) w‖) ≤
        ((3 * j₀ + 1 : ℕ) : ℝ) * ((C_dec * (j₁ : ℝ) ^ (-(A : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ D_half) :=
      (Finset.sum_le_sum fun S_B _ => sl_goodS_l1_bound (D_half := D_half) (S_B := S_B) hM hb hgap rfl rfl rfl hCdec_pos (hdec A hA1) θ).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
    have hj1_pos : (0 : ℝ) < (j₁ : ℝ) := by exact_mod_cast (by omega : 0 < j₁)
    have hj1_rpow : (j₁ : ℝ) ^ (-(A : ℝ)) ≤ (40 : ℝ) ^ A * (b : ℝ) ^ (-(A : ℝ)) := by
      have hp1' : (b : ℝ) ^ A ≤ (40 : ℝ) ^ A * (j₁ : ℝ) ^ A :=
        (pow_le_pow_left₀ hb_pos.le (by exact_mod_cast (by omega : b ≤ 40 * j₁)) A).trans_eq (mul_pow _ _ _)
      rw [Real.rpow_neg hj1_pos.le, Real.rpow_neg hb_pos.le, Real.rpow_natCast, Real.rpow_natCast]
      calc ((j₁ : ℝ) ^ A)⁻¹ = (40 : ℝ) ^ A * ((40 : ℝ) ^ A * (j₁ : ℝ) ^ A)⁻¹ := by
              rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        _ ≤ (40 : ℝ) ^ A * ((b : ℝ) ^ A)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hp1') (by positivity)
    have h2D : (2 : ℝ) ^ D_half ≤ (4 : ℝ) ^ (3 * (p_deg + 1)) * (b : ℝ) ^ (3 * (p_deg + 1)) := by
      have hk_le : 2 ^ k_log ≤ 4 * b := by dsimp [k_log]; rw [pow_succ']; have := Nat.pow_log_le_self 2 (by omega : b + 1 ≠ 0); omega
      exact_mod_cast (by rw [← mul_pow]; dsimp [D_half]; rw [mul_comm (3 * (p_deg + 1)) k_log, pow_mul]; exact Nat.pow_le_pow_left hk_le _ :
        2 ^ D_half ≤ 4 ^ (3 * (p_deg + 1)) * b ^ (3 * (p_deg + 1)))
    have h3j : (3 * (j₀ : ℝ) + 1) * ((j₀ : ℝ) + 1) ≤ 16 * (b : ℝ) ^ 2 := by
      have : (j₀ : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : j₀ ≤ b)
      nlinarith [show (1 : ℝ) ≤ (b : ℝ) by exact_mod_cast (by omega : 1 ≤ b)]
    have hexp_eq : (b : ℝ) ^ (-(A : ℝ)) * (b : ℝ) ^ (3 * (p_deg + 1) + 2 : ℕ) = 1 / ((b : ℝ) ^ p_deg) := by
      rw [← Real.rpow_natCast (b : ℝ) (3 * (p_deg + 1) + 2), ← Real.rpow_add hb_pos, one_div,
        ← Real.rpow_natCast (b : ℝ) p_deg, ← Real.rpow_neg hb_pos.le]; congr 1; dsimp [A]; push_cast; ring
    calc _ ≤ ((3 * (j₀ : ℝ) + 1) * ((j₀ : ℝ) + 1)) * (C_dec * (j₁ : ℝ) ^ (-(A : ℝ)) * (2 : ℝ) ^ D_half) := by refine h1.trans_eq ?_; push_cast; ring
      _ ≤ (16 * (b : ℝ) ^ 2) * (C_dec * ((40 : ℝ) ^ A * (b : ℝ) ^ (-(A : ℝ))) * ((4 : ℝ) ^ (3 * (p_deg + 1)) * (b : ℝ) ^ (3 * (p_deg + 1)))) :=
          mul_le_mul h3j (mul_le_mul (mul_le_mul_of_nonneg_left hj1_rpow hCdec_pos.le) h2D (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = ((40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec) * ((b : ℝ) ^ (-(A : ℝ)) * (b : ℝ) ^ (3 * (p_deg + 1) + 2 : ℕ)) := by rw [pow_add]; ring
      _ = _ := by rw [hexp_eq]; ring
  have hbad_sum : ∑ w, ‖highShellProj b d D_bad w‖ ≤ 2 * geomRealTupleExpect j₀ (fun l => if ¬ slGoodB j₀ D₀ l then (1 : ℝ) else 0) := by
    refine (sum_highShellProj_norm_le_two b d D_bad).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine (Finset.sum_le_sum fun w _ => (norm_geomTupleExpect_le_real (j₀ + j₁) 1 (by norm_num) _
      (fun _ _ _ => by split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])).trans_eq
      (geomRealTupleExpect_congr_len (j₀ + j₁) _ (fun l => if syracIterOffset (halfMod3Pow (b + d)) l = w then
        (if ¬ slGoodB j₀ D₀ (l.take j₀) then (1 : ℝ) else 0) else 0) fun l _ _ => by
          by_cases hw : syracIterOffset (halfMod3Pow (b + d)) l = w
          · by_cases hg : slGoodB j₀ D₀ (l.take j₀)
            · simp [hw, hg]
            · simp only [hw, hg, ↓reduceIte, not_false_eq_true]; exact norm_exp_twist _ _
          · simp [hw])).trans_eq ?_
    rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ (j₀ + j₁) 1 (by norm_num)
      (fun w l => if syracIterOffset (halfMod3Pow (b + d)) l = w then (if ¬ slGoodB j₀ D₀ (l.take j₀) then (1 : ℝ) else 0) else 0)
      (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
    have hcol : (fun l => ∑ w : ZMod (3 ^ (b + d)), if syracIterOffset (halfMod3Pow (b + d)) l = w then
        (if ¬ slGoodB j₀ D₀ (l.take j₀) then (1 : ℝ) else 0) else 0) = fun l => if ¬ slGoodB j₀ D₀ (l.take j₀) then 1 else 0 := funext fun l => by
      rw [Finset.sum_eq_single (syracIterOffset (halfMod3Pow (b + d)) l) (fun _ _ hne => by simp [Ne.symm hne]) (by simp)]; simp
    rw [hcol, geomRealTupleExpect_append_split j₀ j₁ (fun l₁ _ => if ¬ slGoodB j₀ D₀ l₁ then (1 : ℝ) else 0)]
    refine geomRealTupleExpect_congr_len j₀ _ _ fun l₁ _ _ => by
      rw [show (fun _ : List ℕ => if ¬ slGoodB j₀ D₀ l₁ then (1 : ℝ) else 0) = fun _ => (if ¬ slGoodB j₀ D₀ l₁ then (1 : ℝ) else 0) * 1 by funext _; ring,
        geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]
  have hbad_tot := sl_bad_l1_bound hb rfl rfl rfl rfl (p_deg := p_deg)
  have hsplit_sum : ∑ w, ‖highShellProj b d (p3TwistedDist 1 b d θ) w‖ ≤
      (∑ S_B ∈ Finset.range (3 * j₀ + 1), ∑ w, ‖highShellProj b d (slDGoodS b d j₀ j₁ D₀ S_B θ) w‖) + ∑ w, ‖highShellProj b d D_bad w‖ := by
    calc _ ≤ ∑ w, ((∑ S_B ∈ Finset.range (3 * j₀ + 1), ‖highShellProj b d (slDGoodS b d j₀ j₁ D₀ S_B θ) w‖) + ‖highShellProj b d D_bad w‖) :=
          Finset.sum_le_sum fun w _ => by rw [hp3_eq, highShellProj_add, highShellProj_sum]; exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  calc _ ≤ _ := hsplit_sum
    _ ≤ ((40 : ℝ) ^ A * (4 : ℝ) ^ (3 * (p_deg + 1)) * 16 * C_dec +
          (2 + 2 * (8 : ℝ) ^ p_deg * (2 * (1 + (p_deg : ℝ) / (1 - (78125 / 82944 : ℝ)))) ^ p_deg +
            2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ p_deg * (2 * (1 + (p_deg : ℝ) / (1 - ((9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5)))) ^ p_deg)) / ((b : ℝ) ^ p_deg) := by
        rw [add_div]; linarith [hgood_tot, hbad_sum, hbad_tot]
    _ ≤ Real.exp ((243 * c₀ + 102) * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) / ((b : ℝ) ^ p_deg) :=
        div_le_div_of_nonneg_right (sl_const_bound p_deg hp1 c₀ hc0_pos) (by positivity)

/-- **Stretched-logarithmic uniform-in-`θ` high-shell `L¹` decay (`M_div ≥ 16`).** -/
theorem p3_a1_pref_high_shell_twisted_l1_stretched_log_mdiv (M_div : ℕ) (hM : 16 ≤ M_div) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ b d : ℕ, 60 ≤ b →
      (2 ^ (M_div - 7) * d) ^ M_div ≤ (b / 20) ^ (M_div - 7) → ∀ θ : ℝ,
      ∑ w : ZMod (3 ^ (b + d)), ‖highShellProj b d (p3TwistedDist 1 b d θ) w‖ ≤
        C * Real.exp (-c * (Real.log (b : ℝ)) ^ ((5 : ℝ) / 3)) := by
  obtain ⟨c₁, hc1_pos, hsub⟩ := p3_a1_pref_high_shell_twisted_l1_subdouble_exp_mdiv M_div hM
  let c : ℝ := (3 / 10 : ℝ) * (2 / (5 * c₁)) ^ ((2 : ℝ) / 3)
  let C : ℝ := 2 * Real.exp (c * (10 * c₁) ^ ((5 : ℝ) / 3))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨C, c, by dsimp [C]; positivity, hc_pos, fun b d hb hgap θ => ?_⟩
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  set p_star : ℝ := (2 * Real.log (b : ℝ) / (5 * c₁)) ^ ((2 : ℝ) / 3)
  have hps_pos : 0 < p_star := by dsimp [p_star]; positivity
  by_cases hbig : 2 ≤ p_star
  · set p : ℕ := Nat.floor p_star; have hp_ge2 : 2 ≤ p := Nat.le_floor hbig
    have hp_le : (p : ℝ) ≤ p_star := Nat.floor_le hps_pos.le
    have hp_half : p_star / 2 ≤ (p : ℝ) := by linarith [Nat.lt_floor_add_one p_star]
    have hp_32 : (p : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 * Real.log (b : ℝ) / (5 * c₁) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg p) hp_le (by norm_num)).trans_eq
        (by dsimp [p_star]; rw [← Real.rpow_mul (by positivity)]; norm_num)
    have hp_52 : (p : ℝ) ^ ((5 : ℝ) / 2) = (p : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_one_add' (Nat.cast_nonneg p) (by norm_num)]; norm_num
    have hexp_bd : c₁ * (p : ℝ) ^ ((5 : ℝ) / 2) - (p : ℝ) * Real.log (b : ℝ) ≤ -c * (Real.log (b : ℝ)) ^ ((5 : ℝ) / 3) := by
      have h1 : c₁ * (p : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 / 5 : ℝ) * Real.log (b : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hp_32 hc1_pos.le; field_simp [hc1_pos.ne'] at hm ⊢; linarith
      have h4 : (3 / 10 : ℝ) * p_star * Real.log (b : ℝ) = c * (Real.log (b : ℝ)) ^ ((5 : ℝ) / 3) := by
        dsimp [p_star, c]
        rw [show 2 * Real.log (b : ℝ) / (5 * c₁) = (2 / (5 * c₁)) * Real.log (b : ℝ) by ring,
          Real.mul_rpow (by positivity) hlog_pos.le,
          show (Real.log (b : ℝ)) ^ ((5 : ℝ) / 3) = (Real.log (b : ℝ)) ^ ((2 : ℝ) / 3) * Real.log (b : ℝ) by
            rw [← Real.rpow_add_one hlog_pos.ne']; norm_num]; ring
      rw [hp_52]; nlinarith [Nat.cast_nonneg (α := ℝ) p, hp_half, hlog_pos, h1, h4]
    have hdiv_eq : Real.exp (c₁ * (p : ℝ) ^ ((5 : ℝ) / 2)) / ((b : ℝ) ^ p) =
        Real.exp (c₁ * (p : ℝ) ^ ((5 : ℝ) / 2) - (p : ℝ) * Real.log (b : ℝ)) := by
      rw [Real.exp_sub, mul_comm (p : ℝ), ← Real.rpow_def_of_pos hb_pos, Real.rpow_natCast]
    have hC_ge1 : (1 : ℝ) ≤ C := by dsimp [C]; linarith [Real.one_le_exp (by positivity : 0 ≤ c * (10 * c₁) ^ ((5 : ℝ) / 3))]
    exact ((hsub p (by omega) b d hb hgap θ).trans_eq hdiv_eq).trans
      ((Real.exp_le_exp.mpr hexp_bd).trans (le_mul_of_one_le_left (Real.exp_pos _).le hC_ge1))
  · have hlog_bd : Real.log (b : ℝ) ≤ 10 * c₁ := by
      have h1 : 2 * Real.log (b : ℝ) / (5 * c₁) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := by
        have hp := Real.rpow_le_rpow hps_pos.le (le_of_not_ge hbig) (by norm_num : (0 : ℝ) ≤ 3 / 2)
        dsimp [p_star] at hp; rw [← Real.rpow_mul (by positivity)] at hp; norm_num at hp; exact hp
      have h3 : 2 * Real.log (b : ℝ) / (5 * c₁) ≤ 4 :=
        h1.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (3 : ℝ) / 2 ≤ 2)).trans_eq (by norm_num))
      rw [div_le_iff₀ (by positivity)] at h3; linarith
    have htriv : ∑ w : ZMod (3 ^ (b + d)), ‖highShellProj b d (p3TwistedDist 1 b d θ) w‖ ≤ 2 := by
      refine (sum_highShellProj_norm_le_two b d _).trans (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 2) ?_)
      refine (Finset.sum_le_sum fun w _ => norm_p3TwistedDist_le_pref 1 b d θ w).trans_eq ?_
      have := neZero_three_pow (b + d); unfold p3PrefDist syracIterDist
      rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ b 1 (by norm_num) _ (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
      exact (geomRealTupleExpect_congr_len b _ (fun _ => (1 : ℝ)) fun l _ _ => by
        rw [Finset.sum_eq_single ((1 : ZMod (3 ^ (b + d))) * syracIterOffset (halfMod3Pow (b + d)) l)
          (fun _ _ hne => ite_eq_right_iff.mpr fun h => absurd (by simpa using h.symm) hne) (by simp)]; simp).trans
        (geomRealTupleExpect_const_one b)
    exact htriv.trans <| by
      dsimp [C]; rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by
        have hpow := Real.rpow_le_rpow hlog_pos.le hlog_bd (by norm_num : (0 : ℝ) ≤ 5 / 3); nlinarith))

end

end CollatzAnalytic.KrasikovT0PrefixStretchedLogHighShell

/- APAF Bioinformatics | KrasikovT0PrefixStretchedLogHighShell.lean | Approved | 2026-12-28 -/
