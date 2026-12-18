/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.FareyLiftingQuietSlabAndLogConcavityBase
import CollatzAnalytic.CarryQuotientUnwrapAndEffectiveTwoLogCore

/-!
# 2D Vertical Recurrence, 2-Adic Window Identity, & Base-3 Zero-Block Expansion (`#588` Base)

Submodule 1 for `#588` (`TwoStepVerticalSupermartingaleAndLeftModeCore`):
1. **Exact 2D Vertical Recurrence & 2-Adic Window Identity:**
   Proves `3 * gridSwapGen inv2B M s (j + 1) = gridSwapGen inv2B M s j + t_V * 3^M` (`t_V ≤ 2`)
   and the exact `2`-adic window congruence `(gridSwapGen inv2B M s j + 3^M * (negInv3m / 2^u)) % 2^k = 0`.
2. **Base-`3` Zero-Block Expansion Theorem (`DE-0212` `k`-Independence Bypass):**
   Proves `¬ (3^w ∣ 4 * (A₀ + 9 * 3^k * B₀) + c)` for `c ∈ {1, 2, 3}`, forcing `c = 0` along all
   zero-pair steps `d ∈ {0, 1, 2}`, and proves by backward induction that any `Z_V` path `[a..b]`
   forces the `k`-independent congruence `2^(2*(P - a - 1)) * (x a % 3^L_a) ≡ 1 [MOD 3^(j b + 3)]`
   with `L_a ≤ min (j a + 1) (j b + 1 - (b - a))`.
-/

namespace CollatzAnalytic.VerticalRecurrenceAndBaseThreeZeroBlockBase

noncomputable section

open scoped BigOperators Classical

/-! ## 1. Exact 2D Vertical Recurrence & 2-Adic Window Identity -/

/-- Exact local `3^(j + 1)` inverse factor indexed directly by `(s, j)`. -/
def gridSwapInvA (inv2B s j : ℕ) : ℕ :=
  (2 ^ (2 * s) * inv2B) % 3 ^ (j + 1)

/-- Exact natural-number swap generator `3^(M - 1 - j) * gridSwapInvA inv2B s j`. -/
def gridSwapGen (inv2B M s j : ℕ) : ℕ :=
  3 ^ (M - 1 - j) * gridSwapInvA inv2B s j

/-- **Exact 2D Vertical Recurrence:**
For all `j + 1 < M`, `3 * gridSwapGen inv2B M s (j + 1) = gridSwapGen inv2B M s j + t_V * 3^M`
with exact base-`3` digit `t_V = ((2^(2*s) * inv2B) / 3^(j + 1)) % 3 ≤ 2`. -/
theorem gridSwapGen_vertical_recurrence {inv2B M s j : ℕ} (hj : j + 1 < M) :
    let t_V : ℕ := ((2 ^ (2 * s) * inv2B) / 3 ^ (j + 1)) % 3
    t_V ≤ 2 ∧
      gridSwapInvA inv2B s (j + 1) = gridSwapInvA inv2B s j + t_V * 3 ^ (j + 1) ∧
      3 * gridSwapGen inv2B M s (j + 1) = gridSwapGen inv2B M s j + t_V * 3 ^ M := by
  dsimp only
  set X : ℕ := 2 ^ (2 * s) * inv2B
  set m : ℕ := 3 ^ (j + 1)
  have ht_lt : (X / m) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have ht_le : (X / m) % 3 ≤ 2 := by omega
  have hmod_split : X % (3 * m) = X % m + ((X / m) % 3) * m := by
    have h1 : X % (m * 3) = X % m + m * ((X / m) % 3) := Nat.mod_mul
    simpa [mul_comm] using h1
  have ha_eq : gridSwapInvA inv2B s (j + 1) = gridSwapInvA inv2B s j + ((X / m) % 3) * m := by
    dsimp [gridSwapInvA]
    rw [show j + 1 + 1 = (j + 1) + 1 by rfl, pow_succ', show (3 : ℕ) * m = 3 * 3 ^ (j + 1) by rfl]
    exact hmod_split
  have hm_exp : 3 * 3 ^ (M - 1 - (j + 1)) = 3 ^ (M - 1 - j) := by
    rw [← pow_succ', show M - 1 - (j + 1) + 1 = M - 1 - j by omega]
  have hm_full : 3 ^ (M - 1 - j) * m = 3 ^ M := by
    dsimp [m]; rw [← pow_add, show M - 1 - j + (j + 1) = M by omega]
  have hgen : 3 * gridSwapGen inv2B M s (j + 1) =
      gridSwapGen inv2B M s j + ((X / m) % 3) * 3 ^ M := by
    dsimp [gridSwapGen]
    calc 3 * (3 ^ (M - 1 - (j + 1)) * gridSwapInvA inv2B s (j + 1))
        = (3 * 3 ^ (M - 1 - (j + 1))) * gridSwapInvA inv2B s (j + 1) := by ring
      _ = 3 ^ (M - 1 - j) * (gridSwapInvA inv2B s j + ((X / m) % 3) * m) := by
          rw [hm_exp, ha_eq]
      _ = 3 ^ (M - 1 - j) * gridSwapInvA inv2B s j + ((X / m) % 3) * (3 ^ (M - 1 - j) * m) := by
          ring
      _ = 3 ^ (M - 1 - j) * gridSwapInvA inv2B s j + ((X / m) % 3) * 3 ^ M := by
          rw [hm_full]
  exact ⟨ht_le, ha_eq, hgen⟩

private lemma modEq_of_mul_modEq_coprime {m a b c : ℕ} (hc : Nat.Coprime c m)
    (h : c * a ≡ c * b [MOD m]) : a ≡ b [MOD m] := by
  exact Nat.ModEq.cancel_left_of_coprime hc.symm h

/-- **Exact 2-Adic Window Identity:**
Whenever `2^(2*P) * inv2B ≡ 1 [MOD 3^(j + 1)]` (`s ≤ P`, `j + 1 ≤ M`) and `negInv3m` satisfies
`2^(2*(P - s) + k) ∣ 3^(j + 1) * negInv3m + 1`, the swap generator matches the shifted
`k`-bit window of `-3^-(j + 1)`: `(gridSwapGen inv2B M s j + 3^M * (negInv3m / 2^(2*(P - s)))) % 2^k = 0`. -/
theorem gridSwapGen_two_adic_window_mod_pow_two
    {inv2B M P s j k negInv3m : ℕ} (hs : s ≤ P) (hjM : j + 1 ≤ M)
    (hinv : (2 ^ (2 * P) * inv2B) % 3 ^ (j + 1) = 1)
    (hneg : (3 ^ (j + 1) * negInv3m + 1) % 2 ^ (2 * (P - s) + k) = 0) :
    (gridSwapGen inv2B M s j + 3 ^ M * (negInv3m / 2 ^ (2 * (P - s)))) % 2 ^ k = 0 := by
  set u : ℕ := 2 * (P - s)
  set m : ℕ := 3 ^ (j + 1)
  set a : ℕ := gridSwapInvA inv2B s j
  have ha_lt : a < m := Nat.mod_lt _ (by positivity)
  have hu_le : 2 ^ u ∣ 2 ^ (u + k) := pow_dvd_pow 2 (by omega)
  have hdvd_full : 2 ^ (u + k) ∣ m * negInv3m + 1 := Nat.dvd_of_mod_eq_zero hneg
  obtain ⟨K, hK⟩ := hdvd_full
  have hdvd_u : 2 ^ u ∣ m * negInv3m + 1 := hu_le.trans ⟨K, hK⟩
  set r : ℕ := negInv3m % 2 ^ u
  set q : ℕ := negInv3m / 2 ^ u
  have hneg_split : negInv3m = 2 ^ u * q + r := (Nat.div_add_mod negInv3m (2 ^ u)).symm
  have hr_lt : r < 2 ^ u := Nat.mod_lt _ (by positivity)
  have hdvd_r : 2 ^ u ∣ m * r + 1 := by
    have hsplit : m * negInv3m + 1 = 2 ^ u * (m * q) + (m * r + 1) := by
      rw [hneg_split]; ring
    exact (Nat.dvd_add_right ⟨m * q, rfl⟩).mp (hsplit ▸ hdvd_u)
  set a' : ℕ := (m * r + 1) / 2 ^ u
  have ha'_mul : 2 ^ u * a' = m * r + 1 := Nat.mul_div_cancel' hdvd_r
  have hm_ge3 : 3 ≤ m := by
    dsimp [m]
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ha'_lt : a' < m := by
    have hlt_mul : 2 ^ u * a' < 2 ^ u * m := by
      rw [ha'_mul]
      have h1 : m * r + 1 ≤ m * (2 ^ u - 1) + 1 := by
        have : r ≤ 2 ^ u - 1 := by omega
        nlinarith
      have h2u_pos : 1 ≤ 2 ^ u := Nat.one_le_two_pow
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have ha'_cong : 2 ^ u * a' ≡ 1 [MOD m] := by
    rw [ha'_mul, Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
  have ha_cong : 2 ^ u * a ≡ 1 [MOD m] := by
    have hpow2 : u + 2 * s = 2 * P := by dsimp [u]; omega
    have hmod_inv : (2 ^ (2 * P) * inv2B) ≡ 1 [MOD m] := by
      rw [Nat.ModEq, hinv, Nat.mod_eq_of_lt (by omega)]
    have ha_m : a ≡ 2 ^ (2 * s) * inv2B [MOD m] := Nat.mod_modEq _ _
    calc 2 ^ u * a
        ≡ 2 ^ u * (2 ^ (2 * s) * inv2B) [MOD m] := ha_m.mul_left _
      _ = 2 ^ (u + 2 * s) * inv2B := by rw [← mul_assoc, ← pow_add]
      _ = 2 ^ (2 * P) * inv2B := by rw [hpow2]
      _ ≡ 1 [MOD m] := hmod_inv
  have hcop : Nat.Coprime (2 ^ u) m := by
    have h23 : Nat.Coprime 2 3 := by decide
    exact (h23.pow u (j + 1))
  have ha_eq_a' : a = a' := by
    have hca : 2 ^ u * a ≡ 2 ^ u * a' [MOD m] := ha_cong.trans ha'_cong.symm
    have hmod : a ≡ a' [MOD m] := modEq_of_mul_modEq_coprime hcop hca
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt ha'_lt] at hmod
  have h2u_sum : 2 ^ u * (a + m * q) = 2 ^ u * (2 ^ k * K) := by
    calc 2 ^ u * (a + m * q)
        = 2 ^ u * a' + m * (2 ^ u * q) := by rw [ha_eq_a']; ring
      _ = (m * r + 1) + m * (2 ^ u * q) := by rw [ha'_mul]
      _ = m * (2 ^ u * q + r) + 1 := by ring
      _ = m * negInv3m + 1 := by rw [← hneg_split]
      _ = 2 ^ (u + k) * K := hK
      _ = 2 ^ u * (2 ^ k * K) := by rw [pow_add, mul_assoc]
  have hsum_eq : a + m * q = 2 ^ k * K := Nat.eq_of_mul_eq_mul_left (by positivity) h2u_sum
  have hm_pow : 3 ^ (M - 1 - j) * m = 3 ^ M := by
    dsimp [m]; rw [← pow_add, show M - 1 - j + (j + 1) = M by omega]
  have hgen_eq : gridSwapGen inv2B M s j + 3 ^ M * q = (3 ^ (M - 1 - j) * K) * 2 ^ k := by
    calc gridSwapGen inv2B M s j + 3 ^ M * q
        = 3 ^ (M - 1 - j) * a + (3 ^ (M - 1 - j) * m) * q := by dsimp [gridSwapGen]; rw [hm_pow]
      _ = 3 ^ (M - 1 - j) * (a + m * q) := by ring
      _ = 3 ^ (M - 1 - j) * (2 ^ k * K) := by rw [hsum_eq]
      _ = (3 ^ (M - 1 - j) * K) * 2 ^ k := by ring
  rw [hgen_eq, Nat.mul_mod_left]

/-! ## 2. Base-`3` Zero-Block Expansion Theorem (`DE-0212` `k`-Independence Bypass) -/

/-- **Three-Line Key Lemma:** For `c ∈ {1, 2, 3}`, `4 * (A₀ + 9 * 3^k * B₀) + c` can never be
divisible by `3^w` (`k + 2 ≤ w`, `A₀ < 3^k`), because `0 < 4 * A₀ + c < 9 * 3^k`. -/
theorem four_mul_mod_pow3_no_double_zero {w k A₀ B₀ c : ℕ}
    (hc1 : 1 ≤ c) (hc3 : c ≤ 3) (hkw : k + 2 ≤ w) (hA : A₀ < 3 ^ k) :
    ¬ (3 ^ w ∣ 4 * (A₀ + 9 * 3 ^ k * B₀) + c) := by
  intro hdvd
  have hk2_dvd : 3 ^ (k + 2) ∣ 3 ^ w := pow_dvd_pow 3 hkw
  have hmid : 3 ^ (k + 2) ∣ 3 ^ (k + 2) * (4 * B₀) + (4 * A₀ + c) := by
    have heq : 4 * (A₀ + 9 * 3 ^ k * B₀) + c = 3 ^ (k + 2) * (4 * B₀) + (4 * A₀ + c) := by
      rw [pow_add]; norm_num; ring
    exact heq ▸ hk2_dvd.trans hdvd
  have hdvd_rem : 3 ^ (k + 2) ∣ 4 * A₀ + c := (Nat.dvd_add_right ⟨4 * B₀, rfl⟩).mp hmid
  have hpos : 0 < 4 * A₀ + c := by omega
  have hlt : 4 * A₀ + c < 3 ^ (k + 2) := by
    have h9 : 3 ^ (k + 2) = 9 * 3 ^ k := by rw [pow_add]; norm_num; ring
    omega
  exact absurd (Nat.le_of_dvd hpos hdvd_rem) (by omega)

/-- **Base-`3` Zero-Block Backward-Step Theorem:**
Given `4 * x ≡ y [MOD 3^(R + 1)]`, `y % 3^(R + 1) < 3^L` (`2 ≤ L`, `L + 1 ≤ R`), and two consecutive
base-`3` zero digits `(x / 3^p) % 9 = 0` covering interior (`L ≤ p ∧ p + 1 ≤ R`), `d = 1` boundary
(`p + 1 = L`), or `d = 2` boundary (`p + 2 = L`), the carry quotient `c` vanishes identically and
`x % 3^(R + 1) < 3^(if p + 2 = L then L - 2 else L - 1)`. -/
theorem base3_zero_block_backward_step {R L p x y : ℕ}
    (hL2 : 2 ≤ L) (hLR : L + 1 ≤ R)
    (hp : (L ≤ p ∧ p + 1 ≤ R) ∨ p + 1 = L ∨ p + 2 = L)
    (hcong : 4 * x ≡ y [MOD 3 ^ (R + 1)])
    (hy : y % 3 ^ (R + 1) < 3 ^ L)
    (hz : (x / 3 ^ p) % 9 = 0) :
    x % 3 ^ (R + 1) < 3 ^ (if p + 2 = L then L - 2 else L - 1) := by
  set M3 : ℕ := 3 ^ (R + 1)
  set X : ℕ := x % M3
  set Y : ℕ := y % M3
  have hX_lt : X < M3 := Nat.mod_lt _ (by positivity)
  have h4X_cong : 4 * X ≡ Y [MOD M3] := by
    have hx_mod : X ≡ x [MOD M3] := Nat.mod_modEq _ _
    have hy_mod : y ≡ Y [MOD M3] := (Nat.mod_modEq _ _).symm
    exact (hx_mod.mul_left 4).trans (hcong.trans hy_mod)
  have hX_z : (X / 3 ^ p) % 9 = 0 := by
    have hpR : p + 2 ≤ R + 1 := by rcases hp with ⟨_, h2⟩ | h1 | h2 <;> omega
    have hM3_eq : M3 = (9 * 3 ^ p) * 3 ^ (R + 1 - (p + 2)) := by
      dsimp [M3]
      calc 3 ^ (R + 1) = 3 ^ ((p + 2) + (R + 1 - (p + 2))) := by
            rw [show p + 2 + (R + 1 - (p + 2)) = R + 1 by omega]
        _ = (9 * 3 ^ p) * 3 ^ (R + 1 - (p + 2)) := by
            rw [pow_add, pow_add]; norm_num; ring
    have hsplit : x = X + M3 * (x / M3) := (Nat.mod_add_div x M3).symm
    have hdiv_p : x / 3 ^ p = X / 3 ^ p + 9 * 3 ^ (R + 1 - (p + 2)) * (x / M3) := by
      have hsub : M3 * (x / M3) = 3 ^ p * (9 * 3 ^ (R + 1 - (p + 2)) * (x / M3)) := by
        rw [hM3_eq]; ring
      rw [hsub] at hsplit
      calc x / 3 ^ p = (X + 3 ^ p * (9 * 3 ^ (R + 1 - (p + 2)) * (x / M3))) / 3 ^ p := by
            rw [← hsplit]
        _ = X / 3 ^ p + 9 * 3 ^ (R + 1 - (p + 2)) * (x / M3) :=
            Nat.add_mul_div_left _ _ (by positivity)
    rw [hdiv_p, Nat.add_mod, show 9 * 3 ^ (R + 1 - (p + 2)) * (x / M3) =
      9 * (3 ^ (R + 1 - (p + 2)) * (x / M3)) by ring, Nat.mul_mod_right, add_zero, Nat.mod_mod] at hz
    exact hz
  set P3L : ℕ := 3 ^ L
  set Xlo : ℕ := X % P3L
  set Xhi : ℕ := X / P3L
  have hX_split : X = Xlo + P3L * Xhi := (Nat.mod_add_div X P3L).symm
  have hXlo_lt : Xlo < P3L := Nat.mod_lt _ (by positivity)
  have hL_le_R1 : L ≤ R + 1 := by omega
  have hP3L_dvd_M3 : P3L ∣ M3 := pow_dvd_pow 3 hL_le_R1
  have hM3_eq_L : M3 = P3L * 3 ^ (R + 1 - L) := by
    dsimp [M3, P3L]; rw [← pow_add, show L + (R + 1 - L) = R + 1 by omega]
  have hXhi_lt : Xhi < 3 ^ (R + 1 - L) := by
    dsimp [Xhi]; rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hM3_eq_L]; exact hX_lt
  -- Quick branch when 4 * X < Y (< 3^L): X < 3^(L - 1), and in c-case p + 2 = L we get X < 3^(L - 2)
  have hlt_pow : 4 * X < P3L → X < 3 ^ (if p + 2 = L then L - 2 else L - 1) := by
    intro h4lt
    by_cases hpc : p + 2 = L
    · simp only [hpc, ↓reduceIte]
      have hp_eq : p = L - 2 := by omega
      have hX_lt_p2 : X < 3 ^ (p + 2) := by rw [show p + 2 = L by omega]; omega
      have hdiv_zero : X / 3 ^ p = 0 := by
        have hlt9 : X / 3 ^ p < 9 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          calc X < 3 ^ (p + 2) := hX_lt_p2
            _ = 9 * 3 ^ p := by rw [pow_add]; norm_num; ring
        rw [← Nat.mod_eq_of_lt hlt9, hX_z]
      rw [Nat.div_eq_zero_iff] at hdiv_zero
      rcases hdiv_zero with hpos | hlt_p
      · exact absurd hpos (by positivity)
      · rwa [hp_eq] at hlt_p
    · simp only [hpc, ↓reduceIte]
      have h3L : P3L = 3 * 3 ^ (L - 1) := by
        dsimp [P3L]; rw [← pow_succ', show L - 1 + 1 = L by omega]
      omega
  by_cases h4ltY : 4 * X < Y
  · exact hlt_pow (h4ltY.trans hy)
  · have hY_le : Y ≤ 4 * X := by omega
    have hdvd_diff : M3 ∣ 4 * X - Y := by
      have hY_lt_M3 : Y < M3 := hy.trans_le (Nat.le_of_dvd (by positivity) hP3L_dvd_M3)
      have h4X_mod : 4 * X % M3 = Y := by
        rw [Nat.ModEq] at h4X_cong; rwa [Nat.mod_eq_of_lt hY_lt_M3] at h4X_cong
      have h4X_sp := (Nat.div_add_mod (4 * X) M3).symm
      rw [h4X_mod] at h4X_sp
      exact ⟨4 * X / M3, by omega⟩
    obtain ⟨m, hm⟩ := hdvd_diff
    have h4X_eq : 4 * X = Y + M3 * m := by omega
    have hP3L_mod : 4 * Xlo ≡ Y [MOD P3L] := by
      have h4X_L : 4 * X ≡ Y [MOD P3L] := h4X_cong.of_dvd hP3L_dvd_M3
      have hx_L : Xlo ≡ X [MOD P3L] := Nat.mod_modEq _ _
      exact (hx_L.mul_left 4).trans h4X_L
    have h4Xlo_mod : (4 * Xlo) % P3L = Y := by
      rw [Nat.ModEq] at hP3L_mod; rwa [Nat.mod_eq_of_lt hy] at hP3L_mod
    set c : ℕ := (4 * Xlo) / P3L
    have hc_le3 : c ≤ 3 := by
      have hc_lt4 : c < 4 := by
        dsimp [c]; rw [Nat.div_lt_iff_lt_mul (by positivity)]
        omega
      omega
    have h4Xlo_eq : 4 * Xlo = Y + P3L * c := by
      have := Nat.mod_add_div (4 * Xlo) P3L
      rw [h4Xlo_mod] at this
      exact this.symm
    have hsum_L : P3L * (4 * Xhi + c) = P3L * (3 ^ (R + 1 - L) * m) := by
      calc P3L * (4 * Xhi + c)
          = P3L * c + 4 * (P3L * Xhi) := by ring
        _ = (Y + P3L * c) + 4 * (P3L * Xhi) - Y := by omega
        _ = 4 * Xlo + 4 * (P3L * Xhi) - Y := by rw [← h4Xlo_eq]
        _ = 4 * (Xlo + P3L * Xhi) - Y := by rw [← mul_add]
        _ = 4 * X - Y := by rw [← hX_split]
        _ = M3 * m := hm
        _ = P3L * (3 ^ (R + 1 - L) * m) := by rw [hM3_eq_L]; ring
    have hdvd_hi : 3 ^ (R + 1 - L) ∣ 4 * Xhi + c :=
      ⟨m, Nat.eq_of_mul_eq_mul_left (by positivity) hsum_L⟩
    have hc0 : c = 0 := by
      rcases hp with ⟨hp1, hp2⟩ | hp1 | hp2
      · by_contra hc_ne0
        have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc_ne0
        set k : ℕ := p - L
        have hkw : k + 2 ≤ R + 1 - L := by omega
        have hXhi_eq : Xhi = (Xhi % 3 ^ k) + 9 * 3 ^ k * (Xhi / 3 ^ (k + 2)) := by
          have h1 : Xhi = (Xhi % 3 ^ k) + 3 ^ k * (Xhi / 3 ^ k) := (Nat.mod_add_div _ _).symm
          have h2 : Xhi / 3 ^ k = (Xhi / 3 ^ k) % 9 + 9 * ((Xhi / 3 ^ k) / 9) :=
            (Nat.mod_add_div _ _).symm
          have hmod9 : (Xhi / 3 ^ k) % 9 = 0 := by
            have hp_eq : 3 ^ p = P3L * 3 ^ k := by
              dsimp [P3L, k]; rw [← pow_add, show L + (p - L) = p by omega]
            rw [hp_eq, ← Nat.div_div_eq_div_mul] at hX_z
            exact hX_z
          have hdiv9 : (Xhi / 3 ^ k) / 9 = Xhi / 3 ^ (k + 2) := by
            rw [Nat.div_div_eq_div_mul, show 3 ^ k * 9 = 3 ^ (k + 2) by rw [pow_add]; norm_num]
          rw [hmod9, hdiv9, zero_add] at h2
          calc Xhi = (Xhi % 3 ^ k) + 3 ^ k * (Xhi / 3 ^ k) := h1
            _ = (Xhi % 3 ^ k) + 3 ^ k * (9 * (Xhi / 3 ^ (k + 2))) := by rw [h2]
            _ = (Xhi % 3 ^ k) + 9 * 3 ^ k * (Xhi / 3 ^ (k + 2)) := by ring
        have hdvd_bad : 3 ^ (R + 1 - L) ∣ 4 * ((Xhi % 3 ^ k) + 9 * 3 ^ k * (Xhi / 3 ^ (k + 2))) + c := by
          rwa [← hXhi_eq]
        exact four_mul_mod_pow3_no_double_zero hc1 hc_le3 hkw (Nat.mod_lt _ (by positivity)) hdvd_bad
      · -- d = 1 case: p + 1 = L, so 3 ∣ Xhi and Xlo < 3^(L - 1), hence 4 * Xlo < 2 * 3^L (c <= 1) and 3 ∣ c
        have hP3Lm1 : P3L = 3 * 3 ^ p := by
          dsimp [P3L]; rw [← pow_succ', show p + 1 = L by omega]
        have hdiv_3 : X / 3 ^ p = (Xlo / 3 ^ p) + 3 * Xhi := by
          have hspl : X = Xlo + 3 ^ p * (3 * Xhi) := by
            rw [hX_split, hP3Lm1]; ring
          calc X / 3 ^ p = (Xlo + 3 ^ p * (3 * Xhi)) / 3 ^ p := by rw [← hspl]
            _ = Xlo / 3 ^ p + 3 * Xhi := Nat.add_mul_div_left _ _ (by positivity)
        have hXlo_mod3 : (Xlo / 3 ^ p) % 3 = 0 := by
          have h1 : (Xlo / 3 ^ p + 3 * Xhi) % 3 = 0 := by
            have := Nat.dvd_trans (by decide : 3 ∣ 9) (Nat.dvd_of_mod_eq_zero hX_z)
            rw [hdiv_3] at this
            exact Nat.mod_eq_zero_of_dvd this
          rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod] at h1
          exact h1
        have hXlo_lt_m1 : Xlo < 3 ^ p := by
          have hlt3 : Xlo / 3 ^ p < 3 := by
            rw [Nat.div_lt_iff_lt_mul (by positivity)]
            calc Xlo < P3L := hXlo_lt
              _ = 3 * 3 ^ p := hP3Lm1
          have hdiv0 : Xlo / 3 ^ p = 0 := by
            rwa [Nat.mod_eq_of_lt hlt3] at hXlo_mod3
          rw [Nat.div_eq_zero_iff] at hdiv0
          exact hdiv0.resolve_left (by positivity)
        have hc_le1 : c ≤ 1 := by
          have hc_lt2 : c < 2 := by
            dsimp [c]; rw [Nat.div_lt_iff_lt_mul (by positivity)]
            have h3p_pos : 0 < 3 ^ p := by positivity
            calc 4 * Xlo < 4 * 3 ^ p := by omega
              _ < 2 * P3L := by rw [hP3Lm1]; omega
          omega
        have hXhi_mod3 : Xhi % 3 = 0 := by
          have hXlo_div0 : Xlo / 3 ^ p = 0 := (Nat.div_eq_zero_iff).mpr (Or.inr hXlo_lt_m1)
          rw [hXlo_div0, zero_add] at hdiv_3
          have h3X_mod9 : (3 * Xhi) % (3 * 3) = 0 := by simpa [← hdiv_3] using hX_z
          rw [Nat.mul_mod_mul_left] at h3X_mod9
          omega
        have h3_dvd_rem : 3 ∣ 4 * Xhi + c := by
          have h3_dvd_RL : 3 ∣ 3 ^ (R + 1 - L) := by
            calc 3 = 3 ^ 1 := by norm_num
              _ ∣ 3 ^ (R + 1 - L) := pow_dvd_pow 3 (by omega)
          exact h3_dvd_RL.trans hdvd_hi
        have h3_c : c = 0 := by
          by_contra hc_ne0
          have h3Xhi : 3 ∣ 4 * Xhi := ⟨4 * (Xhi / 3), by omega⟩
          have h3c : 3 ∣ c := (Nat.dvd_add_right h3Xhi).mp h3_dvd_rem
          exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hc_ne0) h3c) (by omega)
        exact h3_c
      · -- d = 2 case: p + 2 = L, so Xlo < 3^p and 4 * Xlo < 9 * 3^p = 3^L
        have hP3Lp2 : P3L = 9 * 3 ^ p := by
          dsimp [P3L]; rw [show L = p + 2 by omega, pow_add]; norm_num; ring
        have hXlo_div_eq : Xlo / 3 ^ p = (X / 3 ^ p) % 9 := by
          have hX_sp : X = Xlo + 3 ^ p * (9 * Xhi) := by rw [hX_split, hP3Lp2]; ring
          have hd : X / 3 ^ p = Xlo / 3 ^ p + 9 * Xhi := by
            calc X / 3 ^ p = (Xlo + 3 ^ p * (9 * Xhi)) / 3 ^ p := by rw [← hX_sp]
              _ = Xlo / 3 ^ p + 9 * Xhi := Nat.add_mul_div_left _ _ (by positivity)
          have hXlo_lt9 : Xlo / 3 ^ p < 9 := by
            rw [Nat.div_lt_iff_lt_mul (by positivity)]
            calc Xlo < P3L := hXlo_lt
              _ = 9 * 3 ^ p := hP3Lp2
          rw [hd, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hXlo_lt9]
        have hXlo_lt_p : Xlo < 3 ^ p := by
          have hdiv0 : Xlo / 3 ^ p = 0 := by rw [hXlo_div_eq, hX_z]
          exact ((Nat.div_eq_zero_iff).mp hdiv0).resolve_left (by positivity)
        dsimp [c]
        rw [Nat.div_eq_zero_iff]
        refine Or.inr ?_
        rw [hP3Lp2]
        omega
    have hXhi0 : Xhi = 0 := by
      rw [hc0, add_zero] at hdvd_hi
      have hcop4 : Nat.Coprime (3 ^ (R + 1 - L)) 4 :=
        ((by decide : Nat.Coprime 3 4)).pow_left (R + 1 - L)
      have hdvd_xhi : 3 ^ (R + 1 - L) ∣ Xhi := hcop4.dvd_of_dvd_mul_left hdvd_hi
      by_contra hne0
      have hpos : 0 < Xhi := Nat.pos_of_ne_zero hne0
      exact absurd (Nat.le_of_dvd hpos hdvd_xhi) (by omega)
    have h4X_lt_P3L : 4 * X < P3L := by
      have hX_eq_lo : X = Xlo := by rw [hX_split, hXhi0]; ring
      rw [hX_eq_lo, h4Xlo_eq, hc0, mul_zero, add_zero]
      exact hy
    exact hlt_pow h4X_lt_P3L

/-- **Backward Induction on `Z_V` Paths (`k`-Independent `3`-Adic Congruence):**
Along any zero-pair path `s ∈ [a, b]` (`1 ≤ j a`, `b - a ≤ j a`, `j s ≤ j (s + 1) ≤ j s + 2`)
where `4 * x s ≡ x (s + 1) [MOD 3^(j b + 3)]` and `(x s / 3^(j s + 1)) % 9 = 0`,
there exists `L_a` with `1 ≤ L_a`, `L_a ≤ j a + 1`, `L_a + (b - a) ≤ j b + 1`, and
`x a % 3^(j b + 3) < 3^L_a`. Consequently any inverse relation `2^u * x a ≡ 1` lifts
to `2^u * (x a % 3^L_a) ≡ 1 [MOD 3^(j b + 3)]` with zero `2^ℓ` height dependence. -/
theorem base3_zero_pair_path_forces_three_adic_congruence
    {a b : ℕ} (hab : a ≤ b) (j x : ℕ → ℕ)
    (_hja1 : 1 ≤ j a) (hba_le : b - a ≤ j a)
    (hj_step : ∀ s : ℕ, a ≤ s → s < b → j s ≤ j (s + 1) ∧ j (s + 1) ≤ j s + 2)
    (hx_step : ∀ s : ℕ, a ≤ s → s < b → 4 * x s ≡ x (s + 1) [MOD 3 ^ (j b + 3)])
    (hx_zero : ∀ s : ℕ, a ≤ s → s ≤ b → (x s / 3 ^ (j s + 1)) % 9 = 0) :
    ∃ L_a : ℕ, 1 ≤ L_a ∧ L_a ≤ j a + 1 ∧ L_a + (b - a) ≤ j b + 1 ∧
      x a % 3 ^ (j b + 3) < 3 ^ L_a ∧
      ∀ u : ℕ, 2 ^ u * x a ≡ 1 [MOD 3 ^ (j b + 3)] →
        2 ^ u * (x a % 3 ^ L_a) ≡ 1 [MOD 3 ^ (j b + 3)] := by
  have hj_mono : ∀ {u v : ℕ}, a ≤ u → u ≤ v → v ≤ b → j u ≤ j v := by
    intro u v hau huv hvb
    have hd : ∀ d : ℕ, u + d ≤ b → j u ≤ j (u + d) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d' ihd => exact (ihd (by omega)).trans (hj_step (u + d') (by omega) (by omega)).1
    have := hd (v - u) (by omega)
    rwa [show u + (v - u) = v by omega] at this
  have hja_jb : j a ≤ j b := hj_mono le_rfl hab le_rfl
  have hind : ∀ t s : ℕ, s + t = b → a ≤ s →
      ∃ L_s : ℕ, s - a + 1 ≤ L_s ∧ L_s ≤ j s + 1 ∧ L_s + t ≤ j b + 1 ∧
        x s % 3 ^ (j b + 3) < 3 ^ L_s := by
    intro t
    induction t with
    | zero =>
        intro s hs h_as
        have hbs : s = b := by omega
        rw [hbs]
        refine ⟨j b + 1, by omega, le_rfl, by omega, ?_⟩
        set p : ℕ := j b + 1
        have hp_mod : x b % 3 ^ (p + 2) < 3 ^ p := by
          have h3p2 : 3 ^ (p + 2) = 9 * 3 ^ p := by rw [pow_add]; norm_num; ring
          have hdiv_lt : (x b % 3 ^ (p + 2)) / 3 ^ p < 9 := by
            rw [Nat.div_lt_iff_lt_mul (by positivity), ← h3p2]
            exact Nat.mod_lt _ (by positivity)
          have hx_z_rem : ((x b % 3 ^ (p + 2)) / 3 ^ p) % 9 = 0 := by
            have hspl : x b = x b % 3 ^ (p + 2) + 3 ^ p * (9 * (x b / 3 ^ (p + 2))) := by
              calc x b = x b % 3 ^ (p + 2) + 3 ^ (p + 2) * (x b / 3 ^ (p + 2)) :=
                    (Nat.mod_add_div (x b) (3 ^ (p + 2))).symm
                _ = x b % 3 ^ (p + 2) + 3 ^ p * (9 * (x b / 3 ^ (p + 2))) := by
                    rw [h3p2]; ring
            have hd : x b / 3 ^ p = (x b % 3 ^ (p + 2)) / 3 ^ p + 9 * (x b / 3 ^ (p + 2)) := by
              calc x b / 3 ^ p = (x b % 3 ^ (p + 2) + 3 ^ p * (9 * (x b / 3 ^ (p + 2)))) / 3 ^ p := by
                    rw [← hspl]
                _ = (x b % 3 ^ (p + 2)) / 3 ^ p + 9 * (x b / 3 ^ (p + 2)) :=
                    Nat.add_mul_div_left _ _ (by positivity)
            have hz := hx_zero b hab le_rfl
            rw [hd, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod] at hz
            exact hz
          have hdiv0 : (x b % 3 ^ (p + 2)) / 3 ^ p = 0 := by
            rwa [Nat.mod_eq_of_lt hdiv_lt] at hx_z_rem
          exact ((Nat.div_eq_zero_iff).mp hdiv0).resolve_left (by positivity)
        simpa [p, add_zero] using hp_mod
    | succ t ih =>
        intro s hs h_as
        have hs_lt_b : s < b := by omega
        obtain ⟨L1, hL1_lo, hL1_js, hL1_jb, hxs1⟩ := ih (s + 1) (by omega) (by omega)
        have hja_le_js : j a ≤ j s := hj_mono le_rfl h_as (by omega)
        have hja_le_js1 : j a ≤ j (s + 1) :=
          hja_le_js.trans (hj_step s h_as hs_lt_b).1
        have hjs_lt_jb : j s ≤ j b := hj_mono h_as (by omega) le_rfl
        set p : ℕ := j s + 1
        have hstep_j := hj_step s h_as hs_lt_b
        have hL1_ge2 : 2 ≤ L1 := by omega
        have hL1_le_R : L1 + 1 ≤ j b + 2 := by omega
        have hp_cases : (L1 ≤ p ∧ p + 1 ≤ j b + 2) ∨ p + 1 = L1 ∨ p + 2 = L1 := by omega
        have hback := base3_zero_block_backward_step hL1_ge2 hL1_le_R hp_cases
          (hx_step s h_as hs_lt_b) hxs1 (hx_zero s h_as (by omega))
        refine ⟨if p + 2 = L1 then L1 - 2 else L1 - 1, ?_, ?_, ?_, hback⟩
        · split_ifs with hc <;> omega
        · split_ifs with hc <;> omega
        · split_ifs with hc <;> omega
  obtain ⟨L_a, hL_lo, hL_ja, hL_jb, hx_lt⟩ := hind (b - a) a (by omega) le_rfl
  have hLa_pos : 1 ≤ L_a := by omega
  have hLa_le : L_a ≤ j b + 3 := by omega
  refine ⟨L_a, hLa_pos, hL_ja, hL_jb, hx_lt, fun u hcong => ?_⟩
  have hmod_eq : x a % 3 ^ L_a = x a % 3 ^ (j b + 3) := by
    have hdvd : 3 ^ L_a ∣ 3 ^ (j b + 3) := pow_dvd_pow 3 hLa_le
    have := Nat.mod_mod_of_dvd (x a) hdvd
    rw [← this, Nat.mod_eq_of_lt hx_lt]
  have hxm : x a % 3 ^ (j b + 3) ≡ x a [MOD 3 ^ (j b + 3)] := Nat.mod_modEq _ _
  rw [hmod_eq]
  exact (hxm.mul_left (2 ^ u)).trans hcong

end

end CollatzAnalytic.VerticalRecurrenceAndBaseThreeZeroBlockBase

-- APAF Bioinformatics | VerticalRecurrenceAndBaseThreeZeroBlockBase.lean | Approved | 2026-12-18
