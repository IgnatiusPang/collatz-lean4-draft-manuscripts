/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.VerticalRecurrenceAndBaseThreeZeroBlockBase

/-!
# Near-1/2 Parity Lock, Exact 4^L Zero-Block Equality, & 3-Regime Partition (`#589` Base 1)

Submodule 1 for `#589` (`AllFrequencyThreeRegimeSupermartingaleCore`):
1. **Exact `4^L` Natural-Number Zero-Block Equality:** Upgrades `#588`'s `3^L`-factor lemma on
   `Z_V` to exact natural-number equality `4^(b - a) * (x a % 3^(j b + 3)) = x b % 3^(j b + 3)`.
2. **Exact Horizontal Recurrence & `2`-Adic Parity Lock:** Proves
   `4 * gridSwapInvA inv2B s j = gridSwapInvA inv2B (s + 1) j + q_H * 3^(j + 1)` (`q_H ≤ 3`) and
   `q_H % 2 = gridSwapInvA inv2B (s + 1) j % 2 = W(s + 1, j) % 2`.
3. **Complete `100%` 3-Regime Partition & Near-`1/2` Closure:** Proves oddness of `2*γ` near-integers
   and closes Regime II outside `Z_half := {t_V ∈ {0, 2} ∧ q_H ∈ {0, 2}}` (`6 ≤ C_shell`, `C_quiet = 4*C_shell`),
   plus exact order-`2` annihilation (`|θ| ≥ 1/2`) when `γ = 1/2`.
-/

namespace CollatzAnalytic.NearHalfParityAndExactFourPowZeroBlockBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.VerticalRecurrenceAndBaseThreeZeroBlockBase

/-! ## 1. Exact 4^L Zero-Block Equality on Z_V -/

/-- **Exact `4 * X = Y` Zero-Wraparound Step:** Whenever `base3_zero_block_backward_step` applies
to `4 * x ≡ y [MOD 3^(R + 1)]`, zero wraparound forces exact equality `4 * (x % M₃) = y % M₃`. -/
theorem base3_zero_block_exact_four_mul {R L p x y : ℕ}
    (hL2 : 2 ≤ L) (hLR : L + 1 ≤ R)
    (hp : (L ≤ p ∧ p + 1 ≤ R) ∨ p + 1 = L ∨ p + 2 = L)
    (hcong : 4 * x ≡ y [MOD 3 ^ (R + 1)])
    (hy : y % 3 ^ (R + 1) < 3 ^ L)
    (hz : (x / 3 ^ p) % 9 = 0) :
    4 * (x % 3 ^ (R + 1)) = y % 3 ^ (R + 1) := by
  set M3 : ℕ := 3 ^ (R + 1)
  have hx_lt := base3_zero_block_backward_step hL2 hLR hp hcong hy hz
  have hL_dec : (if p + 2 = L then L - 2 else L - 1) ≤ L - 1 := by
    split_ifs <;> omega
  have hx_le_pow : x % M3 < 3 ^ (L - 1) :=
    hx_lt.trans_le (Nat.pow_le_pow_right (by norm_num) hL_dec)
  have hpow_le : 4 * 3 ^ (L - 1) ≤ M3 := by
    have hL1 : 3 ^ (L + 1) = 9 * 3 ^ (L - 1) := by
      rw [show L + 1 = (L - 1) + 2 by omega, pow_add]; norm_num; ring
    have hL_dvd : 3 ^ (L + 1) ≤ M3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h4x_lt_M3 : 4 * (x % M3) < M3 := by omega
  have hmod_eq : (4 * (x % M3)) % M3 = y % M3 := by
    have h1 : x % M3 ≡ x [MOD M3] := Nat.mod_modEq _ _
    have h2 : 4 * (x % M3) ≡ y [MOD M3] := (h1.mul_left 4).trans hcong
    exact h2
  rwa [Nat.mod_eq_of_lt h4x_lt_M3] at hmod_eq

/-- **Exact `4^(b - a)` Identity Along Any `Z_V` Path:**
Along `s ∈ [a, b]` (`hja1 : 1 ≤ j a`, `b - a ≤ j a`, `4 * x s ≡ x (s + 1) [MOD 3^(j b + 3)]`),
zero wraparound holds at every step and forces exact equality
`4^(b - a) * (x a % 3^(j b + 3)) = x b % 3^(j b + 3) < 3^(j b + 1)`. -/
theorem base3_zero_pair_path_exact_four_pow
    {a b : ℕ} (hab : a ≤ b) (j x : ℕ → ℕ)
    (_hja1 : 1 ≤ j a) (hba_le : b - a ≤ j a)
    (hj_step : ∀ s : ℕ, a ≤ s → s < b → j s ≤ j (s + 1) ∧ j (s + 1) ≤ j s + 2)
    (hx_step : ∀ s : ℕ, a ≤ s → s < b → 4 * x s ≡ x (s + 1) [MOD 3 ^ (j b + 3)])
    (hx_zero : ∀ s : ℕ, a ≤ s → s ≤ b → (x s / 3 ^ (j s + 1)) % 9 = 0) :
    4 ^ (b - a) * (x a % 3 ^ (j b + 3)) = x b % 3 ^ (j b + 3) ∧
      x b % 3 ^ (j b + 3) < 3 ^ (j b + 1) := by
  set M3 : ℕ := 3 ^ (j b + 3)
  have hj_mono : ∀ {u v : ℕ}, a ≤ u → u ≤ v → v ≤ b → j u ≤ j v := by
    intro u v hau huv hvb
    have hd : ∀ d : ℕ, u + d ≤ b → j u ≤ j (u + d) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d' ihd => exact (ihd (by omega)).trans (hj_step (u + d') (by omega) (by omega)).1
    have := hd (v - u) (by omega)
    rwa [show u + (v - u) = v by omega] at this
  have hind : ∀ t s : ℕ, s + t = b → a ≤ s →
      ∃ L_s : ℕ, s - a + 1 ≤ L_s ∧ L_s ≤ j s + 1 ∧ L_s + t ≤ j b + 1 ∧
        x s % M3 < 3 ^ L_s ∧ 4 ^ t * (x s % M3) = x b % M3 := by
    intro t
    induction t with
    | zero =>
        intro s hs h_as
        have hbs : s = b := by omega
        have hja_jb : j a ≤ j b := hj_mono le_rfl hab le_rfl
        rw [hbs]
        refine ⟨j b + 1, by omega, le_rfl, by omega, ?_, by simp⟩
        set p : ℕ := j b + 1
        have h3p2 : 3 ^ (p + 2) = 9 * 3 ^ p := by rw [pow_add]; norm_num; ring
        have hM3_eq : M3 = 3 ^ (p + 2) := by dsimp [M3, p]
        have hdiv_lt : (x b % M3) / 3 ^ p < 9 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← h3p2, ← hM3_eq]
          exact Nat.mod_lt _ (by positivity)
        have hx_z_rem : ((x b % M3) / 3 ^ p) % 9 = 0 := by
          have hspl : x b = x b % M3 + 3 ^ p * (9 * (x b / M3)) := by
            calc x b = x b % M3 + M3 * (x b / M3) := (Nat.mod_add_div _ _).symm
              _ = x b % M3 + 3 ^ p * (9 * (x b / M3)) := by rw [hM3_eq, h3p2]; ring
          have hd : x b / 3 ^ p = (x b % M3) / 3 ^ p + 9 * (x b / M3) := by
            calc x b / 3 ^ p = (x b % M3 + 3 ^ p * (9 * (x b / M3))) / 3 ^ p := by rw [← hspl]
              _ = (x b % M3) / 3 ^ p + 9 * (x b / M3) := Nat.add_mul_div_left _ _ (by positivity)
          have hz := hx_zero b hab le_rfl
          rw [hd, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod] at hz
          exact hz
        have hdiv0 : (x b % M3) / 3 ^ p = 0 := by rwa [Nat.mod_eq_of_lt hdiv_lt] at hx_z_rem
        exact ((Nat.div_eq_zero_iff).mp hdiv0).resolve_left (by positivity)
    | succ t ih =>
        intro s hs h_as
        have hs_lt_b : s < b := by omega
        obtain ⟨L1, hL1_lo, hL1_js, hL1_jb, hxs1, h4pow⟩ := ih (s + 1) (by omega) (by omega)
        have hstep_j := hj_step s h_as hs_lt_b
        have hja_jb : j a ≤ j s := hj_mono le_rfl h_as (by omega)
        have hjs_le_jb : j s ≤ j b := hj_mono h_as (by omega) le_rfl
        have hL1_ge2 : 2 ≤ L1 := by omega
        have hL1_le_R : L1 + 1 ≤ j b + 2 := by omega
        set p : ℕ := j s + 1
        have hp_cases : (L1 ≤ p ∧ p + 1 ≤ j b + 2) ∨ p + 1 = L1 ∨ p + 2 = L1 := by omega
        have hback := base3_zero_block_backward_step hL1_ge2 hL1_le_R hp_cases
          (hx_step s h_as hs_lt_b) hxs1 (hx_zero s h_as (by omega))
        have heq4 := base3_zero_block_exact_four_mul hL1_ge2 hL1_le_R hp_cases
          (hx_step s h_as hs_lt_b) hxs1 (hx_zero s h_as (by omega))
        refine ⟨if p + 2 = L1 then L1 - 2 else L1 - 1, ?_, ?_, ?_, hback, ?_⟩
        · split_ifs with hc <;> omega
        · split_ifs with hc <;> omega
        · split_ifs with hc <;> omega
        · calc 4 ^ (t + 1) * (x s % M3) = 4 ^ t * (4 * (x s % M3)) := by rw [pow_succ]; ring
            _ = 4 ^ t * (x (s + 1) % M3) := by rw [heq4]
            _ = x b % M3 := h4pow
  obtain ⟨_, _, _, _, _, hpow_eq⟩ := hind (b - a) a (by omega) le_rfl
  obtain ⟨Lb, _, _, hLb_jb, hxb_lt, _⟩ := hind 0 b (by omega) hab
  exact ⟨hpow_eq, hxb_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

/-! ## 2. Exact Horizontal Recurrence & 2-Adic Parity Lock -/

/-- **Exact Horizontal Recurrence & Parity Identity:**
`4 * gridSwapInvA inv2B s j = gridSwapInvA inv2B (s + 1) j + q_H * 3^(j + 1)` with `q_H ≤ 3`,
lifting to `4 * gridSwapGen inv2B M s j = gridSwapGen inv2B M (s + 1) j + q_H * 3^M` (`j + 1 ≤ M`)
and forcing exact mod-`2` parity `q_H % 2 = gridSwapInvA inv2B (s + 1) j % 2`. -/
theorem gridSwapGen_horizontal_recurrence_and_parity {inv2B M s j : ℕ} (hjM : j + 1 ≤ M) :
    let q_H : ℕ := (4 * gridSwapInvA inv2B s j) / 3 ^ (j + 1)
    q_H ≤ 3 ∧
      gridSwapInvA inv2B (s + 1) j = (4 * gridSwapInvA inv2B s j) % 3 ^ (j + 1) ∧
      4 * gridSwapInvA inv2B s j = gridSwapInvA inv2B (s + 1) j + q_H * 3 ^ (j + 1) ∧
      4 * gridSwapGen inv2B M s j = gridSwapGen inv2B M (s + 1) j + q_H * 3 ^ M ∧
      q_H % 2 = gridSwapInvA inv2B (s + 1) j % 2 := by
  dsimp only
  set m : ℕ := 3 ^ (j + 1)
  set a0 : ℕ := gridSwapInvA inv2B s j
  set a1 : ℕ := gridSwapInvA inv2B (s + 1) j
  set q_H : ℕ := (4 * a0) / m
  have hm_pos : 0 < m := by positivity
  have ha0_lt : a0 < m := Nat.mod_lt _ hm_pos
  have hq_le : q_H ≤ 3 := by
    have hlt4 : q_H < 4 := by dsimp [q_H]; rw [Nat.div_lt_iff_lt_mul hm_pos]; omega
    omega
  have ha1_mod : a1 = (4 * a0) % m := by
    have ha0_m : a0 ≡ 2 ^ (2 * s) * inv2B [MOD m] := Nat.mod_modEq _ _
    have h4m : 4 * a0 ≡ 2 ^ (2 * (s + 1)) * inv2B [MOD m] := by
      have heq : 2 ^ (2 * (s + 1)) * inv2B = 4 * (2 ^ (2 * s) * inv2B) := by
        rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]; norm_num; ring
      rw [heq]; exact ha0_m.mul_left 4
    have ha1_m : a1 ≡ 2 ^ (2 * (s + 1)) * inv2B [MOD m] := Nat.mod_modEq _ _
    have hcong : a1 ≡ 4 * a0 [MOD m] := ha1_m.trans h4m.symm
    dsimp [a1, gridSwapInvA] at hcong ⊢
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ hm_pos)] at hcong
    exact hcong
  have heq_a : 4 * a0 = a1 + q_H * m := by
    rw [ha1_mod]
    have h := (Nat.div_add_mod (4 * a0) m).symm
    dsimp [q_H]
    linarith [mul_comm m ((4 * a0) / m)]
  have hm_full : 3 ^ (M - 1 - j) * m = 3 ^ M := by
    dsimp [m]; rw [← pow_add, show M - 1 - j + (j + 1) = M by omega]
  have heq_gen : 4 * gridSwapGen inv2B M s j = gridSwapGen inv2B M (s + 1) j + q_H * 3 ^ M := by
    dsimp [gridSwapGen]
    calc 4 * (3 ^ (M - 1 - j) * a0)
        = 3 ^ (M - 1 - j) * (4 * a0) := by ring
      _ = 3 ^ (M - 1 - j) * (a1 + q_H * m) := by rw [heq_a]
      _ = 3 ^ (M - 1 - j) * a1 + q_H * (3 ^ (M - 1 - j) * m) := by ring
      _ = 3 ^ (M - 1 - j) * a1 + q_H * 3 ^ M := by rw [hm_full]
  have hm_odd : m % 2 = 1 := by
    dsimp [m]
    induction (j + 1) with
    | zero => simp
    | succ n ihn => rw [pow_succ, Nat.mul_mod, ihn]
  have hpar : q_H % 2 = a1 % 2 := by
    have h4_mod2 : (4 * a0) % 2 = 0 := by omega
    rw [heq_a, Nat.add_mod, Nat.mul_mod, hm_odd] at h4_mod2
    omega
  exact ⟨hq_le, ha1_mod, heq_a, heq_gen, hpar⟩

/-- **Window Parity Law:** From `(a + 3^(j + 1) * W) % 2^k = 0` (`1 ≤ k`), the parity of
the swap inverse `a` equals the parity of the shifted `2`-adic window `W`: `a % 2 = W % 2`,
so even `a` forces `2^(k - 1) * W % 2^k = 0` (exact `Z_half` parity collapse). -/
theorem gridSwapInvA_parity_eq_window_parity {a j W k : ℕ} (hk : 1 ≤ k)
    (hwin : (a + 3 ^ (j + 1) * W) % 2 ^ k = 0) :
    a % 2 = W % 2 ∧ (a % 2 = 0 → (2 ^ (k - 1) * W) % 2 ^ k = 0) := by
  have h2_dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have hdvd_k : 2 ^ k ∣ a + 3 ^ (j + 1) * W := Nat.dvd_of_mod_eq_zero hwin
  have h2_dvd_sum : 2 ∣ a + 3 ^ (j + 1) * W := h2_dvd.trans hdvd_k
  have hm_odd : (3 ^ (j + 1)) % 2 = 1 := by
    induction (j + 1) with
    | zero => simp
    | succ n ihn => rw [pow_succ, Nat.mul_mod, ihn]
  have hsum_mod2 : (a + 3 ^ (j + 1) * W) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_dvd_sum
  rw [Nat.add_mod, Nat.mul_mod, hm_odd] at hsum_mod2
  have hpar : a % 2 = W % 2 := by omega
  refine ⟨hpar, fun ha => ?_⟩
  have hW_even : 2 ∣ W := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨W', hW'⟩ := hW_even
  have hpow : 2 ^ (k - 1) * W = W' * 2 ^ k := by
    rw [hW']
    calc 2 ^ (k - 1) * (2 * W') = W' * (2 ^ (k - 1) * 2) := by ring
      _ = W' * 2 ^ k := by rw [← pow_succ, show k - 1 + 1 = k by omega]
  rw [hpow, Nat.mul_mod_left]

/-! ## 3. Complete 100%-Frequency 3-Regime Partition & Near-1/2 Closure -/

/-- **Regime II Near-`1/2` Half-Integer Characterisation:**
For `2 ≤ C_shell`, any frequency `γ : ℝ` that is outside Regime III (`∀ m : ℤ, 1 / C_shell ≤ |γ - m|`)
yet has `∃ m₂ : ℤ, |2 * γ - m₂| < 1 / C_shell` forces `m₂` to be **odd** (`m₂ = 2 * m_half + 1`),
pinning `γ` strictly inside the `1 / (2 * C_shell)` neighbourhood of `m_half + 1/2`. -/
theorem near_half_odd_midpoint {γ C_shell : ℝ} (hC : 2 ≤ C_shell)
    (h_not_r3 : ∀ m : ℤ, 1 / C_shell ≤ |γ - (m : ℝ)|)
    {m₂ : ℤ} (hm₂ : |2 * γ - (m₂ : ℝ)| < 1 / C_shell) :
    ∃ m_half : ℤ, m₂ = 2 * m_half + 1 ∧ |γ - ((m_half : ℝ) + 1 / 2)| < 1 / (2 * C_shell) := by
  have hC_pos : 0 < C_shell := by linarith
  rcases Int.even_or_odd m₂ with ⟨q, hq⟩ | ⟨q, hq⟩
  · exfalso
    have hq_eq : (m₂ : ℝ) = 2 * (q : ℝ) := by rw [hq]; push_cast; ring
    have h1 : |2 * (γ - (q : ℝ))| < 1 / C_shell := by
      simpa [hq_eq, show 2 * γ - 2 * (q : ℝ) = 2 * (γ - (q : ℝ)) by ring] using hm₂
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    have h2 : |γ - (q : ℝ)| < 1 / (2 * C_shell) := by
      rw [show 1 / (2 * C_shell) = (1 / C_shell) / 2 by ring]; linarith
    have h3 := h_not_r3 q
    have h4 : 1 / (2 * C_shell) ≤ 1 / C_shell := by
      exact one_div_le_one_div_of_le hC_pos (by linarith)
    linarith
  · refine ⟨q, hq, ?_⟩
    have hq_eq : (m₂ : ℝ) = 2 * ((q : ℝ) + 1 / 2) := by rw [hq]; push_cast; ring
    have h1 : |2 * (γ - ((q : ℝ) + 1 / 2))| < 1 / C_shell := by
      rw [show 2 * (γ - ((q : ℝ) + 1 / 2)) = 2 * γ - (m₂ : ℝ) by rw [hq_eq]; ring]
      exact hm₂
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    rw [show 1 / (2 * C_shell) = (1 / C_shell) / 2 by ring]; linarith

/-- **Near-`1/2` Vertical + Horizontal Loud Dichotomy (`6 ≤ C_shell`, `C_quiet = 4 * C_shell`):**
For any frequency near `1/2` (`|γ - (m_half + 1/2)| < 1 / (2 * C_shell)`), outside `Z_half`
(`t₀ = 1 ∨ t₁ = 1 ∨ q_H = 1 ∨ q_H = 3`), at least one of `{θ_self, θ₀, θ₁, θ₂}` satisfies
`1 / (4 * C_shell) ≤ |θ|`. -/
theorem near_half_vertical_horizontal_loud_dichotomy {θ_self θ₀ θ₁ θ₂ γ C_shell : ℝ}
    (hC : 6 ≤ C_shell) {m_half t₀ t₁ q_H m₀ m₁ m_H : ℤ}
    (h_half : |γ - ((m_half : ℝ) + 1 / 2)| < 1 / (2 * C_shell))
    (hv0 : 3 * θ₁ - θ₀ + (t₀ : ℝ) * γ = (m₀ : ℝ))
    (hv1 : 3 * θ₂ - θ₁ + (t₁ : ℝ) * γ = (m₁ : ℝ))
    (hh : 4 * θ_self - θ₀ + (q_H : ℝ) * γ = (m_H : ℝ))
    (hne : t₀ = 1 ∨ t₁ = 1 ∨ q_H = 1 ∨ q_H = 3) :
    1 / (4 * C_shell) ≤ |θ_self| ∨ 1 / (4 * C_shell) ≤ |θ₀| ∨
      1 / (4 * C_shell) ≤ |θ₁| ∨ 1 / (4 * C_shell) ≤ |θ₂| := by
  have hC_pos : 0 < C_shell := by linarith
  set δ : ℝ := γ - ((m_half : ℝ) + 1 / 2)
  have hγ_eq : γ = (m_half : ℝ) + 1 / 2 + δ := by dsimp [δ]; ring
  have h_half_int : ∀ k : ℤ, (1 : ℝ) / 2 ≤ |(k : ℝ) + 1 / 2| := fun k => by
    have hk : (2 * k + 1 : ℤ) ≠ 0 := by omega
    have habs : (1 : ℤ) ≤ |2 * k + 1| := Int.one_le_abs hk
    have hreal : (1 : ℝ) ≤ |(2 * (k : ℝ) + 1)| := by exact_mod_cast habs
    have h2 : |2 * ((k : ℝ) + 1 / 2)| = 2 * |(k : ℝ) + 1 / 2| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2_eq : 2 * ((k : ℝ) + 1 / 2) = 2 * (k : ℝ) + 1 := by ring
    rw [← h2_eq, h2] at hreal
    linarith
  by_contra hlt
  have hts : |θ_self| < 1 / (4 * C_shell) := not_le.mp fun h => hlt (Or.inl h)
  have ht0 : |θ₀| < 1 / (4 * C_shell) := not_le.mp fun h => hlt (Or.inr (Or.inl h))
  have ht1 : |θ₁| < 1 / (4 * C_shell) := not_le.mp fun h => hlt (Or.inr (Or.inr (Or.inl h)))
  have ht2 : |θ₂| < 1 / (4 * C_shell) := not_le.mp fun h => hlt (Or.inr (Or.inr (Or.inr h)))
  have h3_bd : ∀ a b : ℝ, |a| < 1 / (4 * C_shell) → |b| < 1 / (4 * C_shell) →
      |a - 3 * b| < 1 / C_shell := fun a b ha hb => by
    calc |a - 3 * b| ≤ |a| + |3 * b| := abs_sub a (3 * b)
      _ = |a| + 3 * |b| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ < 1 / (4 * C_shell) + 3 * (1 / (4 * C_shell)) := by linarith
      _ = 1 / C_shell := by ring
  have h4_bd : ∀ a b : ℝ, |a| < 1 / (4 * C_shell) → |b| < 1 / (4 * C_shell) →
      |4 * a - b| < 5 / (4 * C_shell) := fun a b ha hb => by
    calc |4 * a - b| ≤ |4 * a| + |b| := abs_sub (4 * a) b
      _ = 4 * |a| + |b| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ < 4 * (1 / (4 * C_shell)) + 1 / (4 * C_shell) := by linarith
      _ = 5 / (4 * C_shell) := by ring
  have h_odd_q : ∀ (q : ℤ) (_hq_pos : 0 ≤ q) (_hq_le : q ≤ 3) (k : ℤ),
      q = 2 * k + 1 →
      4 * θ_self - θ₀ + (q : ℝ) * γ = (m_H : ℝ) →
      1 / 2 - (q : ℝ) * (1 / (2 * C_shell)) < |4 * θ_self - θ₀| := by
    intro q hq0 _hq3 k hqk hhq
    have hhi := h_half_int (2 * k * m_half + k + m_half - m_H)
    have hq_real : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
    have hdecomp : 4 * θ_self - θ₀ =
        -((((2 * k * m_half + k + m_half - m_H : ℤ) : ℝ) + 1 / 2) + (q : ℝ) * δ) := by
      have hqk_r : (q : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hqk
      calc 4 * θ_self - θ₀ = (m_H : ℝ) - (q : ℝ) * γ := by linarith [hhq]
        _ = (m_H : ℝ) - (q : ℝ) * ((m_half : ℝ) + 1 / 2 + δ) := by rw [hγ_eq]
        _ = (m_H : ℝ) - (2 * (k : ℝ) + 1) * ((m_half : ℝ) + 1 / 2) - (q : ℝ) * δ := by
            rw [← hqk_r]; ring
        _ = -((((2 * k * m_half + k + m_half - m_H : ℤ) : ℝ) + 1 / 2) + (q : ℝ) * δ) := by
            push_cast; ring
    have hlow : |((2 * k * m_half + k + m_half - m_H : ℤ) : ℝ) + 1 / 2| ≤
        |4 * θ_self - θ₀| + |(q : ℝ) * δ| := by
      have := abs_add_le
        (((2 * k * m_half + k + m_half - m_H : ℤ) : ℝ) + 1 / 2 + (q : ℝ) * δ) (-((q : ℝ) * δ))
      rw [add_neg_cancel_right, abs_neg] at this
      have hab : |4 * θ_self - θ₀| =
          |((2 * k * m_half + k + m_half - m_H : ℤ) : ℝ) + 1 / 2 + (q : ℝ) * δ| := by
        rw [hdecomp, abs_neg]
      linarith
    have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hqδ_lt : |(q : ℝ) * δ| < (q : ℝ) * (1 / (2 * C_shell)) := by
      rw [abs_mul, abs_of_nonneg hq_real]
      exact mul_lt_mul_of_pos_left h_half hqp
    linarith
  rcases hne with rfl | rfl | rfl | rfl
  · norm_num at hv0
    have hupp := h3_bd θ₀ θ₁ ht0 ht1
    have hhi := h_half_int (m_half - m₀)
    have h3eq : θ₀ - 3 * θ₁ = ((m_half - m₀ : ℤ) : ℝ) + 1 / 2 + δ := by
      push_cast; linarith [hγ_eq]
    have hlow : |((m_half - m₀ : ℤ) : ℝ) + 1 / 2| ≤ |θ₀ - 3 * θ₁| + |δ| := by
      have := abs_add_le (((m_half - m₀ : ℤ) : ℝ) + 1 / 2 + δ) (-δ)
      rw [add_neg_cancel_right, abs_neg, ← h3eq] at this
      exact this
    have hC6 : 3 * (1 / (2 * C_shell)) ≤ 1 / 4 := by
      have : 1 / (2 * C_shell) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have h12 : 1 / C_shell = 2 * (1 / (2 * C_shell)) := by ring
    linarith [h_half]
  · norm_num at hv1
    have hupp := h3_bd θ₁ θ₂ ht1 ht2
    have hhi := h_half_int (m_half - m₁)
    have h3eq : θ₁ - 3 * θ₂ = ((m_half - m₁ : ℤ) : ℝ) + 1 / 2 + δ := by
      push_cast; linarith [hγ_eq]
    have hlow : |((m_half - m₁ : ℤ) : ℝ) + 1 / 2| ≤ |θ₁ - 3 * θ₂| + |δ| := by
      have := abs_add_le (((m_half - m₁ : ℤ) : ℝ) + 1 / 2 + δ) (-δ)
      rw [add_neg_cancel_right, abs_neg, ← h3eq] at this
      exact this
    have hC6 : 3 * (1 / (2 * C_shell)) ≤ 1 / 4 := by
      have : 1 / (2 * C_shell) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have h12 : 1 / C_shell = 2 * (1 / (2 * C_shell)) := by ring
    linarith [h_half]
  · have hlow := h_odd_q 1 (by norm_num) (by norm_num) 0 rfl hh
    rw [Int.cast_one, one_mul] at hlow
    have hupp := h4_bd θ_self θ₀ hts ht0
    have h14 : (1 : ℝ) / (2 * C_shell) = 2 * (1 / (4 * C_shell)) := by ring
    have h54 : (5 : ℝ) / (4 * C_shell) = 5 * (1 / (4 * C_shell)) := by ring
    have hC6 : 7 * (1 / (4 * C_shell)) ≤ 7 / 24 := by
      have : 1 / (4 * C_shell) ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    linarith
  · have hlow := h_odd_q 3 (by norm_num) (by norm_num) 1 rfl hh
    rw [show ((3 : ℤ) : ℝ) = (3 : ℝ) by norm_num] at hlow
    have hupp := h4_bd θ_self θ₀ hts ht0
    have h34 : 3 * ((1 : ℝ) / (2 * C_shell)) = 6 * (1 / (4 * C_shell)) := by ring
    have h54 : (5 : ℝ) / (4 * C_shell) = 5 * (1 / (4 * C_shell)) := by ring
    have hC6 : 11 * (1 / (4 * C_shell)) ≤ 11 / 24 := by
      have : 1 / (4 * C_shell) ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    linarith

/-- **Exact Order-`2` Annihilation (`r = 2^(k - 1)`, `γ = 1/2`):**
Whenever `2 * θ_self`, `2 * θ₀`, `2 * θ₁`, `2 * θ₂` are integers (`r * α / 2^k` for `r = 2^(k-1)`),
any vertex outside `Z_half` (`t₀ = 1 ∨ t₁ = 1 ∨ q_H = 1 ∨ q_H = 3`) forces `1 / 2 ≤ |θ|` on at least
one of `{θ_self, θ₀, θ₁, θ₂}`. -/
theorem exact_half_order_two_annihilation_outside_zhalf {θ_self θ₀ θ₁ θ₂ : ℝ}
    {ns n0 n1 n2 t₀ t₁ q_H m₀ m₁ m_H : ℤ}
    (hs : 2 * θ_self = (ns : ℝ)) (h0 : 2 * θ₀ = (n0 : ℝ))
    (h1 : 2 * θ₁ = (n1 : ℝ)) (h2 : 2 * θ₂ = (n2 : ℝ))
    (hv0 : 3 * θ₁ - θ₀ + (t₀ : ℝ) * (1 / 2) = (m₀ : ℝ))
    (hv1 : 3 * θ₂ - θ₁ + (t₁ : ℝ) * (1 / 2) = (m₁ : ℝ))
    (hh : 4 * θ_self - θ₀ + (q_H : ℝ) * (1 / 2) = (m_H : ℝ))
    (hne : t₀ = 1 ∨ t₁ = 1 ∨ q_H = 1 ∨ q_H = 3) :
    (1 : ℝ) / 2 ≤ |θ_self| ∨ (1 : ℝ) / 2 ≤ |θ₀| ∨ (1 : ℝ) / 2 ≤ |θ₁| ∨ (1 : ℝ) / 2 ≤ |θ₂| := by
  have h_abs_nz : ∀ (θ : ℝ) (n : ℤ), 2 * θ = (n : ℝ) → n ≠ 0 → (1 : ℝ) / 2 ≤ |θ| := by
    intro θ n hn hnz
    have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hnz
    have h1r : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h1
    rw [← hn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1r
    linarith
  have hv0_i : 3 * n1 - n0 + t₀ = 2 * m₀ := by
    have hr : (3 * n1 - n0 + t₀ : ℝ) = (2 * m₀ : ℝ) := by linarith
    exact_mod_cast hr
  have hv1_i : 3 * n2 - n1 + t₁ = 2 * m₁ := by
    have hr : (3 * n2 - n1 + t₁ : ℝ) = (2 * m₁ : ℝ) := by linarith
    exact_mod_cast hr
  have hh_i : 4 * ns - n0 + q_H = 2 * m_H := by
    have hr : (4 * ns - n0 + q_H : ℝ) = (2 * m_H : ℝ) := by linarith
    exact_mod_cast hr
  by_cases hns : ns = 0 <;> by_cases hn0 : n0 = 0 <;> by_cases hn1 : n1 = 0 <;> by_cases hn2 : n2 = 0
  · exfalso; subst hns hn0 hn1 hn2
    rcases hne with rfl | rfl | rfl | rfl <;> omega
  · exact Or.inr (Or.inr (Or.inr (h_abs_nz θ₂ n2 h2 hn2)))
  · exact Or.inr (Or.inr (Or.inl (h_abs_nz θ₁ n1 h1 hn1)))
  · exact Or.inr (Or.inr (Or.inl (h_abs_nz θ₁ n1 h1 hn1)))
  · exact Or.inr (Or.inl (h_abs_nz θ₀ n0 h0 hn0))
  · exact Or.inr (Or.inl (h_abs_nz θ₀ n0 h0 hn0))
  · exact Or.inr (Or.inl (h_abs_nz θ₀ n0 h0 hn0))
  · exact Or.inr (Or.inl (h_abs_nz θ₀ n0 h0 hn0))
  · exact Or.inl (h_abs_nz θ_self ns hs hns)
  · exact Or.inl (h_abs_nz θ_self ns hs hns)
  · exact Or.inl (h_abs_nz θ_self ns hs hns)
  · exact Or.inl (h_abs_nz θ_self ns hs hns)
  · exact Or.inl (h_abs_nz θ_self ns hs hns)
  · exact Or.inl (h_abs_nz θ_self ns hs hns)
  · exact Or.inl (h_abs_nz θ_self ns hs hns)
  · exact Or.inl (h_abs_nz θ_self ns hs hns)

end

end CollatzAnalytic.NearHalfParityAndExactFourPowZeroBlockBase

-- APAF Bioinformatics | NearHalfParityAndExactFourPowZeroBlockBase.lean | Approved | 2026-12-18
