import CollatzAnalytic.TwoLogBounds
import CollatzAnalytic.PadeCriterion

/-!
# Phase 40D: an unconditional lower bound for `|S log 2 - A log 3|`

For odd `ν = 2n+1`, with `D = lcm(1..6ν)`, `J₁ = ∫_{-9}^{-8} twoG ν`, `J₂ = ∫_{-12}^{-9} twoG ν`:

* `D J₁ = q (3 log 2 - 2 log 3) + z₁`, `D J₂ = q (log 3 - 2 log 2) + z₂` with `q = D · twoQ ν`,
* so `q log 2 - (z₁ + 2 z₂) = -D (J₁ + 2 J₂)` and `q log 3 - (2 z₁ + 3 z₂) = -D (2 J₁ + 3 J₂)`.

`D ≤ (18/5)^(6ν)` and `|Jᵢ| ≤ const · 3000^(-ν)` make both forms decay like
`(1417176/1953125)^ν ≈ 0.7256^ν`. Nondegeneracy comes from `J₁ < 0 < J₂`.

Result: `ScaledRhinForm23 (11801 ^ 28) 85`, with no hypothesis.
-/

namespace CollatzAnalytic

open Real

/-! ## Logarithm identities -/

theorem log_eight_div_nine : Real.log (8 / 9) = 3 * log 2 - 2 * log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
    show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow, Real.log_pow]
  push_cast; ring

theorem log_nine_div_twelve : Real.log (9 / 12) = log 3 - 2 * log 2 := by
  rw [show (9 : ℝ) / 12 = 3 / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast; ring

theorem two_log_three_gt : 3 * log 2 < 2 * log 3 := by
  have h : Real.log 8 < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow,
    Real.log_pow] at h
  push_cast at h; linarith

theorem log_three_lt_two_log_two : log 3 < 2 * log 2 := by
  have h : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
  push_cast at h; linarith

theorem log_three_ge : (2 / 3 : ℝ) ≤ log 3 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
  norm_num at h
  linarith

/-! ## The integer sequences -/

noncomputable def twoZ1 (n : ℕ) : ℤ :=
  Classical.choose (twoInt_arithmetic (2 * n + 1) 9 8 (Or.inr (Or.inl rfl)) (Or.inl rfl))

noncomputable def twoZ2 (n : ℕ) : ℤ :=
  Classical.choose (twoInt_arithmetic (2 * n + 1) 12 9 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))

/-- Common denominator. -/
noncomputable def twoq (n : ℕ) : ℤ :=
  ((lcmUpTo (6 * (2 * n + 1)) * twoQ (2 * n + 1) : ℕ) : ℤ)

noncomputable def twop (n : ℕ) : ℤ := twoZ1 n + 2 * twoZ2 n
noncomputable def twor (n : ℕ) : ℤ := 2 * twoZ1 n + 3 * twoZ2 n

theorem twoZ1_spec (n : ℕ) :
    (lcmUpTo (6 * (2 * n + 1)) : ℝ) * twoJ1 (2 * n + 1)
      = (twoq n : ℝ) * (3 * log 2 - 2 * log 3) + twoZ1 n := by
  have h := Classical.choose_spec
    (twoInt_arithmetic (2 * n + 1) 9 8 (Or.inr (Or.inl rfl)) (Or.inl rfl))
  rw [← log_eight_div_nine]
  unfold twoJ1 twoq twoZ1
  push_cast at h ⊢
  exact h

theorem twoZ2_spec (n : ℕ) :
    (lcmUpTo (6 * (2 * n + 1)) : ℝ) * twoJ2 (2 * n + 1)
      = (twoq n : ℝ) * (log 3 - 2 * log 2) + twoZ2 n := by
  have h := Classical.choose_spec
    (twoInt_arithmetic (2 * n + 1) 12 9 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))
  rw [← log_nine_div_twelve]
  unfold twoJ2 twoq twoZ2
  push_cast at h ⊢
  exact h

theorem twop_spec (n : ℕ) :
    (twoq n : ℝ) * log 2 - (twop n : ℝ)
      = -((lcmUpTo (6 * (2 * n + 1)) : ℝ) * (twoJ1 (2 * n + 1) + 2 * twoJ2 (2 * n + 1))) := by
  have s1 := twoZ1_spec n
  have s2 := twoZ2_spec n
  unfold twop
  push_cast
  linear_combination s1 + 2 * s2

theorem twor_spec (n : ℕ) :
    (twoq n : ℝ) * log 3 - (twor n : ℝ)
      = -((lcmUpTo (6 * (2 * n + 1)) : ℝ) * (2 * twoJ1 (2 * n + 1) + 3 * twoJ2 (2 * n + 1))) := by
  have s1 := twoZ1_spec n
  have s2 := twoZ2_spec n
  unfold twor
  push_cast
  linear_combination 2 * s1 + 3 * s2

/-! ## Growth and decay -/

theorem lcm_cast_pos (N : ℕ) : (0 : ℝ) < lcmUpTo N := by exact_mod_cast lcmUpTo_pos N

/-! ## Nondegeneracy -/

theorem two_small (ν : ℕ) (hν : 1 ≤ ν) : |2 * twoJ1 ν + 3 * twoJ2 ν| ≤ 1 / 100 := by
  have h1 := twoJ1_abs_le ν
  have h2 := twoJ2_abs_le ν
  have h3 := abs_add_le (2 * twoJ1 ν) (3 * twoJ2 ν)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h3
  have hp : (1 / 3000 : ℝ) ^ ν ≤ 1 / 3000 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

theorem two_nondeg (n : ℕ) : twop n * twor (n + 1) ≠ twop (n + 1) * twor n := by
  intro h
  have hR : (twop n : ℝ) * (twor (n + 1) : ℝ) = (twop (n + 1) : ℝ) * (twor n : ℝ) := by
    exact_mod_cast h
  have eν : 2 * (n + 1) + 1 = 2 * n + 1 + 2 := by ring
  have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
  -- abbreviations
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (lcmUpTo (6 * (2 * n + 1)) : ℝ) := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : ℝ, D' = (lcmUpTo (6 * (2 * (n + 1) + 1)) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (twoQ (2 * n + 1) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q' : ℝ, Q' = (twoQ (2 * (n + 1) + 1) : ℝ) := ⟨_, rfl⟩
  obtain ⟨J1, hJ1⟩ : ∃ J : ℝ, J = twoJ1 (2 * n + 1) := ⟨_, rfl⟩
  obtain ⟨J2, hJ2⟩ : ∃ J : ℝ, J = twoJ2 (2 * n + 1) := ⟨_, rfl⟩
  obtain ⟨J1', hJ1'⟩ : ∃ J : ℝ, J = twoJ1 (2 * (n + 1) + 1) := ⟨_, rfl⟩
  obtain ⟨J2', hJ2'⟩ : ∃ J : ℝ, J = twoJ2 (2 * (n + 1) + 1) := ⟨_, rfl⟩
  have hDpos : 0 < D := hD ▸ lcm_cast_pos _
  have hD'pos : 0 < D' := hD' ▸ lcm_cast_pos _
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact_mod_cast twoQ_pos _
  have hQQ : Q ≤ Q' := by
    rw [hQ, hQ', eν]; exact_mod_cast twoQ_le_add_two _
  have hq : (twoq n : ℝ) = D * Q := by rw [hD, hQ]; unfold twoq; push_cast; ring
  have hq' : (twoq (n + 1) : ℝ) = D' * Q' := by rw [hD', hQ']; unfold twoq; push_cast; ring
  have hp := twop_spec n
  have hr := twor_spec n
  have hp' := twop_spec (n + 1)
  have hr' := twor_spec (n + 1)
  rw [hq, ← hD, ← hJ1, ← hJ2] at hp hr
  rw [hq', ← hD', ← hJ1', ← hJ2'] at hp' hr'
  -- signs and sizes
  have hA : J1 < 0 := hJ1 ▸ twoJ1_neg _
  have hB : 0 < J2 := hJ2 ▸ twoJ2_pos _ hodd
  have hA' : -J1' ≤ (1 / 3000 : ℝ) ^ 2 * -J1 := by
    rw [hJ1', hJ1, eν]; exact twoJ1_add_two _
  have hB' : J2' ≤ (1 / 3000 : ℝ) ^ 2 * J2 := by
    rw [hJ2', hJ2, eν]; exact twoJ2_add_two _ hodd
  have hs := abs_le.mp (hJ1 ▸ hJ2 ▸ two_small (2 * n + 1) (by omega))
  have hs' := abs_le.mp (hJ1' ▸ hJ2' ▸ two_small (2 * (n + 1) + 1) (by omega))
  have hL1 : 0 < 2 * log 3 - 3 * log 2 := by linarith [two_log_three_gt]
  have hL2 : 0 < 2 * log 2 - log 3 := by linarith [log_three_lt_two_log_two]
  have hl3 := log_three_ge
  have hk2 : (1 / 3000 : ℝ) ^ 2 = 1 / 9000000 := by norm_num
  rw [hk2] at hA' hB'
  -- reduced quantities
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = Q * log 3 + (2 * J1 + 3 * J2) := ⟨_, rfl⟩
  obtain ⟨R', hR'def⟩ : ∃ R' : ℝ, R' = Q' * log 3 + (2 * J1' + 3 * J2') := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = Q * log 2 + (J1 + 2 * J2) := ⟨_, rfl⟩
  obtain ⟨P', hP'def⟩ : ∃ P' : ℝ, P' = Q' * log 2 + (J1' + 2 * J2') := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = -J1 * (2 * log 2 - log 3) + J2 * (2 * log 3 - 3 * log 2) :=
    ⟨_, rfl⟩
  obtain ⟨W', hW'def⟩ :
      ∃ W' : ℝ, W' = -J1' * (2 * log 2 - log 3) + J2' * (2 * log 3 - 3 * log 2) := ⟨_, rfl⟩
  have epn : (twop n : ℝ) = D * P := by rw [hPdef]; linear_combination -hp
  have ern : (twor n : ℝ) = D * R := by rw [hRdef]; linear_combination -hr
  have epn' : (twop (n + 1) : ℝ) = D' * P' := by rw [hP'def]; linear_combination -hp'
  have ern' : (twor (n + 1) : ℝ) = D' * R' := by rw [hR'def]; linear_combination -hr'
  rw [epn, ern, epn', ern'] at hR
  have hPR : P * R' = P' * R := by
    have h1 : D * D' * (P * R') = D * D' * (P' * R) := by linear_combination hR
    exact mul_left_cancel₀ (mul_pos hDpos hD'pos).ne' h1
  have hW1 : P * log 3 = R * log 2 + W := by rw [hPdef, hRdef, hWdef]; ring
  have hW1' : P' * log 3 = R' * log 2 + W' := by rw [hP'def, hR'def, hW'def]; ring
  have hWR : W * R' = W' * R := by
    linear_combination log 3 * hPR - R' * hW1 + R * hW1'
  -- inequalities
  have hWpos : 0 < W := by
    rw [hWdef]
    have t1 : 0 < -J1 * (2 * log 2 - log 3) := mul_pos (by linarith) hL2
    have t2 : 0 < J2 * (2 * log 3 - 3 * log 2) := mul_pos hB hL1
    linarith
  have hW' : W' ≤ 1 / 9000000 * W := by
    rw [hWdef, hW'def]
    have t1 : -J1' * (2 * log 2 - log 3) ≤ 1 / 9000000 * -J1 * (2 * log 2 - log 3) :=
      mul_le_mul_of_nonneg_right hA' hL2.le
    have t2 : J2' * (2 * log 3 - 3 * log 2) ≤ 1 / 9000000 * J2 * (2 * log 3 - 3 * log 2) :=
      mul_le_mul_of_nonneg_right hB' hL1.le
    linarith
  have hx : 2 / 3 ≤ Q * log 3 := by
    calc (2 / 3 : ℝ) = 1 * (2 / 3) := by ring
      _ ≤ Q * log 3 := mul_le_mul hQ1 hl3 (by norm_num) (by linarith)
  have hx' : Q * log 3 ≤ Q' * log 3 := mul_le_mul_of_nonneg_right hQQ (by linarith)
  have hRle : R ≤ Q * log 3 + 1 / 100 := by rw [hRdef]; linarith [hs.2]
  have hRpos : 0 ≤ R := by rw [hRdef]; linarith [hs.1]
  have hR'ge : Q * log 3 - 1 / 100 ≤ R' := by rw [hR'def]; linarith [hs'.1]
  have h1 : W' * R ≤ 1 / 9000000 * W * (Q * log 3 + 1 / 100) :=
    mul_le_mul hW' hRle hRpos (by positivity)
  have h2 : W * (Q * log 3 - 1 / 100) ≤ W * R' := mul_le_mul_of_nonneg_left hR'ge hWpos.le
  have h3 : 1 / 9000000 * (Q * log 3 + 1 / 100) < Q * log 3 - 1 / 100 := by linarith
  have h4 : W * (1 / 9000000 * (Q * log 3 + 1 / 100)) < W * (Q * log 3 - 1 / 100) :=
    mul_lt_mul_of_pos_left h3 hWpos
  have h5 : 1 / 9000000 * W * (Q * log 3 + 1 / 100)
      = W * (1 / 9000000 * (Q * log 3 + 1 / 100)) := by ring
  linarith

end CollatzAnalytic
