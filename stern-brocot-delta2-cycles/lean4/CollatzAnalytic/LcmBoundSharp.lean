import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CollatzAnalytic.LcmBound

/-!
# Phase 40A: `lcm(1, …, 6T) ≤ (18/5) ^ (6T)`

The halving bound `lcmUpTo n ≤ 4 ^ n` is just too weak for the two-logarithm construction
(which needs growth rate below `3.958`). A three-part split gives rate `432^(1/5) ≈ 3.37`:

* `lcmUpTo_dvd_three`: `lcm(1..n) ∣ lcm(1..r) * C(n, n/2) * C(n - n/2, n/3)` with
  `r = n - n/2 - n/3`. A prime power `q ∈ (r, n]` forces a carry in one of the two binomials,
  because `u = u/2 + u/3` has no solution `u ≥ 1`.
* `lcmUpTo_six_mul_le`: `lcm(1..6T) ≤ lcm(1..T) * 432 ^ T`.
* `lcmUpTo_six_mul_le_pow`: `lcm(1..6T) ≤ (18/5) ^ (6T)` for every `T` (constant `1`).
-/

namespace CollatzAnalytic

theorem lcmUpTo_mono {a b : ℕ} (h : a ≤ b) : lcmUpTo a ≤ lcmUpTo b := by
  apply Nat.le_of_dvd (lcmUpTo_pos b)
  show (Finset.Icc 1 a).lcm id ∣ _
  apply Finset.lcm_dvd
  intro j hj
  rw [Finset.mem_Icc] at hj
  exact dvd_lcmUpTo hj.1 (le_trans hj.2 h)

/-- No level `q ∈ (r, n]` is carry-free in both binomials. -/
theorem carry_of_three_split {n q : ℕ} (hq : 0 < q) (hqn : q ≤ n) (hr : n - n / 2 - n / 3 < q) :
    q ≤ (n / 2) % q + (n - n / 2) % q ∨ q ≤ (n / 3) % q + (n - n / 2 - n / 3) % q := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have e1 : n / 2 + (n - n / 2) = n := by omega
  have e2 : n / 3 + (n - n / 2 - n / 3) = n - n / 2 := by omega
  have d1 := Nat.add_div (a := n / 2) (b := n - n / 2) hq
  have d2 := Nat.add_div (a := n / 3) (b := n - n / 2 - n / 3) hq
  rw [e1] at d1
  rw [e2] at d2
  split_ifs at d1 with hc1
  · exact absurd hc1 (not_le.mpr h1)
  split_ifs at d2 with hc2
  · exact absurd hc2 (not_le.mpr h2)
  have d3 : (n - n / 2 - n / 3) / q = 0 := Nat.div_eq_of_lt hr
  have d4 : n / 2 / q = n / q / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  have d5 : n / 3 / q = n / q / 3 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  have hu : 1 ≤ n / q := (Nat.one_le_div_iff hq).mpr hqn
  omega

theorem prime_pow_dvd_lcm_three {p e n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hpe : p ^ e ≤ n) :
    p ^ e ∣ lcmUpTo (n - n / 2 - n / 3) *
      (n.choose (n / 2) * (n - n / 2).choose (n / 3)) := by
  obtain ⟨r, hr⟩ : ∃ r, r = n - n / 2 - n / 3 := ⟨_, rfl⟩
  rw [← hr]
  have hr1 : 1 ≤ r := by omega
  have hpb : p ^ Nat.log p r ∣ lcmUpTo r :=
    dvd_lcmUpTo (Nat.pow_pos hp.pos) (Nat.pow_log_le_self p (by omega))
  rcases Nat.le_total e (Nat.log p r) with h | h
  · exact Dvd.dvd.mul_right (dvd_trans (pow_dvd_pow p h) hpb) _
  · have hk1 : n / 2 ≤ n := by omega
    have hk2 : n / 3 ≤ n - n / 2 := by omega
    have hc1 : n.choose (n / 2) ≠ 0 := (Nat.choose_pos hk1).ne'
    have hc2 : (n - n / 2).choose (n / 3) ≠ 0 := (Nat.choose_pos hk2).ne'
    have hlog : Nat.log p (n - n / 2) < Nat.log p n + 1 :=
      Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
    have hfac : e - Nat.log p r ≤
        (n.choose (n / 2) * (n - n / 2).choose (n / 3)).factorization p := by
      rw [Nat.factorization_mul hc1 hc2, Finsupp.add_apply,
        Nat.factorization_choose hp hk1 (Nat.lt_succ_self (Nat.log p n)),
        Nat.factorization_choose hp hk2 hlog]
      have hsub : Finset.Ioc (Nat.log p r) e ⊆
          {i ∈ Finset.Ico 1 (Nat.log p n + 1) | p ^ i ≤ (n / 2) % p ^ i + (n - n / 2) % p ^ i} ∪
          {i ∈ Finset.Ico 1 (Nat.log p n + 1) |
            p ^ i ≤ (n / 3) % p ^ i + (n - n / 2 - n / 3) % p ^ i} := by
        intro i hi
        rw [Finset.mem_Ioc] at hi
        have hpi : p ^ i ≤ n := le_trans (Nat.pow_le_pow_right hp.pos hi.2) hpe
        have hri : r < p ^ i := Nat.lt_pow_of_log_lt hp.one_lt hi.1
        have hmem : i ∈ Finset.Ico 1 (Nat.log p n + 1) :=
          Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hpi)⟩
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases carry_of_three_split (Nat.pow_pos hp.pos) hpi (by omega) with hc | hc
        · exact Or.inl ⟨hmem, hc⟩
        · exact Or.inr ⟨hmem, hc⟩
      calc e - Nat.log p r = (Finset.Ioc (Nat.log p r) e).card := by simp
        _ ≤ _ := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hdiv : p ^ (e - Nat.log p r) ∣ n.choose (n / 2) * (n - n / 2).choose (n / 3) :=
      (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hc1 hc2)).mpr hfac
    have e1 : p ^ e = p ^ Nat.log p r * p ^ (e - Nat.log p r) := by
      rw [← pow_add]; congr 1; omega
    rw [e1]
    exact mul_dvd_mul hpb hdiv

/-- **Three-part split.** -/
theorem lcmUpTo_dvd_three {n : ℕ} (hn : 1 ≤ n) :
    lcmUpTo n ∣ lcmUpTo (n - n / 2 - n / 3) *
      (n.choose (n / 2) * (n - n / 2).choose (n / 3)) := by
  show (Finset.Icc 1 n).lcm id ∣ _
  apply Finset.lcm_dvd
  intro j hj
  rw [Finset.mem_Icc] at hj
  simp only [id]
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  exact prime_pow_dvd_lcm_three hp hn (le_trans (Nat.le_of_dvd (by omega) hpe) hj.2)

theorem choose_mul_two_pow_le (m b : ℕ) (hb : b ≤ m) : m.choose b * 2 ^ b ≤ 3 ^ m := by
  have h := add_pow (2 : ℕ) 1 m
  rw [show (2 : ℕ) + 1 = 3 from rfl] at h
  rw [h]
  calc m.choose b * 2 ^ b = 2 ^ b * 1 ^ (m - b) * m.choose b := by rw [one_pow, mul_one, mul_comm]
    _ ≤ _ := Finset.single_le_sum (f := fun i => 2 ^ i * 1 ^ (m - i) * m.choose i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

/-- **`lcm(1..6T) ≤ lcm(1..T) * 432 ^ T`.** -/
theorem lcmUpTo_six_mul_le (T : ℕ) (hT : 1 ≤ T) : lcmUpTo (6 * T) ≤ lcmUpTo T * 432 ^ T := by
  have hd := lcmUpTo_dvd_three (n := 6 * T) (by omega)
  have e1 : 6 * T / 2 = 3 * T := by omega
  have e2 : 6 * T / 3 = 2 * T := by omega
  have e3 : 6 * T - 3 * T = 3 * T := by omega
  have e4 : 3 * T - 2 * T = T := by omega
  rw [e1, e2, e3, e4] at hd
  have hpos : 0 < lcmUpTo T * ((6 * T).choose (3 * T) * (3 * T).choose (2 * T)) :=
    Nat.mul_pos (lcmUpTo_pos T)
      (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
  have h1 := Nat.le_of_dvd hpos hd
  have h2 : (6 * T).choose (3 * T) ≤ 2 ^ (6 * T) := Nat.choose_le_two_pow _ _
  have h3 : (3 * T).choose (2 * T) * 2 ^ (2 * T) ≤ 3 ^ (3 * T) :=
    choose_mul_two_pow_le _ _ (by omega)
  have e5 : (4 : ℕ) ^ T = 2 ^ (2 * T) := by rw [pow_mul]; norm_num
  have e6 : (2 : ℕ) ^ (6 * T) * 3 ^ (3 * T) = 432 ^ T * 4 ^ T := by
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]; norm_num
  have h4 : lcmUpTo (6 * T) * 4 ^ T ≤ lcmUpTo T * 432 ^ T * 4 ^ T := by
    calc lcmUpTo (6 * T) * 4 ^ T
        ≤ lcmUpTo T * ((6 * T).choose (3 * T) * (3 * T).choose (2 * T)) * 2 ^ (2 * T) := by
          rw [e5]; exact Nat.mul_le_mul_right _ h1
      _ = lcmUpTo T * ((6 * T).choose (3 * T) * ((3 * T).choose (2 * T) * 2 ^ (2 * T))) := by
          ring
      _ ≤ lcmUpTo T * (2 ^ (6 * T) * 3 ^ (3 * T)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3)
      _ = lcmUpTo T * 432 ^ T * 4 ^ T := by rw [e6, mul_assoc]
  exact Nat.le_of_mul_le_mul_right h4 (by positivity)

theorem lcmUpTo_six : lcmUpTo 6 = 60 := by decide
theorem lcmUpTo_twelve : lcmUpTo 12 = 27720 := by decide
theorem lcmUpTo_eighteen : lcmUpTo 18 = 12252240 := by decide

theorem lcm_base_step (T U c : ℕ) (hT : 1 ≤ T) (hU : T ≤ 6 * U) (hc : lcmUpTo (6 * U) ≤ c)
    (hnum : c * 432 ^ T * 5 ^ (6 * T) ≤ 18 ^ (6 * T)) :
    lcmUpTo (6 * T) * 5 ^ (6 * T) ≤ 18 ^ (6 * T) :=
  le_trans (Nat.mul_le_mul_right _ (le_trans (lcmUpTo_six_mul_le T hT)
    (Nat.mul_le_mul_right _ (le_trans (lcmUpTo_mono hU) hc)))) hnum

theorem lcmUpTo_twentyfour_le : lcmUpTo (6 * 4) ≤ 60 * 432 ^ 4 := by
  have h := lcmUpTo_six_mul_le 4 (by norm_num)
  have h2 : lcmUpTo 4 ≤ 60 := by
    have := lcmUpTo_mono (a := 4) (b := 6) (by norm_num)
    rwa [lcmUpTo_six] at this
  exact le_trans h (Nat.mul_le_mul_right _ h2)

theorem lcm_base (T : ℕ) (h1 : 1 ≤ T) (h2 : T < 20) :
    lcmUpTo (6 * T) * 5 ^ (6 * T) ≤ 18 ^ (6 * T) := by
  have c1 : lcmUpTo (6 * 1) ≤ 60 := le_of_eq lcmUpTo_six
  have c2 : lcmUpTo (6 * 2) ≤ 27720 := le_of_eq lcmUpTo_twelve
  have c3 : lcmUpTo (6 * 3) ≤ 12252240 := le_of_eq lcmUpTo_eighteen
  have c4 := lcmUpTo_twentyfour_le
  interval_cases T
  · exact le_trans (Nat.mul_le_mul_right _ c1) (by norm_num)
  · exact le_trans (Nat.mul_le_mul_right _ c2) (by norm_num)
  · exact le_trans (Nat.mul_le_mul_right _ c3) (by norm_num)
  · exact lcm_base_step 4 1 60 (by norm_num) (by norm_num) c1 (by norm_num)
  · exact lcm_base_step 5 1 60 (by norm_num) (by norm_num) c1 (by norm_num)
  · exact lcm_base_step 6 1 60 (by norm_num) (by norm_num) c1 (by norm_num)
  · exact lcm_base_step 7 2 27720 (by norm_num) (by norm_num) c2 (by norm_num)
  · exact lcm_base_step 8 2 27720 (by norm_num) (by norm_num) c2 (by norm_num)
  · exact lcm_base_step 9 2 27720 (by norm_num) (by norm_num) c2 (by norm_num)
  · exact lcm_base_step 10 2 27720 (by norm_num) (by norm_num) c2 (by norm_num)
  · exact lcm_base_step 11 2 27720 (by norm_num) (by norm_num) c2 (by norm_num)
  · exact lcm_base_step 12 2 27720 (by norm_num) (by norm_num) c2 (by norm_num)
  · exact lcm_base_step 13 3 12252240 (by norm_num) (by norm_num) c3 (by norm_num)
  · exact lcm_base_step 14 3 12252240 (by norm_num) (by norm_num) c3 (by norm_num)
  · exact lcm_base_step 15 3 12252240 (by norm_num) (by norm_num) c3 (by norm_num)
  · exact lcm_base_step 16 3 12252240 (by norm_num) (by norm_num) c3 (by norm_num)
  · exact lcm_base_step 17 3 12252240 (by norm_num) (by norm_num) c3 (by norm_num)
  · exact lcm_base_step 18 3 12252240 (by norm_num) (by norm_num) c3 (by norm_num)
  · exact lcm_base_step 19 4 (60 * 432 ^ 4) (by norm_num) (by norm_num) c4 (by norm_num)

/-- **`lcm(1, …, 6T) ≤ (18/5) ^ (6T)`.** -/
theorem lcmUpTo_six_mul_le_pow (T : ℕ) : (lcmUpTo (6 * T) : ℝ) ≤ (18 / 5 : ℝ) ^ (6 * T) := by
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp [lcmUpTo]
    rcases Nat.lt_or_ge T 20 with hlt | hge
    · have h := lcm_base T hT hlt
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact_mod_cast h
    · obtain ⟨k, rfl⟩ : ∃ k, T = 20 + k := ⟨T - 20, by omega⟩
      obtain ⟨U, hU⟩ : ∃ U, U = (20 + k + 5) / 6 := ⟨_, rfl⟩
      have hU1 : 20 + k ≤ 6 * U := by omega
      have hU2 : 6 * U ≤ 20 + k + 5 := by omega
      have hU3 : U < 20 + k := by omega
      have h1 : (lcmUpTo (6 * (20 + k)) : ℝ) ≤ (lcmUpTo (6 * U) : ℝ) * (432 : ℝ) ^ (20 + k) := by
        have hn := le_trans (lcmUpTo_six_mul_le (20 + k) (by omega))
          (Nat.mul_le_mul_right _ (lcmUpTo_mono hU1))
        exact_mod_cast hn
      have h2 : (lcmUpTo (6 * U) : ℝ) ≤ (18 / 5 : ℝ) ^ (20 + k + 5) :=
        le_trans (ih U hU3) (pow_le_pow_right₀ (by norm_num) hU2)
      have hb1 : (432 : ℝ) ^ 20 ≤ (18 / 5) ^ 95 := by norm_num
      have hb2 : (432 : ℝ) ≤ (18 / 5) ^ 5 := by norm_num
      have hk : (432 : ℝ) ^ (20 + k) ≤ (18 / 5) ^ (95 + 5 * k) := by
        rw [pow_add, pow_add, pow_mul]
        exact mul_le_mul hb1 (pow_le_pow_left₀ (by norm_num) hb2 k) (by positivity)
          (by positivity)
      calc (lcmUpTo (6 * (20 + k)) : ℝ)
          ≤ (lcmUpTo (6 * U) : ℝ) * (432 : ℝ) ^ (20 + k) := h1
        _ ≤ (18 / 5 : ℝ) ^ (20 + k + 5) * (18 / 5) ^ (95 + 5 * k) :=
            mul_le_mul h2 hk (by positivity) (by positivity)
        _ = (18 / 5 : ℝ) ^ (6 * (20 + k)) := by rw [← pow_add]; congr 1; ring

end CollatzAnalytic
