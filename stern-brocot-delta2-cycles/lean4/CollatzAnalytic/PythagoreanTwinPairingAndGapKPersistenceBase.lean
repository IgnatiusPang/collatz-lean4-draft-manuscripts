/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SmallGammaKInvariantAndLatticeCollinearityBase

/-!
# Pythagorean Twin Pairing, Cross-Regime Odd Collinearity, & Gap-G K-Persistence (`#590` Base 2)

Submodule 2 for `#590` (`TwinGeometricMeanAndJensenDiagonalBarrierCore`):
1. **Pythagorean Twin Pairing (`r ↔ r + 2^(k - 1)`):** Proves `|c_r| = |c_{r'}|` (and twin `tildeK`
   equality) when `2 ∣ a`, and `cos^2 θ_r + cos^2 θ_{r'} = 1` (`|c_r * c_{r'}| ≤ 1/2`,
   `sqrt (|c_r| * |c_{r'}|) ≤ 1 / sqrt 2`) when `2 ∤ a`.
2. **Unified Cross-Regime (II + III) Collinearity & Odd-Frequency Halving:** Lifts `#589`'s
   `2 x 2` lattice collinearity and primitive-line collapse across mixed Regime II + Regime III
   pairs and sharpens odd-frequency box cardinality from `2 * M` to `2 * ((M + 1) / 2)`.
3. **Universal Gap-`G` `K`-Persistence & Loud-Cluster Forcing:** Proves `K(s + G, j + d) = 4^G * K(s, j)`
   across loud intermediates whenever `C ≥ 2 * (4^G + 3^(2 * G))`, small-`j` `K = 0` and
   `3^(j + 1) ∣ xi` divisibility, and impossibility of connecting `2 * 3^(j_a + 1) ≤ C` to
   `|xi| < 3^(j_b + 1)` without a loud gap `> G`.
-/

namespace CollatzAnalytic.PythagoreanTwinPairingAndGapKPersistenceBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.SmallGammaKInvariantAndLatticeCollinearityBase

/-! ## 1. Exact Pythagorean Twin Pairing (r ↔ r + 2^(k - 1)) -/

/-- **Twin Angle Decomposition (Even vs. Odd `a`):**
Relates `π * ((r + 2^(k - 1)) * (3^e * a)) / 2^k` to `π * (r * (3^e * a)) / 2^k` plus integer
multiples of `π` (when `a % 2 = 0`) or a half-turn `π / 2` plus integer multiples of `π` (when `a % 2 = 1`). -/
private lemma twin_angle_shift {r k e a : ℕ} (hk : 1 ≤ k) :
    (a % 2 = 0 →
      ∃ n : ℕ, Real.pi * (((r + 2 ^ (k - 1)) * (3 ^ e * a) : ℕ) : ℝ) / (2 ^ k : ℝ) =
        Real.pi * ((r * (3 ^ e * a) : ℕ) : ℝ) / (2 ^ k : ℝ) + (n : ℝ) * Real.pi) ∧
    (a % 2 = 1 →
      ∃ n : ℕ, Real.pi * (((r + 2 ^ (k - 1)) * (3 ^ e * a) : ℕ) : ℝ) / (2 ^ k : ℝ) =
        (Real.pi * ((r * (3 ^ e * a) : ℕ) : ℝ) / (2 ^ k : ℝ) + Real.pi / 2) + (n : ℝ) * Real.pi) := by
  have h2k_ne : (2 ^ k : ℝ) ≠ 0 := by positivity
  have hpow2 : 2 ^ (k - 1) * 2 = 2 ^ k := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  have h3e_odd : (3 ^ e) % 2 = 1 := by
    induction e with
    | zero => simp
    | succ e' ih => rw [pow_succ, Nat.mul_mod, ih]
  constructor
  · intro ha
    obtain ⟨a', ha'⟩ := Nat.dvd_of_mod_eq_zero ha
    refine ⟨3 ^ e * a', ?_⟩
    have hmul : (r + 2 ^ (k - 1)) * (3 ^ e * a) =
        r * (3 ^ e * a) + 2 ^ k * (3 ^ e * a') := by
      calc (r + 2 ^ (k - 1)) * (3 ^ e * a)
          = r * (3 ^ e * a) + (2 ^ (k - 1) * 2) * (3 ^ e * a') := by rw [ha']; ring
        _ = r * (3 ^ e * a) + 2 ^ k * (3 ^ e * a') := by rw [hpow2]
    rw [hmul]
    push_cast
    field_simp [h2k_ne]
  · intro ha
    have hprod_odd : (3 ^ e * a) % 2 = 1 := by rw [Nat.mul_mod, h3e_odd, ha]
    set m : ℕ := (3 ^ e * a) / 2
    have hdecomp : 3 ^ e * a = 2 * m + 1 := by
      have h : 2 * m + (3 ^ e * a) % 2 = 3 ^ e * a := Nat.div_add_mod (3 ^ e * a) 2
      rw [hprod_odd] at h
      exact h.symm
    refine ⟨m, ?_⟩
    have hmul : (r + 2 ^ (k - 1)) * (3 ^ e * a) =
        r * (3 ^ e * a) + 2 ^ k * m + 2 ^ (k - 1) := by
      calc (r + 2 ^ (k - 1)) * (3 ^ e * a)
          = r * (3 ^ e * a) + 2 ^ (k - 1) * (2 * m + 1) := by rw [hdecomp]; ring
        _ = r * (3 ^ e * a) + (2 ^ (k - 1) * 2) * m + 2 ^ (k - 1) := by ring
        _ = r * (3 ^ e * a) + 2 ^ k * m + 2 ^ (k - 1) := by rw [hpow2]
    rw [hmul]
    have h2k_split : (2 ^ k : ℝ) = 2 * (2 ^ (k - 1) : ℝ) := by
      exact_mod_cast hpow2.symm.trans (mul_comm _ 2)
    have h2km_ne : (2 ^ (k - 1) : ℝ) ≠ 0 := by positivity
    push_cast
    rw [h2k_split]
    field_simp [h2km_ne]
    ring

private lemma abs_cos_add_nat_mul_pi (θ : ℝ) (n : ℕ) :
    |Real.cos (θ + (n : ℝ) * Real.pi)| = |Real.cos θ| := by
  induction n with
  | zero => simp
  | succ n' ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.cos_add_pi, abs_neg, ih]

/-- **Pythagorean Twin Even-`a` Amplitude Equality:**
When `2 ∣ a` and `1 ≤ k`, twin frequencies `r` and `r + 2^(k - 1)` have identical cosine magnitudes
`|cos (π * ((r + 2^(k - 1)) * (3^e * a)) / 2^k)| = |cos (π * (r * (3^e * a)) / 2^k)|`. -/
theorem pythagorean_twin_even_cos_eq {r k e a : ℕ} (hk : 1 ≤ k) (ha : a % 2 = 0) :
    |Real.cos (Real.pi * (((r + 2 ^ (k - 1)) * (3 ^ e * a) : ℕ) : ℝ) / (2 ^ k : ℝ))| =
      |Real.cos (Real.pi * ((r * (3 ^ e * a) : ℕ) : ℝ) / (2 ^ k : ℝ))| := by
  obtain ⟨n, hn⟩ := (twin_angle_shift (r := r) (k := k) (e := e) (a := a) hk).1 ha
  rw [hn, abs_cos_add_nat_mul_pi]

/-- **Pythagorean Twin Odd-`a` Pythagorean Sum & Contraction Law:**
When `2 ∤ a` and `1 ≤ k`, `(cos θ_r)^2 + (cos θ_{r'})^2 = 1`, forcing
`|cos θ_r| * |cos θ_{r'}| ≤ 1 / 2` and `Real.sqrt (|cos θ_r| * |cos θ_{r'}|) ≤ 1 / Real.sqrt 2`. -/
theorem pythagorean_twin_odd_sum_sq_eq_one {r k e a : ℕ} (hk : 1 ≤ k) (ha : a % 2 = 1) :
    let θ1 : ℝ := Real.pi * ((r * (3 ^ e * a) : ℕ) : ℝ) / (2 ^ k : ℝ)
    let θ2 : ℝ := Real.pi * (((r + 2 ^ (k - 1)) * (3 ^ e * a) : ℕ) : ℝ) / (2 ^ k : ℝ)
    Real.cos θ1 ^ 2 + Real.cos θ2 ^ 2 = 1 ∧
      |Real.cos θ1| * |Real.cos θ2| ≤ 1 / 2 ∧
      Real.sqrt (|Real.cos θ1| * |Real.cos θ2|) ≤ 1 / Real.sqrt 2 := by
  dsimp only
  set θ1 : ℝ := Real.pi * ((r * (3 ^ e * a) : ℕ) : ℝ) / (2 ^ k : ℝ)
  set θ2 : ℝ := Real.pi * (((r + 2 ^ (k - 1)) * (3 ^ e * a) : ℕ) : ℝ) / (2 ^ k : ℝ)
  obtain ⟨n, hn⟩ := (twin_angle_shift (r := r) (k := k) (e := e) (a := a) hk).2 ha
  have hcos2 : |Real.cos θ2| = |Real.sin θ1| := by
    dsimp [θ2, θ1]
    rw [hn, abs_cos_add_nat_mul_pi, Real.cos_add_pi_div_two, abs_neg]
  have hsq2 : Real.cos θ2 ^ 2 = Real.sin θ1 ^ 2 := by
    have h1 := congrArg (fun x : ℝ => x ^ 2) hcos2
    simpa [sq_abs] using h1
  have hsum : Real.cos θ1 ^ 2 + Real.cos θ2 ^ 2 = 1 := by
    rw [hsq2, Real.cos_sq_add_sin_sq]
  have hprod : |Real.cos θ1| * |Real.cos θ2| ≤ 1 / 2 := by
    have hsq : 0 ≤ (|Real.cos θ1| - |Real.cos θ2|) ^ 2 := sq_nonneg _
    have h1 : Real.cos θ1 ^ 2 = |Real.cos θ1| ^ 2 := (sq_abs _).symm
    have h2 : Real.cos θ2 ^ 2 = |Real.cos θ2| ^ 2 := (sq_abs _).symm
    nlinarith
  have hsqrt : Real.sqrt (|Real.cos θ1| * |Real.cos θ2|) ≤ 1 / Real.sqrt 2 := by
    have hle : |Real.cos θ1| * |Real.cos θ2| ≤ 1 / 2 := hprod
    have hs := Real.sqrt_le_sqrt hle
    have hhalf : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    exact hs.trans_eq hhalf
  exact ⟨hsum, hprod, hsqrt⟩

/-- **Twin Shift Congruence Parity (`r' = r + 2^(k - 1)`):**
Whenever `2 ∣ a`, `2^(k - 1)` vanishes modulo `2^k` against both `3^e * a` and `3^M - 1`,
preserving the Regime III / near-`1/2` residual congruences across the twin shift. -/
theorem pythagorean_twin_even_residue_and_tilde_xi {r k e M a : ℕ} (hk : 1 ≤ k) (ha : a % 2 = 0) :
    (r + 2 ^ (k - 1)) * (3 ^ e * a) ≡ r * (3 ^ e * a) [MOD 2 ^ k] ∧
      ((r + 2 ^ (k - 1)) * 3 ^ M + 2 ^ (k - 1)) ≡ r * 3 ^ M [MOD 2 ^ k] := by
  have hpow2 : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← pow_succ, show k - 1 + 1 = k by omega]
  have h3M_odd : (3 ^ M) % 2 = 1 := by
    induction M with
    | zero => simp
    | succ M' ih => rw [pow_succ, Nat.mul_mod, ih]
  constructor
  · obtain ⟨a', ha'⟩ := Nat.dvd_of_mod_eq_zero ha
    have heq : (r + 2 ^ (k - 1)) * (3 ^ e * a) = r * (3 ^ e * a) + 2 ^ k * (3 ^ e * a') := by
      calc (r + 2 ^ (k - 1)) * (3 ^ e * a)
          = r * (3 ^ e * a) + (2 ^ (k - 1) * 2) * (3 ^ e * a') := by rw [ha']; ring
        _ = r * (3 ^ e * a) + 2 ^ k * (3 ^ e * a') := by rw [hpow2]
    rw [Nat.ModEq, heq, Nat.add_mul_mod_self_left]
  · set q : ℕ := (3 ^ M + 1) / 2
    have hq : 3 ^ M + 1 = 2 * q := by
      have hdm : 2 * q + (3 ^ M + 1) % 2 = 3 ^ M + 1 := Nat.div_add_mod (3 ^ M + 1) 2
      have hmod : (3 ^ M + 1) % 2 = 0 := by omega
      rw [hmod, add_zero] at hdm
      exact hdm.symm
    have heq : (r + 2 ^ (k - 1)) * 3 ^ M + 2 ^ (k - 1) = r * 3 ^ M + 2 ^ k * q := by
      calc (r + 2 ^ (k - 1)) * 3 ^ M + 2 ^ (k - 1)
          = r * 3 ^ M + 2 ^ (k - 1) * (3 ^ M + 1) := by ring
        _ = r * 3 ^ M + (2 ^ (k - 1) * 2) * q := by rw [hq]; ring
        _ = r * 3 ^ M + 2 ^ k * q := by rw [hpow2]
    rw [Nat.ModEq, heq, Nat.add_mul_mod_self_left]

/-! ## 2. Unified Cross-Regime (II + III) Collinearity & Odd-Frequency Halving -/

private lemma card_filter_odd_Icc (n : ℕ) :
    ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z : ℤ => z % 2 ≠ 0)).card = 2 * ((n + 1) / 2) := by
  induction n with
  | zero => simp
  | succ n' ih =>
      have hIcc : Finset.Icc (-((n' + 1 : ℕ) : ℤ)) ((n' + 1 : ℕ) : ℤ) =
          insert (-((n' + 1 : ℕ) : ℤ)) (insert ((n' + 1 : ℕ) : ℤ) (Finset.Icc (-(n' : ℤ)) (n' : ℤ))) := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hmem1 : ((n' + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n' : ℤ)) (n' : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      have hmem2 : (-((n' + 1 : ℕ) : ℤ)) ∉ insert ((n' + 1 : ℕ) : ℤ) (Finset.Icc (-(n' : ℤ)) (n' : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.filter_insert, Finset.filter_insert]
      by_cases hodd : ((n' + 1 : ℕ) : ℤ) % 2 ≠ 0
      · have hodd_neg : (-((n' + 1 : ℕ) : ℤ)) % 2 ≠ 0 := by omega
        split_ifs
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, ih]
          · omega
          · intro hm; exact hmem1 (Finset.mem_filter.mp hm).1
          · intro hm
            rcases Finset.mem_insert.mp hm with h | h
            · simp only [Finset.mem_insert, Finset.mem_Icc] at hmem2
              omega
            · exact hmem2 (Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1)
        all_goals contradiction
      · have heven_neg : ¬ ((-((n' + 1 : ℕ) : ℤ)) % 2 ≠ 0) := by omega
        split_ifs
        all_goals first | contradiction | (rw [ih]; omega)

private lemma int_mul_odd_iff {a b : ℤ} (h : (a * b) % 2 ≠ 0) : a % 2 ≠ 0 ∧ b % 2 ≠ 0 := by
  rw [Int.mul_emod] at h
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb <;> simp_all

/-- **Unified Cross-Regime (II + III) Collinearity & Odd-Frequency Halving:**
Every finite set `S : Finset (ℤ × ℤ)` of nonzero `(K, eff_xi)` pairs (spanning both Regime II
`tildeXi ≠ 0` and Regime III `xi`) solving `3^(j_b + 1) ∣ 2^U * K - eff_xi` inside `|K| ≤ B_K`,
`|eff_xi| ≤ B_xi` with `2 * B_K * B_xi < 3^(j_b + 1)` and distinct `eff_xi` coordinates collapses
onto a single primitive lattice line `ℤ * (K₀, xi₀)`. If every `eff_xi` in `S` is odd, `xi₀` is
odd and the box count halves to `S.card ≤ 2 * ((min (B_K / |K₀|).toNat (B_xi / xi₀).toNat + 1) / 2)`. -/
theorem cross_regime_r2_r3_odd_primitive_line_card_le
    (S : Finset (ℤ × ℤ)) (hS : S.Nonempty)
    {U j_b : ℕ} {B_K B_xi : ℤ}
    (hK_ne : ∀ p ∈ S, p.1 ≠ 0) (hxi_ne : ∀ p ∈ S, p.2 ≠ 0)
    (hBK : ∀ p ∈ S, |p.1| ≤ B_K) (hBxi : ∀ p ∈ S, |p.2| ≤ B_xi)
    (hcong : ∀ p ∈ S, (3 : ℤ) ^ (j_b + 1) ∣ (2 : ℤ) ^ U * p.1 - p.2)
    (hdet_lt : 2 * B_K * B_xi < (3 : ℤ) ^ (j_b + 1))
    (hinj : ∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p = q) :
    ∃ K0 xi0 : ℤ, K0 ≠ 0 ∧ 0 < xi0 ∧ Int.gcd K0 xi0 = 1 ∧
      (∀ p ∈ S, ∃ m : ℤ, m ≠ 0 ∧ p.1 = m * K0 ∧ p.2 = m * xi0 ∧
        |m| * |K0| ≤ B_K ∧ |m| * xi0 ≤ B_xi) ∧
      S.card ≤ 2 * min (B_K / |K0|).toNat (B_xi / xi0).toNat ∧
      ((∀ p ∈ S, p.2 % 2 ≠ 0) →
        xi0 % 2 ≠ 0 ∧
        S.card ≤ 2 * ((min (B_K / |K0|).toNat (B_xi / xi0).toNat + 1) / 2)) := by
  have hcol : ∀ p ∈ S, ∀ q ∈ S, p.1 * q.2 = q.1 * p.2 := by
    intro p hp q hq
    have hsm : |p.1 * q.2 - q.1 * p.2| < (3 : ℤ) ^ (j_b + 1) := by
      have hp1 := hBK p hp
      have hq1 := hBK q hq
      have hp2 := hBxi p hp
      have hq2 := hBxi q hq
      have hp_nn : 0 ≤ B_K := le_trans (abs_nonneg _) hp1
      have hq_nn : 0 ≤ B_xi := le_trans (abs_nonneg _) hp2
      have h1 : |p.1 * q.2| ≤ B_K * B_xi := by
        rw [abs_mul]; exact mul_le_mul hp1 hq2 (abs_nonneg _) hp_nn
      have h2 : |q.1 * p.2| ≤ B_K * B_xi := by
        rw [abs_mul]; exact mul_le_mul hq1 hp2 (abs_nonneg _) hp_nn
      have htri := abs_sub (p.1 * q.2) (q.1 * p.2)
      linarith
    exact two_by_two_three_adic_lattice_collinearity (hcong p hp) (hcong q hq) hsm
  obtain ⟨K0, xi0, hK0_ne, hxi0_pos, hgcd0, hmult, hcard⟩ :=
    collinear_box_primitive_line_card_le S hS hK_ne hxi_ne hBK hBxi hcol hinj
  refine ⟨K0, xi0, hK0_ne, hxi0_pos, hgcd0, hmult, hcard, fun hodd => ?_⟩
  obtain ⟨ps, hps⟩ := hS
  obtain ⟨ms, _, _, hps2, hbdKs, hbdXis⟩ := hmult ps hps
  have hodd_ps := hodd ps hps
  have hxi0_odd : xi0 % 2 ≠ 0 := by
    rw [hps2] at hodd_ps
    exact (int_mul_odd_iff hodd_ps).2
  set M_bd : ℤ := min (B_K / |K0|) (B_xi / xi0)
  have hM_nn : 0 ≤ M_bd := by
    have hBK0 : 0 ≤ B_K := le_trans (by positivity) hbdKs
    have hBXi0 : 0 ≤ B_xi := le_trans (by positivity) hbdXis
    exact le_min (Int.ediv_nonneg hBK0 (abs_nonneg _)) (Int.ediv_nonneg hBXi0 hxi0_pos.le)
  set boxOdd : Finset ℤ := (Finset.Icc (-M_bd) M_bd).filter (fun z : ℤ => z % 2 ≠ 0)
  have hM_cast : M_bd = (M_bd.toNat : ℤ) := (Int.toNat_of_nonneg hM_nn).symm
  have hbox_card : boxOdd.card = 2 * ((M_bd.toNat + 1) / 2) := by
    dsimp [boxOdd]
    rw [hM_cast]
    exact card_filter_odd_Icc M_bd.toNat
  set hm_fun : ℤ × ℤ → ℤ := fun p => p.2 / xi0
  have hmaps : Set.MapsTo hm_fun S boxOdd := by
    intro p hp
    obtain ⟨m, _, _, hp2_eq, hbdK, hbdXi⟩ := hmult p hp
    have hdiv_eq : hm_fun p = m := by
      dsimp [hm_fun]; rw [hp2_eq]; exact Int.mul_ediv_cancel m hxi0_pos.ne'
    rw [hdiv_eq]
    have hodd_p := hodd p hp
    have hm_odd : m % 2 ≠ 0 := by
      rw [hp2_eq] at hodd_p
      exact (int_mul_odd_iff hodd_p).1
    have hK0_pos : 0 < |K0| := abs_pos.mpr hK0_ne
    have hm_le_M : |m| ≤ M_bd := le_min
      ((Int.le_ediv_iff_mul_le hK0_pos).mpr hbdK)
      ((Int.le_ediv_iff_mul_le hxi0_pos).mpr hbdXi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hm_le_M), hm_odd⟩
  have hinj_on : Set.InjOn hm_fun S := by
    intro p hp q hq heq
    obtain ⟨mp, _, _, hp2, _, _⟩ := hmult p hp
    obtain ⟨mq, _, _, hq2, _, _⟩ := hmult q hq
    have hmp : hm_fun p = mp := by dsimp [hm_fun]; rw [hp2]; exact Int.mul_ediv_cancel mp hxi0_pos.ne'
    have hmq : hm_fun q = mq := by dsimp [hm_fun]; rw [hq2]; exact Int.mul_ediv_cancel mq hxi0_pos.ne'
    exact hinj p hp q hq (by rw [hp2, hq2, ← hmp, ← hmq, heq])
  have hcard_le : S.card ≤ boxOdd.card := Finset.card_le_card_of_injOn hm_fun hmaps hinj_on
  have hM_eq : M_bd.toNat = min (B_K / |K0|).toNat (B_xi / xi0).toNat := by
    dsimp [M_bd]; omega
  refine ⟨hxi0_odd, ?_⟩
  rw [← hM_eq]
  exact hcard_le.trans_eq hbox_card

/-! ## 3. Universal Gap-G K-Persistence & Small-j Loud-Cluster Forcing -/

/-- **Universal Gap-`G` `K`-Persistence Across Loud Intermediates:**
For any `G : ℕ`, `d ≤ 2 * G`, and `C ≥ 2 * (4^G + 3^(2 * G))`, whenever `(s, j0)` and
`(s + G, j0 + d)` both obey `3^(j + 1) ∣ 2^U * K - xi` and `|K| * C < 2 * 3^(j + 1)`
with `U_a = u + 2 * G + k` and `U_b = u + k`, exact `K1 = 4^G * K0` holds regardless of
whether any intermediate vertices are loud. -/
theorem smallGammaK_gap_G_persistence {G j0 d u k : ℕ} {K0 K1 xi C : ℤ}
    (hd : d ≤ 2 * G)
    (hC : 2 * ((4 : ℤ) ^ G + (3 : ℤ) ^ (2 * G)) ≤ C)
    (hcong0 : (3 : ℤ) ^ (j0 + 1) ∣ (2 : ℤ) ^ (u + 2 * G + k) * K0 - xi)
    (hcong1 : (3 : ℤ) ^ (j0 + d + 1) ∣ (2 : ℤ) ^ (u + k) * K1 - xi)
    (hb0 : |K0| * C < 2 * (3 : ℤ) ^ (j0 + 1))
    (hb1 : |K1| * C < 2 * (3 : ℤ) ^ (j0 + d + 1)) :
    K1 = (4 : ℤ) ^ G * K0 := by
  have hdvd_d : (3 : ℤ) ^ (j0 + 1) ∣ (3 : ℤ) ^ (j0 + d + 1) :=
    pow_dvd_pow (3 : ℤ) (by omega)
  have hcong1' : (3 : ℤ) ^ (j0 + 1) ∣ (2 : ℤ) ^ (u + k) * K1 - xi :=
    hdvd_d.trans hcong1
  have h4pow : (2 : ℤ) ^ (u + 2 * G + k) * K0 = (2 : ℤ) ^ (u + k) * ((4 : ℤ) ^ G * K0) := by
    have h4 : (4 : ℤ) ^ G = (2 : ℤ) ^ (2 * G) := by
      rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul, mul_comm]
    rw [h4, show u + 2 * G + k = (u + k) + 2 * G by omega, pow_add]
    ring
  rw [h4pow] at hcong0
  have hdvd_mul : (3 : ℤ) ^ (j0 + 1) ∣ (2 : ℤ) ^ (u + k) * (K1 - (4 : ℤ) ^ G * K0) := by
    have heq : (2 : ℤ) ^ (u + k) * (K1 - (4 : ℤ) ^ G * K0) =
        ((2 : ℤ) ^ (u + k) * K1 - xi) - ((2 : ℤ) ^ (u + k) * ((4 : ℤ) ^ G * K0) - xi) := by ring
    rw [heq]
    exact dvd_sub hcong1' hcong0
  have hcop : IsCoprime ((2 : ℤ) ^ (u + k)) ((3 : ℤ) ^ (j0 + 1)) := by
    have h23 : Nat.Coprime (2 ^ (u + k)) (3 ^ (j0 + 1)) := ((by decide : Nat.Coprime 2 3)).pow _ _
    exact_mod_cast h23.isCoprime
  have hdvd_diff : (3 : ℤ) ^ (j0 + 1) ∣ K1 - (4 : ℤ) ^ G * K0 :=
    hcop.symm.dvd_of_dvd_mul_left hdvd_mul
  have hC_pos : 0 < C := by
    have h4p : (1 : ℤ) ≤ (4 : ℤ) ^ G := one_le_pow₀ (by norm_num)
    have h3p : (1 : ℤ) ≤ (3 : ℤ) ^ (2 * G) := one_le_pow₀ (by norm_num)
    linarith
  have h3_pos : (0 : ℤ) < (3 : ℤ) ^ (j0 + 1) := by positivity
  have h3d_le : (3 : ℤ) ^ (j0 + d + 1) ≤ (3 : ℤ) ^ (2 * G) * (3 : ℤ) ^ (j0 + 1) := by
    have h1 : (3 : ℤ) ^ (j0 + d + 1) ≤ (3 : ℤ) ^ (j0 + 2 * G + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (3 : ℤ) ^ (j0 + 2 * G + 1) = (3 : ℤ) ^ (2 * G) * (3 : ℤ) ^ (j0 + 1) := by
      rw [← pow_add]; congr 1; omega
    exact h1.trans_eq h2
  have hb1' : |K1| * C < 2 * (3 : ℤ) ^ (2 * G) * (3 : ℤ) ^ (j0 + 1) := by
    have h1 : 2 * (3 : ℤ) ^ (j0 + d + 1) ≤ 2 * (3 : ℤ) ^ (2 * G) * (3 : ℤ) ^ (j0 + 1) := by
      linarith
    exact hb1.trans_le h1
  have h4nn : (0 : ℤ) ≤ (4 : ℤ) ^ G := by positivity
  have htri : |K1 - (4 : ℤ) ^ G * K0| ≤ |K1| + (4 : ℤ) ^ G * |K0| := by
    have h1 := abs_sub K1 ((4 : ℤ) ^ G * K0)
    rw [abs_mul, abs_of_nonneg h4nn] at h1
    exact h1
  have hmul_C : |K1 - (4 : ℤ) ^ G * K0| * C < C * (3 : ℤ) ^ (j0 + 1) := by
    have h1 := mul_le_mul_of_nonneg_right htri hC_pos.le
    have h2 : (4 : ℤ) ^ G * (|K0| * C) ≤ 2 * (4 : ℤ) ^ G * (3 : ℤ) ^ (j0 + 1) := by
      have := mul_le_mul_of_nonneg_left hb0.le h4nn
      linarith
    have h3 : 2 * ((4 : ℤ) ^ G + (3 : ℤ) ^ (2 * G)) * (3 : ℤ) ^ (j0 + 1) ≤ C * (3 : ℤ) ^ (j0 + 1) :=
      mul_le_mul_of_nonneg_right hC h3_pos.le
    nlinarith
  have hdiff_lt : |K1 - (4 : ℤ) ^ G * K0| < (3 : ℤ) ^ (j0 + 1) := by nlinarith
  by_contra hne
  have hpos : 0 < |K1 - (4 : ℤ) ^ G * K0| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hdvd_abs : (3 : ℤ) ^ (j0 + 1) ∣ |K1 - (4 : ℤ) ^ G * K0| := by
    rcases abs_choice (K1 - (4 : ℤ) ^ G * K0) with h | h <;> rw [h]
    · exact hdvd_diff
    · exact dvd_neg.mpr hdvd_diff
  have hle : (3 : ℤ) ^ (j0 + 1) ≤ |K1 - (4 : ℤ) ^ G * K0| := Int.le_of_dvd hpos hdvd_abs
  omega

/-- **Small-`j` Zero-Invariant & `3`-Adic Divisibility Law:**
Whenever `2 * 3^(j + 1) ≤ C` and `|K| * C < 2 * 3^(j + 1)`, `K = 0` is forced, so
`3^(j + 1) ∣ 2^U * K - xi` immediately yields `(3 : ℤ)^(j + 1) ∣ xi`. -/
theorem smallGammaK_small_j_zero_and_three_pow_dvd_xi {U j : ℕ} {K xi C : ℤ}
    (hsmall : 2 * (3 : ℤ) ^ (j + 1) ≤ C)
    (hbound : |K| * C < 2 * (3 : ℤ) ^ (j + 1))
    (hcong : (3 : ℤ) ^ (j + 1) ∣ (2 : ℤ) ^ U * K - xi) :
    K = 0 ∧ (3 : ℤ) ^ (j + 1) ∣ xi := by
  have h3_pos : (0 : ℤ) < (3 : ℤ) ^ (j + 1) := by positivity
  have hC_pos : 0 < C := by linarith
  have hK0 : K = 0 := by
    by_contra hne
    have h1 : (1 : ℤ) ≤ |K| := Int.one_le_abs hne
    have h2 : C ≤ |K| * C := le_mul_of_one_le_left hC_pos.le h1
    linarith
  rw [hK0, mul_zero, zero_sub, dvd_neg] at hcong
  exact ⟨hK0, hcong⟩

/-- **Loud-Cluster Forcing Across Gap-`G` Quiet Chains:**
Any monotonic sequence of quiet stops `t ∈ [0, T]` with gaps `g_t = s(t + 1) - s(t) ≤ G` and
`0 ≤ j(t + 1) - j(t) ≤ 2 * g_t` satisfying `C ≥ 2 * (4^G + 3^(2 * G))` propagates `K(t) = 0`
from `2 * 3^(j 0 + 1) ≤ C` all the way to `K(T) = 0`, contradicting `0 < |xi| < 3^(j T + 1)`.
Thus every quiet Regime III chain reaching `3^(j_b + 1) > |xi|` from small `j_a` must jump
across a loud cluster of length `> G`. -/
theorem regime3_gap_G_loud_cluster_forced_from_small_j
    {T G P2 k : ℕ} {xi C : ℤ}
    (s j : ℕ → ℕ) (K : ℕ → ℤ)
    (hC : 2 * ((4 : ℤ) ^ G + (3 : ℤ) ^ (2 * G)) ≤ C)
    (hsmall0 : 2 * (3 : ℤ) ^ (j 0 + 1) ≤ C)
    (hxi_pos : 0 < |xi|) (hxi_lt : |xi| < (3 : ℤ) ^ (j T + 1))
    (hs_end : 2 * s T ≤ P2)
    (hstep : ∀ t < T, s t ≤ s (t + 1) ∧ s (t + 1) - s t ≤ G ∧
      j t ≤ j (t + 1) ∧ j (t + 1) - j t ≤ 2 * (s (t + 1) - s t))
    (hcong : ∀ t ≤ T, (3 : ℤ) ^ (j t + 1) ∣ (2 : ℤ) ^ (P2 - 2 * s t + k) * K t - xi)
    (hbound : ∀ t ≤ T, |K t| * C < 2 * (3 : ℤ) ^ (j t + 1)) :
    False := by
  have hs_mono : ∀ t1 t2 : ℕ, t1 ≤ t2 → t2 ≤ T → s t1 ≤ s t2 := by
    intro t1 t2 h12 h2T
    have hd : ∀ d : ℕ, t1 + d ≤ T → s t1 ≤ s (t1 + d) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d' ih => exact (ih (by omega)).trans (hstep (t1 + d') (by omega)).1
    simpa [show t1 + (t2 - t1) = t2 by omega] using hd (t2 - t1) (by omega)
  have hK_zero : ∀ t ≤ T, K t = 0 := by
    intro t ht
    induction t with
    | zero =>
        exact (smallGammaK_small_j_zero_and_three_pow_dvd_xi hsmall0 (hbound 0 (by omega)) (hcong 0 (by omega))).1
    | succ t' ih =>
        have hKt' := ih (by omega)
        have hst := hstep t' (by omega)
        set g : ℕ := s (t' + 1) - s t'
        set d : ℕ := j (t' + 1) - j t'
        have hsT : s (t' + 1) ≤ s T := hs_mono (t' + 1) T (by omega) le_rfl
        have hP2 : 2 * s (t' + 1) ≤ P2 := by omega
        have hCg : 2 * ((4 : ℤ) ^ g + (3 : ℤ) ^ (2 * g)) ≤ C := by
          have h4 : (4 : ℤ) ^ g ≤ (4 : ℤ) ^ G := pow_le_pow_right₀ (by norm_num) hst.2.1
          have h3 : (3 : ℤ) ^ (2 * g) ≤ (3 : ℤ) ^ (2 * G) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hU0 : P2 - 2 * s t' + k = (P2 - 2 * s (t' + 1)) + 2 * g + k := by omega
        have hU1 : P2 - 2 * s (t' + 1) + k = (P2 - 2 * s (t' + 1)) + k := by omega
        have hc0 := hcong t' (by omega)
        have hc1 := hcong (t' + 1) ht
        rw [hU0] at hc0
        rw [hU1] at hc1
        have hj1 : j (t' + 1) = j t' + d := by omega
        rw [hj1] at hc1
        have hb1 := hbound (t' + 1) ht
        rw [hj1] at hb1
        have hpers := smallGammaK_gap_G_persistence (G := g) (j0 := j t') (d := d)
          (u := P2 - 2 * s (t' + 1)) (k := k) hst.2.2.2 hCg hc0 hc1 (hbound t' (by omega)) hb1
        rw [hpers, hKt', mul_zero]
  have hKT := hK_zero T le_rfl
  have hcT := hcong T le_rfl
  rw [hKT, mul_zero, zero_sub, dvd_neg] at hcT
  have hdvd_abs : (3 : ℤ) ^ (j T + 1) ∣ |xi| := by
    rcases abs_choice xi with h | h <;> rw [h]
    · exact hcT
    · exact dvd_neg.mpr hcT
  have hle : (3 : ℤ) ^ (j T + 1) ≤ |xi| := Int.le_of_dvd hxi_pos hdvd_abs
  omega

end

end CollatzAnalytic.PythagoreanTwinPairingAndGapKPersistenceBase

-- APAF Bioinformatics | PythagoreanTwinPairingAndGapKPersistenceBase.lean | Approved | 2026-12-18
