/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import CollatzAnalytic.SeedInvariantTreeCore

/-!
# Universal `3`-Adic Lifting-the-Exponent & Top-Trit Fibre Permutations (`Track 57A` Part 1)

Establishes the elementary all-`k` `3`-adic order and Lifting-the-Exponent foundation for base `2`:

1. **`coprimeClasses_nonempty`, `sum_coprimeClasses_succ`, & `coprimeClasses_card`:**
   Proves the `3`-to-`1` top-trit fibre decomposition on `(ℤ / 3^k ℤ)^×` and `|(ℤ / 3^k ℤ)^×| = 2 * 3^(k - 1)`.
2. **`two_pow_two_mul_three_pow_sub_one_eq_mul_three_pow` & `padicValNat_three_two_pow_period`:**
   Elementary binomial proof of LTE for all `k ≥ 1`:
   `2^(2 * 3^(k - 1)) = 1 + q_k * 3^k` with `3 ∤ q_k`, hence `v₃(2^(2 * 3^(k - 1)) - 1) = k`.
3. **`topTritFibre_cyclic_perm` & `syracuse_sibling_triple_topTrit_perm`:**
   Multiplication by `2^(2 * 3^(k - 1))` cycles every top-trit fibre `{r₀, r₀ + 3^k, r₀ + 2 * 3^k}`
   bijectively, and for every `k ≥ 2` the Syracuse sibling triple `(V, s_k V, s_k^2 V)` either falls
   wholly into `3 ℤ` or spans one complete top-trit coset modulo `3^k`.
-/

namespace CollatzAnalytic.TwoPowOrderModThreePowLTEBase

open scoped BigOperators
open CollatzAnalytic.SeedInvariantBackwardTree

/-! ## 1. Coprime-to-`3` Class Cardinality & Top-Trit Fibre Sum Decomposition -/

/-- Critical `3`-adic doubling period `P_k = 2 * 3^(k - 1) = |(ℤ / 3^k ℤ)^×|` (`k ≥ 1`). -/
def twoPowPeriod (k : ℕ) : ℕ :=
  2 * 3 ^ (k - 1)

lemma coprimeClasses_nonempty {k : ℕ} (_hk : 1 ≤ k) : (coprimeClasses k).Nonempty := by
  refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by decide⟩⟩
  exact Nat.one_lt_pow (by omega) (by decide)

lemma mem_coprimeClasses_iff {k r : ℕ} :
    r ∈ coprimeClasses k ↔ r < 3 ^ k ∧ r % 3 ≠ 0 := by
  simp [coprimeClasses, Finset.mem_filter, Finset.mem_range]

private lemma coprimeClasses_lift_mem {k j r₀ : ℕ} (hk : 1 ≤ k) (hj : j < 3)
    (hr₀ : r₀ ∈ coprimeClasses k) :
    r₀ + j * 3 ^ k ∈ coprimeClasses (k + 1) := by
  rw [mem_coprimeClasses_iff] at hr₀ ⊢
  have h3_dvd : 3 ∣ 3 ^ k := ⟨3 ^ (k - 1), by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 * 3 ^ (k - 1) := by rw [pow_succ']⟩
  have hlt : r₀ + j * 3 ^ k < 3 ^ (k + 1) := by
    rw [pow_succ']
    nlinarith [hr₀.1, hj]
  have hmod3 : (r₀ + j * 3 ^ k) % 3 = r₀ % 3 := by
    rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right h3_dvd j), add_zero, Nat.mod_mod]
  exact ⟨hlt, by rw [hmod3]; exact hr₀.2⟩

/-- **Top-Trit Fibre Sum Splitting (`Track 57A`):**
Splits any sum over `coprimeClasses (k + 1)` into `3`-element top-trit fibres over `coprimeClasses k`. -/
theorem sum_coprimeClasses_succ {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ r ∈ coprimeClasses (k + 1), f r =
      ∑ r₀ ∈ coprimeClasses k, (f r₀ + f (r₀ + 3 ^ k) + f (r₀ + 2 * 3 ^ k)) := by
  have hpow_pos : 0 < 3 ^ k := pow_pos (by decide) k
  have h3_dvd : 3 ∣ 3 ^ k := ⟨3 ^ (k - 1), by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 * 3 ^ (k - 1) := by rw [pow_succ']⟩
  let S := coprimeClasses k ×ˢ (Finset.range 3)
  have hbij : ∑ p ∈ S, f (p.1 + p.2 * 3 ^ k) = ∑ r ∈ coprimeClasses (k + 1), f r := by
    refine Finset.sum_bij (fun p _ => p.1 + p.2 * 3 ^ k) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨r₀, j⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hr₀, hj⟩
      exact coprimeClasses_lift_mem hk (Finset.mem_range.mp hj) hr₀
    · rintro ⟨r₁, j₁⟩ hp₁ ⟨r₂, j₂⟩ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨hr₁, hj₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hr₂, hj₂⟩
      rw [mem_coprimeClasses_iff] at hr₁ hr₂
      have hj₁_lt : j₁ < 3 := Finset.mem_range.mp hj₁
      have hj₂_lt : j₂ < 3 := Finset.mem_range.mp hj₂
      have hdiv : j₁ = j₂ := by
        have hq1 : (r₁ + j₁ * 3 ^ k) / 3 ^ k = j₁ := by
          rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hr₁.1, zero_add]
        have hq2 : (r₂ + j₂ * 3 ^ k) / 3 ^ k = j₂ := by
          rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hr₂.1, zero_add]
        rw [← hq1, ← hq2, heq]
      subst hdiv
      exact Prod.ext (Nat.add_right_cancel heq) rfl
    · intro r hr
      rw [mem_coprimeClasses_iff] at hr
      let r₀ := r % 3 ^ k
      let j := r / 3 ^ k
      have hj : j < 3 := by
        rw [pow_succ'] at hr
        exact Nat.div_lt_of_lt_mul (by omega)
      have hr₀_mem : r₀ ∈ coprimeClasses k := by
        rw [mem_coprimeClasses_iff]
        refine ⟨Nat.mod_lt r hpow_pos, ?_⟩
        rw [mod_three_of_mod_three_pow r k hk]
        exact hr.2
      refine ⟨(r₀, j), Finset.mem_product.mpr ⟨hr₀_mem, Finset.mem_range.mpr hj⟩, ?_⟩
      dsimp [r₀, j]
      rw [add_comm, mul_comm]
      exact Nat.div_add_mod r (3 ^ k)
  rw [← hbij]
  dsimp [S]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun r₀ _ => ?_
  have hr3 : (Finset.range 3 : Finset ℕ) = {0, 1, 2} := by decide
  rw [hr3]
  simp [Finset.sum_insert, Finset.sum_singleton]
  ring

/-- Cardinality of `(ℤ / 3^k ℤ)^×` equals `2 * 3^(k - 1)` for all `k ≥ 1`. -/
theorem coprimeClasses_card {k : ℕ} (hk : 1 ≤ k) :
    (coprimeClasses k).card = 2 * 3 ^ (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction n with
  | zero => decide
  | succ m ih =>
      have hsumR := sum_coprimeClasses_succ (by omega : 1 ≤ m + 1) (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsumR
      have hcardR : ((coprimeClasses (m + 2)).card : ℝ) = 3 * ((coprimeClasses (m + 1)).card : ℝ) := by
        linarith only [hsumR]
      have hcard : (coprimeClasses (m + 2)).card = 3 * (coprimeClasses (m + 1)).card := by
        exact_mod_cast hcardR
      rw [hcard, ih]
      simp [pow_succ]
      ring

/-! ## 2. Elementary `3`-Adic Lifting-the-Exponent (`v₃(2^(2 * 3^(k-1)) - 1) = k`) -/

private lemma two_pow_two_mul_three_pow_succ_congr (n : ℕ) :
    ∃ q : ℕ, 2 ^ (2 * 3 ^ n) = 1 + q * 3 ^ (n + 1) ∧ q % 3 ≠ 0 := by
  induction n with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ m ih =>
      rcases ih with ⟨q, hpow, hq3⟩
      refine ⟨q + q ^ 2 * 3 ^ (m + 1) + q ^ 3 * 3 ^ (2 * m + 1), ?_, ?_⟩
      · have hexp : 2 * 3 ^ (m + 1) = 3 * (2 * 3 ^ m) := by rw [pow_succ']; ring
        rw [hexp, mul_comm 3 (2 * 3 ^ m), pow_mul, hpow]
        have h3_m1 : 3 ^ (m + 1) * 3 = 3 ^ (m + 2) := (pow_succ 3 (m + 1)).symm
        have h3_sq : (3 ^ (m + 1)) ^ 2 = 3 ^ (m + 1) * 3 ^ (m + 1) := sq _
        have h3_cb : (3 ^ (m + 1)) ^ 3 = 3 ^ (2 * m + 1) * 3 ^ (m + 2) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
        calc (1 + q * 3 ^ (m + 1)) ^ 3
            = 1 + 3 * q * 3 ^ (m + 1) + 3 * q ^ 2 * (3 ^ (m + 1)) ^ 2 + q ^ 3 * (3 ^ (m + 1)) ^ 3 := by ring
          _ = 1 + q * (3 ^ (m + 1) * 3) + q ^ 2 * 3 ^ (m + 1) * (3 ^ (m + 1) * 3) +
                q ^ 3 * (3 ^ (m + 1)) ^ 3 := by ring
          _ = 1 + (q + q ^ 2 * 3 ^ (m + 1) + q ^ 3 * 3 ^ (2 * m + 1)) * 3 ^ (m + 2) := by
                rw [h3_m1, h3_cb]; ring
      · have h3_a : 3 ∣ q ^ 2 * 3 ^ (m + 1) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
        have h3_b : 3 ∣ q ^ 3 * 3 ^ (2 * m + 1) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
        omega

/-- **All-`k` Lifting-the-Exponent Binomial Expansion (`Track 57A`):**
For every `k ≥ 1`, `2^(2 * 3^(k - 1)) = 1 + q * 3^k` for some integer `q` with `3 ∤ q`. -/
theorem two_pow_two_mul_three_pow_sub_one_eq_mul_three_pow {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℕ, 2 ^ (2 * 3 ^ (k - 1)) = 1 + q * 3 ^ k ∧ q % 3 ≠ 0 := by
  have h := two_pow_two_mul_three_pow_succ_congr (k - 1)
  rwa [Nat.sub_add_cancel hk] at h

/-- Period congruence `2^(2 * 3^(k - 1)) ≡ 1 (mod 3^k)` for all `k ≥ 1`. -/
theorem two_pow_period_mod_three_pow {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (2 * 3 ^ (k - 1)) % 3 ^ k = 1 := by
  rcases two_pow_two_mul_three_pow_sub_one_eq_mul_three_pow hk with ⟨q, hpow, _⟩
  have hlt : 1 < 3 ^ k := Nat.one_lt_pow (by omega) (by decide)
  rw [hpow, add_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Exact `3`-adic Lifting-the-Exponent evaluation: `v₃(2^(2 * 3^(k - 1)) - 1) = k` for all `k ≥ 1`. -/
theorem padicValNat_three_two_pow_period {k : ℕ} (hk : 1 ≤ k) :
    padicValNat 3 (2 ^ (2 * 3 ^ (k - 1)) - 1) = k := by
  rcases two_pow_two_mul_three_pow_sub_one_eq_mul_three_pow hk with ⟨q, hpow, hq3⟩
  have hsub : 2 ^ (2 * 3 ^ (k - 1)) - 1 = q * 3 ^ k := by omega
  have hq0 : q ≠ 0 := fun hz => by rw [hz] at hq3; exact hq3 (by decide)
  have h3k0 : 3 ^ k ≠ 0 := (pow_pos (by decide : 0 < 3) k).ne'
  have hp3 : Nat.Prime 3 := by decide
  rw [hsub, Nat.padicValNat_def, ← Nat.factorization_def _ hp3, Nat.factorization_mul hq0 h3k0,
    Finsupp.coe_add, Pi.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (Nat.dvd_iff_mod_eq_zero.not.mpr hq3), zero_add,
    Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    hp3.factorization_self, mul_one]

/-! ## 3. Universal Top-Trit Cyclic Permutations & Syracuse Sibling-Triple Cosine -/

private lemma tri_mod_three_sum_eq {f : ℕ → ℝ} (c d : ℕ) (hd : d % 3 ≠ 0) :
    f (c % 3) + f ((c + d) % 3) + f ((c + 2 * d) % 3) = f 0 + f 1 + f 2 := by
  have hc3 : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
  have hd3 : d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hc3 with hc | hc | hc <;> rcases hd3 with hdm | hdm
  · simp [hc, Nat.add_mod, Nat.mul_mod, hdm]
  · simp [hc, Nat.add_mod, Nat.mul_mod, hdm]; ring
  · simp [hc, Nat.add_mod, Nat.mul_mod, hdm]; ring
  · simp [hc, Nat.add_mod, Nat.mul_mod, hdm]; ring
  · simp [hc, Nat.add_mod, Nat.mul_mod, hdm]; ring
  · simp [hc, Nat.add_mod, Nat.mul_mod, hdm]; ring

/-- **Top-Trit Fibre Cyclic Permutation (`Track 57A`):**
For any `k ≥ 1`, `3 ∤ r`, and any `f : ℕ → ℝ` periodic modulo `3^(k + 1)`, summing `f` along the
`2^(2 * 3^(k - 1))`-orbit `(r, s * r, s^2 * r)` equals the full top-trit fibre sum at `r₀ = r % 3^k`. -/
theorem topTritFibre_cyclic_perm {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr3 : r % 3 ≠ 0)
    (f : ℕ → ℝ) (hf : ∀ x, f (x % 3 ^ (k + 1)) = f x) :
    let s := 2 ^ (2 * 3 ^ (k - 1))
    let r₀ := r % 3 ^ k
    f r + f (s * r) + f (s ^ 2 * r) =
      f r₀ + f (r₀ + 3 ^ k) + f (r₀ + 2 * 3 ^ k) := by
  intro s r₀
  rcases two_pow_two_mul_three_pow_sub_one_eq_mul_three_pow hk with ⟨q, hs_eq, hq3⟩
  have hs_def : s = 1 + q * 3 ^ k := hs_eq
  have hpow_pos : 0 < 3 ^ k := pow_pos (by decide) k
  have hpow_succ : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
  let c := (r % 3 ^ (k + 1)) / 3 ^ k
  have hc_lt : c < 3 := by dsimp [c]; rw [Nat.div_lt_iff_lt_mul hpow_pos, ← hpow_succ]; exact Nat.mod_lt r (by positivity)
  have hr_decomp : r % 3 ^ (k + 1) = r₀ + c * 3 ^ k := by
    have hdiv_mod := Nat.div_add_mod (r % 3 ^ (k + 1)) (3 ^ k)
    have hmod_r : (r % 3 ^ (k + 1)) % 3 ^ k = r₀ := by
      dsimp [r₀]
      exact Nat.mod_mod_of_dvd r ⟨3, pow_succ 3 k⟩
    dsimp [c]; rw [hmod_r] at hdiv_mod; linarith only [hdiv_mod]
  have hmod1 : (s * r) % 3 ^ (k + 1) = r₀ + ((c + q * r₀) % 3) * 3 ^ k := by
    have h32 : 3 ^ k * 3 ^ k = 3 ^ (k - 1) * 3 ^ (k + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpow_eq : (1 + q * 3 ^ k) * (r₀ + c * 3 ^ k) =
        r₀ + ((c + q * r₀) % 3) * 3 ^ k + (((c + q * r₀) / 3) + q * c * 3 ^ (k - 1)) * 3 ^ (k + 1) := by
      have hdiv_mod := Nat.div_add_mod (c + q * r₀) 3
      calc (1 + q * 3 ^ k) * (r₀ + c * 3 ^ k)
          = r₀ + (c + q * r₀) * 3 ^ k + q * c * (3 ^ k * 3 ^ k) := by ring
        _ = r₀ + (3 * ((c + q * r₀) / 3) + (c + q * r₀) % 3) * 3 ^ k +
              q * c * (3 ^ (k - 1) * 3 ^ (k + 1)) := by rw [hdiv_mod, h32]
        _ = r₀ + ((c + q * r₀) % 3) * 3 ^ k +
              (((c + q * r₀) / 3) + q * c * 3 ^ (k - 1)) * 3 ^ (k + 1) := by rw [hpow_succ]; ring
    have hlt_rhs : r₀ + ((c + q * r₀) % 3) * 3 ^ k < 3 ^ (k + 1) := by
      rw [hpow_succ]
      have hr0_lt : r₀ < 3 ^ k := Nat.mod_lt r hpow_pos
      have hm_lt : (c + q * r₀) % 3 < 3 := Nat.mod_lt _ (by decide)
      nlinarith only [hr0_lt, hm_lt]
    calc (s * r) % 3 ^ (k + 1)
        = (s * (r % 3 ^ (k + 1))) % 3 ^ (k + 1) := (Nat.mul_mod_mod s r (3 ^ (k + 1))).symm
      _ = ((1 + q * 3 ^ k) * (r₀ + c * 3 ^ k)) % 3 ^ (k + 1) := by rw [hs_def, hr_decomp]
      _ = r₀ + ((c + q * r₀) % 3) * 3 ^ k := by rw [hpow_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_rhs]
  have hmod2 : (s ^ 2 * r) % 3 ^ (k + 1) = r₀ + ((c + 2 * (q * r₀)) % 3) * 3 ^ k := by
    have h32 : 3 ^ k * 3 ^ k = 3 ^ (k - 1) * 3 ^ (k + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hs2_mod : s ^ 2 % 3 ^ (k + 1) = (1 + 2 * q * 3 ^ k) % 3 ^ (k + 1) := by
      rw [hs_def]
      have hexp : (1 + q * 3 ^ k) ^ 2 = 1 + 2 * q * 3 ^ k + q ^ 2 * 3 ^ (k - 1) * 3 ^ (k + 1) := by
        calc (1 + q * 3 ^ k) ^ 2 = 1 + 2 * q * 3 ^ k + q ^ 2 * (3 ^ k * 3 ^ k) := by ring
          _ = 1 + 2 * q * 3 ^ k + q ^ 2 * 3 ^ (k - 1) * 3 ^ (k + 1) := by rw [h32]; ring
      rw [hexp, Nat.add_mul_mod_self_right]
    have hpow_eq : (1 + 2 * q * 3 ^ k) * (r₀ + c * 3 ^ k) =
        r₀ + ((c + 2 * (q * r₀)) % 3) * 3 ^ k + (((c + 2 * (q * r₀)) / 3) + 2 * q * c * 3 ^ (k - 1)) * 3 ^ (k + 1) := by
      have hdiv_mod := Nat.div_add_mod (c + 2 * (q * r₀)) 3
      calc (1 + 2 * q * 3 ^ k) * (r₀ + c * 3 ^ k)
          = r₀ + (c + 2 * (q * r₀)) * 3 ^ k + 2 * q * c * (3 ^ k * 3 ^ k) := by ring
        _ = r₀ + (3 * ((c + 2 * (q * r₀)) / 3) + (c + 2 * (q * r₀)) % 3) * 3 ^ k +
              2 * q * c * (3 ^ (k - 1) * 3 ^ (k + 1)) := by rw [hdiv_mod, h32]
        _ = r₀ + ((c + 2 * (q * r₀)) % 3) * 3 ^ k +
              (((c + 2 * (q * r₀)) / 3) + 2 * q * c * 3 ^ (k - 1)) * 3 ^ (k + 1) := by rw [hpow_succ]; ring
    have hlt_rhs : r₀ + ((c + 2 * (q * r₀)) % 3) * 3 ^ k < 3 ^ (k + 1) := by
      rw [hpow_succ]
      have hr0_lt : r₀ < 3 ^ k := Nat.mod_lt r hpow_pos
      have hm_lt : (c + 2 * (q * r₀)) % 3 < 3 := Nat.mod_lt _ (by decide)
      nlinarith only [hr0_lt, hm_lt]
    calc (s ^ 2 * r) % 3 ^ (k + 1)
        = (s ^ 2 % 3 ^ (k + 1) * (r % 3 ^ (k + 1))) % 3 ^ (k + 1) := Nat.mul_mod _ _ _
      _ = ((1 + 2 * q * 3 ^ k) % 3 ^ (k + 1) * (r₀ + c * 3 ^ k)) % 3 ^ (k + 1) := by rw [hs2_mod, hr_decomp]
      _ = ((1 + 2 * q * 3 ^ k) * (r₀ + c * 3 ^ k)) % 3 ^ (k + 1) := Nat.mod_mul_mod _ _ _
      _ = r₀ + ((c + 2 * (q * r₀)) % 3) * 3 ^ k := by rw [hpow_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_rhs]
  have hr0_3 : r₀ % 3 ≠ 0 := by
    dsimp [r₀]; rw [mod_three_of_mod_three_pow r k hk]; exact hr3
  have hd3 : (q * r₀) % 3 ≠ 0 := by
    rw [Nat.mul_mod]
    have hq_c : q % 3 = 1 ∨ q % 3 = 2 := by omega
    have hr_c : r₀ % 3 = 1 ∨ r₀ % 3 = 2 := by omega
    rcases hq_c with hq | hq <;> rcases hr_c with hr' | hr' <;> simp [hq, hr']
  rw [← hf r, ← hf (s * r), ← hf (s ^ 2 * r), hr_decomp, hmod1, hmod2]
  have hc_mod : c % 3 = c := Nat.mod_eq_of_lt hc_lt
  simpa [hc_mod, mul_assoc] using tri_mod_three_sum_eq (f := fun j => f (r₀ + j * 3 ^ k)) c (q * r₀) hd3

/-- **Universal Syracuse Sibling-Triple Top-Trit Cosine (`Track 57A`):**
For every `k ≥ 2` and `V ≡ 1 (mod 3)`, letting `s = 2^(2 * 3^(k - 1))`, the Syracuse children
`n₀ = (V - 1) / 3`, `n₁ = (s * V - 1) / 3`, `n₂ = (s^2 * V - 1) / 3` satisfy `3 ∣ n₀ → 3 ∣ n₁ ∧ 3 ∣ n₂`,
and if `3 ∤ n₀`, any mod-`3^k` periodic function sums identically across `(n₀, n₁, n₂)` and the
canonical top-trit fibre `{r₀, r₀ + 3^(k - 1), r₀ + 2 * 3^(k - 1)}` (`r₀ = n₀ % 3^(k - 1)`). -/
theorem syracuse_sibling_triple_topTrit_perm {k V : ℕ} (hk : 2 ≤ k) (hV : V % 3 = 1) :
    let s := 2 ^ (2 * 3 ^ (k - 1))
    let n₀ := (V - 1) / 3
    let n₁ := (s * V - 1) / 3
    let n₂ := (s ^ 2 * V - 1) / 3
    (s * V) % 3 = 1 ∧ (s ^ 2 * V) % 3 = 1 ∧
    n₀ % 3 ^ (k - 1) = n₁ % 3 ^ (k - 1) ∧ n₀ % 3 ^ (k - 1) = n₂ % 3 ^ (k - 1) ∧
    (n₀ % 3 = 0 → n₁ % 3 = 0 ∧ n₂ % 3 = 0) ∧
    (n₀ % 3 ≠ 0 → ∀ f : ℕ → ℝ, (∀ x, f (x % 3 ^ k) = f x) →
      f n₀ + f n₁ + f n₂ =
        f (n₀ % 3 ^ (k - 1)) + f (n₀ % 3 ^ (k - 1) + 3 ^ (k - 1)) +
          f (n₀ % 3 ^ (k - 1) + 2 * 3 ^ (k - 1))) := by
  intro s n₀ n₁ n₂
  rcases two_pow_two_mul_three_pow_sub_one_eq_mul_three_pow (by omega : 1 ≤ k) with ⟨q, hs_eq, hq3⟩
  have hs_def : s = 1 + q * 3 ^ k := hs_eq
  have hs_mod3 : s % 3 = 1 := by
    rw [hs_def]
    have h3 : 3 ∣ 3 ^ k := ⟨3 ^ (k - 1), by
      calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
        _ = 3 * 3 ^ (k - 1) := by rw [pow_succ']⟩
    rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right h3 q)]
  have h1V : (s * V) % 3 = 1 := by rw [Nat.mul_mod, hs_mod3, hV]
  have h2V : (s ^ 2 * V) % 3 = 1 := by rw [Nat.mul_mod, sq, Nat.mul_mod s s 3, hs_mod3, hV]
  have hV_eq : V = 3 * n₀ + 1 := by dsimp [n₀]; omega
  have h3_split : 3 ^ k = 3 * 3 ^ (k - 1) := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 * 3 ^ (k - 1) := by rw [pow_succ']
  have hn1_eq : n₁ = n₀ + q * V * 3 ^ (k - 1) := by
    dsimp [n₁]
    have hV1 : 1 ≤ V := by omega
    have hs1 : 1 ≤ s := by rw [hs_def]; omega
    have hmul : s * V - 1 = 3 * (n₀ + q * V * 3 ^ (k - 1)) := by
      have hsV1 : 1 ≤ s * V := by nlinarith only [hs1, hV1]
      zify [hsV1, hV1]
      have hsZ : (s : ℤ) = 1 + (q : ℤ) * (3 : ℤ) ^ k := by exact_mod_cast hs_def
      have hVZ : (V : ℤ) = 3 * (n₀ : ℤ) + 1 := by exact_mod_cast hV_eq
      have h3Z : (3 : ℤ) ^ k = 3 * (3 : ℤ) ^ (k - 1) := by exact_mod_cast h3_split
      calc (s : ℤ) * (V : ℤ) - 1
          = (1 + (q : ℤ) * (3 : ℤ) ^ k) * (V : ℤ) - 1 := by rw [hsZ]
        _ = ((V : ℤ) - 1) + (q : ℤ) * (V : ℤ) * (3 : ℤ) ^ k := by ring
        _ = 3 * (n₀ : ℤ) + (q : ℤ) * (V : ℤ) * (3 * (3 : ℤ) ^ (k - 1)) := by rw [hVZ, h3Z]; ring
        _ = 3 * ((n₀ : ℤ) + (q : ℤ) * (V : ℤ) * (3 : ℤ) ^ (k - 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  have hn2_eq : n₂ = n₀ + (2 * q * V + q ^ 2 * V * 3 ^ k) * 3 ^ (k - 1) := by
    dsimp [n₂]
    have hV1 : 1 ≤ V := by omega
    have hs1 : 1 ≤ s := by rw [hs_def]; omega
    have h32 : 3 ^ (2 * k) = 3 * (3 ^ k * 3 ^ (k - 1)) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    have hmul : s ^ 2 * V - 1 = 3 * (n₀ + (2 * q * V + q ^ 2 * V * 3 ^ k) * 3 ^ (k - 1)) := by
      have hs2V1 : 1 ≤ s ^ 2 * V := by nlinarith only [hs1, hV1]
      zify [hs2V1, hV1]
      have hsZ : (s : ℤ) = 1 + (q : ℤ) * (3 : ℤ) ^ k := by exact_mod_cast hs_def
      have hVZ : (V : ℤ) = 3 * (n₀ : ℤ) + 1 := by exact_mod_cast hV_eq
      have h3Z : (3 : ℤ) ^ k = 3 * (3 : ℤ) ^ (k - 1) := by exact_mod_cast h3_split
      have h32Z : (3 : ℤ) ^ (2 * k) = 3 * ((3 : ℤ) ^ k * (3 : ℤ) ^ (k - 1)) := by exact_mod_cast h32
      have hsqZ : ((3 : ℤ) ^ k) ^ 2 = (3 : ℤ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
      calc (s : ℤ) ^ 2 * (V : ℤ) - 1
          = (1 + (q : ℤ) * (3 : ℤ) ^ k) ^ 2 * (V : ℤ) - 1 := by rw [hsZ]
        _ = ((V : ℤ) - 1) + 2 * (q : ℤ) * (V : ℤ) * (3 : ℤ) ^ k +
              (q : ℤ) ^ 2 * (V : ℤ) * ((3 : ℤ) ^ k) ^ 2 := by ring
        _ = 3 * (n₀ : ℤ) + 2 * (q : ℤ) * (V : ℤ) * (3 * (3 : ℤ) ^ (k - 1)) +
              (q : ℤ) ^ 2 * (V : ℤ) * (3 * ((3 : ℤ) ^ k * (3 : ℤ) ^ (k - 1))) := by
            rw [hVZ, hsqZ, h32Z, h3Z]; ring
        _ = 3 * ((n₀ : ℤ) + (2 * (q : ℤ) * (V : ℤ) + (q : ℤ) ^ 2 * (V : ℤ) * (3 : ℤ) ^ k) *
              (3 : ℤ) ^ (k - 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  have hm1 : n₀ % 3 ^ (k - 1) = n₁ % 3 ^ (k - 1) := by
    rw [hn1_eq, Nat.add_mul_mod_self_right]
  have hm2 : n₀ % 3 ^ (k - 1) = n₂ % 3 ^ (k - 1) := by
    rw [hn2_eq, Nat.add_mul_mod_self_right]
  have hm3_1 : n₁ % 3 = n₀ % 3 := by
    have h := congrArg (· % 3) hm1.symm
    rwa [mod_three_of_mod_three_pow n₁ (k - 1) (by omega),
      mod_three_of_mod_three_pow n₀ (k - 1) (by omega)] at h
  have hm3_2 : n₂ % 3 = n₀ % 3 := by
    have h := congrArg (· % 3) hm2.symm
    rwa [mod_three_of_mod_three_pow n₂ (k - 1) (by omega),
      mod_three_of_mod_three_pow n₀ (k - 1) (by omega)] at h
  refine ⟨h1V, h2V, hm1, hm2, fun h0 => ⟨by omega, by omega⟩, fun hnz f hf => ?_⟩
  let r₀ := n₀ % 3 ^ (k - 1)
  have hpow_pos : 0 < 3 ^ (k - 1) := pow_pos (by decide) (k - 1)
  let c := (n₀ % 3 ^ k) / 3 ^ (k - 1)
  have hc_lt : c < 3 := by
    dsimp [c]; rw [Nat.div_lt_iff_lt_mul hpow_pos, ← h3_split]; exact Nat.mod_lt n₀ (by positivity)
  have hn0_mod : n₀ % 3 ^ k = r₀ + c * 3 ^ (k - 1) := by
    have hdiv_mod := Nat.div_add_mod (n₀ % 3 ^ k) (3 ^ (k - 1))
    have hmod_r : (n₀ % 3 ^ k) % 3 ^ (k - 1) = r₀ := by
      dsimp [r₀]; exact Nat.mod_mod_of_dvd n₀ ⟨3, by rw [h3_split, mul_comm]⟩
    dsimp [c]; rw [hmod_r] at hdiv_mod; linarith only [hdiv_mod]
  have hn1_mod : n₁ % 3 ^ k = r₀ + ((c + q * V) % 3) * 3 ^ (k - 1) := by
    have hdiv_mod := Nat.div_add_mod (c + q * V) 3
    have hex : r₀ + c * 3 ^ (k - 1) + q * V * 3 ^ (k - 1) =
        r₀ + ((c + q * V) % 3) * 3 ^ (k - 1) + ((c + q * V) / 3) * 3 ^ k := by
      calc r₀ + c * 3 ^ (k - 1) + q * V * 3 ^ (k - 1)
          = r₀ + (3 * ((c + q * V) / 3) + (c + q * V) % 3) * 3 ^ (k - 1) := by rw [hdiv_mod]; ring
        _ = r₀ + ((c + q * V) % 3) * 3 ^ (k - 1) + ((c + q * V) / 3) * 3 ^ k := by rw [h3_split]; ring
    have hlt_rhs : r₀ + ((c + q * V) % 3) * 3 ^ (k - 1) < 3 ^ k := by
      rw [h3_split]
      have hr0_lt : r₀ < 3 ^ (k - 1) := Nat.mod_lt n₀ hpow_pos
      have hm_lt : (c + q * V) % 3 < 3 := Nat.mod_lt _ (by decide)
      nlinarith only [hr0_lt, hm_lt]
    calc n₁ % 3 ^ k
        = (n₀ + q * V * 3 ^ (k - 1)) % 3 ^ k := by rw [hn1_eq]
      _ = (n₀ % 3 ^ k + q * V * 3 ^ (k - 1)) % 3 ^ k := (Nat.mod_add_mod n₀ (3 ^ k) (q * V * 3 ^ (k - 1))).symm
      _ = (r₀ + c * 3 ^ (k - 1) + q * V * 3 ^ (k - 1)) % 3 ^ k := by rw [hn0_mod]
      _ = r₀ + ((c + q * V) % 3) * 3 ^ (k - 1) := by rw [hex, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_rhs]
  have hn2_mod : n₂ % 3 ^ k = r₀ + ((c + 2 * (q * V)) % 3) * 3 ^ (k - 1) := by
    have hdiv_mod := Nat.div_add_mod (c + 2 * (q * V)) 3
    have hex : r₀ + c * 3 ^ (k - 1) + (2 * q * V + q ^ 2 * V * 3 ^ k) * 3 ^ (k - 1) =
        r₀ + ((c + 2 * (q * V)) % 3) * 3 ^ (k - 1) +
          ((c + 2 * (q * V)) / 3 + q ^ 2 * V * 3 ^ (k - 1)) * 3 ^ k := by
      calc r₀ + c * 3 ^ (k - 1) + (2 * q * V + q ^ 2 * V * 3 ^ k) * 3 ^ (k - 1)
          = r₀ + (3 * ((c + 2 * (q * V)) / 3) + (c + 2 * (q * V)) % 3) * 3 ^ (k - 1) +
              q ^ 2 * V * 3 ^ (k - 1) * 3 ^ k := by rw [hdiv_mod]; ring
        _ = r₀ + ((c + 2 * (q * V)) % 3) * 3 ^ (k - 1) +
              ((c + 2 * (q * V)) / 3 + q ^ 2 * V * 3 ^ (k - 1)) * 3 ^ k := by rw [h3_split]; ring
    have hlt_rhs : r₀ + ((c + 2 * (q * V)) % 3) * 3 ^ (k - 1) < 3 ^ k := by
      rw [h3_split]
      have hr0_lt : r₀ < 3 ^ (k - 1) := Nat.mod_lt n₀ hpow_pos
      have hm_lt : (c + 2 * (q * V)) % 3 < 3 := Nat.mod_lt _ (by decide)
      nlinarith only [hr0_lt, hm_lt]
    calc n₂ % 3 ^ k
        = (n₀ + (2 * q * V + q ^ 2 * V * 3 ^ k) * 3 ^ (k - 1)) % 3 ^ k := by rw [hn2_eq]
      _ = (n₀ % 3 ^ k + (2 * q * V + q ^ 2 * V * 3 ^ k) * 3 ^ (k - 1)) % 3 ^ k :=
            (Nat.mod_add_mod n₀ (3 ^ k) ((2 * q * V + q ^ 2 * V * 3 ^ k) * 3 ^ (k - 1))).symm
      _ = (r₀ + c * 3 ^ (k - 1) + (2 * q * V + q ^ 2 * V * 3 ^ k) * 3 ^ (k - 1)) % 3 ^ k := by rw [hn0_mod]
      _ = r₀ + ((c + 2 * (q * V)) % 3) * 3 ^ (k - 1) := by rw [hex, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_rhs]
  have hd3 : (q * V) % 3 ≠ 0 := by
    rw [Nat.mul_mod, hV, mul_one, Nat.mod_mod]; exact hq3
  rw [← hf n₀, ← hf n₁, ← hf n₂, hn0_mod, hn1_mod, hn2_mod]
  have hc_mod : c % 3 = c := Nat.mod_eq_of_lt hc_lt
  simpa [hc_mod] using tri_mod_three_sum_eq (f := fun j => f (r₀ + j * 3 ^ (k - 1))) c (q * V) hd3

end CollatzAnalytic.TwoPowOrderModThreePowLTEBase

-- APAF Bioinformatics | TwoPowOrderModThreePowLTEBase.lean | Approved | 2026-12-15
