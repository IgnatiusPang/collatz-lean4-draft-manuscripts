/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore
import CollatzAnalytic.GlobalValleyTransitivityAndBudgetCore
import CollatzAnalytic.GlobalValleyBudgetCrashAndRegimeTwoCoreInjectivityCore
import CollatzAnalytic.TwoLogWuPadeKappa9

/-!
# Valley `3`-Adic LTE Resonance, Compressed Product Identity, & Foil Separation (`Track 45C`)

Establishes four unconditional structural results for primitive odd affine Syracuse cycles
(`2^(a_t) x_{t+1} = 3 x_t + c`, `c` odd, `3 ∤ c`) using exact `2`-adic valley factorisation:

1. **`padicValNat_three_two_pow_sub_one`:**
   For `1 ≤ d`, `3 ∣ 2^d - 1 ↔ Even d`, and when `d = 2 * t` (`1 ≤ t`),
   `padicValNat 3 (2^d - 1) = 1 + padicValNat 3 t`.
2. **`valley_transition_exact_equation_and_lte_resonance`:**
   Exact valley-to-valley transition identity
   `2^(d v + h (nextV v)) * u (nextV v) = 3^(h v) * u v + c * (2^(d v) - 1)`
   together with its `3`-adic resonance dichotomy (`Odd (d v) → 3 ∤ u (nextV v)`, and exact
   ultrametric valuation locking when `Even (d v)`).
3. **`valley_compressed_product_identity_and_c1_baker_bound`:**
   Exact compressed product identity
   `∏ v ∈ V, (1 + c * (2^(d v) - 1) / (3^(h v) * u v)) = 2^P / 3^m`
   along the valley bijection `nextV`, plus the `c = 1` upper bound `(1 + 1 / x_min)^|V|` and
   unconditional Wu-Baker lower bound `(x_min : ℝ) ≤ C₉ * |V| * P^9`.
4. **`f1_and_f2_violate_c1_valley_compressed_bound`:**
   Certified finite foil witnesses separating `c = 1` from `F1` (`3x - 1`, `m = 2`) and `F2`
   (`3x + 5`, `m = 3`; `3x + 13`, `m = 15`).
-/

namespace CollatzAnalytic.ValleyLTEResonanceAndCompressedProductCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore
open CollatzAnalytic.ValleyCoreCouplingAndAllRSixFreeFinitenessCore
open CollatzAnalytic.MultiValleyCoreDiversityFinitenessAndThreeAdicLTECore
open CollatzAnalytic.GlobalValleyTransitivityAndBudgetCore
open CollatzAnalytic.GlobalValleyBudgetCrashAndRegimeTwoCoreInjectivityCore
open CollatzAnalytic.TwoLogWuPadeKappa9

/-! ## 1. `3`-Adic Lifting The Exponent (`v₃(2^d - 1)`) -/

private lemma vlte_pow4_mod9_one (q : ℕ) : 4 ^ (3 * q) % 9 = 1 := by
  induction q with
  | zero => decide
  | succ q ih => rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]; decide

lemma vlte_padicValNat3_zero_of_not_dvd {n : ℕ} (hn : ¬ 3 ∣ n) :
    padicValNat 3 n = 0 := by
  by_contra h0
  have h1 : 1 ≤ padicValNat 3 n := Nat.pos_of_ne_zero h0
  have hdvd : 3 ^ 1 ∣ n :=
    (pow_dvd_pow 3 h1).trans (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 n)
  exact hn (by simpa using hdvd)

private lemma vlte_not_three_dvd_quot {a a' : ℕ} (ha : a ≠ 0)
    (ha' : a = 3 ^ padicValNat 3 a * a') : ¬ 3 ∣ a' := fun hd => by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let va := padicValNat 3 a
  have h1 : 3 ^ (va + 1) ∣ a := by
    rcases hd with ⟨q, hq⟩; exact ⟨q, by rw [ha', hq, pow_succ]; ring⟩
  have h1' : 3 ^ (multiplicity 3 a + 1) ∣ a := by simpa [va, Nat.padicValNat_def] using h1
  have hle : multiplicity 3 a + 1 ≤ multiplicity 3 a := (multiplicity_dvd_iff_le ha).mp h1'
  omega

lemma vlte_padicValNat3_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 3 (a * b) = padicValNat 3 a + padicValNat 3 b := by
  have hp3 : Nat.Prime 3 := by decide
  let va := padicValNat 3 a
  let vb := padicValNat 3 b
  have hva_dvd : 3 ^ va ∣ a := by dsimp [va]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 a
  have hvb_dvd : 3 ^ vb ∣ b := by dsimp [vb]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 b
  have hab_ge : va + vb ≤ padicValNat 3 (a * b) := by
    rw [Nat.padicValNat_def]
    refine (multiplicity_dvd_iff_le (Nat.mul_ne_zero ha hb)).mp ?_
    rw [pow_add]; exact mul_dvd_mul hva_dvd hvb_dvd
  rcases hva_dvd with ⟨a', ha'⟩
  rcases hvb_dvd with ⟨b', hb'⟩
  have hna' : ¬ 3 ∣ a' := vlte_not_three_dvd_quot ha ha'
  have hnb' : ¬ 3 ∣ b' := vlte_not_three_dvd_quot hb hb'
  have hnab : ¬ 3 ^ (va + vb + 1) ∣ a * b := fun hdv => by
    have hmul : a * b = 3 ^ (va + vb) * (a' * b') := by rw [ha', hb', pow_add]; ring
    rw [hmul, pow_succ] at hdv
    have h3ab : 3 ∣ a' * b' := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 3) _)).mp hdv
    rcases hp3.dvd_mul.mp h3ab with h | h
    · exact hna' h
    · exact hnb' h
  have hab_lt : padicValNat 3 (a * b) < va + vb + 1 := by
    by_contra hge
    have hge' : va + vb + 1 ≤ padicValNat 3 (a * b) := by omega
    exact hnab ((pow_dvd_pow 3 hge').trans (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 _))
  omega

private lemma vlte_padicValNat3_eq_one_of_mod9 {n : ℕ} (h3 : n % 3 = 0) (h9 : n % 9 ≠ 0) :
    padicValNat 3 n = 1 := by
  have hne : n ≠ 0 := fun hz => by rw [hz] at h9; exact h9 (by decide)
  have hdv3 : 3 ^ 1 ∣ n := ⟨n / 3, by omega⟩
  have hnd9 : ¬ (3 ^ 2 ∣ n) := by rintro ⟨q, hq⟩; omega
  have hge : 1 ≤ padicValNat 3 n := by
    rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le hne).mp hdv3
  have hlt : padicValNat 3 n < 2 := by
    by_contra h2
    have h2' : 2 ≤ padicValNat 3 n := by omega
    exact hnd9 ((pow_dvd_pow 3 h2').trans (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 n))
  omega

private lemma vlte_cubic_decomp {A : ℕ} (hA1 : 1 ≤ A) :
    A ^ 3 - 1 = (A - 1) * (A ^ 2 + A + 1) := by
  zify [hA1, (by exact Nat.one_le_pow 3 A hA1 : 1 ≤ A ^ 3)]; ring

private lemma vlte_four_pow_sub_one_val : ∀ t : ℕ, 1 ≤ t →
    padicValNat 3 (4 ^ t - 1) = 1 + padicValNat 3 t := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind n ih =>
      intro hn1
      by_cases hdiv3 : n % 3 = 0
      · rcases Nat.dvd_of_mod_eq_zero hdiv3 with ⟨k, hk_eq⟩
        have hk1 : 1 ≤ k := by omega
        have hk_lt : k < n := by omega
        have ihk := ih k hk_lt hk1
        let A := 4 ^ k
        have hA4 : 4 ≤ A := le_trans (by decide : 4 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) hk1)
        have hA_mod3 : A % 3 = 1 := by simpa [A] using Nat.pow_mod 4 k 3
        have hcub : 4 ^ n - 1 = (A - 1) * (A ^ 2 + A + 1) := by
          have h4n : 4 ^ n = A ^ 3 := by dsimp [A]; rw [hk_eq, mul_comm, pow_mul]
          rw [h4n]; exact vlte_cubic_decomp (by omega)
        have hA_q : A = 3 * (A / 3) + 1 := by omega
        have hcyc_eq : A ^ 2 + A + 1 = 9 * ((A / 3) ^ 2 + (A / 3)) + 3 := by
          conv_lhs => rw [hA_q]
          ring
        have hcyc_mod3 : (A ^ 2 + A + 1) % 3 = 0 := by rw [hcyc_eq]; omega
        have hcyc_mod9 : (A ^ 2 + A + 1) % 9 ≠ 0 := by rw [hcyc_eq]; omega
        have hv_cyc : padicValNat 3 (A ^ 2 + A + 1) = 1 :=
          vlte_padicValNat3_eq_one_of_mod9 hcyc_mod3 hcyc_mod9
        have hmul_val : padicValNat 3 (4 ^ n - 1) =
            padicValNat 3 (A - 1) + padicValNat 3 (A ^ 2 + A + 1) := by
          rw [hcub]
          exact vlte_padicValNat3_mul (by omega) (by positivity)
        have hv3 : padicValNat 3 3 = 1 := vlte_padicValNat3_eq_one_of_mod9 (by decide) (by decide)
        have hn_val : padicValNat 3 n = 1 + padicValNat 3 k := by
          rw [hk_eq, vlte_padicValNat3_mul (by decide) (by omega), hv3]
        rw [hv_cyc] at hmul_val
        dsimp [A] at hmul_val
        omega
      · have hndvd3 : ¬ 3 ∣ n := fun h => by rcases h with ⟨q, rfl⟩; omega
        have hv_n : padicValNat 3 n = 0 := vlte_padicValNat3_zero_of_not_dvd hndvd3
        have hq := vlte_pow4_mod9_one (n / 3)
        have h4_le : 4 ≤ 4 ^ n := le_trans (by decide : 4 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) hn1)
        have hmod3 : n % 3 = 1 ∨ n % 3 = 2 := by omega
        have hmod9 : (4 ^ n - 1) % 3 = 0 ∧ (4 ^ n - 1) % 9 ≠ 0 := by
          rcases hmod3 with hm1 | hm2
          · have hn_eq : n = 3 * (n / 3) + 1 := by omega
            have h4mod9 : 4 ^ n % 9 = 4 := by
              conv_lhs => rw [hn_eq, pow_add, pow_one]
              rw [Nat.mul_mod, hq]
            omega
          · have hn_eq : n = 3 * (n / 3) + 2 := by omega
            have h4mod9 : 4 ^ n % 9 = 7 := by
              conv_lhs => rw [hn_eq, pow_add]
              rw [Nat.mul_mod, hq]
              decide
            omega
        rw [vlte_padicValNat3_eq_one_of_mod9 hmod9.1 hmod9.2, hv_n]

/-- **`3`-Adic Lifting The Exponent for `2^d - 1` (`Track 45C`):**
For all `d ≥ 1`, `3 ∣ 2^d - 1 ↔ Even d`, and when `d = 2 * t` (`t ≥ 1`),
`padicValNat 3 (2^d - 1) = 1 + padicValNat 3 t`. -/
theorem padicValNat_three_two_pow_sub_one {d : ℕ} (hd : 1 ≤ d) :
    (3 ∣ 2 ^ d - 1 ↔ Even d) ∧
    (∀ t : ℕ, 1 ≤ t → d = 2 * t → padicValNat 3 (2 ^ d - 1) = 1 + padicValNat 3 t) := by
  constructor
  · constructor
    · intro h3
      by_contra hne
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hne
      have h2k : 2 ^ d = 2 * 4 ^ k := by
        rw [hk, pow_add, pow_one, pow_mul, mul_comm _ 2]; norm_num
      have h4m : 4 ^ k % 3 = 1 := by simpa using Nat.pow_mod 4 k 3
      have h1_le : 1 ≤ 2 * 4 ^ k := by omega
      have h2m3 : 2 ^ d % 3 = 2 := by rw [h2k, Nat.mul_mod, h4m]
      have h1_le' : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      rcases h3 with ⟨q, hq⟩
      omega
    · rintro ⟨t, rfl⟩
      have h2m : 2 ^ (t + t) = 4 ^ t := by rw [← two_mul, pow_mul]; norm_num
      have h4m : 4 ^ t % 3 = 1 := by simpa using Nat.pow_mod 4 t 3
      have h4_le : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by decide)
      exact Nat.dvd_of_mod_eq_zero (by rw [h2m]; omega)
  · intro t ht rfl
    have h2m : 2 ^ (2 * t) = 4 ^ t := by rw [pow_mul]; norm_num
    rw [h2m]
    exact vlte_four_pow_sub_one_val t ht

/-! ## 2. Exact Valley Transition Equation & `3`-Adic Resonance Dichotomy -/

lemma vlte_padicValNat_add_eq_left {A B : ℕ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hlt : padicValNat 3 A < padicValNat 3 B) :
    padicValNat 3 (A + B) = padicValNat 3 A := by
  let v := padicValNat 3 A
  have hdA : 3 ^ v ∣ A := by dsimp [v]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 A
  have hdB : 3 ^ (v + 1) ∣ B := by
    have hv_lt : v + 1 ≤ padicValNat 3 B := hlt
    rw [Nat.padicValNat_def] at hv_lt
    exact (multiplicity_dvd_iff_le hB).mpr hv_lt
  have hndA : ¬ (3 ^ (v + 1) ∣ A) := fun h => by
    dsimp [v] at h
    rw [Nat.padicValNat_def] at h
    have hle := (multiplicity_dvd_iff_le hA).mp h
    have hv_eq : multiplicity 3 A = v := by dsimp [v]; rw [Nat.padicValNat_def]
    omega
  have hd_sum : 3 ^ v ∣ A + B := dvd_add hdA (dvd_trans (Nat.pow_dvd_pow 3 (by omega : v ≤ v + 1)) hdB)
  have hnd_sum : ¬ (3 ^ (v + 1) ∣ A + B) := fun h => hndA ((Nat.dvd_add_left hdB).mp h)
  have hne : A + B ≠ 0 := by omega
  have hge : v ≤ padicValNat 3 (A + B) := by
    rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le hne).mp hd_sum
  have hlt2 : padicValNat 3 (A + B) < v + 1 := by
    by_contra h2
    have hle' : v + 1 ≤ multiplicity 3 (A + B) := by rw [← Nat.padicValNat_def]; omega
    exact hnd_sum ((multiplicity_dvd_iff_le hne).mpr hle')
  omega

private lemma vlte_padicValNat3_three_pow (h : ℕ) : padicValNat 3 (3 ^ h) = h := by
  have hne : 3 ^ h ≠ 0 := by positivity
  have hd : 3 ^ h ∣ 3 ^ h := dvd_rfl
  have hnd : ¬ (3 ^ (h + 1) ∣ 3 ^ h) := fun hdv => by
    have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hdv
    omega
  have hge : h ≤ padicValNat 3 (3 ^ h) := by
    rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le hne).mp hd
  have hlt : padicValNat 3 (3 ^ h) < h + 1 := by
    by_contra h2
    have hle' : h + 1 ≤ multiplicity 3 (3 ^ h) := by rw [← Nat.padicValNat_def]; omega
    exact hnd ((multiplicity_dvd_iff_le hne).mpr hle')
  omega

lemma vlte_padicValNat_three_pow_mul {h n : ℕ} (hn : 1 ≤ n) :
    padicValNat 3 (3 ^ h * n) = h + padicValNat 3 n := by
  rw [vlte_padicValNat3_mul (by positivity) (by omega), vlte_padicValNat3_three_pow h]

/-- **Valley-to-Valley Transition Equation & `3`-Adic LTE Resonance (`Track 45C`):**
Along any primitive odd affine Syracuse cycle (`c` odd, `3 ∤ c`) strictly outside `x ≤ c`,
every valley transition satisfies `2^(d v + h (nextV v)) * u (nextV v) = 3^(h v) * u v + c * (2^(d v) - 1)`,
odd `d v` forces `3 ∤ u (nextV v)`, and `3 ∣ u (nextV v)` forces `Even (d v)` with exact
`3`-adic ultrametric resonance between `1 + v₃(d v / 2)` and `h v + v₃(u v)`. -/
theorem valley_transition_exact_equation_and_lte_resonance {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
      Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
      V.Nonempty ∧
      (∀ v ∈ V,
        1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
        2 ^ (d v + h (nextV v)) * u (nextV v) = 3 ^ h v * u v + c * (2 ^ d v - 1) ∧
        (¬ Even (d v) → u (nextV v) % 3 ≠ 0 ∧ padicValNat 3 (u (nextV v)) = 0) ∧
        (u (nextV v) % 3 = 0 →
          Even (d v) ∧
          min (h v + padicValNat 3 (u v)) (1 + padicValNat 3 (d v / 2)) ≤ padicValNat 3 (u (nextV v)) ∧
          (1 + padicValNat 3 (d v / 2) < h v + padicValNat 3 (u v) →
            padicValNat 3 (u (nextV v)) = 1 + padicValNat 3 (d v / 2)) ∧
          (h v + padicValNat 3 (u v) < 1 + padicValNat 3 (d v / 2) →
            padicValNat 3 (u (nextV v)) = h v + padicValNat 3 (u v)))) := by
  intro hm V
  rcases exact_valley_two_adic_factorisation_and_peak_coupling x a hp hgt with
    ⟨h, d, u, nextV, hbij, hneV, _, _, hv_all, _, _, _⟩
  have hcodd : c % 3 ≠ 0 := hp.2.2.1
  have hc1 : 1 ≤ c := hp.1
  refine ⟨h, d, u, nextV, hbij, hneV, fun v hv => ?_⟩
  have hsv := hv_all v hv
  have hnext := hv_all (nextV v) (hbij.1 hv)
  have h2d1 : 1 ≤ 2 ^ d v := Nat.one_le_pow (d v) 2 (by decide)
  have htrans : 2 ^ (d v + h (nextV v)) * u (nextV v) = 3 ^ h v * u v + c * (2 ^ d v - 1) := by
    calc 2 ^ (d v + h (nextV v)) * u (nextV v)
        = 2 ^ d v * (2 ^ h (nextV v) * u (nextV v)) := by rw [pow_add, mul_assoc]
      _ = 2 ^ d v * (x (nextV v) + c) := by rw [hnext.2.2.2.2.2.1]
      _ = (2 ^ d v * x (nextV v) + c) + c * (2 ^ d v - 1) := by zify [h2d1]; ring
      _ = 3 ^ h v * u v + c * (2 ^ d v - 1) := by rw [hsv.2.2.2.2.2.2.1]
  have hlte := padicValNat_three_two_pow_sub_one hsv.2.1
  have hodd_imp : ¬ Even (d v) → u (nextV v) % 3 ≠ 0 := fun hne hd3 => by
    have h3u : 3 ∣ u (nextV v) := Nat.dvd_of_mod_eq_zero hd3
    have h3lhs : 3 ∣ 2 ^ (d v + h (nextV v)) * u (nextV v) := dvd_mul_of_dvd_right h3u _
    have h3pow : 3 ∣ 3 ^ h v * u v :=
      dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
    have h3rhs : 3 ∣ c * (2 ^ d v - 1) := by
      rw [htrans] at h3lhs
      exact (Nat.dvd_add_right h3pow).mp h3lhs
    rcases (by decide : Nat.Prime 3).dvd_mul.mp h3rhs with h3c | h3d
    · rcases h3c with ⟨q, hq⟩; omega
    · exact hne (hlte.1.mp h3d)
  refine ⟨hsv.1, hsv.2.1, hsv.2.2.1, hsv.2.2.2.1, htrans,
    fun hne => ⟨hodd_imp hne, vlte_padicValNat3_zero_of_not_dvd fun hd => by rcases hd with ⟨q, hq⟩; exact hodd_imp hne (by omega)⟩,
    fun hmod3 => ?_⟩
  have hev : Even (d v) := by by_contra hne; exact hodd_imp hne hmod3
  obtain ⟨t, ht_eq⟩ := hev
  have hdt : d v = 2 * t := by omega
  have ht1 : 1 ≤ t := by have := hsv.2.1; omega
  have hdiv2 : d v / 2 = t := by omega
  have hv_d : padicValNat 3 (2 ^ d v - 1) = 1 + padicValNat 3 (d v / 2) := by
    rw [hdiv2]; exact hlte.2 t ht1 hdt
  have hv_c : padicValNat 3 c = 0 := vlte_padicValNat3_zero_of_not_dvd fun hd => by
    rcases hd with ⟨q, hq⟩; omega
  have h2d_pos : 0 < 2 ^ d v - 1 := by
    have : 2 ≤ 2 ^ d v := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hsv.2.1)
    omega
  have hv_cd : padicValNat 3 (c * (2 ^ d v - 1)) = 1 + padicValNat 3 (d v / 2) := by
    rw [vlte_padicValNat3_mul (by omega : c ≠ 0) h2d_pos.ne', hv_c, zero_add, hv_d]
  have hv_left : padicValNat 3 (2 ^ (d v + h (nextV v)) * u (nextV v)) = padicValNat 3 (u (nextV v)) := by
    have hnot3 : ¬ 3 ∣ 2 ^ (d v + h (nextV v)) := fun hdvd => by
      have : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow hdvd
      omega
    rw [vlte_padicValNat3_mul (by positivity) (by have := hnext.2.2.1; omega),
      vlte_padicValNat3_zero_of_not_dvd hnot3, zero_add]
  have hv_3u : padicValNat 3 (3 ^ h v * u v) = h v + padicValNat 3 (u v) :=
    vlte_padicValNat_three_pow_mul hsv.2.2.1
  have h3u_ne : 3 ^ h v * u v ≠ 0 := by have := hsv.2.2.1; positivity
  have hcd_ne : c * (2 ^ d v - 1) ≠ 0 := Nat.mul_ne_zero (by omega) h2d_pos.ne'
  have hmin : min (h v + padicValNat 3 (u v)) (1 + padicValNat 3 (d v / 2)) ≤
      padicValNat 3 (u (nextV v)) := by
    let k := min (h v + padicValNat 3 (u v)) (1 + padicValNat 3 (d v / 2))
    have hd1 : 3 ^ k ∣ 3 ^ h v * u v := by
      have hk1 : k ≤ h v + padicValNat 3 (u v) := min_le_left _ _
      rw [← hv_3u, Nat.padicValNat_def] at hk1
      exact (multiplicity_dvd_iff_le h3u_ne).mpr hk1
    have hd2 : 3 ^ k ∣ c * (2 ^ d v - 1) := by
      have hk2 : k ≤ 1 + padicValNat 3 (d v / 2) := min_le_right _ _
      rw [← hv_cd, Nat.padicValNat_def] at hk2
      exact (multiplicity_dvd_iff_le hcd_ne).mpr hk2
    have hlhs_ne : 2 ^ (d v + h (nextV v)) * u (nextV v) ≠ 0 := by have := hnext.2.2.1; positivity
    have hds : 3 ^ k ∣ 2 ^ (d v + h (nextV v)) * u (nextV v) := by
      rw [htrans]; exact dvd_add hd1 hd2
    rw [← hv_left]
    conv_rhs => rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le hlhs_ne).mp hds
  refine ⟨⟨t, ht_eq⟩, hmin, fun hlt1 => ?_, fun hlt2 => ?_⟩
  · rw [← hv_left, htrans, add_comm]
    exact (vlte_padicValNat_add_eq_left hcd_ne h3u_ne (by omega)).trans hv_cd
  · rw [← hv_left, htrans]
    exact (vlte_padicValNat_add_eq_left h3u_ne hcd_ne (by omega)).trans hv_3u

/-! ## 3. Exact Compressed Product Identity & `c = 1` Unconditional Baker Lower Bound -/

/-- **Exact Compressed Valley Product Identity & `c = 1` Baker Bound (`Track 45C`):**
Over the valley bijection `nextV`, every primitive cycle satisfies
`∏ v ∈ V, (1 + c * (2^(d v) - 1) / (3^(h v) * u v)) = 2^P / 3^m`.
When `c = 1` with `∀ t, x_min ≤ x t` (`2 ≤ x_min`), this yields
`2^P / 3^m ≤ (1 + 1 / x_min)^|V|` and the unconditional Wu-Baker bound
`(x_min : ℝ) ≤ C₉ * |V| * P^9`. -/
theorem valley_compressed_product_identity_and_c1_baker_bound {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t) :
    let hm := hp.2.2.2.1
    let V : Finset (Fin m) := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
      Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
      V.Nonempty ∧
      (∏ v ∈ V, (1 + ((c : ℝ) * ((2 : ℝ) ^ d v - 1)) / ((3 : ℝ) ^ h v * (u v : ℝ))) =
        (2 : ℝ) ^ P / (3 : ℝ) ^ m) ∧
      (c = 1 → ∀ x_min : ℕ, 1 ≤ x_min → (∀ t : Fin m, x_min ≤ x t) →
        (2 : ℝ) ^ P / (3 : ℝ) ^ m ≤ (1 + (1 : ℝ) / (x_min : ℝ)) ^ V.card ∧
        ∃ C₉ : ℝ, 0 < C₉ ∧ HasTwoLogMeasure 9 C₉ ∧
          (x_min : ℝ) ≤ C₉ * (V.card : ℝ) * (P : ℝ) ^ 9) := by
  intro hm V P
  rcases exact_valley_two_adic_factorisation_and_peak_coupling x a hp hgt with
    ⟨h, d, u, nextV, hbij, hneV, hsum_h, hsum_hd, hv_all, _, _, _⟩
  have hprod_id :
      ∏ v ∈ V, (1 + ((c : ℝ) * ((2 : ℝ) ^ d v - 1)) / ((3 : ℝ) ^ h v * (u v : ℝ))) =
      (2 : ℝ) ^ P / (3 : ℝ) ^ m := by
    have hfac : ∀ v ∈ V,
        (1 + ((c : ℝ) * ((2 : ℝ) ^ d v - 1)) / ((3 : ℝ) ^ h v * (u v : ℝ))) =
        ((2 : ℝ) ^ (d v + h (nextV v)) * (u (nextV v) : ℝ)) / ((3 : ℝ) ^ h v * (u v : ℝ)) := by
      intro v hv
      have hsv := hv_all v hv
      have hnext := hv_all (nextV v) (hbij.1 hv)
      have h2d1 : 1 ≤ 2 ^ d v := Nat.one_le_pow (d v) 2 (by decide)
      have htrans_nat : 2 ^ (d v + h (nextV v)) * u (nextV v) = 3 ^ h v * u v + c * (2 ^ d v - 1) := by
        calc 2 ^ (d v + h (nextV v)) * u (nextV v)
            = 2 ^ d v * (2 ^ h (nextV v) * u (nextV v)) := by rw [pow_add, mul_assoc]
          _ = 2 ^ d v * (x (nextV v) + c) := by rw [hnext.2.2.2.2.2.1]
          _ = (2 ^ d v * x (nextV v) + c) + c * (2 ^ d v - 1) := by zify [h2d1]; ring
          _ = 3 ^ h v * u v + c * (2 ^ d v - 1) := by rw [hsv.2.2.2.2.2.2.1]
      have htrans_R : (2 : ℝ) ^ (d v + h (nextV v)) * (u (nextV v) : ℝ) =
          (3 : ℝ) ^ h v * (u v : ℝ) + (c : ℝ) * ((2 : ℝ) ^ d v - 1) := by
        have hcast := congrArg (Nat.cast (R := ℝ)) htrans_nat
        push_cast [h2d1] at hcast
        exact hcast
      have hu_pos : (0 : ℝ) < (3 : ℝ) ^ h v * (u v : ℝ) := by
        have : (1 : ℝ) ≤ (u v : ℝ) := by exact_mod_cast hsv.2.2.1
        positivity
      have hu_ne : (u v : ℝ) ≠ 0 := by exact_mod_cast (by have := hsv.2.2.1; omega : u v ≠ 0)
      rw [htrans_R]
      field_simp [hu_pos.ne', hu_ne]
    rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib]
    have hnum : (∏ v ∈ V, ((2 : ℝ) ^ (d v + h (nextV v)) * (u (nextV v) : ℝ))) =
        (2 : ℝ) ^ P * ∏ v ∈ V, (u v : ℝ) := by
      rw [Finset.prod_mul_distrib]
      have hpow_add : (∏ v ∈ V, (2 : ℝ) ^ (d v + h (nextV v))) =
          (∏ v ∈ V, (2 : ℝ) ^ d v) * ∏ v ∈ V, (2 : ℝ) ^ h (nextV v) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun v _ => pow_add (2 : ℝ) (d v) (h (nextV v))
      have hperm2 : ∏ v ∈ V, (2 : ℝ) ^ h (nextV v) = ∏ v ∈ V, (2 : ℝ) ^ h v :=
        Finset.prod_bij (fun v _ => nextV v) (fun v hv => hbij.1 hv)
          (fun _ hv1 _ hv2 heq => hbij.2.1 hv1 hv2 heq)
          (fun w hw => let ⟨a, ha, he⟩ := hbij.2.2 hw; ⟨a, ha, he⟩) (fun _ _ => rfl)
      have hpermu : ∏ v ∈ V, (u (nextV v) : ℝ) = ∏ v ∈ V, (u v : ℝ) :=
        Finset.prod_bij (fun v _ => nextV v) (fun v hv => hbij.1 hv)
          (fun _ hv1 _ hv2 heq => hbij.2.1 hv1 hv2 heq)
          (fun w hw => let ⟨a, ha, he⟩ := hbij.2.2 hw; ⟨a, ha, he⟩) (fun _ _ => rfl)
      have h2sum : (∏ v ∈ V, (2 : ℝ) ^ d v) * ∏ v ∈ V, (2 : ℝ) ^ h v = (2 : ℝ) ^ P := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add,
          ← Finset.sum_add_distrib]
        have hhd : ∑ v ∈ V, (d v + h v) = P := by simpa [add_comm] using hsum_hd
        rw [hhd]
      rw [hpow_add, hperm2, hpermu, h2sum]
    have hden : (∏ v ∈ V, ((3 : ℝ) ^ h v * (u v : ℝ))) =
        (3 : ℝ) ^ m * ∏ v ∈ V, (u v : ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_h]
    have hu_prod_pos : (0 : ℝ) < ∏ v ∈ V, (u v : ℝ) :=
      Finset.prod_pos fun v hv => by exact_mod_cast (hv_all v hv).2.2.1
    rw [hnum, hden]
    field_simp [hu_prod_pos.ne']
  refine ⟨h, d, u, nextV, hbij, hneV, hprod_id, fun hc1 x_min hxmin1 hxmin => ?_⟩
  have hterm_ub : ∀ v ∈ V,
      1 + ((c : ℝ) * ((2 : ℝ) ^ d v - 1)) / ((3 : ℝ) ^ h v * (u v : ℝ)) ≤
      1 + (1 : ℝ) / (x_min : ℝ) := fun v hv => by
    have hsv := hv_all v hv
    have hnext_le : x_min ≤ x (nextV v) := hxmin (nextV v)
    have hxm_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast (by omega : 0 < x_min)
    have hx_pos : (0 : ℝ) < (x (nextV v) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by omega : 0 < x_min) hnext_le)
    have h3u_eq : (3 : ℝ) ^ h v * (u v : ℝ) = (2 : ℝ) ^ d v * (x (nextV v) : ℝ) + 1 := by
      have hc1_eq : 3 ^ h v * u v = 2 ^ d v * x (nextV v) + 1 := by
        simpa [hc1] using hsv.2.2.2.2.2.2.1.symm
      exact_mod_cast hc1_eq
    have hfac_eq : 1 + ((c : ℝ) * ((2 : ℝ) ^ d v - 1)) / ((3 : ℝ) ^ h v * (u v : ℝ)) =
        (2 : ℝ) ^ d v * ((x (nextV v) : ℝ) + 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + 1) := by
      rw [hc1, Nat.cast_one, one_mul, h3u_eq]
      field_simp [(by positivity : (2 : ℝ) ^ d v * (x (nextV v) : ℝ) + 1 ≠ 0)]
      ring
    have hdiv_le : (2 : ℝ) ^ d v * ((x (nextV v) : ℝ) + 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + 1) ≤
        (2 : ℝ) ^ d v * ((x (nextV v) : ℝ) + 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hsimp : (2 : ℝ) ^ d v * ((x (nextV v) : ℝ) + 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ)) =
        1 + (1 : ℝ) / (x (nextV v) : ℝ) := by
      field_simp [(by positivity : (2 : ℝ) ^ d v ≠ 0), hx_pos.ne']
    have hmin_le : (1 : ℝ) / (x (nextV v) : ℝ) ≤ (1 : ℝ) / (x_min : ℝ) :=
      one_div_le_one_div_of_le hxm_pos (by exact_mod_cast hnext_le)
    linarith only [hfac_eq, hdiv_le, hsimp, hmin_le]
  have hterm_gt1 : ∀ v ∈ V,
      1 < 1 + ((c : ℝ) * ((2 : ℝ) ^ d v - 1)) / ((3 : ℝ) ^ h v * (u v : ℝ)) := fun v hv => by
    have hsv := hv_all v hv
    have h2d_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ d v := by
      exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hsv.2.1)
    have hc_pos : (0 : ℝ) < (c : ℝ) := by rw [hc1]; norm_num
    have hnum_pos : 0 < (c : ℝ) * ((2 : ℝ) ^ d v - 1) := mul_pos hc_pos (by linarith only [h2d_ge2])
    have hu_pos : (0 : ℝ) < (3 : ℝ) ^ h v * (u v : ℝ) := by
      have : (1 : ℝ) ≤ (u v : ℝ) := by exact_mod_cast hsv.2.2.1
      positivity
    linarith only [div_pos hnum_pos hu_pos]
  have hprod_le : (2 : ℝ) ^ P / (3 : ℝ) ^ m ≤ (1 + (1 : ℝ) / (x_min : ℝ)) ^ V.card := by
    rw [← hprod_id]
    have hle_prod : ∀ s : Finset (Fin m), s ⊆ V →
        ∏ v ∈ s, (1 + ((c : ℝ) * ((2 : ℝ) ^ d v - 1)) / ((3 : ℝ) ^ h v * (u v : ℝ))) ≤
        ∏ _v ∈ s, (1 + (1 : ℝ) / (x_min : ℝ)) := fun s hs => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have haV : a ∈ V := hs (Finset.mem_insert_self a s)
          have hsV : s ⊆ V := fun z hz => hs (Finset.mem_insert_of_mem hz)
          exact mul_le_mul (hterm_ub a haV) (ih hsV)
            (Finset.prod_nonneg fun z hz => by linarith only [hterm_gt1 z (hsV hz)]) (by positivity)
    calc ∏ v ∈ V, (1 + ((c : ℝ) * ((2 : ℝ) ^ d v - 1)) / ((3 : ℝ) ^ h v * (u v : ℝ)))
        ≤ ∏ _v ∈ V, (1 + (1 : ℝ) / (x_min : ℝ)) := hle_prod V Finset.Subset.rfl
      _ = (1 + (1 : ℝ) / (x_min : ℝ)) ^ V.card := by rw [Finset.prod_const]
  have hprod_gt1 : 1 < (2 : ℝ) ^ P / (3 : ℝ) ^ m := by
    rw [← hprod_id]
    rcases hneV with ⟨v₀, hv₀⟩
    have hlt_v0 := hterm_gt1 v₀ hv₀
    have hrest_ge1 : 1 ≤ ∏ v ∈ V.erase v₀,
        (1 + ((c : ℝ) * ((2 : ℝ) ^ d v - 1)) / ((3 : ℝ) ^ h v * (u v : ℝ))) := by
      have hge1 : ∀ s : Finset (Fin m), s ⊆ V →
          1 ≤ ∏ v ∈ s, (1 + ((c : ℝ) * ((2 : ℝ) ^ d v - 1)) / ((3 : ℝ) ^ h v * (u v : ℝ))) := fun s hs => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            have haV : a ∈ V := hs (Finset.mem_insert_self a s)
            have hsV : s ⊆ V := fun z hz => hs (Finset.mem_insert_of_mem hz)
            have h1a : 1 ≤ 1 + ((c : ℝ) * ((2 : ℝ) ^ d a - 1)) / ((3 : ℝ) ^ h a * (u a : ℝ)) :=
              le_of_lt (hterm_gt1 a haV)
            nlinarith only [h1a, ih hsV]
      exact hge1 (V.erase v₀) (Finset.erase_subset _ _)
    rw [← Finset.mul_prod_erase V _ hv₀]
    nlinarith only [hlt_v0, hrest_ge1]
  obtain ⟨C₉, hκ9, hC9_pos, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  refine ⟨hprod_le, C₉, hC9_pos, ⟨hκ9, hC9_pos, hmeas⟩, ?_⟩
  have hm1 : 1 ≤ m := hm
  have hmP : m ≤ P := by
    have ha1 : ∀ t : Fin m, 1 ≤ a t := fun t => (hp.2.2.2.2.2.1 t).1
    calc m = ∑ _t ∈ (Finset.univ : Finset (Fin m)), 1 := by simp
      _ ≤ ∑ t ∈ (Finset.univ : Finset (Fin m)), a t := Finset.sum_le_sum fun t _ => ha1 t
  have hP1 : 1 ≤ P := le_trans hm1 hmP
  have hdiff_pos : 0 < (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
    have hlog_pos : 0 < Real.log ((2 : ℝ) ^ P / (3 : ℝ) ^ m) := Real.log_pos hprod_gt1
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog_pos
    exact hlog_pos
  have hwu := hmeas P m hP1 hmP
  rw [abs_of_pos hdiff_pos] at hwu
  have hdiff_eq : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 = Real.log ((2 : ℝ) ^ P / (3 : ℝ) ^ m) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hxm_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast (by omega : 0 < x_min)
  have hlog_ub : Real.log ((2 : ℝ) ^ P / (3 : ℝ) ^ m) ≤ (V.card : ℝ) / (x_min : ℝ) := by
    have h1x_pos : (0 : ℝ) < 1 + (1 : ℝ) / (x_min : ℝ) := by positivity
    calc Real.log ((2 : ℝ) ^ P / (3 : ℝ) ^ m)
        ≤ Real.log ((1 + (1 : ℝ) / (x_min : ℝ)) ^ V.card) := Real.log_le_log (by positivity) hprod_le
      _ = (V.card : ℝ) * Real.log (1 + (1 : ℝ) / (x_min : ℝ)) := Real.log_pow _ _
      _ ≤ (V.card : ℝ) * ((1 + (1 : ℝ) / (x_min : ℝ)) - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h1x_pos) (Nat.cast_nonneg _)
      _ = (V.card : ℝ) / (x_min : ℝ) := by ring
  have hlow : 1 ≤ ((V.card : ℝ) / (x_min : ℝ)) * (C₉ * (P : ℝ) ^ (9 : ℝ)) := by
    have hle1 : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (V.card : ℝ) / (x_min : ℝ) := by
      rw [hdiff_eq]; exact hlog_ub
    exact hwu.trans (mul_le_mul_of_nonneg_right hle1 (by positivity))
  have hr9 : (P : ℝ) ^ (9 : ℝ) = (P : ℝ) ^ (9 : ℕ) := by norm_cast
  rw [hr9] at hlow
  exact (one_le_div hxm_pos).mp (by
    calc (1 : ℝ) ≤ ((V.card : ℝ) / (x_min : ℝ)) * (C₉ * (P : ℝ) ^ (9 : ℕ)) := hlow
      _ = (C₉ * (V.card : ℝ) * (P : ℝ) ^ (9 : ℕ)) / (x_min : ℝ) := by ring)

/-! ## 4. Certified `F1` (`3x - 1`) & `F2` (`3x + 5`, `3x + 13`) Foil Separation -/

private def vlte_f1_x : Fin 2 → ℕ := ![5, 7]
private def vlte_f1_a : Fin 2 → ℕ := ![1, 2]

private def vlte_f2_5_x : Fin 3 → ℕ := ![19, 31, 49]
private def vlte_f2_5_a : Fin 3 → ℕ := ![1, 1, 3]

private def vlte_f2_13_x : Fin 15 → ℕ :=
  ![131, 203, 311, 473, 179, 275, 419, 635, 959, 1445, 1087, 1637, 1231, 1853, 1393]

private def vlte_f2_13_a : Fin 15 → ℕ :=
  ![1, 1, 1, 3, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 5]

/-- **Certified `F1` (`3x - 1`, `m = 2`) & `F2` (`3x + 5`, `m = 3`; `3x + 13`, `m = 15`) Foil Separation (`Track 45C`):**
Separates `c = 1` from `F1` (`2^P / 3^m = 8/9 < 1`) and `F2` (where both `3x + 5` and `3x + 13`
violate `(2^P / 3^m) ≤ (1 + 1 / x_min)^|V|`). -/
theorem f1_and_f2_violate_c1_valley_compressed_bound :
    (∃ (x1 a1 : Fin 2 → ℕ), Function.Injective x1 ∧
      (∀ t : Fin 2, 2 ^ (a1 t) * x1 ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ = 3 * x1 t - 1) ∧
      (2 : ℝ) ^ (∑ t : Fin 2, a1 t) / (3 : ℝ) ^ 2 < 1) ∧
    (∃ (x5 a5 : Fin 3 → ℕ) (hp5 : IsPrimitiveAffineSyracuseCycle 5 3 x5 a5),
      (∀ t : Fin 3, 5 < x5 t) ∧
      (∀ t : Fin 3, 19 ≤ x5 t) ∧
      (cycleValleys hp5.2.2.2.1 a5).card = 1 ∧
      (1 + (1 : ℝ) / (19 : ℝ)) ^ 1 < (2 : ℝ) ^ (∑ t : Fin 3, a5 t) / (3 : ℝ) ^ 3) ∧
    (∃ (x13 a13 : Fin 15 → ℕ) (hp13 : IsPrimitiveAffineSyracuseCycle 13 15 x13 a13),
      (∀ t : Fin 15, 13 < x13 t) ∧
      (∀ t : Fin 15, 131 ≤ x13 t) ∧
      (cycleValleys hp13.2.2.2.1 a13).card = 5 ∧
      (1 + (1 : ℝ) / (131 : ℝ)) ^ 5 < (2 : ℝ) ^ (∑ t : Fin 15, a13 t) / (3 : ℝ) ^ 15) := by
  have hf1 : Function.Injective vlte_f1_x ∧
      (∀ t : Fin 2, 2 ^ (vlte_f1_a t) * vlte_f1_x ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ = 3 * vlte_f1_x t - 1) ∧
      (2 : ℝ) ^ (∑ t : Fin 2, vlte_f1_a t) / (3 : ℝ) ^ 2 < 1 := by
    refine ⟨by decide, by decide, ?_⟩
    have hP3 : ∑ t : Fin 2, vlte_f1_a t = 3 := by decide
    rw [hP3]; norm_num
  have hp5 : IsPrimitiveAffineSyracuseCycle 5 3 vlte_f2_5_x vlte_f2_5_a :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hV5_1 : (cycleValleys hp5.2.2.2.1 vlte_f2_5_a).card = 1 := by
    change (cycleValleys (by decide : 1 ≤ 3) vlte_f2_5_a).card = 1; decide
  have hviol5 : (1 + (1 : ℝ) / (19 : ℝ)) ^ 1 < (2 : ℝ) ^ (∑ t : Fin 3, vlte_f2_5_a t) / (3 : ℝ) ^ 3 := by
    have hP5 : ∑ t : Fin 3, vlte_f2_5_a t = 5 := by decide
    rw [hP5]; norm_num
  have hp13 : IsPrimitiveAffineSyracuseCycle 13 15 vlte_f2_13_x vlte_f2_13_a :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hV13_5 : (cycleValleys hp13.2.2.2.1 vlte_f2_13_a).card = 5 := by
    change (cycleValleys (by decide : 1 ≤ 15) vlte_f2_13_a).card = 5; decide
  have hviol13 : (1 + (1 : ℝ) / (131 : ℝ)) ^ 5 < (2 : ℝ) ^ (∑ t : Fin 15, vlte_f2_13_a t) / (3 : ℝ) ^ 15 := by
    have hP24 : ∑ t : Fin 15, vlte_f2_13_a t = 24 := by decide
    rw [hP24]
    have hrat : (1 + (1 : ℝ) / (131 : ℝ)) ^ 5 = (132 : ℝ) ^ 5 / (131 : ℝ) ^ 5 := by ring
    rw [hrat, div_lt_div_iff₀ (by positivity) (by positivity)]
    norm_num
  exact ⟨⟨vlte_f1_x, vlte_f1_a, hf1⟩, ⟨vlte_f2_5_x, vlte_f2_5_a, hp5, by decide, by decide, hV5_1, hviol5⟩,
    ⟨vlte_f2_13_x, vlte_f2_13_a, hp13, by decide, by decide, hV13_5, hviol13⟩⟩

end CollatzAnalytic.ValleyLTEResonanceAndCompressedProductCore

-- APAF Bioinformatics | ValleyLTEResonanceAndCompressedProductCore.lean | Approved | 2026-12-13