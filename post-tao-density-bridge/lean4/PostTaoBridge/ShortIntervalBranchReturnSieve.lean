/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.PrimeFin
import PostTaoBridge.SubQuinticNecklaceCollapse
import PostTaoBridge.DirichletOrbitMultiPrimeProbe

/-!
# Campaign 4 Pillar 1: Short-Interval Branch-Return Sieve & `abc` / `F1` Radical Barriers

Formalises Pillar 1 (Declarations 1–6) of Campaign 4:
1. **`global_cycle_abc_collapses_to_denom_radical`:**
   On any Collatz shortcut cycle equation `3^m * x₀ + C_short = 2^S * x₀`, the common seed
   `x₀` factors out (`gcd(3^m * x₀, (2^S - 3^m) * x₀) = x₀`), collapsing the primitive `abc`
   triple to `3^m + (2^S - 3^m) = 2^S` and `primeRadical ((2^S - 3^m) * 3^m * 2^S) ≤ 6 * primeRadical (2^S - 3^m)`.
2. **`squarefree_d65_and_f1_step_abc_insufficiency_barrier`:**
   Reuses `convergent_denom_65_485_prime_obstruction` to certify `Squarefree (2^65 - 3^41)` and
   `primeRadical (2^65 - 3^41) = 2^65 - 3^41`, paired with `coupled_biradix_tight_carry_phantom_evader65`
   and kernel verification that `3 * x_t < primeRadical (2^k_t * x_{t+1} * (3 * x_t))` along all
   `7` odd steps `[17, 25, 37, 55, 41, 61, 91]` of the `3x - 1` foil `F1`.
3. **`short_interval_seed_to_parity_word_injective`:**
   Proves `Set.InjOn (shortcutItinerary S) (Set.Icc 1 X)` for every `X ≤ 2^S` and exact image
   cardinality `((Finset.Icc L₀ X).image (shortcutItinerary S)).card = (Finset.Icc L₀ X).card`.
4. **`prefix_branch_dyadic_affine_progression`:**
   Proves prefix-word invariance `shortcutItinerary H (r + 2^H * u) = shortcutItinerary H r`
   and the exact affine branch progression
   `T^H(r + 2^H * u) = T^H(r) + 3^(wordOnes (shortcutItinerary H r)) * u`.
5. **`short_interval_affine_preimage_nonintersection_iff_no_cycle`:**
   Equivalence between cycle exclusion on `[L₀, X]` (`1 ≤ L₀`, `X ≤ 2^S`, `H ≤ S`) and empty
   intersection of each `r < 2^H` affine progression with `(S - H)`-step cycle return preimages,
   together with prime-power congruence obstruction modulo `∏ q ∈ P, q ^ (e q) ∣ (2^S - 3^m)`.
6. **`lock_a_branch_equidistribution_implies_tier3a`:**
   Connects `HasTwoLogMeasure 5 C₅` (`sub_sextic_necklace_count_under_kappa5`) and an explicit
   unbounded-GPF hypothesis (`∀ B, ∃ S₀, ...`) with short-interval affine-branch cancellation
   to force finitely many non-trivial shortcut cycles above `2^71`.
-/

namespace PostTaoBridge.ShortIntervalBranchReturnSieve

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.GeomCycleParameterExplosion
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.ConditionalCycleFiniteness
open PostTaoBridge.SubQuinticNecklaceCollapse
open PostTaoBridge.DirichletOrbitMultiPrimeProbe

/-! ## 1. Global Cycle `abc` Radical Collapse & `d65` / `F1` Sufficiency Barriers -/

private lemma coprime_three_pow_sub (S m : ℕ) (hlt : 3 ^ m < 2 ^ S) :
    Nat.Coprime (3 ^ m) (2 ^ S - 3 ^ m) := by
  have hsum : 3 ^ m + (2 ^ S - 3 ^ m) = 2 ^ S := Nat.add_sub_cancel' hlt.le
  have hc32 : Nat.Coprime (3 ^ m) (2 ^ S) := Nat.Coprime.pow m S (by decide)
  refine Nat.coprime_iff_gcd_eq_one.mpr ?_
  have hd : Nat.gcd (3 ^ m) (2 ^ S - 3 ^ m) ∣ 2 ^ S := by
    calc Nat.gcd (3 ^ m) (2 ^ S - 3 ^ m)
        ∣ 3 ^ m + (2 ^ S - 3 ^ m) := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      _ = 2 ^ S := hsum
  have hg : Nat.gcd (3 ^ m) (2 ^ S - 3 ^ m) ∣ Nat.gcd (3 ^ m) (2 ^ S) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd
  rw [hc32.gcd_eq_one] at hg
  exact Nat.eq_one_of_dvd_one hg

private lemma primeRadical_mul_le' {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    primeRadical (a * b) ≤ primeRadical a * primeRadical b := by
  unfold primeRadical
  have hsub : (a * b).primeFactors ⊆ a.primeFactors ∪ b.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rcases hp.1.dvd_mul.mp hp.2.1 with hpa | hpb
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp.1, hpa, by omega⟩)
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp.1, hpb, by omega⟩)
  have h1 : (∏ p ∈ (a * b).primeFactors, p) ≤ ∏ p ∈ (a.primeFactors ∪ b.primeFactors), p :=
    Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => by
      rw [Finset.mem_union, Nat.mem_primeFactors, Nat.mem_primeFactors] at hp
      rcases hp with ⟨hp', _, _⟩ | ⟨hp', _, _⟩ <;> exact hp'.pos
  have h2 : (∏ p ∈ (a.primeFactors ∪ b.primeFactors), p) ≤
      (∏ p ∈ a.primeFactors, p) * ∏ p ∈ b.primeFactors, p := by
    calc (∏ p ∈ (a.primeFactors ∪ b.primeFactors), p)
        = (∏ p ∈ a.primeFactors, p) * ∏ p ∈ (b.primeFactors \ a.primeFactors), p := by
            rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_self_eq_union]
      _ ≤ (∏ p ∈ a.primeFactors, p) * ∏ p ∈ b.primeFactors, p := by
            refine Nat.mul_le_mul_left _ ?_
            exact Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset fun p hp _ =>
              (Nat.prime_of_mem_primeFactors hp).pos
  exact h1.trans h2

private lemma primeRadical_prime_pow_le (p k : ℕ) (hp : p.Prime) :
    primeRadical (p ^ k) ≤ p := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [primeRadical]; exact hp.pos
  · unfold primeRadical
    rw [Nat.primeFactors_prime_pow hk hp]
    simp

/-- **Declaration 1 (`global_cycle_abc_collapses_to_denom_radical`):**
Along any cycle equation `3^m * x₀ + C_short = 2^S * x₀` with `3^m < 2^S` and `1 ≤ x₀`, the
common factor `x₀` cancels identically (`gcd(3^m * x₀, (2^S - 3^m) * x₀) = x₀`), collapsing
the triple to `3^m + (2^S - 3^m) = 2^S` with `primeRadical ((2^S - 3^m) * 3^m * 2^S) ≤ 6 * primeRadical (2^S - 3^m)`. -/
theorem global_cycle_abc_collapses_to_denom_radical (S m x₀ C_short : ℕ)
    (_hx₀ : 1 ≤ x₀) (hlt : 3 ^ m < 2 ^ S) (heq : 3 ^ m * x₀ + C_short = 2 ^ S * x₀) :
    Nat.gcd (3 ^ m * x₀) ((2 ^ S - 3 ^ m) * x₀) = x₀ ∧
      C_short = (2 ^ S - 3 ^ m) * x₀ ∧
      3 ^ m + (2 ^ S - 3 ^ m) = 2 ^ S ∧
      Nat.Coprime (3 ^ m) (2 ^ S - 3 ^ m) ∧
      primeRadical ((2 ^ S - 3 ^ m) * 3 ^ m * 2 ^ S) ≤ 6 * primeRadical (2 ^ S - 3 ^ m) := by
  have hcop := coprime_three_pow_sub S m hlt
  have hgcd : Nat.gcd (3 ^ m * x₀) ((2 ^ S - 3 ^ m) * x₀) = x₀ := by
    rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
  have hC : C_short = (2 ^ S - 3 ^ m) * x₀ := by
    have hmul : (2 ^ S - 3 ^ m) * x₀ = 2 ^ S * x₀ - 3 ^ m * x₀ := Nat.sub_mul _ _ _
    omega
  have hsum : 3 ^ m + (2 ^ S - 3 ^ m) = 2 ^ S := Nat.add_sub_cancel' hlt.le
  have hD_pos : 1 ≤ 2 ^ S - 3 ^ m := Nat.sub_pos_of_lt hlt
  have h3_pos : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
  have h2_pos : 1 ≤ 2 ^ S := Nat.one_le_pow _ _ (by decide)
  have hrad : primeRadical ((2 ^ S - 3 ^ m) * 3 ^ m * 2 ^ S) ≤ 6 * primeRadical (2 ^ S - 3 ^ m) := by
    have h1 := primeRadical_mul_le' (Nat.mul_pos hD_pos h3_pos) h2_pos
    have h2 := primeRadical_mul_le' hD_pos h3_pos
    have h3 := primeRadical_prime_pow_le 3 m Nat.prime_three
    have h4 := primeRadical_prime_pow_le 2 S Nat.prime_two
    nlinarith
  exact ⟨hgcd, hC, hsum, hcop, hrad⟩

private lemma squarefree_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b)
    (ha : Squarefree a) (hb : Squarefree b) : Squarefree (a * b) := by
  rw [Nat.squarefree_iff_prime_squarefree] at ha hb ⊢
  intro p hp hdvd
  have hpd : p ∣ a * b := dvd_trans (dvd_mul_left p p) hdvd
  rcases hp.dvd_mul.mp hpd with hpa | hpb
  · have hnotb : ¬ p ∣ b := fun h => by
      have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa h
      rw [hcop.gcd_eq_one] at h1
      exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
    have hcop_pb : Nat.Coprime (p * p) b := by
      have hcp := hp.coprime_iff_not_dvd.mpr hnotb
      exact hcp.mul_left hcp
    exact ha p hp (hcop_pb.dvd_of_dvd_mul_right hdvd)
  · have hnota : ¬ p ∣ a := fun h => by
      have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd h hpb
      rw [hcop.gcd_eq_one] at h1
      exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
    have hcop_pa : Nat.Coprime (p * p) a := by
      have hcp := hp.coprime_iff_not_dvd.mpr hnota
      exact hcp.mul_left hcp
    exact hb p hp (hcop_pa.dvd_of_dvd_mul_left hdvd)

private lemma primeRadical_eq_self_of_squarefree {n : ℕ} (_hn : 1 ≤ n) (hsq : Squarefree n) :
    primeRadical n = n := by
  unfold primeRadical
  exact Nat.prod_primeFactors_of_squarefree hsq

private lemma prod_primes_le_primeRadical {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ∣ n) : (∏ p ∈ S, p) ≤ primeRadical n := by
  unfold primeRadical
  have hsub : S ⊆ n.primeFactors := by
    intro p hp
    have ⟨hpr, hd⟩ := hS p hp
    exact Nat.mem_primeFactors.mpr ⟨hpr, hd, by omega⟩
  exact Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
    (Nat.prime_of_mem_primeFactors hp).pos

/-- **Declaration 2 (`squarefree_d65_and_f1_step_abc_insufficiency_barrier`):**
Certifies:
(a) `Squarefree (2^65 - 3^41)` and `primeRadical (2^65 - 3^41) = 2^65 - 3^41` from
    `convergent_denom_65_485_prime_obstruction`;
(b) the `(65, 41)` non-integer tight-carry phantom witness `coupled_biradix_tight_carry_phantom_evader65`;
(c) along all `7` odd steps `[17, 25, 37, 55, 41, 61, 91]` of the `3x - 1` foil `F1`,
    `3 * x_t - 1 = 2^k_t * x_{t+1}` and `3 * x_t < primeRadical (2^k_t * x_{t+1} * (3 * x_t))`. -/
theorem squarefree_d65_and_f1_step_abc_insufficiency_barrier :
    Squarefree (2 ^ 65 - 3 ^ 41) ∧
      primeRadical (2 ^ 65 - 3 ^ 41) = 2 ^ 65 - 3 ^ 41 ∧
      ((∀ t : Fin 41, (3 : ℚ) * x65 t + 1 =
          (2 : ℚ) ^ (ks65.getD t.1 0) * x65 ⟨(t.1 + 1) % 41, Nat.mod_lt _ (by decide)⟩) ∧
        (¬ ∃ m : ℤ, x65 0 = m)) ∧
      ((3 * 17 - 1 = 2 ^ 1 * 25 ∧ 3 * 17 < primeRadical (2 ^ 1 * 25 * (3 * 17))) ∧
       (3 * 25 - 1 = 2 ^ 1 * 37 ∧ 3 * 25 < primeRadical (2 ^ 1 * 37 * (3 * 25))) ∧
       (3 * 37 - 1 = 2 ^ 1 * 55 ∧ 3 * 37 < primeRadical (2 ^ 1 * 55 * (3 * 37))) ∧
       (3 * 55 - 1 = 2 ^ 2 * 41 ∧ 3 * 55 < primeRadical (2 ^ 2 * 41 * (3 * 55))) ∧
       (3 * 41 - 1 = 2 ^ 1 * 61 ∧ 3 * 41 < primeRadical (2 ^ 1 * 61 * (3 * 41))) ∧
       (3 * 61 - 1 = 2 ^ 1 * 91 ∧ 3 * 61 < primeRadical (2 ^ 1 * 91 * (3 * 61))) ∧
       (3 * 91 - 1 = 2 ^ 4 * 17 ∧ 3 * 91 < primeRadical (2 ^ 4 * 17 * (3 * 91)))) := by
  obtain ⟨h65, hp19, hp29, hp17021, hp448, _⟩ := convergent_denom_65_485_prime_obstruction
  have hsq : Squarefree (2 ^ 65 - 3 ^ 41) := by
    rw [h65]
    refine squarefree_mul_of_coprime ?_ ?_ hp448.squarefree
    · refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
      · exact hp19.coprime_iff_not_dvd.mpr (by decide)
      · exact hp29.coprime_iff_not_dvd.mpr (by decide)
      · exact hp17021.coprime_iff_not_dvd.mpr (by decide)
    · refine squarefree_mul_of_coprime ?_ ?_ hp17021.squarefree
      · exact Nat.Coprime.mul_left
          (hp19.coprime_iff_not_dvd.mpr (by decide))
          (hp29.coprime_iff_not_dvd.mpr (by decide))
      · exact squarefree_mul_of_coprime (hp19.coprime_iff_not_dvd.mpr (by decide))
          hp19.squarefree hp29.squarefree
  have hrad_65 : primeRadical (2 ^ 65 - 3 ^ 41) = 2 ^ 65 - 3 ^ 41 :=
    primeRadical_eq_self_of_squarefree (by rw [h65]; decide) hsq
  have hev := coupled_biradix_tight_carry_phantom_evader65
  refine ⟨hsq, hrad_65, ⟨hev.1, hev.2.2.2.2.2.2.2.2⟩, ?_⟩
  have h2 : Nat.Prime 2 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have h17 : Nat.Prime 17 := by norm_num
  have h37 : Nat.Prime 37 := by norm_num
  have h41 : Nat.Prime 41 := by norm_num
  have h61 : Nat.Prime 61 := by norm_num
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩,
      ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · have hle := prod_primes_le_primeRadical (n := 2 ^ 1 * 25 * (3 * 17)) (by decide) {2, 3, 5, 17} fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by decide⟩
    have hprod : (∏ p ∈ ({2, 3, 5, 17} : Finset ℕ), p) = 510 := by decide
    omega
  · have hle := prod_primes_le_primeRadical (n := 2 ^ 1 * 37 * (3 * 25)) (by decide) {2, 3, 5, 37} fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by decide⟩
    have hprod : (∏ p ∈ ({2, 3, 5, 37} : Finset ℕ), p) = 1110 := by decide
    omega
  · have hle := prod_primes_le_primeRadical (n := 2 ^ 1 * 55 * (3 * 37)) (by decide) {2, 3, 5, 11, 37} fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by decide⟩
    have hprod : (∏ p ∈ ({2, 3, 5, 11, 37} : Finset ℕ), p) = 12210 := by decide
    omega
  · have hle := prod_primes_le_primeRadical (n := 2 ^ 2 * 41 * (3 * 55)) (by decide) {2, 3, 5, 11, 41} fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by decide⟩
    have hprod : (∏ p ∈ ({2, 3, 5, 11, 41} : Finset ℕ), p) = 13530 := by decide
    omega
  · have hle := prod_primes_le_primeRadical (n := 2 ^ 1 * 61 * (3 * 41)) (by decide) {2, 3, 41, 61} fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by decide⟩
    have hprod : (∏ p ∈ ({2, 3, 41, 61} : Finset ℕ), p) = 15006 := by decide
    omega
  · have hle := prod_primes_le_primeRadical (n := 2 ^ 1 * 91 * (3 * 61)) (by decide) {2, 3, 7, 13, 61} fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by decide⟩
    have hprod : (∏ p ∈ ({2, 3, 7, 13, 61} : Finset ℕ), p) = 33306 := by decide
    omega
  · have hle := prod_primes_le_primeRadical (n := 2 ^ 4 * 17 * (3 * 91)) (by decide) {2, 3, 7, 13, 17} fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by decide⟩
    have hprod : (∏ p ∈ ({2, 3, 7, 13, 17} : Finset ℕ), p) = 9282 := by decide
    omega

/-! ## 2. Short-Interval Parity-Word Injectivity & Affine Branch Progressions -/

/-- **Declaration 3 (`short_interval_seed_to_parity_word_injective`):**
For any `X ≤ 2^S`, `shortcutItinerary S` is injective on `[1, X]`, so every sub-interval
`[L₀, X]` (`1 ≤ L₀`) maps bijectively onto `(Finset.Icc L₀ X).image (shortcutItinerary S)` of
exact cardinality `(Finset.Icc L₀ X).card`. -/
theorem short_interval_seed_to_parity_word_injective (S L₀ X : ℕ) (hL : 1 ≤ L₀) (hX : X ≤ 2 ^ S) :
    Set.InjOn (shortcutItinerary S) (Set.Icc 1 X) ∧
      ((Finset.Icc L₀ X).image (shortcutItinerary S)).card = (Finset.Icc L₀ X).card := by
  have hinj_le : ∀ {x y : ℕ}, x ≤ y → x ∈ Set.Icc 1 X → y ∈ Set.Icc 1 X →
      shortcutItinerary S x = shortcutItinerary S y → x = y := by
    intro x y hxy hx hy heq
    rw [Set.mem_Icc] at hx hy
    have h1 := collatz_orbit_affine_eq S x
    have h2 := collatz_orbit_affine_eq S y
    rw [heq] at h1
    set m := wordOnes (shortcutItinerary S y)
    have hdiff_mul : 3 ^ m * (y - x) =
        2 ^ S * (Nat.iterate collatzShortcut S y - Nat.iterate collatzShortcut S x) := by
      have hle_iter : Nat.iterate collatzShortcut S x ≤ Nat.iterate collatzShortcut S y := by
        have hle2 : 2 ^ S * Nat.iterate collatzShortcut S x ≤ 2 ^ S * Nat.iterate collatzShortcut S y := by
          have hm1 : 3 ^ m * x ≤ 3 ^ m * y := Nat.mul_le_mul_left _ hxy
          omega
        exact Nat.le_of_mul_le_mul_left hle2 (by positivity)
      zify [hxy, hle_iter]
      have h1z : (2 : ℤ) ^ S * ((Nat.iterate collatzShortcut S x : ℕ) : ℤ) =
          (3 : ℤ) ^ m * (x : ℤ) + (bohmShortNum (shortcutItinerary S y) : ℤ) := by
        exact_mod_cast h1
      have h2z : (2 : ℤ) ^ S * ((Nat.iterate collatzShortcut S y : ℕ) : ℤ) =
          (3 : ℤ) ^ m * (y : ℤ) + (bohmShortNum (shortcutItinerary S y) : ℤ) := by
        exact_mod_cast h2
      linarith
    have hdvd : 2 ^ S ∣ 3 ^ m * (y - x) := ⟨_, hdiff_mul⟩
    have hcop : Nat.Coprime (2 ^ S) (3 ^ m) := Nat.Coprime.pow S m (by decide)
    have hdvd_diff : 2 ^ S ∣ (y - x) := hcop.dvd_of_dvd_mul_left hdvd
    have hlt_diff : y - x < 2 ^ S := by omega
    have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt_diff
    omega
  have hinj : Set.InjOn (shortcutItinerary S) (Set.Icc 1 X) := by
    intro x hx y hy heq
    rcases le_total x y with hxy | hyx
    · exact hinj_le hxy hx hy heq
    · exact (hinj_le hyx hy hx heq.symm).symm
  refine ⟨hinj, Finset.card_image_of_injOn ?_⟩
  intro x hx y hy heq
  rw [Finset.coe_Icc, Set.mem_Icc] at hx hy
  exact hinj ⟨by omega, hx.2⟩ ⟨by omega, hy.2⟩ heq

/-- **Declaration 4 (`prefix_branch_dyadic_affine_progression`):**
Along any prefix depth `H`, every arithmetic progression `r + 2^H * u` shares the exact same
`H`-step parity word `shortcutItinerary H r` and evaluates under `T^H` to the affine
progression `T^H(r) + 3^(wordOnes (shortcutItinerary H r)) * u`. -/
theorem prefix_branch_dyadic_affine_progression (H r u : ℕ) :
    shortcutItinerary H (r + 2 ^ H * u) = shortcutItinerary H r ∧
      Nat.iterate collatzShortcut H (r + 2 ^ H * u) =
        Nat.iterate collatzShortcut H r + 3 ^ wordOnes (shortcutItinerary H r) * u := by
  induction H generalizing r u with
  | zero => simp [shortcutItinerary, wordOnes]
  | succ H ih =>
    have hmod : (r + 2 ^ (H + 1) * u) % 2 = r % 2 := by
      rw [pow_succ', mul_assoc, Nat.add_mul_mod_self_left]
    rw [shortcutItinerary, shortcutItinerary, Function.iterate_succ_apply,
      Function.iterate_succ_apply, wordOnes_cons]
    by_cases hodd : r % 2 = 1
    · have hdec1 : decide ((r + 2 ^ (H + 1) * u) % 2 = 1) = true := by
        rw [hmod]; exact decide_eq_true hodd
      have hdec2 : decide (r % 2 = 1) = true := decide_eq_true hodd
      have hstep : collatzShortcut (r + 2 ^ (H + 1) * u) = collatzShortcut r + 2 ^ H * (3 * u) := by
        unfold collatzShortcut
        have he1 : ¬ ((r + 2 ^ (H + 1) * u) % 2 = 0) := by omega
        have he2 : ¬ (r % 2 = 0) := by omega
        simp only [he1, he2, ↓reduceIte]
        rw [pow_succ']
        have h31 : 3 * (r + 2 * 2 ^ H * u) + 1 = (3 * r + 1) + 2 * (2 ^ H * (3 * u)) := by ring
        rw [h31, Nat.add_mul_div_left _ _ (by decide)]
      obtain ⟨ih1, ih2⟩ := ih (collatzShortcut r) (3 * u)
      refine ⟨?_, ?_⟩
      · rw [hdec1, hdec2, hstep, ih1]
      · rw [hdec2, hstep, ih2]
        simp only [↓reduceIte]
        rw [add_comm 1, pow_succ]
        ring
    · have heven : r % 2 = 0 := by omega
      have hdec1 : decide ((r + 2 ^ (H + 1) * u) % 2 = 1) = false := by
        rw [hmod]; exact decide_eq_false hodd
      have hdec2 : decide (r % 2 = 1) = false := decide_eq_false hodd
      have hstep : collatzShortcut (r + 2 ^ (H + 1) * u) = collatzShortcut r + 2 ^ H * u := by
        unfold collatzShortcut
        have he1 : (r + 2 ^ (H + 1) * u) % 2 = 0 := by omega
        simp only [he1, heven, ↓reduceIte]
        rw [pow_succ', mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
      obtain ⟨ih1, ih2⟩ := ih (collatzShortcut r) u
      refine ⟨?_, ?_⟩
      · rw [hdec1, hdec2, hstep, ih1]
      · rw [hdec2, hstep, ih2]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]

/-! ## 3. Short-Interval Affine Preimage Equivalence & Lock A Synthesis -/

/-- **Declaration 5 (`short_interval_affine_preimage_nonintersection_iff_no_cycle`):**
(a) Cycle exclusion on `[L₀, X]` (`1 ≤ L₀`, `X ≤ 2^S`, `H ≤ S`, `1 ≤ S`) holds iff for every
    prefix residue `r < 2^H`, the affine progression `T^H(r) + 3^(m_H(r)) * u` avoids the
    `(S - H)`-step cycle return preimage of `r + 2^H * u` across all `u` with `r + 2^H * u ∈ [L₀, X]`.
(b) Moreover, any prime-power divisor `M = ∏ q ∈ P, q ^ e q ∣ (2^S - 3^m)` failing to divide
    `bohmShortNum (shortcutItinerary S (r + 2^H * u))` immediately rules out return on that branch. -/
theorem short_interval_affine_preimage_nonintersection_iff_no_cycle
    (S H L₀ X : ℕ) (hS : 1 ≤ S) (hHS : H ≤ S) (hL₀ : 1 ≤ L₀) (hX : X ≤ 2 ^ S) :
    ((∀ x₀ ∈ Finset.Icc L₀ X,
        ¬ (Nat.iterate collatzShortcut S x₀ = x₀ ∧ 3 ^ wordOnes (shortcutItinerary S x₀) < 2 ^ S)) ↔
      (∀ r < 2 ^ H,
        ((fun u => Nat.iterate collatzShortcut H r + 3 ^ wordOnes (shortcutItinerary H r) * u) ''
            {u : ℕ | r + 2 ^ H * u ∈ Finset.Icc L₀ X ∧
              Nat.iterate collatzShortcut (S - H)
                (Nat.iterate collatzShortcut H r + 3 ^ wordOnes (shortcutItinerary H r) * u) =
                r + 2 ^ H * u ∧
              3 ^ wordOnes (shortcutItinerary S (r + 2 ^ H * u)) < 2 ^ S}) = ∅)) ∧
    (∀ (P : Finset ℕ) (e : ℕ → ℕ) (r u m : ℕ),
      (∏ q ∈ P, q ^ e q) ∣ (2 ^ S - 3 ^ m) →
      m = wordOnes (shortcutItinerary S (r + 2 ^ H * u)) →
      3 ^ m < 2 ^ S →
      ¬ ((∏ q ∈ P, q ^ e q) ∣ bohmShortNum (shortcutItinerary S (r + 2 ^ H * u))) →
      Nat.iterate collatzShortcut (S - H)
        (Nat.iterate collatzShortcut H r + 3 ^ wordOnes (shortcutItinerary H r) * u) ≠
        r + 2 ^ H * u) := by
  have _ := hL₀
  have _ := hX
  have hsplit : ∀ y : ℕ, Nat.iterate collatzShortcut S y =
      Nat.iterate collatzShortcut (S - H) (Nat.iterate collatzShortcut H y) := by
    intro y
    rw [← Function.iterate_add_apply, show (S - H) + H = S by omega]
  constructor
  · constructor
    · intro hno r _hr
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro u hu _hz
      have haff := (prefix_branch_dyadic_affine_progression H r u).2
      have hret := hu.2.1
      rw [← haff, ← hsplit] at hret
      exact hno (r + 2 ^ H * u) hu.1 ⟨hret, hu.2.2⟩
    · intro hempty x₀ hx₀ ⟨hret, hlt⟩
      let r := x₀ % 2 ^ H
      let u := x₀ / 2 ^ H
      have hr_lt : r < 2 ^ H := Nat.mod_lt x₀ (by positivity)
      have hx₀_eq : r + 2 ^ H * u = x₀ := by
        dsimp [r, u]
        rw [Nat.mod_add_div]
      have haff := (prefix_branch_dyadic_affine_progression H r u).2
      have hret' : Nat.iterate collatzShortcut (S - H)
          (Nat.iterate collatzShortcut H r + 3 ^ wordOnes (shortcutItinerary H r) * u) =
          r + 2 ^ H * u := by
        rw [← haff, hx₀_eq, ← hsplit]
        exact hret
      have hmem : Nat.iterate collatzShortcut H r + 3 ^ wordOnes (shortcutItinerary H r) * u ∈
          ((fun u => Nat.iterate collatzShortcut H r + 3 ^ wordOnes (shortcutItinerary H r) * u) ''
            {u : ℕ | r + 2 ^ H * u ∈ Finset.Icc L₀ X ∧
              Nat.iterate collatzShortcut (S - H)
                (Nat.iterate collatzShortcut H r + 3 ^ wordOnes (shortcutItinerary H r) * u) =
                r + 2 ^ H * u ∧
              3 ^ wordOnes (shortcutItinerary S (r + 2 ^ H * u)) < 2 ^ S}) := by
        refine ⟨u, ⟨?_, hret', ?_⟩, rfl⟩
        · simpa [hx₀_eq] using hx₀
        · simpa [hx₀_eq] using hlt
      rw [hempty r hr_lt] at hmem
      exact hmem
  · intro P e r u m hMdvd hm hlt hndvd hret
    let x₀ := r + 2 ^ H * u
    have haff := (prefix_branch_dyadic_affine_progression H r u).2
    have hper : Nat.iterate collatzShortcut S x₀ = x₀ := by
      dsimp [x₀]
      rw [hsplit, haff]
      exact hret
    let w := shortcutItinerary S x₀
    have hlen : w.length = S := shortcutItinerary_length S x₀
    have hS_w : 1 ≤ w.length := by omega
    have hlt_w : 3 ^ wordOnes w < 2 ^ w.length := by
      dsimp [w]
      rw [hlen, ← hm]
      exact hlt
    have hbs := (shortcut_bohm_sontacchi_iff_collatz_cycle w x₀ hS_w hlt_w).mp
      ⟨by simp [w, hlen], by simpa [w, hlen] using hper⟩
    have hdvd : (2 ^ S - 3 ^ m) ∣ bohmShortNum w := by
      have hd := hbs.1
      rw [hlen] at hd
      dsimp [w] at hd
      rwa [hm]
    exact hndvd (dvd_trans hMdvd hdvd)

private lemma shortcut_cycle_min_hasCollatzCycleWith (S x₀ : ℕ) (hx₀ : 1 ≤ x₀) (hS : 1 ≤ S)
    (hm : 1 ≤ wordOnes (shortcutItinerary S x₀))
    (hper : Nat.iterate collatzShortcut S x₀ = x₀)
    (hmin : ∀ t : ℕ, x₀ ≤ Nat.iterate collatzShortcut t x₀) :
    HasCollatzCycleWith x₀ (wordOnes (shortcutItinerary S x₀)) S := by
  let y : ℕ → ℕ := fun t => Nat.iterate collatzShortcut t x₀
  let oddIdx : Finset ℕ := (Finset.range S).filter (fun j => y j % 2 = 1)
  let evenIdx : Finset ℕ := (Finset.range S).filter (fun j => y j % 2 = 0)
  have hcard_odd : oddIdx.card = wordOnes (shortcutItinerary S x₀) := by
    have hgen : ∀ T z, ((Finset.range T).filter (fun j => Nat.iterate collatzShortcut j z % 2 = 1)).card =
        wordOnes (shortcutItinerary T z) := by
      intro T
      induction T with
      | zero => intro z; simp [shortcutItinerary, wordOnes]
      | succ T ih =>
        intro z
        rw [shortcutItinerary, wordOnes_cons]
        have hpart : (Finset.range (T + 1)).filter (fun j => Nat.iterate collatzShortcut j z % 2 = 1) =
            (if z % 2 = 1 then {0} else ∅) ∪
              ((Finset.range T).filter (fun j => Nat.iterate collatzShortcut j (collatzShortcut z) % 2 = 1)).map
                ⟨Nat.succ, Nat.succ_injective⟩ := by
          ext j
          cases j with
          | zero => by_cases hz : z % 2 = 1 <;> simp [hz]
          | succ k =>
            by_cases hz : z % 2 = 1 <;> simp [hz, Function.iterate_succ_apply]
        rw [hpart, Finset.card_union_of_disjoint]
        · rw [Finset.card_map, ih (collatzShortcut z)]
          by_cases hz : z % 2 = 1 <;> simp [hz]
        · by_cases hz : z % 2 = 1 <;> simp [hz, Finset.disjoint_left]
    exact hgen S x₀
  have hpart_oe : oddIdx ∪ evenIdx = Finset.range S := by
    ext j
    simp only [oddIdx, evenIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    omega
  have hdisj : Disjoint oddIdx evenIdx := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [oddIdx, evenIdx, Finset.mem_filter] at h1 h2
    omega
  have hprod_shift : ∏ j ∈ Finset.range S, y (j + 1) = ∏ j ∈ Finset.range S, y j := by
    have hS0 : S ≠ 0 := by omega
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hS
    rw [Finset.prod_range_succ, Finset.prod_range_succ']
    have hyK1 : y (K + 1) = y 0 := by simpa [y] using hper
    rw [hyK1, mul_comm]
  have hprod_two : ∏ j ∈ Finset.range S, (2 * y (j + 1)) = 2 ^ S * ∏ j ∈ Finset.range S, y j := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hprod_shift]
  have hprod_step : ∏ j ∈ Finset.range S, (2 * y (j + 1)) =
      (∏ j ∈ oddIdx, (3 * y j + 1)) * ∏ j ∈ evenIdx, y j := by
    rw [← hpart_oe, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_filter] at hj
      have hj_odd : y j % 2 = 1 := hj.2
      have hy1 : y (j + 1) = collatzShortcut (y j) := Function.iterate_succ_apply' collatzShortcut j x₀
      rw [hy1]
      unfold collatzShortcut
      simp only [show ¬ (y j % 2 = 0) by omega, ↓reduceIte]
      omega
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_filter] at hj
      have hj_even : y j % 2 = 0 := hj.2
      have hy1 : y (j + 1) = collatzShortcut (y j) := Function.iterate_succ_apply' collatzShortcut j x₀
      rw [hy1]
      unfold collatzShortcut
      simp only [hj_even, ↓reduceIte]
      omega
  have hprod_rhs : 2 ^ S * ∏ j ∈ Finset.range S, y j =
      (2 ^ S * ∏ j ∈ oddIdx, y j) * ∏ j ∈ evenIdx, y j := by
    rw [← hpart_oe, Finset.prod_union hdisj]
    ring
  have heven_pos : 0 < ∏ j ∈ evenIdx, y j :=
    Finset.prod_pos fun j _ => lt_of_lt_of_le hx₀ (hmin j)
  have hodd_prod : ∏ j ∈ oddIdx, (3 * y j + 1) = 2 ^ S * ∏ j ∈ oddIdx, y j := by
    have hmul : (∏ j ∈ oddIdx, (3 * y j + 1)) * ∏ j ∈ evenIdx, y j =
        (2 ^ S * ∏ j ∈ oddIdx, y j) * ∏ j ∈ evenIdx, y j := by
      rw [← hprod_step, hprod_two, hprod_rhs]
    exact Nat.mul_right_cancel heven_pos hmul
  let e : Fin (wordOnes (shortcutItinerary S x₀)) ≃o oddIdx :=
    oddIdx.orderIsoOfFin hcard_odd
  let x : Fin (wordOnes (shortcutItinerary S x₀)) → ℕ := fun i => y (e i).1
  refine ⟨hx₀, hm, hS, x, fun i => hmin (e i).1, ?_⟩
  have he1 : ∏ i : Fin (wordOnes (shortcutItinerary S x₀)), (3 * x i + 1) =
      ∏ j ∈ oddIdx, (3 * y j + 1) := by
    refine (Fintype.prod_equiv e (fun i => 3 * y (e i).1 + 1)
      (fun (j : oddIdx) => 3 * y j.1 + 1) (fun _ => rfl)).trans ?_
    exact Finset.prod_coe_sort oddIdx (fun j => 3 * y j + 1)
  have he2 : ∏ i : Fin (wordOnes (shortcutItinerary S x₀)), x i = ∏ j ∈ oddIdx, y j := by
    refine (Fintype.prod_equiv e (fun i => y (e i).1)
      (fun (j : oddIdx) => y j.1) (fun _ => rfl)).trans ?_
    exact Finset.prod_coe_sort oddIdx (fun j => y j)
  rw [he1, he2, hodd_prod]

/-- **Declaration 6 (`lock_a_branch_equidistribution_implies_tier3a`):**
Lock A Tier-3a synthesis: combining `HasTwoLogMeasure 5 C₅`, an explicit unbounded-GPF
hypothesis (`∀ B, ∃ S₀, ...` on `2^S - 3^m`), and short-interval affine-branch cancellation
on `[2^71, ⌊(C₅ / 3) * S^6⌋]` forces every non-trivial shortcut cycle with minimum `x₀ ≥ 2^71`
to satisfy `x₀ ≤ N_max` and `S ≤ S_max` (finitely many cycles above `2^71`). -/
theorem lock_a_branch_equidistribution_implies_tier3a
    (C₅ : ℝ) (h5 : HasTwoLogMeasure 5 C₅)
    (hgpf : ∀ B : ℕ, ∃ S₀ : ℕ, ∀ S m : ℕ, S₀ ≤ S → 1 ≤ m → 3 ^ m < 2 ^ S →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ (2 ^ S - 3 ^ m) ∧ B < p)
    (hcancel : ∀ B : ℕ, ∃ S₁ : ℕ, ∀ S H m : ℕ, S₁ ≤ S → H ≤ S → 1 ≤ m → 3 ^ m < 2 ^ S →
      (∃ p : ℕ, Nat.Prime p ∧ p ∣ (2 ^ S - 3 ^ m) ∧ B < p) →
      ∀ r < 2 ^ H, ∀ u : ℕ,
        r + 2 ^ H * u ∈ Finset.Icc (2 ^ 71) (Nat.floor ((C₅ / 3) * (S : ℝ) ^ (6 : ℝ))) →
        wordOnes (shortcutItinerary S (r + 2 ^ H * u)) = m →
        Nat.iterate collatzShortcut (S - H)
          (Nat.iterate collatzShortcut H r + 3 ^ wordOnes (shortcutItinerary H r) * u) ≠
          r + 2 ^ H * u) :
    ∃ N_max S_max : ℕ,
      ∀ x₀ S : ℕ, 2 ^ 71 ≤ x₀ → 1 ≤ S →
        Nat.iterate collatzShortcut S x₀ = x₀ →
        1 ≤ wordOnes (shortcutItinerary S x₀) →
        3 ^ wordOnes (shortcutItinerary S x₀) < 2 ^ S →
        (∀ t : ℕ, x₀ ≤ Nat.iterate collatzShortcut t x₀) →
        x₀ ≤ N_max ∧ S ≤ S_max ∧
          (x₀ : ℝ) ≤ (C₅ / 3) * (S : ℝ) ^ (6 : ℝ) := by
  obtain ⟨S₀, hS₀⟩ := hgpf (2 ^ 71)
  obtain ⟨S₁, hS₁⟩ := hcancel (2 ^ 71)
  let S_max := max S₀ S₁
  let N_max := Nat.floor ((C₅ / 3) * (S_max : ℝ) ^ (6 : ℝ))
  refine ⟨N_max, S_max, fun x₀ S hx71 hS hper hm hlt hmin => ?_⟩
  have hcyc : HasCollatzCycleWith x₀ (wordOnes (shortcutItinerary S x₀)) S :=
    shortcut_cycle_min_hasCollatzCycleWith S x₀ (le_trans (by decide) hx71) hS hm hper hmin
  have hcap := (collatz_cycle_kappa13_and_parametric_min_cap.1 5 C₅ h5 x₀
    (wordOnes (shortcutItinerary S x₀)) S hcyc).2
  have h51 : (5 : ℝ) + 1 = 6 := by norm_num
  rw [h51] at hcap
  have hS_lt : S < S_max := by
    by_contra hge
    push Not at hge
    have hS_gpf : S₀ ≤ S := le_trans (le_max_left S₀ S₁) hge
    have hS_can : S₁ ≤ S := le_trans (le_max_right S₀ S₁) hge
    obtain ⟨p, hp, hpdvd, hp_gt⟩ := hS₀ S (wordOnes (shortcutItinerary S x₀)) hS_gpf hm hlt
    have hfloor_mem : x₀ ∈ Finset.Icc (2 ^ 71) (Nat.floor ((C₅ / 3) * (S : ℝ) ^ (6 : ℝ))) := by
      rw [Finset.mem_Icc]
      exact ⟨hx71, Nat.le_floor hcap⟩
    have hne := hS₁ S 0 (wordOnes (shortcutItinerary S x₀)) hS_can (Nat.zero_le S) hm hlt
      ⟨p, hp, hpdvd, hp_gt⟩ 0 (by decide) x₀ (by simpa using hfloor_mem) (by simp)
    simp only [Nat.sub_zero, Function.iterate_zero, id_eq, shortcutItinerary, wordOnes,
      List.count_nil, pow_zero, one_mul, zero_add] at hne
    exact hne hper
  have hS_le : S ≤ S_max := hS_lt.le
  have hC5_nn : 0 ≤ C₅ / 3 := by
    have := h5.2.1
    positivity
  have hx_le_max : (x₀ : ℝ) ≤ (C₅ / 3) * (S_max : ℝ) ^ (6 : ℝ) := by
    refine hcap.trans (mul_le_mul_of_nonneg_left ?_ hC5_nn)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hS_le) (by norm_num)
  exact ⟨Nat.le_floor hx_le_max, hS_le, hcap⟩

end PostTaoBridge.ShortIntervalBranchReturnSieve
