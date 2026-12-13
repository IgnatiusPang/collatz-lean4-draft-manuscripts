/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ValleyCoreCouplingAndAllRSixFreeFinitenessCore

/-!
# `3`-Adic Valley LTE, Multi-Valley Core-Cancelling Pinch, & All-`D_W` Core-Diversity Finiteness (`Track 43C`)

Generalises Campaign 42's constant `{2, 3}`-free valley core (`D_W = 1`) finiteness to **every**
finite core diversity `D_W ≥ 1` and establishes the exact `p = 3` Lifting the Exponent (LTE) valley
drop law:

1. **`exact_three_adic_valley_parity_and_lte_drop_bound`:**
   On EVERY scale-matched primitive affine `3x + c` cycle (`3 ∤ c`), proves `3 ∣ u (nextV v) ↔ 2 ∣ d v`
   and exact `p = 3` LTE (`padicValNat 3 (2^d - 1) = 1 + padicValNat 3 d` for even `d ≥ 1`), forcing
   `2 * 3^(min (v₃(u(nextV v))) (h v + v₃(u v)) - 1) ∣ d v` whenever `3 ∣ u (nextV v)`.
2. **`valley_next_add_one_le_sq` & `same_sixFree_core_arc_two_log_pinch`:**
   Proves pure integer forward valley growth `x (nextV v) + 1 ≤ (x v + 1)^2` and a telescoping
   multi-valley `{2, 3}`-free core-cancelling arc pinch `(M_lo : ℝ) < C₉ * ℓ * A^9` via
   `TwoLogWuPadeKappa9` across arbitrary intermediate cores.
3. **`all_r_bounded_sixFree_core_diversity_finiteness` & `F2` `D_W = 2` Contrast:**
   Combines forward quadratic valley caps, backward-window Pigeonhole from `v_max`, and the
   multi-valley arc pinch to cap `x v ≤ X_DW`, `V.card ≤ X_DW`, and `m ≤ M_DW` unconditionally for
   every `D_W ≥ 1`, contrasted with the `F2` (`3x + 5`) `D_W = 2` cycle `[23, 37, 29]`.
-/

namespace CollatzAnalytic.MultiValleyCoreDiversityFinitenessAndThreeAdicLTECore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.ModSixHarmonicLogSteinerAndRisingExcursionCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore
open CollatzAnalytic.UniversalRCircuitCascadeAndLogValleyGrowthCore
open CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore
open CollatzAnalytic.ValleyCoreCouplingAndAllRSixFreeFinitenessCore

/-! ## 1. Elementary `p = 3` LTE & `3`-Adic Valley Drop Bound -/

private lemma lte3_four_pow_mod9 : ∀ k : ℕ, 4 ^ k % 9 = (1 + 3 * k) % 9
  | 0 => by simp
  | k + 1 => by
      have ih := lte3_four_pow_mod9 k
      rw [pow_succ, Nat.mul_mod, ih]
      omega

private lemma lte3_four_pow_sub_one_not9 {k : ℕ} (hk : k % 3 ≠ 0) :
    (4 ^ k - 1) % 3 = 0 ∧ (4 ^ k - 1) % 9 ≠ 0 := by
  have hm := lte3_four_pow_mod9 k
  have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  omega

private lemma lte3_four_pow_add_mod9 (a : ℕ) :
    (4 ^ (2 * a) + 4 ^ a + 1) % 9 = 3 := by
  have h1 := lte3_four_pow_mod9 a
  have h2 := lte3_four_pow_mod9 (2 * a)
  rw [Nat.add_mod, Nat.add_mod (4 ^ (2 * a)), h2, h1]
  omega

private lemma lte3_padicValNat_three_of_mod9_eq3 {n : ℕ} (hn : n % 9 = 3) :
    padicValNat 3 n = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hne : n ≠ 0 := by omega
  have h3 : 3 ^ 1 ∣ n := ⟨n / 3, by omega⟩
  have h9 : ¬ 3 ^ 2 ∣ n := by rintro ⟨q, hq⟩; omega
  have hge : 1 ≤ padicValNat 3 n := by
    rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le hne).mp h3
  have hlt : padicValNat 3 n < 2 := by
    by_contra h2
    have h2' : 2 ≤ padicValNat 3 n := by omega
    exact h9 ((pow_dvd_pow 3 h2').trans (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 n))
  omega

private lemma lte3_padicValNat_zero_of_not_dvd {n : ℕ} (hn : ¬ 3 ∣ n) :
    padicValNat 3 n = 0 := by
  by_contra h0
  have h1 : 1 ≤ padicValNat 3 n := Nat.pos_of_ne_zero h0
  have hdvd : 3 ^ 1 ∣ n :=
    (pow_dvd_pow 3 h1).trans (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 n)
  exact hn (by simpa using hdvd)

private lemma lte3_not_three_dvd_quot {a a' : ℕ} (ha : a ≠ 0)
    (ha' : a = 3 ^ padicValNat 3 a * a') : ¬ 3 ∣ a' := fun hd => by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let va := padicValNat 3 a
  have h1 : 3 ^ (va + 1) ∣ a := by
    rcases hd with ⟨q, hq⟩; exact ⟨q, by rw [ha', hq, pow_succ]; ring⟩
  have h1' : 3 ^ (multiplicity 3 a + 1) ∣ a := by simpa [va, Nat.padicValNat_def] using h1
  have hle : multiplicity 3 a + 1 ≤ multiplicity 3 a := (multiplicity_dvd_iff_le ha).mp h1'
  omega

private lemma lte3_padicValNat_three_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 3 (a * b) = padicValNat 3 a + padicValNat 3 b := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp3 : Nat.Prime 3 := by decide
  let va := padicValNat 3 a
  let vb := padicValNat 3 b
  have hva_dvd : 3 ^ va ∣ a := by dsimp [va]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 a
  have hvb_dvd : 3 ^ vb ∣ b := by dsimp [vb]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 b
  have hab_ge : va + vb ≤ padicValNat 3 (a * b) := by
    rw [Nat.padicValNat_def]; refine (multiplicity_dvd_iff_le (Nat.mul_ne_zero ha hb)).mp ?_
    rw [pow_add]; exact mul_dvd_mul hva_dvd hvb_dvd
  rcases hva_dvd with ⟨a', ha'⟩
  rcases hvb_dvd with ⟨b', hb'⟩
  have hna' : ¬ 3 ∣ a' := lte3_not_three_dvd_quot ha ha'
  have hnb' : ¬ 3 ∣ b' := lte3_not_three_dvd_quot hb hb'
  have hnab : ¬ 3 ^ (va + vb + 1) ∣ a * b := fun hdv => by
    have hmul : a * b = 3 ^ (va + vb) * (a' * b') := by
      rw [ha', hb', pow_add]; ring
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

private lemma lte3_padicValNat_three_four_pow_sub_one : ∀ k : ℕ, 1 ≤ k →
    padicValNat 3 (4 ^ k - 1) = 1 + padicValNat 3 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hk1
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      by_cases hk3 : k % 3 = 0
      · rcases Nat.dvd_of_mod_eq_zero hk3 with ⟨k', hk'⟩
        have hk'_pos : 1 ≤ k' := by omega
        have hk'_lt : k' < k := by omega
        have ih' := ih k' hk'_lt hk'_pos
        have h1k' : 1 ≤ 4 ^ k' := Nat.one_le_pow k' 4 (by decide)
        have h1k : 1 ≤ 4 ^ (k' * 3) := Nat.one_le_pow _ 4 (by decide)
        have hfac : 4 ^ k - 1 = (4 ^ k' - 1) * (4 ^ (2 * k') + 4 ^ k' + 1) := by
          rw [hk', show 3 * k' = k' * 3 by ring]
          zify [h1k', h1k]
          rw [show (4 : ℤ) ^ (k' * 3) = ((4 : ℤ) ^ k') ^ 3 by rw [← pow_mul]]
          rw [show (4 : ℤ) ^ (2 * k') = ((4 : ℤ) ^ k') ^ 2 by rw [← pow_mul, mul_comm 2 k']]
          ring
        have hne1 : 4 ^ k' - 1 ≠ 0 := by
          have h4k' : 4 ≤ 4 ^ k' := le_trans (by decide : 4 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) hk'_pos)
          omega
        have hne2 : 4 ^ (2 * k') + 4 ^ k' + 1 ≠ 0 := Nat.succ_ne_zero _
        have hv3 : padicValNat 3 3 = 1 := lte3_padicValNat_three_of_mod9_eq3 (by decide)
        have hmul3 : padicValNat 3 (3 * k') = 1 + padicValNat 3 k' := by
          rw [lte3_padicValNat_three_mul (by decide) (by omega : k' ≠ 0), hv3]
        rw [hfac, lte3_padicValNat_three_mul hne1 hne2, ih',
          lte3_padicValNat_three_of_mod9_eq3 (lte3_four_pow_add_mod9 k'), hk', hmul3]
        omega
      · have hk_zero : padicValNat 3 k = 0 :=
          lte3_padicValNat_zero_of_not_dvd (fun hd => hk3 (Nat.mod_eq_zero_of_dvd hd))
        obtain ⟨h3, h9⟩ := lte3_four_pow_sub_one_not9 hk3
        have hn : 4 ^ k - 1 ≠ 0 := by
          have h4k : 4 ≤ 4 ^ k := le_trans (by decide : 4 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) hk1)
          omega
        have hd3 : 3 ^ 1 ∣ 4 ^ k - 1 := ⟨(4 ^ k - 1) / 3, by omega⟩
        have hnd9 : ¬ 3 ^ 2 ∣ 4 ^ k - 1 := by rintro ⟨q, hq⟩; omega
        have hge : 1 ≤ padicValNat 3 (4 ^ k - 1) := by
          rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le hn).mp hd3
        have hlt : padicValNat 3 (4 ^ k - 1) < 2 := by
          by_contra h2
          have h2' : 2 ≤ padicValNat 3 (4 ^ k - 1) := by omega
          exact hnd9 ((pow_dvd_pow 3 h2').trans (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 _))
        omega

/-- **Exact `p = 3` Lifting the Exponent (LTE) for Even Powers of `2` (`Track 43C`):** -/
lemma padicValNat_three_two_pow_sub_one_even {d : ℕ} (hd1 : 1 ≤ d) (hdev : 2 ∣ d) :
    padicValNat 3 (2 ^ d - 1) = 1 + padicValNat 3 d := by
  rcases hdev with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by omega
  have h2eq : 2 ^ d - 1 = 4 ^ k - 1 := by
    rw [hk, pow_mul]; norm_num
  have hval2 : padicValNat 3 2 = 0 := lte3_padicValNat_zero_of_not_dvd (by decide)
  rw [h2eq, lte3_padicValNat_three_four_pow_sub_one k hk1, hk,
    lte3_padicValNat_three_mul (by decide) (by omega), hval2, zero_add]

private lemma lte3_two_pow_sub_one_dvd3_iff : ∀ d : ℕ, 3 ∣ 2 ^ d - 1 ↔ 2 ∣ d := by
  intro d
  have hmod3 : ∀ k : ℕ, (k % 2 = 0 → 2 ^ k % 3 = 1) ∧ (k % 2 = 1 → 2 ^ k % 3 = 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        constructor <;> intro hk <;> rw [pow_succ, Nat.mul_mod]
        · have := ih.2 (by omega); omega
        · have := ih.1 (by omega); omega
  have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  constructor
  · intro hd3
    by_contra hodd
    have h2 : 2 ^ d % 3 = 2 := (hmod3 d).2 (by omega)
    omega
  · rintro ⟨k, rfl⟩
    have h2 : 2 ^ (2 * k) % 3 = 1 := (hmod3 (2 * k)).1 (by omega)
    omega

/-- **Exact `3`-Adic Valley Parity & LTE Drop Bound (`Track 43C`):**
On EVERY scale-matched primitive affine `3x + c` cycle (`3 ∤ c`), at every valley `v ∈ V`:
1. `3 ∣ u (nextV v) ↔ 2 ∣ d v` (falling peaks `d v` odd force `3 ∤ u (nextV v)`);
2. `1 ≤ v₃(u (nextV v)) → 2 * 3 ^ (min (v₃(u (nextV v))) (h v + v₃(u v)) - 1) ∣ d v`. -/
theorem exact_three_adic_valley_parity_and_lte_drop_bound {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t) (hc3 : c % 3 ≠ 0) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
      Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
      (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
        x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v) ∧
      (∀ v ∈ V,
        (3 ∣ u (nextV v) ↔ 2 ∣ d v) ∧
        (d v % 2 = 1 → padicValNat 3 (u (nextV v)) = 0) ∧
        (1 ≤ padicValNat 3 (u (nextV v)) →
          2 * 3 ^ (min (padicValNat 3 (u (nextV v))) (h v + padicValNat 3 (u v)) - 1) ∣ d v ∧
          2 * 3 ^ (min (padicValNat 3 (u (nextV v))) (h v + padicValNat 3 (u v)) - 1) ≤ d v)) := by
  intro hm V
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases exact_valley_to_valley_coupling_and_dual_harmonic_pinch x a hp hgt with
    ⟨h, d, u, nextV, hbij, _, _, _, hv_coupl, _, _, _⟩
  have hbase : ∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v := fun v hv => by
    have hs := hv_coupl v hv
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
  refine ⟨h, d, u, nextV, hbij, hbase, fun v hv => ?_⟩
  have hs := hv_coupl v hv
  have hvn := hv_coupl (nextV v) (hbij.1 hv)
  have hvv := hs.2.2.2.2.2.2.2.2.1
  have hc3_cop : ∀ e : ℕ, Nat.Coprime (3 ^ e) c := fun e => by
    refine Nat.Coprime.pow_left e ?_
    exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun hd => hc3 (Nat.mod_eq_zero_of_dvd hd))
  have h2_cop : ∀ e : ℕ, Nat.Coprime (3 ^ e) (2 ^ (d v + h (nextV v))) := fun e =>
    Nat.Coprime.pow_left e (Nat.Coprime.pow_right _ (by decide))
  have hiff : 3 ∣ u (nextV v) ↔ 2 ∣ d v := by
    have h3hv : 3 ∣ 3 ^ h v * u v := ⟨3 ^ (h v - 1) * u v, by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hs.1]⟩
    have h_and : 3 ∣ u (nextV v) ↔ 3 ∣ 2 ^ d v - 1 := by
      constructor
      · intro hd
        have hl : 3 ∣ 2 ^ (d v + h (nextV v)) * u (nextV v) := dvd_mul_of_dvd_right hd _
        have hs1 : 3 ∣ c * (2 ^ d v - 1) := by
          rw [show c * (2 ^ d v - 1) = 2 ^ (d v + h (nextV v)) * u (nextV v) - 3 ^ h v * u v by omega]
          exact Nat.dvd_sub hl h3hv
        have hc3_1 : Nat.Coprime 3 c := by simpa using hc3_cop 1
        exact hc3_1.dvd_of_dvd_mul_left hs1
      · intro hd
        have hr : 3 ∣ 3 ^ h v * u v + c * (2 ^ d v - 1) := dvd_add h3hv (dvd_mul_of_dvd_right hd c)
        rw [← hvv] at hr
        have hcop2 : Nat.Coprime 3 (2 ^ (d v + h (nextV v))) := by
          simpa using h2_cop 1
        exact hcop2.dvd_of_dvd_mul_left hr
    exact h_and.trans (lte3_two_pow_sub_one_dvd3_iff (d v))
  have hodd : d v % 2 = 1 → padicValNat 3 (u (nextV v)) = 0 := fun hdo =>
    lte3_padicValNat_zero_of_not_dvd fun hd => by have := hiff.mp hd; omega
  have hlte : 1 ≤ padicValNat 3 (u (nextV v)) →
      2 * 3 ^ (min (padicValNat 3 (u (nextV v))) (h v + padicValNat 3 (u v)) - 1) ∣ d v ∧
      2 * 3 ^ (min (padicValNat 3 (u (nextV v))) (h v + padicValNat 3 (u v)) - 1) ≤ d v := fun hk1 => by
    have hu_nv_dvd : 3 ∣ u (nextV v) := by
      have h1 : 3 ^ 1 ∣ u (nextV v) :=
        (pow_dvd_pow 3 hk1).trans (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 _)
      simpa using h1
    have hdev : 2 ∣ d v := hiff.mp hu_nv_dvd
    let e := min (padicValNat 3 (u (nextV v))) (h v + padicValNat 3 (u v))
    have he_nv : 3 ^ e ∣ u (nextV v) :=
      (pow_dvd_pow 3 (min_le_left _ _)).trans (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 _)
    have he_v : 3 ^ e ∣ 3 ^ h v * u v := by
      have h1 : 3 ^ padicValNat 3 (u v) ∣ u v := by
        rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 _
      exact (pow_dvd_pow 3 (min_le_right _ _)).trans (by
        rw [pow_add]; exact mul_dvd_mul_left (3 ^ h v) h1)
    have hsub : 3 ^ e ∣ c * (2 ^ d v - 1) := by
      rw [show c * (2 ^ d v - 1) = 2 ^ (d v + h (nextV v)) * u (nextV v) - 3 ^ h v * u v by omega]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right he_nv _) he_v
    have hdvd_2d : 3 ^ e ∣ 2 ^ d v - 1 := (hc3_cop e).dvd_of_dvd_mul_left hsub
    have h2d_ne : 2 ^ d v - 1 ≠ 0 := by
      have h2 := Nat.one_lt_pow (by omega : d v ≠ 0) (by decide : 1 < 2)
      omega
    have he_le : e ≤ padicValNat 3 (2 ^ d v - 1) := by
      rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le h2d_ne).mp hdvd_2d
    have hlte_eq := padicValNat_three_two_pow_sub_one_even hs.2.1 hdev
    have he1_le : e - 1 ≤ padicValNat 3 (d v) := by omega
    have h3_dvd : 3 ^ (e - 1) ∣ d v :=
      (pow_dvd_pow 3 he1_le).trans (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 _)
    have hcop23 : Nat.Coprime 2 (3 ^ (e - 1)) := Nat.Coprime.pow_right _ (by decide)
    have hmul_dvd : 2 * 3 ^ (e - 1) ∣ d v := hcop23.mul_dvd_of_dvd_of_dvd hdev h3_dvd
    exact ⟨hmul_dvd, Nat.le_of_dvd hs.2.1 hmul_dvd⟩
  exact ⟨hiff, hodd, hlte⟩

/-! ## 2. Forward Quadratic Cap & Multi-Valley `{2, 3}`-Free Arc Pinch -/

/-- **Pure Integer Forward Valley Growth Cap (`Track 43C`):**
At `c = 1`, every valley transition satisfies `x (nextV v) + 1 ≤ (x v + 1) ^ 2`. -/
theorem valley_next_add_one_le_sq {x_v x_nv h d u : ℕ} (hd : 1 ≤ d) (_hu : 1 ≤ u)
    (hx : x_v + 1 = 2 ^ h * u) (hstep : 2 ^ d * x_nv + 1 = 3 ^ h * u) :
    x_nv + 1 ≤ (x_v + 1) ^ 2 := by
  have h1 : 3 ^ h ≤ (2 ^ h) ^ 2 := by
    rw [← pow_mul, mul_comm h 2, pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) h
  have hu2 : u ≤ u ^ 2 := by nlinarith
  have h2d2 : 2 ≤ 2 ^ d := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hd)
  have h3u_le : 3 ^ h * u ≤ (x_v + 1) ^ 2 := calc
    3 ^ h * u ≤ (2 ^ h) ^ 2 * u ^ 2 := Nat.mul_le_mul h1 hu2
    _ = (2 ^ h * u) ^ 2 := by ring
    _ = (x_v + 1) ^ 2 := by rw [← hx]
  nlinarith only [h2d2, hstep, h3u_le]

private lemma mvcd_iter_add_one_le {m : ℕ} {x h d u : Fin m → ℕ} {nextV : Fin m → Fin m}
    {V : Finset (Fin m)} (hbij : Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)))
    (hcoup : ∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v) :
    ∀ ℓ : ℕ, ∀ v₀ ∈ V, x (nextV^[ℓ] v₀) + 1 ≤ (x v₀ + 1) ^ (2 ^ ℓ) := by
  intro ℓ v₀ hv₀
  induction ℓ with
  | zero => simp
  | succ t ih =>
      have htV : nextV^[t] v₀ ∈ V := by
        clear ih
        induction t with
        | zero => exact hv₀
        | succ s ihs => rw [Function.iterate_succ_apply']; exact hbij.1 ihs
      have hst := hcoup (nextV^[t] v₀) htV
      have h1 := valley_next_add_one_le_sq hst.2.1 hst.2.2.1 hst.2.2.2.2.1 hst.2.2.2.2.2
      rw [Function.iterate_succ_apply']
      calc x (nextV (nextV^[t] v₀)) + 1 ≤ (x (nextV^[t] v₀) + 1) ^ 2 := h1
        _ ≤ ((x v₀ + 1) ^ (2 ^ t)) ^ 2 := Nat.pow_le_pow_left ih 2
        _ = (x v₀ + 1) ^ (2 ^ (t + 1)) := by rw [← pow_mul, pow_succ]

private lemma mvcd_iter_mem {m : ℕ} {nextV : Fin m → Fin m} {V : Finset (Fin m)}
    (hbij : Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m))) {v₀ : Fin m} (hv₀ : v₀ ∈ V) :
    ∀ t : ℕ, nextV^[t] v₀ ∈ V
  | 0 => hv₀
  | t + 1 => by rw [Function.iterate_succ_apply']; exact hbij.1 (mvcd_iter_mem hbij hv₀ t)

/-- **Multi-Valley `{2, 3}`-Free Core-Cancelling Arc Pinch (`Track 43C`):**
On ANY length-`ℓ` valley arc `v₀ → nextV^[ℓ] v₀` (`ℓ ≥ 1`, arbitrary intermediate cores) whose
endpoints share `threeFreeNat (u (nextV^[ℓ] v₀)) = threeFreeNat (u v₀)`, whenever `2 * ℓ ≤ M_lo`
(`∀ t < ℓ, M_lo ≤ x (nextV^[t + 1] v₀)`), `TwoLogWuPadeKappa9` caps `(M_lo : ℝ) < C₉ * ℓ * A^9`. -/
theorem same_sixFree_core_arc_two_log_pinch {m ℓ M_lo : ℕ} (x : Fin m → ℕ)
    (_hgt : ∀ t : Fin m, 1 < x t) (V : Finset (Fin m)) (h d u : Fin m → ℕ) (nextV : Fin m → Fin m)
    (hbij : Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)))
    (hcoup : ∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v)
    {v₀ : Fin m} (hv₀ : v₀ ∈ V) (hℓ : 1 ≤ ℓ) (hMlo : 2 * ℓ ≤ M_lo)
    (hM_arc : ∀ t : ℕ, t < ℓ → M_lo ≤ x (nextV^[t + 1] v₀))
    (hW : threeFreeNat (u (nextV^[ℓ] v₀)) = threeFreeNat (u v₀)) :
    let C₉ := linear_form_two_log_kappa9_unconditional.choose
    let y : ℕ → Fin m := fun t => nextV^[t] v₀
    let H := ∑ t ∈ Finset.range ℓ, h (y t)
    let D := ∑ t ∈ Finset.range ℓ, d (y t)
    let A := H + D + h (y ℓ) - h (y 0)
    (M_lo : ℝ) < C₉ * (ℓ : ℝ) * (A : ℝ) ^ 9 := by
  intro C₉ y H D A
  have hC₉_pos : 0 < C₉ := linear_form_two_log_kappa9_unconditional.choose_spec.2.1
  have hmeasure := linear_form_two_log_kappa9_unconditional.choose_spec.2.2
  have hyV : ∀ t : ℕ, y t ∈ V := mvcd_iter_mem hbij hv₀
  have hstepR : ∀ t : ℕ, (2 : ℝ) ^ (h (y t) + d (y t)) * ((x (y (t + 1)) + 1 : ℕ) : ℝ) =
        (3 : ℝ) ^ h (y t) * ((x (y t) + 1 : ℕ) : ℝ) * (1 + ((2 : ℝ) ^ d (y t) - 1) / ((3 : ℝ) ^ h (y t) * (u (y t) : ℝ))) := fun t => by
    have hs := hcoup (y t) (hyV t)
    have hsn := hcoup (y (t + 1)) (hyV (t + 1))
    have hy1 : y (t + 1) = nextV (y t) := Function.iterate_succ_apply' nextV t v₀
    have h1d : 1 ≤ 2 ^ d (y t) := Nat.one_le_pow _ 2 (by decide)
    have hlin : 2 ^ (h (y t) + d (y t)) * (x (y (t + 1)) + 1) =
        3 ^ h (y t) * (x (y t) + 1) + 2 ^ h (y t) * (2 ^ d (y t) - 1) := by
      have hn : 2 ^ d (y t) * (x (nextV (y t)) + 1) = (2 ^ d (y t) * x (nextV (y t)) + 1) + (2 ^ d (y t) - 1) := by zify [h1d]; ring
      calc 2 ^ (h (y t) + d (y t)) * (x (y (t + 1)) + 1)
          = 2 ^ h (y t) * (2 ^ d (y t) * (x (nextV (y t)) + 1)) := by rw [hy1, pow_add, mul_assoc]
        _ = 2 ^ h (y t) * ((2 ^ d (y t) * x (nextV (y t)) + 1) + (2 ^ d (y t) - 1)) := by rw [hn]
        _ = 2 ^ h (y t) * (3 ^ h (y t) * u (y t) + (2 ^ d (y t) - 1)) := by rw [hs.2.2.2.2.2]
        _ = 3 ^ h (y t) * (2 ^ h (y t) * u (y t)) + 2 ^ h (y t) * (2 ^ d (y t) - 1) := by ring
        _ = 3 ^ h (y t) * (x (y t) + 1) + 2 ^ h (y t) * (2 ^ d (y t) - 1) := by rw [← hs.2.2.2.2.1]
    have hlinR : (2 : ℝ) ^ (h (y t) + d (y t)) * ((x (y (t + 1)) + 1 : ℕ) : ℝ) =
        (3 : ℝ) ^ h (y t) * ((x (y t) + 1 : ℕ) : ℝ) + (2 : ℝ) ^ h (y t) * ((2 : ℝ) ^ d (y t) - 1) := by
      have h1 : ((2 ^ d (y t) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ d (y t) - 1 := by rw [Nat.cast_sub h1d]; norm_num
      calc (2 : ℝ) ^ (h (y t) + d (y t)) * ((x (y (t + 1)) + 1 : ℕ) : ℝ)
          = ((2 ^ (h (y t) + d (y t)) * (x (y (t + 1)) + 1) : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ = ((3 ^ h (y t) * (x (y t) + 1) + 2 ^ h (y t) * (2 ^ d (y t) - 1) : ℕ) : ℝ) := by rw [hlin]
        _ = (3 : ℝ) ^ h (y t) * ((x (y t) + 1 : ℕ) : ℝ) + (2 : ℝ) ^ h (y t) * ((2 : ℝ) ^ d (y t) - 1) := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, h1,
                show ((3 ^ h (y t) : ℕ) : ℝ) = (3 : ℝ) ^ h (y t) by push_cast; rfl,
                show ((2 ^ h (y t) : ℕ) : ℝ) = (2 : ℝ) ^ h (y t) by push_cast; rfl]
    have hxy : ((x (y t) + 1 : ℕ) : ℝ) = (2 : ℝ) ^ h (y t) * (u (y t) : ℝ) := by exact_mod_cast hs.2.2.2.2.1
    rw [hlinR, hxy]
    have hu_ne : (u (y t) : ℝ) ≠ 0 := by exact_mod_cast (by omega : u (y t) ≠ 0)
    have h3_ne : (3 : ℝ) ^ h (y t) ≠ 0 := by positivity
    field_simp [hu_ne, h3_ne]
  let z : ℕ → ℝ := fun t => ((2 : ℝ) ^ d (y t) - 1) / ((3 : ℝ) ^ h (y t) * (u (y t) : ℝ))
  have hz_bounds : ∀ t : ℕ, t < ℓ → 0 < z t ∧ z t < 1 / (M_lo : ℝ) := fun t ht => by
    have hs := hcoup (y t) (hyV t)
    have hy1 : y (t + 1) = nextV (y t) := Function.iterate_succ_apply' nextV t v₀
    have h2d2 : (2 : ℝ) ≤ (2 : ℝ) ^ d (y t) := by
      exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hs.2.1)
    have hz_pos : 0 < z t := by dsimp [z]; exact div_pos (by linarith) (by exact_mod_cast Nat.mul_pos (pow_pos (by decide) _) hs.2.2.1)
    have hden_eq : (3 : ℝ) ^ h (y t) * (u (y t) : ℝ) = (2 : ℝ) ^ d (y t) * (x (y (t + 1)) : ℝ) + 1 := by
      rw [hy1]; exact_mod_cast hs.2.2.2.2.2.symm
    have hx_ge : (M_lo : ℝ) ≤ (x (y (t + 1)) : ℝ) := by exact_mod_cast hM_arc t ht
    have hMlo_pos : (0 : ℝ) < (M_lo : ℝ) := by exact_mod_cast (by omega : 0 < M_lo)
    have hdiv : z t < 1 / (M_lo : ℝ) := by
      dsimp [z]; rw [hden_eq, div_lt_div_iff₀ (by positivity) hMlo_pos]
      have hmul := mul_le_mul_of_nonneg_left hx_ge (by positivity : 0 ≤ (2 : ℝ) ^ d (y t))
      linarith only [hmul]
    exact ⟨hz_pos, hdiv⟩
  have hprod_id : ∀ n : ℕ, (2 : ℝ) ^ (∑ t ∈ Finset.range n, (h (y t) + d (y t))) * ((x (y n) + 1 : ℕ) : ℝ) =
      (3 : ℝ) ^ (∑ t ∈ Finset.range n, h (y t)) * ((x (y 0) + 1 : ℕ) : ℝ) * ∏ t ∈ Finset.range n, (1 + z t) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.prod_range_succ]
        calc (2 : ℝ) ^ (∑ t ∈ Finset.range n, (h (y t) + d (y t)) + (h (y n) + d (y n))) * ((x (y (n + 1)) + 1 : ℕ) : ℝ)
            = (2 : ℝ) ^ (∑ t ∈ Finset.range n, (h (y t) + d (y t))) * ((2 : ℝ) ^ (h (y n) + d (y n)) * ((x (y (n + 1)) + 1 : ℕ) : ℝ)) := by rw [pow_add, mul_assoc]
          _ = (2 : ℝ) ^ (∑ t ∈ Finset.range n, (h (y t) + d (y t))) * ((3 : ℝ) ^ h (y n) * ((x (y n) + 1 : ℕ) : ℝ) * (1 + z n)) := by rw [hstepR n]
          _ = ((2 : ℝ) ^ (∑ t ∈ Finset.range n, (h (y t) + d (y t))) * ((x (y n) + 1 : ℕ) : ℝ)) * ((3 : ℝ) ^ h (y n) * (1 + z n)) := by ring
          _ = ((3 : ℝ) ^ (∑ t ∈ Finset.range n, h (y t)) * ((x (y 0) + 1 : ℕ) : ℝ) * ∏ t ∈ Finset.range n, (1 + z t)) * ((3 : ℝ) ^ h (y n) * (1 + z n)) := by rw [ih]
          _ = (3 : ℝ) ^ (∑ t ∈ Finset.range n, h (y t) + h (y n)) * ((x (y 0) + 1 : ℕ) : ℝ) * ((∏ t ∈ Finset.range n, (1 + z t)) * (1 + z n)) := by rw [pow_add]; ring
  have hpi_ℓ := hprod_id ℓ
  have hsum_split : ∑ t ∈ Finset.range ℓ, (h (y t) + d (y t)) = H + D := Finset.sum_add_distrib
  rw [hsum_split] at hpi_ℓ
  change (2 : ℝ) ^ (H + D) * ((x (y ℓ) + 1 : ℕ) : ℝ) =
    (3 : ℝ) ^ H * ((x (y 0) + 1 : ℕ) : ℝ) * ∏ t ∈ Finset.range ℓ, (1 + z t) at hpi_ℓ
  have hh0_le_H : h (y 0) ≤ H := by
    have h0mem : 0 ∈ Finset.range ℓ := Finset.mem_range.mpr hℓ
    exact Finset.single_le_sum (f := fun t => h (y t)) (fun _ _ => Nat.zero_le _) h0mem
  have hℓ_le_D : ℓ ≤ D := by
    calc ℓ = ∑ _t ∈ Finset.range ℓ, 1 := by simp
      _ ≤ D := Finset.sum_le_sum fun t _ => (hcoup (y t) (hyV t)).2.1
  have hA1 : 1 ≤ A := by dsimp [A]; omega
  let W := threeFreeNat (u (y 0))
  let kv := padicValNat 3 (u (y 0))
  let knv := padicValNat 3 (u (y ℓ))
  have htf_v := threeFreeNat_spec (hcoup (y 0) (hyV 0)).2.2.1
  have htf_ℓ := threeFreeNat_spec (hcoup (y ℓ) (hyV ℓ)).2.2.1
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast htf_v.2.1
  have hx0_eq : ((x (y 0) + 1 : ℕ) : ℝ) = (2 : ℝ) ^ h (y 0) * (3 : ℝ) ^ kv * (W : ℝ) := by
    have hnat : x (y 0) + 1 = 2 ^ h (y 0) * (3 ^ kv * W) := by rw [(hcoup (y 0) (hyV 0)).2.2.2.2.1, htf_v.1]
    exact_mod_cast (by linarith only [hnat] : x (y 0) + 1 = 2 ^ h (y 0) * 3 ^ kv * W)
  have hxℓ_eq : ((x (y ℓ) + 1 : ℕ) : ℝ) = (2 : ℝ) ^ h (y ℓ) * (3 : ℝ) ^ knv * (W : ℝ) := by
    have hW' : threeFreeNat (u (y ℓ)) = W := hW
    have hnat : x (y ℓ) + 1 = 2 ^ h (y ℓ) * (3 ^ knv * W) := by
      rw [(hcoup (y ℓ) (hyV ℓ)).2.2.2.2.1, ← hW', htf_ℓ.1]
    exact_mod_cast (by linarith only [hnat] : x (y ℓ) + 1 = 2 ^ h (y ℓ) * 3 ^ knv * W)
  have hpow2_eq : H + D + h (y ℓ) = h (y 0) + A := by dsimp [A]; omega
  have hrat_eq : (2 : ℝ) ^ A * (3 : ℝ) ^ knv / (3 : ℝ) ^ (H + kv) = ∏ t ∈ Finset.range ℓ, (1 + z t) := by
    rw [hx0_eq, hxℓ_eq] at hpi_ℓ
    have h1 : (2 : ℝ) ^ (H + D) * ((2 : ℝ) ^ h (y ℓ) * (3 : ℝ) ^ knv * (W : ℝ)) =
        (2 : ℝ) ^ h (y 0) * (W : ℝ) * ((2 : ℝ) ^ A * (3 : ℝ) ^ knv) := by
      have : (2 : ℝ) ^ (H + D) * (2 : ℝ) ^ h (y ℓ) = (2 : ℝ) ^ h (y 0) * (2 : ℝ) ^ A := by
        rw [← pow_add, ← pow_add, hpow2_eq]
      calc (2 : ℝ) ^ (H + D) * ((2 : ℝ) ^ h (y ℓ) * (3 : ℝ) ^ knv * (W : ℝ))
          = ((2 : ℝ) ^ (H + D) * (2 : ℝ) ^ h (y ℓ)) * (3 : ℝ) ^ knv * (W : ℝ) := by ring
        _ = ((2 : ℝ) ^ h (y 0) * (2 : ℝ) ^ A) * (3 : ℝ) ^ knv * (W : ℝ) := by rw [this]
        _ = (2 : ℝ) ^ h (y 0) * (W : ℝ) * ((2 : ℝ) ^ A * (3 : ℝ) ^ knv) := by ring
    have h2 : (3 : ℝ) ^ H * ((2 : ℝ) ^ h (y 0) * (3 : ℝ) ^ kv * (W : ℝ)) =
        (2 : ℝ) ^ h (y 0) * (W : ℝ) * (3 : ℝ) ^ (H + kv) := by rw [pow_add]; ring
    rw [h1, h2] at hpi_ℓ
    have hnz2W : (2 : ℝ) ^ h (y 0) * (W : ℝ) ≠ 0 := by positivity
    have hmul := mul_left_cancel₀ hnz2W (by linarith only [hpi_ℓ] :
      (2 : ℝ) ^ h (y 0) * (W : ℝ) * ((2 : ℝ) ^ A * (3 : ℝ) ^ knv) =
        (2 : ℝ) ^ h (y 0) * (W : ℝ) * ((3 : ℝ) ^ (H + kv) * ∏ t ∈ Finset.range ℓ, (1 + z t)))
    rw [div_eq_iff (by positivity : (3 : ℝ) ^ (H + kv) ≠ 0)]
    linarith only [hmul]
  have hfac_pos : ∀ t ∈ Finset.range ℓ, (1 + z t) ≠ 0 := fun t ht => by
    have := (hz_bounds t (Finset.mem_range.mp ht)).1; linarith
  have hlog_eq : (A : ℝ) * Real.log 2 - ((H : ℝ) + (kv : ℝ) - (knv : ℝ)) * Real.log 3 =
      ∑ t ∈ Finset.range ℓ, Real.log (1 + z t) := by
    have hl := congrArg Real.log hrat_eq
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_prod hfac_pos] at hl
    push_cast at hl ⊢
    linarith only [hl]
  have hsum_pos : 0 < ∑ t ∈ Finset.range ℓ, Real.log (1 + z t) :=
    Finset.sum_pos (fun t ht => Real.log_pos (by linarith only [(hz_bounds t (Finset.mem_range.mp ht)).1]))
      ⟨0, Finset.mem_range.mpr hℓ⟩
  have hsum_ub : ∑ t ∈ Finset.range ℓ, Real.log (1 + z t) < (ℓ : ℝ) / (M_lo : ℝ) := calc
    ∑ t ∈ Finset.range ℓ, Real.log (1 + z t)
        < ∑ t ∈ Finset.range ℓ, z t := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hℓ⟩
            fun t ht => (Real.log_lt_iff_lt_exp (by linarith only [(hz_bounds t (Finset.mem_range.mp ht)).1])).mpr
              (by linarith only [Real.add_one_lt_exp (hz_bounds t (Finset.mem_range.mp ht)).1.ne'])
    _ < ∑ _t ∈ Finset.range ℓ, (1 : ℝ) / (M_lo : ℝ) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hℓ⟩
            fun t ht => (hz_bounds t (Finset.mem_range.mp ht)).2
    _ = (ℓ : ℝ) / (M_lo : ℝ) := by simp [div_eq_mul_inv]
  have hlt_half : (ℓ : ℝ) / (M_lo : ℝ) ≤ 1 / 2 := by
    have hMlo_pos : (0 : ℝ) < (M_lo : ℝ) := by exact_mod_cast (by omega : 0 < M_lo)
    rw [div_le_div_iff₀ hMlo_pos (by norm_num)]
    exact_mod_cast (by omega : ℓ * 2 ≤ 1 * M_lo)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
      have h_sq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by rw [h_sq]; linarith only [Real.exp_one_lt_d9]
      nlinarith only [hlt, Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  have hlog3_gt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hknv_lt : knv < H + kv := by
    by_contra hge
    have hle : ((H : ℝ) + (kv : ℝ) - (knv : ℝ)) ≤ 0 := by
      have hneg : ((H + kv : ℤ) - (knv : ℤ)) ≤ 0 := by omega
      have : (((H + kv : ℤ) - (knv : ℤ) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hneg
      push_cast at this; linarith only [this]
    have h1 : (A : ℝ) * Real.log 2 ≤ (A : ℝ) * Real.log 2 - ((H : ℝ) + (kv : ℝ) - (knv : ℝ)) * Real.log 3 := by
      have := mul_nonpos_of_nonpos_of_nonneg hle (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
      linarith only [this]
    have hA_ge : Real.log 2 ≤ (A : ℝ) * Real.log 2 := by
      have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
      nlinarith only [hAR, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    linarith only [hA_ge, h1, hlog_eq, hsum_ub, hlt_half, hlog2_gt]
  let B := H + kv - knv
  have hB1 : 1 ≤ B := by omega
  have hlog_eq' : (A : ℝ) * Real.log 2 - (B : ℝ) * Real.log 3 = ∑ t ∈ Finset.range ℓ, Real.log (1 + z t) := by
    have : (H : ℝ) + (kv : ℝ) - (knv : ℝ) = (B : ℝ) := by
      dsimp [B]; rw [Nat.cast_sub hknv_lt.le, Nat.cast_add]
    rw [← hlog_eq, this]
  have hB_le_A : B ≤ A := by
    by_contra hgt_AB
    have hBA : (A : ℝ) * Real.log 3 < (B : ℝ) * Real.log 3 :=
      mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : A < B)) (Real.log_pos (by norm_num))
    have hA23 : (A : ℝ) * Real.log 2 ≤ (A : ℝ) * Real.log 3 := mul_le_mul_of_nonneg_left hlog3_gt.le (Nat.cast_nonneg _)
    linarith only [hlog_eq', hsum_pos, hBA, hA23]
  have hm := hmeasure A B hA1 hB_le_A
  rw [show (A : ℝ) ^ (9 : ℝ) = (A : ℝ) ^ (9 : ℕ) by norm_cast] at hm
  have hdiff_lt : |(A : ℝ) * Real.log 2 - (B : ℝ) * Real.log 3| < (ℓ : ℝ) / (M_lo : ℝ) := by
    rw [abs_of_pos (by linarith only [hlog_eq', hsum_pos]), hlog_eq']; exact hsum_ub
  have hmul : (1 : ℝ) < ((ℓ : ℝ) / (M_lo : ℝ)) * (C₉ * (A : ℝ) ^ 9) := calc
    (1 : ℝ) ≤ |(A : ℝ) * Real.log 2 - (B : ℝ) * Real.log 3| * (C₉ * (A : ℝ) ^ 9) := hm
    _ < ((ℓ : ℝ) / (M_lo : ℝ)) * (C₉ * (A : ℝ) ^ 9) :=
        mul_lt_mul_of_pos_right hdiff_lt (mul_pos hC₉_pos (pow_pos (by exact_mod_cast hA1) 9))
  have hMlo_pos : (0 : ℝ) < (M_lo : ℝ) := by exact_mod_cast (by omega : 0 < M_lo)
  have hdiv' : ((ℓ : ℝ) / (M_lo : ℝ)) * (C₉ * (A : ℝ) ^ 9) = (C₉ * (ℓ : ℝ) * (A : ℝ) ^ 9) / (M_lo : ℝ) := by ring
  rw [hdiv', one_lt_div hMlo_pos] at hmul
  exact hmul

/-! ## 3. All-`D_W` Core-Diversity Effective Finiteness & `F2` `D_W = 2` Contrast -/

private lemma mvcd_exists_preimage_iter {m : ℕ} {nextV : Fin m → Fin m} {V : Finset (Fin m)}
    (hbij : Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m))) :
    ∀ t : ℕ, ∀ v ∈ V, ∃ w ∈ V, nextV^[t] w = v
  | 0, v, hv => ⟨v, hv, rfl⟩
  | t + 1, v, hv => by
      obtain ⟨w', hw', hnext⟩ := mvcd_exists_preimage_iter hbij t v hv
      rcases hbij.2.2 hw' with ⟨w, hw, rfl⟩
      exact ⟨w, hw, by rw [Function.iterate_succ_apply, hnext]⟩

/-- **Unconditional All-`r`, All-`D_W` Core-Diversity Finiteness (`Track 43C`):**
For EVERY finite `{2, 3}`-free valley-core diversity bound `D_W ≥ 1`, there exist explicit universal
constants `X_DW, M_DW ≥ 1` capping `x v ≤ X_DW`, `V.card ≤ X_DW`, and `m ≤ M_DW` across EVERY
scale-matched primitive Collatz (`c = 1`) cycle with `(V.image (fun v => threeFreeNat (u v))).card ≤ D_W`. -/
theorem all_r_bounded_sixFree_core_diversity_finiteness :
    ∀ D_W : ℕ, 1 ≤ D_W → ∃ X_DW M_DW : ℕ, 1 ≤ X_DW ∧ 1 ≤ M_DW ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
        (_hgt : ∀ t : Fin m, 1 < x t),
        let hm := hp.2.2.2.1
        let V := cycleValleys hm a
        ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
          (Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
            ∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
              x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v) ∧
          ((V.image (fun v => threeFreeNat (u v))).card ≤ D_W →
            (∀ v ∈ V, x v ≤ X_DW) ∧ V.card ≤ X_DW ∧ m ≤ M_DW) := by
  intro D_W hDW
  let C₉ := linear_form_two_log_kappa9_unconditional.choose
  let C_big := (Nat.ceil C₉ + 1) * D_W * (4 * D_W * (2 ^ D_W + 1)) ^ 9 + 2
  let Q₀ := max 73 (max C_big (2 * D_W + 4))
  let K₀ := (Q₀ + 1) * 2 ^ D_W + 1
  let X_DW := 2 ^ K₀
  let M_DW := X_DW * (Nat.log 2 (X_DW + 1) + 1)
  refine ⟨X_DW, M_DW, Nat.one_le_pow K₀ 2 (by decide), Nat.mul_pos (Nat.one_le_pow K₀ 2 (by decide)) (Nat.succ_pos _),
    fun {m} x a hp hgt => ?_⟩
  let hm := hp.2.2.2.1
  let V := cycleValleys hm a
  rcases exact_valley_two_adic_factorisation_and_peak_coupling x a hp hgt with
    ⟨h, d, u, nextV, hbij, _, _, _, hv_all, _, _, ⟨v_max, hvmax_mem, hvmax_le, hm_log⟩⟩
  have hcoup : ∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
      x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v := fun v hv => by
    have hs := hv_all v hv
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩
  refine ⟨h, d, u, nextV, ⟨hbij, hcoup⟩, fun hdiv => ?_⟩
  obtain ⟨w₀, hw₀_mem, hw₀_end⟩ := mvcd_exists_preimage_iter hbij D_W v_max hvmax_mem
  let w : ℕ → Fin m := fun t => nextV^[t] w₀
  have hw_mem : ∀ t : ℕ, w t ∈ V := mvcd_iter_mem hbij hw₀_mem
  have hmaps : ∀ i ∈ Finset.range (D_W + 1), threeFreeNat (u (w i)) ∈ V.image (fun v => threeFreeNat (u v)) :=
    fun i _ => Finset.mem_image_of_mem _ (hw_mem i)
  have hlt_card : (V.image (fun v => threeFreeNat (u v))).card < (Finset.range (D_W + 1)).card := by
    change (V.image (fun v => threeFreeNat (u v))).card ≤ D_W at hdiv
    rw [Finset.card_range]; omega
  obtain ⟨i, hi, j, hj, hij_ne, hW_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card hmaps
  have hi_le : i ≤ D_W := by rw [Finset.mem_range] at hi; omega
  have hj_le : j ≤ D_W := by rw [Finset.mem_range] at hj; omega
  obtain ⟨i', j', hij_lt, hj'_le, hW_eq'⟩ :
      ∃ i' j' : ℕ, i' < j' ∧ j' ≤ D_W ∧ threeFreeNat (u (w i')) = threeFreeNat (u (w j')) := by
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt_ij
    · exact ⟨i, j, hlt, hj_le, hW_eq⟩
    · exact ⟨j, i, hgt_ij, hi_le, hW_eq.symm⟩
  let ℓ := j' - i'
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ_DW : ℓ ≤ D_W := by omega
  have hiter_add : ∀ t : ℕ, nextV^[t] (w i') = w (i' + t) := fun t => by
    dsimp [w]; rw [← Function.iterate_add_apply, Nat.add_comm t i']
  have hW_arc : threeFreeNat (u (nextV^[ℓ] (w i'))) = threeFreeNat (u (w i')) := by
    rw [hiter_add ℓ, show i' + ℓ = j' by omega]; exact hW_eq'.symm
  let M_max := x v_max
  let K := Nat.log 2 (M_max + 1) + 1
  let Q := (K - 1) / (2 ^ D_W)
  have hQ_lt_Q0 : Q < Q₀ := by
    by_contra hQ_ge
    have hQ73 : 73 ≤ Q := le_trans (le_max_left _ _) (not_lt.mp hQ_ge)
    have hQC : C_big ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_right 73 _)) (not_lt.mp hQ_ge)
    have hQ2D : 2 * D_W + 4 ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_right 73 _)) (not_lt.mp hQ_ge)
    have hM_lo_sq : ∀ t : ℕ, 2 ^ Q ≤ x (w t) + 1 ∨ D_W < t := fun t => by
      by_cases ht : t ≤ D_W
      · left
        have hiter_end : nextV^[D_W - t] (w t) = v_max := by
          dsimp [w]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht]; exact hw₀_end
        have hup : M_max + 1 ≤ (x (w t) + 1) ^ (2 ^ (D_W - t)) := by
          dsimp [M_max]; rw [← hiter_end]; exact mvcd_iter_add_one_le hbij hcoup (D_W - t) (w t) (hw_mem t)
        have hup2 : M_max + 1 ≤ (x (w t) + 1) ^ (2 ^ D_W) :=
          hup.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
        have h2Q_pow : (2 ^ Q) ^ (2 ^ D_W) ≤ M_max + 1 := by
          rw [← pow_mul]
          have hmul : Q * 2 ^ D_W ≤ K - 1 := by
            rw [mul_comm]; exact Nat.mul_div_le (K - 1) (2 ^ D_W)
          have hK1 : 2 ^ (K - 1) ≤ M_max + 1 := by
            dsimp [K]; simpa using Nat.pow_log_le_self 2 (by omega : M_max + 1 ≠ 0)
          exact (Nat.pow_le_pow_right (by decide) hmul).trans hK1
        exact le_of_pow_le_pow_left₀ (by positivity : 2 ^ D_W ≠ 0) (by positivity) (h2Q_pow.trans hup2)
      · right; omega
    let M_lo := 2 ^ Q - 1
    have hMlo_arc : ∀ t : ℕ, t < ℓ → M_lo ≤ x (nextV^[t + 1] (w i')) := fun t ht => by
      rw [hiter_add (t + 1)]
      rcases hM_lo_sq (i' + (t + 1)) with hle | hgt_D
      · dsimp [M_lo]; omega
      · omega
    have h2ℓ_le : 2 * ℓ ≤ M_lo := by
      have h2Q4 : 2 * D_W + 4 ≤ 2 ^ Q := le_trans hQ2D (Nat.lt_pow_self (by decide : 1 < 2)).le
      dsimp [M_lo]; omega
    have hpinch := same_sixFree_core_arc_two_log_pinch x hgt V h d u nextV hbij hcoup
      (hw_mem i') hℓ1 h2ℓ_le hMlo_arc hW_arc
    have hK_ub : K ≤ (Q + 1) * 2 ^ D_W + 1 := by
      have hdiv : K - 1 < (Q + 1) * 2 ^ D_W := by
        rw [mul_comm]; exact Nat.lt_mul_div_succ (K - 1) (pow_pos (by decide) D_W)
      omega
    have hK_ub2 : K ≤ (2 ^ D_W + 1) * (2 * Q + 3) := by
      have h1 : (Q + 1) * 2 ^ D_W + 1 ≤ (2 ^ D_W + 1) * (Q + 1) := by nlinarith only [show 1 ≤ Q + 1 by omega]
      have h2 : (2 ^ D_W + 1) * (Q + 1) ≤ (2 ^ D_W + 1) * (2 * Q + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      exact hK_ub.trans (h1.trans h2)
    have hA_ub : (∑ t ∈ Finset.range ℓ, h (nextV^[t] (w i'))) +
          (∑ t ∈ Finset.range ℓ, d (nextV^[t] (w i'))) + h (nextV^[ℓ] (w i')) - h (nextV^[0] (w i')) ≤
        4 * D_W * (2 ^ D_W + 1) * (2 * Q + 3) := by
      have h_bnd : ∀ v ∈ V, h v ≤ K ∧ d v ≤ 2 * K := fun v hv => by
        have hsv := hcoup v hv
        have hv_max : x v + 1 ≤ M_max + 1 := by dsimp [M_max]; exact Nat.add_le_add_right (hvmax_le v hv) 1
        have hlt2 : M_max + 1 < 2 ^ K := Nat.lt_pow_succ_log_self (by decide) (M_max + 1)
        have h2h_lt : 2 ^ h v < 2 ^ K := by
          have h1 : 2 ^ h v ≤ 2 ^ h v * u v := Nat.le_mul_of_pos_right _ hsv.2.2.1
          omega
        have hhK : h v ≤ K := ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2h_lt).le
        have h2d_lt : 2 ^ d v < 2 ^ (2 * K) := by
          have h1 : 2 ^ d v ≤ 2 ^ d v * x (nextV v) := Nat.le_mul_of_pos_right _ (by have := hgt (nextV v); omega)
          have h3K : 3 ^ h v * u v ≤ (x v + 1) ^ 2 := by
            have h13 : 3 ^ h v ≤ (2 ^ h v) ^ 2 := by
              rw [← pow_mul, mul_comm (h v) 2, pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _
            have hu2 : u v ≤ (u v) ^ 2 := by nlinarith only [hsv.2.2.1]
            calc 3 ^ h v * u v ≤ (2 ^ h v) ^ 2 * (u v) ^ 2 := Nat.mul_le_mul h13 hu2
              _ = (2 ^ h v * u v) ^ 2 := by ring
              _ = (x v + 1) ^ 2 := by rw [← hsv.2.2.2.2.1]
          have hsq_lt : (x v + 1) ^ 2 < 2 ^ (2 * K) := by
            have hlt' : x v + 1 < 2 ^ K := lt_of_le_of_lt hv_max hlt2
            calc (x v + 1) ^ 2 < (2 ^ K) ^ 2 := Nat.pow_lt_pow_left hlt' (by decide)
              _ = 2 ^ (2 * K) := by rw [← pow_mul, mul_comm K 2]
          omega
        exact ⟨hhK, ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2d_lt).le⟩
      have hH : ∑ t ∈ Finset.range ℓ, h (nextV^[t] (w i')) ≤ ℓ * K := calc
        ∑ t ∈ Finset.range ℓ, h (nextV^[t] (w i')) ≤ ∑ _t ∈ Finset.range ℓ, K :=
          Finset.sum_le_sum fun t ht => (h_bnd _ (by rw [hiter_add t]; exact hw_mem _)).1
        _ = ℓ * K := by simp
      have hD : ∑ t ∈ Finset.range ℓ, d (nextV^[t] (w i')) ≤ ℓ * (2 * K) := calc
        ∑ t ∈ Finset.range ℓ, d (nextV^[t] (w i')) ≤ ∑ _t ∈ Finset.range ℓ, (2 * K) :=
          Finset.sum_le_sum fun t ht => (h_bnd _ (by rw [hiter_add t]; exact hw_mem _)).2
        _ = ℓ * (2 * K) := by simp
      have hhℓ : h (nextV^[ℓ] (w i')) ≤ K := (h_bnd _ (by rw [hiter_add ℓ]; exact hw_mem _)).1
      have hsum_le : (∑ t ∈ Finset.range ℓ, h (nextV^[t] (w i'))) +
            (∑ t ∈ Finset.range ℓ, d (nextV^[t] (w i'))) + h (nextV^[ℓ] (w i')) - h (nextV^[0] (w i')) ≤
          4 * D_W * K := by
        have h3ℓ1 : ℓ * K + ℓ * (2 * K) + K ≤ 4 * D_W * K := by nlinarith only [hℓ1, hℓ_DW]
        omega
      calc _ ≤ 4 * D_W * K := hsum_le
        _ ≤ 4 * D_W * ((2 ^ D_W + 1) * (2 * Q + 3)) := Nat.mul_le_mul_left _ hK_ub2
        _ = 4 * D_W * (2 ^ D_W + 1) * (2 * Q + 3) := by ring
    have h10 := vcc_two_k_add_three_pow_10_le Q hQ73
    have hC_lt : (C_big - 1) * (2 * Q + 3) ^ 9 ≤ 2 ^ Q - 1 := by
      have hmul : C_big * (2 * Q + 3) ^ 9 ≤ 2 ^ Q := calc
        C_big * (2 * Q + 3) ^ 9 ≤ (2 * Q + 3) * (2 * Q + 3) ^ 9 := Nat.mul_le_mul_right _ (by omega)
        _ = (2 * Q + 3) ^ 10 := by rw [← pow_succ']
        _ ≤ 2 ^ Q := h10
      have h1pow : 1 ≤ (2 * Q + 3) ^ 9 := Nat.one_le_pow 9 _ (by omega)
      have h12Q : 1 ≤ 2 ^ Q := Nat.one_le_pow Q 2 (by decide)
      have hC1 : 1 ≤ C_big := by dsimp [C_big]; omega
      have hexp : C_big * (2 * Q + 3) ^ 9 = (C_big - 1) * (2 * Q + 3) ^ 9 + (2 * Q + 3) ^ 9 := by
        calc C_big * (2 * Q + 3) ^ 9 = (C_big - 1 + 1) * (2 * Q + 3) ^ 9 := by rw [Nat.sub_add_cancel hC1]
          _ = (C_big - 1) * (2 * Q + 3) ^ 9 + (2 * Q + 3) ^ 9 := by ring
      omega
    have hRHS_le : C₉ * (ℓ : ℝ) * ((4 * D_W * (2 ^ D_W + 1) * (2 * Q + 3) : ℕ) : ℝ) ^ 9 ≤
        ((C_big - 1 : ℕ) : ℝ) * ((2 * Q + 3 : ℕ) : ℝ) ^ 9 := by
      have hC9_le : C₉ ≤ (Nat.ceil C₉ + 1 : ℕ) := by have := Nat.le_ceil C₉; push_cast; linarith
      have hℓ_R : (ℓ : ℝ) ≤ (D_W : ℝ) := by exact_mod_cast hℓ_DW
      have hsplit : ((4 * D_W * (2 ^ D_W + 1) * (2 * Q + 3) : ℕ) : ℝ) ^ 9 =
          ((4 * D_W * (2 ^ D_W + 1) : ℕ) : ℝ) ^ 9 * ((2 * Q + 3 : ℕ) : ℝ) ^ 9 := by
        push_cast; ring
      rw [hsplit]
      have h_prod : C₉ * (ℓ : ℝ) * ((4 * D_W * (2 ^ D_W + 1) : ℕ) : ℝ) ^ 9 ≤ ((C_big - 1 : ℕ) : ℝ) := calc
        C₉ * (ℓ : ℝ) * ((4 * D_W * (2 ^ D_W + 1) : ℕ) : ℝ) ^ 9
            ≤ ((Nat.ceil C₉ + 1 : ℕ) : ℝ) * (D_W : ℝ) * ((4 * D_W * (2 ^ D_W + 1) : ℕ) : ℝ) ^ 9 := by
              gcongr
        _ ≤ ((C_big - 1 : ℕ) : ℝ) := by
          have hCeq : C_big - 1 = (Nat.ceil C₉ + 1) * D_W * (4 * D_W * (2 ^ D_W + 1)) ^ 9 + 1 := by dsimp [C_big]
          rw [hCeq]; push_cast; linarith
      calc C₉ * (ℓ : ℝ) * (((4 * D_W * (2 ^ D_W + 1) : ℕ) : ℝ) ^ 9 * ((2 * Q + 3 : ℕ) : ℝ) ^ 9)
          = (C₉ * (ℓ : ℝ) * ((4 * D_W * (2 ^ D_W + 1) : ℕ) : ℝ) ^ 9) * ((2 * Q + 3 : ℕ) : ℝ) ^ 9 := by ring
        _ ≤ ((C_big - 1 : ℕ) : ℝ) * ((2 * Q + 3 : ℕ) : ℝ) ^ 9 := mul_le_mul_of_nonneg_right h_prod (by positivity)
    have hpinch_ub : ((M_lo : ℕ) : ℝ) < C₉ * (ℓ : ℝ) * ((4 * D_W * (2 ^ D_W + 1) * (2 * Q + 3) : ℕ) : ℝ) ^ 9 := by
      have hC9_pos : 0 < C₉ := linear_form_two_log_kappa9_unconditional.choose_spec.2.1
      have hpow9 : (((((∑ t ∈ Finset.range ℓ, h (nextV^[t] (w i'))) + (∑ t ∈ Finset.range ℓ, d (nextV^[t] (w i'))) + h (nextV^[ℓ] (w i')) - h (nextV^[0] (w i'))) : ℕ) : ℝ)) ^ 9 ≤
          ((4 * D_W * (2 ^ D_W + 1) * (2 * Q + 3) : ℕ) : ℝ) ^ 9 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hA_ub) 9
      exact hpinch.trans_le (mul_le_mul_of_nonneg_left hpow9 (mul_nonneg hC9_pos.le (Nat.cast_nonneg _)))
    have hC_lt_R : ((C_big - 1 : ℕ) : ℝ) * ((2 * Q + 3 : ℕ) : ℝ) ^ 9 ≤ (M_lo : ℝ) := by exact_mod_cast hC_lt
    linarith only [hpinch_ub, hRHS_le, hC_lt_R]
  have hK_lt_K0 : K ≤ K₀ := by
    have hdiv : K - 1 < (Q + 1) * 2 ^ D_W := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ (K - 1) (pow_pos (by decide) D_W)
    have hQ1 : Q + 1 ≤ Q₀ + 1 := by omega
    have h1 : (Q + 1) * 2 ^ D_W ≤ (Q₀ + 1) * 2 ^ D_W := Nat.mul_le_mul_right _ hQ1
    dsimp [K₀]; omega
  have hMmax_lt : M_max + 1 < 2 ^ K := Nat.lt_pow_succ_log_self (by decide) (M_max + 1)
  have hxmax_le : M_max ≤ X_DW := by
    have hpow : 2 ^ K ≤ X_DW := Nat.pow_le_pow_right (by decide) hK_lt_K0
    omega
  have hv_le : ∀ v ∈ V, x v ≤ X_DW := fun v hv => (hvmax_le v hv).trans hxmax_le
  have hcard_le : V.card ≤ X_DW := by
    have himg : V.image x ⊆ Finset.Icc 1 X_DW := fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      exact Finset.mem_Icc.mpr ⟨(by have := hgt v; omega : 1 ≤ x v), hv_le v hv⟩
    have hcard_eq : (V.image x).card = V.card :=
      Finset.card_image_of_injOn fun v₁ _ v₂ _ heq => hp.2.2.2.2.1 heq
    calc V.card = (V.image x).card := hcard_eq.symm
      _ ≤ (Finset.Icc 1 X_DW).card := Finset.card_le_card himg
      _ = X_DW := by simp [Nat.card_Icc]
  have hm_le : m ≤ M_DW := by
    have hlt2 : M_max + 1 < 2 ^ (Nat.log 2 (X_DW + 1) + 1) :=
      lt_of_le_of_lt (Nat.add_le_add_right hxmax_le 1) (Nat.lt_pow_succ_log_self (by decide) (X_DW + 1))
    have hlog_le : Real.logb 2 ((M_max + 1 : ℕ) : ℝ) ≤ (Nat.log 2 (X_DW + 1) + 1 : ℕ) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2R : ((M_max + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log 2 (X_DW + 1) + 1) := by exact_mod_cast hlt2
      have hl := Real.log_lt_log (by positivity) h2R
      rw [Real.log_pow] at hl
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      exact hl.le
    have hmr_le : (m : ℝ) ≤ (V.card : ℝ) * ((Nat.log 2 (X_DW + 1) + 1 : ℕ) : ℝ) :=
      hm_log.trans (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _))
    have hMDW_le : (V.card : ℝ) * ((Nat.log 2 (X_DW + 1) + 1 : ℕ) : ℝ) ≤ (M_DW : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right (Nat.log 2 (X_DW + 1) + 1) hcard_le
    exact_mod_cast hmr_le.trans hMDW_le
  exact ⟨hv_le, hcard_le, hm_le⟩

/-- **Explicit `F2` (`3x + 5`) `D_W = 2` Multi-Core Cycle Witness (`Track 43C` Contrast):**
Cycle `[23, 37, 29]` (`c = 5`, `m = 3`, `a = ![1, 2, 2]`, `V.card = 2`) satisfies
`∀ t, 5 < x t`, `23 + 5 = 2^2 * 7`, `29 + 5 = 2^1 * 17`, with `threeFreeNat 7 = 7 ≠ 17 = threeFreeNat 17`. -/
theorem f2_3x_plus_5_dw2_contrast_witness :
    IsPrimitiveAffineSyracuseCycle 5 3 ![23, 37, 29] ![1, 2, 2] ∧
    (∀ t : Fin 3, 5 < (![23, 37, 29] : Fin 3 → ℕ) t) ∧
    (cycleValleys (by decide : 1 ≤ 3) ![1, 2, 2]).card = 2 ∧
    (![23, 37, 29] : Fin 3 → ℕ) 0 + 5 = 2 ^ 2 * 7 ∧
    (![23, 37, 29] : Fin 3 → ℕ) 2 + 5 = 2 ^ 1 * 17 ∧
    threeFreeNat 7 = 7 ∧ threeFreeNat 17 = 17 := by
  refine ⟨?_, ?_, ?_, by decide, by decide, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro t; fin_cases t <;> decide
    · intro t; fin_cases t <;> decide
  · intro t; fin_cases t <;> decide
  · decide
  · have htf := threeFreeNat_spec (u := 7) (by decide)
    have h3 : padicValNat 3 7 = 0 := lte3_padicValNat_zero_of_not_dvd (by decide)
    rw [h3, pow_zero, one_mul] at htf; exact htf.1
  · have htf := threeFreeNat_spec (u := 17) (by decide)
    have h3 : padicValNat 3 17 = 0 := lte3_padicValNat_zero_of_not_dvd (by decide)
    rw [h3, pow_zero, one_mul] at htf; exact htf.1

end CollatzAnalytic.MultiValleyCoreDiversityFinitenessAndThreeAdicLTECore

-- APAF Bioinformatics | MultiValleyCoreDiversityFinitenessAndThreeAdicLTECore.lean | Approved | 2026-12-13