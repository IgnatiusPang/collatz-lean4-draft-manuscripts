import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import CollatzLean.ChristoffelCycles

/-!
# Mathlib4 No-Christoffel-Cycles Module & Bridge to `CollatzLean.ChristoffelCycles`

Self-contained, zero-`native_decide`, zero-Baker proof excluding all nontrivial primitive
Christoffel cycles (`Nat.Coprime A S`) and arbitrary non-primitive balanced / Christoffel-power
Collatz cycles (`d = Nat.gcd A S ≥ 1`) for all `1 ≤ A ≤ S` with `(A / d, S / d) ≠ (1, 2)`,
together with explicit bridging theorems back to the root Mathlib-free
`CollatzLean.ChristoffelCycles` definitions (`christoffelTailSum`, `shortcutWordDrift`,
`mechanicalWord`, `mechanicalBit`).
-/

namespace CollatzAnalytic.NoChristoffelCycles

open scoped BigOperators

/-!
## 1. Levi ben Gerson's Theorem (`2^S - 3^A ≠ 1` for `S ≥ 3`) & `{2, 3}`-Coprimality
-/

lemma three_pow_mod_eight (A : ℕ) : 3 ^ A % 8 = 1 ∨ 3 ^ A % 8 = 3 := by
  induction A with
  | zero => left; rfl
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h1 | h3 <;> omega

lemma two_pow_mod_eight_of_ge_three {S : ℕ} (hS : 3 ≤ S) : 2 ^ S % 8 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hS
  rw [pow_add]
  change (8 * 2 ^ k) % 8 = 0
  exact Nat.mul_mod_right 8 (2 ^ k)

/-- **Levi ben Gerson's Theorem (1343):** For `S ≥ 3` and any `A : ℕ`, `2^S ≠ 3^A + 1`. -/
theorem two_pow_ne_three_pow_add_one {S : ℕ} (hS : 3 ≤ S) (A : ℕ) :
    2 ^ S ≠ 3 ^ A + 1 := by
  intro h_eq
  have h2 := two_pow_mod_eight_of_ge_three hS
  have h_mod : 2 ^ S % 8 = (3 ^ A + 1) % 8 := congrArg (· % 8) h_eq
  rcases three_pow_mod_eight A with h3_1 | h3_3 <;> omega

theorem two_pow_sub_three_pow_ne_one {S A : ℕ} (hS : 3 ≤ S) (h_lt : 3 ^ A < 2 ^ S) :
    2 ^ S - 3 ^ A ≠ 1 := by
  intro h_sub
  apply two_pow_ne_three_pow_add_one hS A
  omega

/-- For `S ≥ 1`, `A ≥ 1`, and `3^A < 2^S`, `D := 2^S - 3^A` is coprime to `3^a * 2^b`. -/
theorem coprime_diff_smooth {S A : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S)
    (a b : ℕ) : Nat.Coprime (2 ^ S - 3 ^ A) (3 ^ a * 2 ^ b) := by
  set D := 2 ^ S - 3 ^ A
  have h_eq : D + 3 ^ A = 2 ^ S := Nat.sub_add_cancel (le_of_lt h_lt)
  have h_cop2 : Nat.Coprime D 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h2D
    have h2_pow : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
    have h2_3A : 2 ∣ 3 ^ A := (Nat.dvd_add_right h2D).mp (h_eq ▸ h2_pow)
    have h2_3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_3A
    omega
  have h_cop3 : Nat.Coprime D 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3D
    have h3_pow : 3 ∣ 3 ^ A := dvd_pow_self 3 (by omega)
    have h3_2S : 3 ∣ 2 ^ S := h_eq ▸ dvd_add h3D h3_pow
    have h3_2 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3_2S
    omega
  exact (h_cop3.pow_right a).mul_right (h_cop2.pow_right b)

/-- **Key `{2, 3}`-Smooth Divisibility Obstruction:**
If `(2^S - 3^A) ∣ 3^a * 2^b` with `A ≥ 1`, `S ≥ 3`, and `3^A < 2^S`, we get `False`. -/
theorem not_dvd_smooth_of_ge_three {S A : ℕ} (hS : 3 ≤ S) (hA : 1 ≤ A) (h_lt : 3 ^ A < 2 ^ S)
    (a b : ℕ) (h_dvd : (2 ^ S - 3 ^ A) ∣ 3 ^ a * 2 ^ b) : False := by
  have h_cop := coprime_diff_smooth (by omega) hA h_lt a b
  have h_dvd_one : (2 ^ S - 3 ^ A) ∣ 1 := h_cop.dvd_of_dvd_mul_right (by simpa using h_dvd)
  have h_eq_one : 2 ^ S - 3 ^ A = 1 := Nat.eq_one_of_dvd_one h_dvd_one
  exact two_pow_sub_three_pow_ne_one hS h_lt h_eq_one

/-!
## 2. Mechanical Index Positions `s_j(c) = (j * S + c) / A` & Single-Swap Identity (`c = 0` vs `c = 1`)
-/

/-- Position of the `j`-th `1` in the `c`-th mechanical shift of slope `A / S` (`0 ≤ c < S`). -/
def mechPos (A S c j : ℕ) : ℕ := (j * S + c) / A

/-- Numerator `C(w^(c)) = ∑_{j=0}^{A-1} 3^(A - 1 - j) * 2^(mechPos A S c j)` of the `c`-th shift. -/
def christoffelC (A S c : ℕ) : ℕ :=
  ∑ j ∈ Finset.range A, 3 ^ (A - 1 - j) * 2 ^ (mechPos A S c j)

lemma succ_div_eq_ite {N A : ℕ} (hA : 1 ≤ A) :
    (N + 1) / A = if N % A = A - 1 then N / A + 1 else N / A := by
  have h_div_mod := (Nat.div_add_mod N A).symm
  have h_rem_lt : N % A < A := Nat.mod_lt N (by omega)
  split_ifs with h_max
  · have hN1 : N + 1 = A * (N / A + 1) := by
      calc N + 1 = A * (N / A) + N % A + 1 := by omega
        _ = A * (N / A) + A := by omega
        _ = A * (N / A + 1) := by ring
    rw [hN1, Nat.mul_div_cancel_left _ (by omega)]
  · have h_lt : N % A + 1 < A := by omega
    have hN1 : N + 1 = (N % A + 1) + (N / A) * A := by nlinarith
    rw [hN1, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h_lt, zero_add]

/-- When `Nat.Coprime A S` and `1 ≤ A`, there exists a unique `jStar ∈ Finset.range A`
such that `(jStar * S) % A = A - 1`. -/
theorem exists_unique_carry_index {A S : ℕ} (hA : 1 ≤ A) (h_cop : Nat.Coprime A S) :
    ∃ jStar ∈ Finset.range A,
      (jStar * S) % A = A - 1 ∧
      ∀ j ∈ Finset.range A, (j * S) % A = A - 1 → j = jStar := by
  let f : ℕ → ℕ := fun j => (j * S) % A
  have hf_inj : Set.InjOn f (Finset.range A) := by
    intro j1 hj1 j2 hj2 h_eq
    simp only [Finset.coe_range, Set.mem_Iio] at hj1 hj2
    have h_mod : j1 * S ≡ j2 * S [MOD A] := h_eq
    have h_cancel : j1 ≡ j2 [MOD A] :=
      Nat.ModEq.cancel_right_of_coprime h_cop h_mod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2] at h_cancel
    exact h_cancel
  have hf_maps : (Finset.range A).image f ⊆ Finset.range A := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hf_surj : (Finset.range A).image f = Finset.range A :=
    Finset.eq_of_subset_of_card_le hf_maps
      (by rw [Finset.card_image_of_injOn hf_inj])
  have h_mem : A - 1 ∈ (Finset.range A).image f := by
    rw [hf_surj]; exact Finset.mem_range.mpr (by omega)
  rcases Finset.mem_image.mp h_mem with ⟨jStar, hjStar_mem, hjStar_eq⟩
  refine ⟨jStar, hjStar_mem, hjStar_eq, ?_⟩
  intro j hj h_eq
  exact hf_inj hj hjStar_mem (h_eq.trans hjStar_eq.symm)

/-- **The Single-Monomial Adjacent-Shift Identity (`c = 1` vs `c = 0`):**
For coprime `(A, S)` with `A ≥ 1`, there exists `jStar < A` such that
`christoffelC A S 0 + 3 ^ (A - 1 - jStar) * 2 ^ (mechPos A S 0 jStar) = christoffelC A S 1`. -/
theorem christoffelC_zero_add_monomial_eq_one {A S : ℕ} (hA : 1 ≤ A) (h_cop : Nat.Coprime A S) :
    ∃ jStar < A,
      christoffelC A S 0 + 3 ^ (A - 1 - jStar) * 2 ^ (mechPos A S 0 jStar) =
        christoffelC A S 1 := by
  obtain ⟨jStar, hjStar_mem, hjStar_mod, hjStar_uniq⟩ := exists_unique_carry_index hA h_cop
  refine ⟨jStar, Finset.mem_range.mp hjStar_mem, ?_⟩
  unfold christoffelC
  rw [← Finset.add_sum_erase _ _ hjStar_mem]
  symm
  rw [← Finset.add_sum_erase _ _ hjStar_mem]
  have h_rest_eq :
      (∑ j ∈ (Finset.range A).erase jStar, 3 ^ (A - 1 - j) * 2 ^ mechPos A S 1 j) =
      (∑ j ∈ (Finset.range A).erase jStar, 3 ^ (A - 1 - j) * 2 ^ mechPos A S 0 j) := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj_ne, hj_range⟩ := Finset.mem_erase.mp hj
    have h_not_max : (j * S) % A ≠ A - 1 := fun h => hj_ne (hjStar_uniq j hj_range h)
    have h_pos_eq : mechPos A S 1 j = mechPos A S 0 j := by
      unfold mechPos
      simp only [succ_div_eq_ite hA, h_not_max, ↓reduceIte, add_zero]
    rw [h_pos_eq]
  have h_star_pos : mechPos A S 1 jStar = mechPos A S 0 jStar + 1 := by
    unfold mechPos
    simp only [succ_div_eq_ite hA, hjStar_mod, ↓reduceIte, add_zero]
  rw [h_rest_eq, h_star_pos, pow_succ]
  ring

/-!
## 3. Galois Floor-Mod Characterization & Cyclic Shift (`c = 0` vs `c = 1`)
-/

/-- Predicate asserting index `k` is a `1` (`(3x+1)/2` step) in mechanical shift `c`. -/
def isMechOne (A S c k : ℕ) : Prop :=
  ∃ j < A, mechPos A S c j = k

instance (A S c k : ℕ) : Decidable (isMechOne A S c k) := by
  unfold isMechOne; infer_instance

lemma mechPos_strictMono {A S : ℕ} (hA : 1 ≤ A) (hAS : A ≤ S) (c : ℕ) :
    StrictMono (mechPos A S c) := by
  intro j1 j2 hj
  unfold mechPos
  have h_diff : j1 * S + c + A ≤ j2 * S + c := by
    have : 1 * S ≤ (j2 - j1) * S := Nat.mul_le_mul_right S (by omega)
    nlinarith
  have h1 : (j1 * S + c) / A + 1 = (j1 * S + c + A) / A :=
    (Nat.add_div_right (j1 * S + c) (by omega)).symm
  have h2 : (j1 * S + c + A) / A ≤ (j2 * S + c) / A := Nat.div_le_div_right h_diff
  omega

lemma mechPos_lt_S {A S c j : ℕ} (_hA : 1 ≤ A) (hc : c < S) (hj : j < A) :
    mechPos A S c j < S := by
  unfold mechPos
  have h_num : j * S + c < S * A := by
    have hj_le : j + 1 ≤ A := hj
    nlinarith
  exact Nat.div_lt_of_lt_mul (by linarith)

/-- **Galois Characterization of `isMechOne` (`k = ⌊(j*S + c)/A⌋`):**
For `1 ≤ A ≤ S`, `c < S`, and `k < S`, `isMechOne A S c k` iff `S ≤ (k * A + (S - 1 - c)) % S + A`. -/
theorem isMechOne_iff_mod {A S c k : ℕ}
    (hA : 1 ≤ A) (hAS : A ≤ S) (hc : c < S) (hk : k < S) :
    isMechOne A S c k ↔ S ≤ (k * A + (S - 1 - c)) % S + A := by
  unfold isMechOne mechPos
  constructor
  · rintro ⟨j, _hj, rfl⟩
    set Q := (j * S + c) / A with hQ_def
    have h_lo : Q * A ≤ j * S + c := by rw [hQ_def]; exact Nat.div_mul_le_self (j * S + c) A
    have h_hi : j * S + c < Q * A + A := by
      have h_dmA := Nat.div_add_mod (j * S + c) A
      have h_modA := Nat.mod_lt (j * S + c) (by omega : 0 < A)
      rw [← hQ_def, Nat.mul_comm A Q] at h_dmA
      omega
    have h_left : j * S + (S - A) ≤ Q * A + (S - 1 - c) := by omega
    have h_right : Q * A + (S - 1 - c) < (j + 1) * S := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have h_div_eq : (Q * A + (S - 1 - c)) / S = j :=
      Nat.div_eq_of_lt_le (by omega) h_right
    have h_mod_eq := Nat.div_add_mod (Q * A + (S - 1 - c)) S
    rw [h_div_eq, Nat.mul_comm S j] at h_mod_eq
    omega
  · intro h_mod
    set M := k * A + (S - 1 - c) with hM_def
    set j := M / S with hj_def
    have h_dm : j * S + M % S = M := by
      have h := Nat.div_add_mod M S
      rw [← hj_def, Nat.mul_comm S j] at h
      exact h
    have h_rem_lt : M % S < S := Nat.mod_lt M (by omega)
    have hj_lt_A : j < A := by
      rcases lt_or_ge j A with hj_lt | hj_ge
      · exact hj_lt
      · exfalso
        have h_jS : A * S ≤ j * S := Nat.mul_le_mul_right S hj_ge
        have h_kA : (k + 1) * A ≤ S * A := Nat.mul_le_mul_right A hk
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm S A] at h_kA
        omega
    refine ⟨j, hj_lt_A, ?_⟩
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Cyclic Shift Theorem for Mechanical Words (`Nat.Coprime A S`):**
When `Nat.Coprime A S` and `1 ≤ A < S`, there exists `r < S` such that
`isMechOne A S 1 k ↔ isMechOne A S 0 ((k + r) % S)` for all `k < S`. -/
theorem exists_cyclic_shift_one_zero {A S : ℕ}
    (hA : 1 ≤ A) (hAS : A < S) (h_cop : Nat.Coprime A S) :
    ∃ r < S, ∀ k < S, isMechOne A S 1 k ↔ isMechOne A S 0 ((k + r) % S) := by
  have hS1 : 1 ≤ S := by omega
  obtain ⟨r, hr_mem, hr_mod, _⟩ := exists_unique_carry_index hS1 h_cop.symm
  refine ⟨r, Finset.mem_range.mp hr_mem, ?_⟩
  intro k hk
  rw [isMechOne_iff_mod hA (le_of_lt hAS) (by omega) hk,
      isMechOne_iff_mod hA (le_of_lt hAS) (by omega) (Nat.mod_lt _ (by omega))]
  simp only [Nat.sub_zero]
  have h_cong : ((k + r) % S * A + (S - 1)) % S = (k * A + (S - 1 - 1)) % S := by
    have h1 : ((k + r) % S * A + (S - 1)) ≡ (k + r) * A + (S - 1) [MOD S] :=
      ((Nat.mod_modEq (k + r) S).mul_right A).add_right (S - 1)
    have h2 : (k + r) * A + (S - 1) = k * A + (r * A + (S - 1)) := by ring
    have h3 : k * A + (r * A + (S - 1)) ≡ k * A + ((r * A) % S + (S - 1)) [MOD S] :=
      Nat.ModEq.add_left (k * A) ((Nat.mod_modEq (r * A) S).symm.add_right (S - 1))
    rw [h1, h2, h3, hr_mod, show k * A + ((S - 1) + (S - 1)) = (k * A + (S - 1 - 1)) + S by omega,
        Nat.add_mod_right]
  rw [h_cong]

/-!
## 4. Collatz Block Telescoping & Master Non-Existence Theorems (Primitive & Non-Primitive)
-/

/-- Compressed Collatz step predicate on positive integers. -/
def IsCollatzStep (b : Bool) (x x_next : ℕ) : Prop :=
  if b then Odd x ∧ 2 * x_next = 3 * x + 1
  else Even x ∧ 2 * x_next = x

/-- Deterministic step uniqueness: `IsCollatzStep` uniquely determines `x_next` from `x`. -/
lemma isCollatzStep_det {b : Bool} {x y1 y2 : ℕ}
    (h1 : IsCollatzStep b x y1) (h2 : IsCollatzStep b x y2) : y1 = y2 := by
  unfold IsCollatzStep at h1 h2
  split_ifs at h1 h2 <;> omega

/-- **Block Telescoping Identity (`0 .. S` without periodicity assumption):**
Along any `S` steps following `isMechOne A S c`, `2^S * x S = 3^A * x 0 + christoffelC A S c`. -/
theorem collatz_block_eq_christoffelC
    {A S c : ℕ} (hA : 1 ≤ A) (hAS : A ≤ S) (hc : c < S)
    (x : ℕ → ℕ)
    (h_step : ∀ k < S, IsCollatzStep (decide (isMechOne A S c k)) (x k) (x (k + 1))) :
    2 ^ S * x S = 3 ^ A * x 0 + christoffelC A S c := by
  have h_mono := mechPos_strictMono hA hAS c
  let onesSet (t : ℕ) : Finset ℕ := (Finset.range t).filter (fun k => isMechOne A S c k)
  have h_pref : ∀ t ≤ S,
      2 ^ t * x t = 3 ^ (onesSet t).card * x 0 +
        ∑ j ∈ Finset.range (onesSet t).card,
          3 ^ ((onesSet t).card - 1 - j) * 2 ^ (mechPos A S c j) := by
    intro t ht
    induction t with
    | zero => simp [onesSet]
    | succ t ih =>
      have ht_lt : t < S := Nat.lt_of_succ_le ht
      have ih_t := ih (le_of_lt ht_lt)
      have h_st := h_step t ht_lt
      have h_set_succ : onesSet (t + 1) =
          if isMechOne A S c t then insert t (onesSet t) else onesSet t := by
        simp only [onesSet, Finset.range_add_one, Finset.filter_insert]
      by_cases h_one : isMechOne A S c t
      · simp only [IsCollatzStep, decide_eq_true h_one, ↓reduceIte] at h_st
        have h_card_succ : (onesSet (t + 1)).card = (onesSet t).card + 1 := by
          simp only [h_set_succ, h_one, ↓reduceIte]
          rw [Finset.card_insert_of_notMem]
          simp [onesSet]
        rw [h_card_succ]
        rcases h_one with ⟨j0, hj0_lt, hj0_eq⟩
        have hj0_card : (onesSet t).card = j0 := by
          have h_img : onesSet t = (Finset.range j0).image (mechPos A S c) := by
            ext k
            simp only [onesSet, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
            unfold isMechOne
            constructor
            · rintro ⟨hk_lt, j', _, rfl⟩
              refine ⟨j', ?_, rfl⟩
              by_contra h_ge
              have h_pos_le := h_mono.monotone (by omega : j0 ≤ j')
              omega
            · rintro ⟨j', hj'_lt, rfl⟩
              exact ⟨hj0_eq ▸ h_mono hj'_lt, j', lt_trans hj'_lt hj0_lt, rfl⟩
          rw [h_img, Finset.card_image_of_injective _ h_mono.injective, Finset.card_range]
        have h_mech_card : mechPos A S c (onesSet t).card = t := hj0_card ▸ hj0_eq
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, h_mech_card]
        have h_sum_scale :
            3 * (∑ j ∈ Finset.range (onesSet t).card,
                  3 ^ ((onesSet t).card - 1 - j) * 2 ^ mechPos A S c j) =
            ∑ j ∈ Finset.range (onesSet t).card,
              3 ^ ((onesSet t).card - j) * 2 ^ mechPos A S c j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl (fun j hj => by
            have hj_lt := Finset.mem_range.mp hj
            rw [show (onesSet t).card - j = ((onesSet t).card - 1 - j) + 1 by omega, pow_succ]
            ring)
        have h_lhs_step : 2 ^ (t + 1) * x (t + 1) = 3 * (2 ^ t * x t) + 2 ^ t := by
          calc 2 ^ (t + 1) * x (t + 1)
              = 2 ^ t * (2 * x (t + 1)) := by rw [pow_succ]; ring
            _ = 2 ^ t * (3 * x t + 1) := by rw [h_st.2]
            _ = 3 * (2 ^ t * x t) + 2 ^ t := by ring
        rw [h_lhs_step, ih_t, ← h_sum_scale, pow_succ]
        ring
      · simp only [IsCollatzStep, decide_eq_false h_one, Bool.false_eq_true, ↓reduceIte] at h_st
        have h_card_succ : (onesSet (t + 1)).card = (onesSet t).card := by
          simp [h_set_succ, h_one]
        rw [h_card_succ]
        calc 2 ^ (t + 1) * x (t + 1)
            = 2 ^ t * (2 * x (t + 1)) := by rw [pow_succ]; ring
          _ = 2 ^ t * x t := by rw [h_st.2]
          _ = _ := ih_t
  have hS_inst := h_pref S le_rfl
  have h_card_S : (onesSet S).card = A := by
    have h_img : onesSet S = (Finset.range A).image (mechPos A S c) := by
      ext k
      simp only [onesSet, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      unfold isMechOne
      constructor
      · rintro ⟨_, j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨mechPos_lt_S hA hc hj, j, hj, rfl⟩
    rw [h_img, Finset.card_image_of_injective _ h_mono.injective, Finset.card_range]
  rw [h_card_S] at hS_inst
  exact hS_inst

theorem collatz_period_fixed_point_eq_christoffelC
    {A S c : ℕ} (hA : 1 ≤ A) (hAS : A ≤ S) (hc : c < S)
    (x : ℕ → ℕ)
    (h_step : ∀ k < S, IsCollatzStep (decide (isMechOne A S c k)) (x k) (x (k + 1)))
    (h_per : x S = x 0) :
    3 ^ A * x 0 + christoffelC A S c = 2 ^ S * x 0 := by
  have h := collatz_block_eq_christoffelC hA hAS hc x h_step
  rw [h_per] at h
  exact h.symm

/-- **Master Theorem 1 (Primitive Christoffel Cycles):**
For any coprime `1 ≤ A ≤ S` with `(A, S) ≠ (1, 2)`, no positive-integer `S`-periodic
Collatz trajectory follows `isMechOne A S 0`. -/
theorem no_nontrivial_primitive_christoffel_cycle
    (A S : ℕ) (hA : 1 ≤ A) (hAS : A ≤ S)
    (h_cop : Nat.Coprime A S)
    (h_nontriv : ¬ (A = 1 ∧ S = 2))
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k)
    (h_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsCollatzStep (decide (isMechOne A S 0 (k % S))) (x k) (x (k + 1))) :
    False := by
  rcases eq_or_lt_of_le hAS with rfl | hA_lt_S
  · have hA1 : A = 1 := by simpa using h_cop
    subst hA1
    have h0 := h_step 0
    have hm0 : isMechOne 1 1 0 0 := ⟨0, by omega, by simp [mechPos]⟩
    simp only [Nat.mod_one, zero_add, IsCollatzStep, decide_eq_true hm0, ↓reduceIte] at h0
    have hp0 : x 1 = x 0 := by simpa using h_per 0
    omega
  · have h_eq0 := collatz_block_eq_christoffelC hA hAS (by omega : 0 < S) x
      (fun k hk => by simpa [Nat.mod_eq_of_lt hk] using h_step k)
    rw [show x S = x 0 by simpa using h_per 0] at h_eq0
    have hC0_pos : 1 ≤ christoffelC A S 0 := by
      unfold christoffelC
      have h0_pos : 1 ≤ 3 ^ (A - 1 - 0) * 2 ^ mechPos A S 0 0 :=
        Nat.succ_le_of_lt (by positivity)
      exact le_trans h0_pos
        (Finset.single_le_sum (f := fun j => 3 ^ (A - 1 - j) * 2 ^ mechPos A S 0 j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hA))
    have h_pow_lt : 3 ^ A < 2 ^ S := by
      have hx0 := hx_pos 0
      exact (Nat.mul_lt_mul_right (by omega : 0 < x 0)).mp (by omega)
    have hS3 : 3 ≤ S := by omega
    obtain ⟨r, _, h_shift_iff⟩ := exists_cyclic_shift_one_zero hA hA_lt_S h_cop
    let y : ℕ → ℕ := fun k => x (k + r)
    have hy_step : ∀ k < S, IsCollatzStep (decide (isMechOne A S 1 k)) (y k) (y (k + 1)) := by
      intro k hk
      rw [decide_eq_decide.mpr (h_shift_iff k hk)]
      simpa [y, Nat.add_right_comm k 1 r] using h_step (k + r)
    have h_eq1 := collatz_block_eq_christoffelC hA hAS (by omega : 1 < S) y hy_step
    have hy_per : y S = y 0 := by
      dsimp [y]; rw [show S + r = r + S by omega, h_per r, zero_add]
    rw [hy_per] at h_eq1
    obtain ⟨jStar, _, h_diff_C⟩ := christoffelC_zero_add_monomial_eq_one hA h_cop
    have hD_x0 : (2 ^ S - 3 ^ A) * x 0 = christoffelC A S 0 := by rw [Nat.sub_mul]; omega
    have hD_y0 : (2 ^ S - 3 ^ A) * y 0 = christoffelC A S 1 := by rw [Nat.sub_mul]; omega
    have h_yx_gt : x 0 < y 0 := by
      apply (Nat.mul_lt_mul_left (by omega : 0 < 2 ^ S - 3 ^ A)).mp
      rw [hD_x0, hD_y0, ← h_diff_C]
      have : 0 < 3 ^ (A - 1 - jStar) * 2 ^ mechPos A S 0 jStar := by positivity
      omega
    have h_dvd : (2 ^ S - 3 ^ A) ∣ 3 ^ (A - 1 - jStar) * 2 ^ mechPos A S 0 jStar :=
      ⟨y 0 - x 0, by rw [Nat.mul_sub_left_distrib, hD_y0, hD_x0]; omega⟩
    exact not_dvd_smooth_of_ge_three hS3 hA h_pow_lt _ _ h_dvd

/-- **Master Theorem 2 (All Balanced / Christoffel-Power Cycles for Arbitrary `1 ≤ A ≤ S`):**
Non-primitive balanced cycles (`d = Nat.gcd A S ≥ 1`) collapse to primitive period `S' = S / d`
by monotonicity and determinism, contradicting `no_nontrivial_primitive_christoffel_cycle`. -/
-- [Manuscript: Section 2, Proposition 2.1 (prop:christoffel)]
theorem no_nontrivial_balanced_cycle
    (A S : ℕ) (hA : 1 ≤ A) (hAS : A ≤ S)
    (h_nontriv : ¬ (A / Nat.gcd A S = 1 ∧ S / Nat.gcd A S = 2))
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k)
    (h_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsCollatzStep
      (decide (isMechOne (A / Nat.gcd A S) (S / Nat.gcd A S) 0 (k % (S / Nat.gcd A S))))
      (x k) (x (k + 1))) :
    False := by
  set g := Nat.gcd A S
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left S hA
  set A' := A / g
  set S' := S / g
  have hA'_pos : 1 ≤ A' := Nat.div_pos (Nat.gcd_le_left S hA) hg_pos
  have hAS' : A' ≤ S' := Nat.div_le_div_right hAS
  have h_cop' : Nat.Coprime A' S' := Nat.coprime_div_gcd_div_gcd hg_pos
  have h_block : ∀ b : ℕ, 2 ^ S' * x ((b + 1) * S') = 3 ^ A' * x (b * S') + christoffelC A' S' 0 := by
    intro b
    have h_sub := collatz_block_eq_christoffelC hA'_pos hAS' (by omega : 0 < S')
      (fun k => x (b * S' + k))
      (fun k hk => by
        have h_mod : (b * S' + k) % S' = k := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]
        simpa [h_mod, Nat.add_assoc] using h_step (b * S' + k))
    simpa [Nat.succ_mul, add_comm] using h_sub
  have hgS' : g * S' = S := Nat.mul_div_cancel' (Nat.gcd_dvd_right A S)
  have hxS'_eq : x S' = x 0 := by
    rcases lt_trichotomy (x S') (x 0) with h_lt | h_eq | h_gt
    · have h_dec : ∀ b : ℕ, x ((b + 1) * S') < x (b * S') := by
        intro b; induction b with
        | zero => simpa using h_lt
        | succ b ih =>
          have hb1 := h_block b
          have hb2 := h_block (b + 1)
          have h3_pos : 0 < 3 ^ A' := by positivity
          have h_mul : 2 ^ S' * x ((b + 2) * S') < 2 ^ S' * x ((b + 1) * S') := by
            nlinarith [Nat.mul_lt_mul_left h3_pos |>.mpr ih]
          exact (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ S')).mp h_mul
      have h_g_lt : ∀ b : ℕ, 1 ≤ b → x (b * S') < x 0 := by
        intro b hb; induction hb with
        | refl => simpa using h_dec 0
        | @step m _ ihm => exact lt_trans (h_dec m) ihm
      have h_contra := h_g_lt g hg_pos
      rw [hgS', show x S = x 0 by simpa using h_per 0] at h_contra
      omega
    · exact h_eq
    · have h_inc : ∀ b : ℕ, x (b * S') < x ((b + 1) * S') := by
        intro b; induction b with
        | zero => simpa using h_gt
        | succ b ih =>
          have hb1 := h_block b
          have hb2 := h_block (b + 1)
          have h3_pos : 0 < 3 ^ A' := by positivity
          have h_mul : 2 ^ S' * x ((b + 1) * S') < 2 ^ S' * x ((b + 2) * S') := by
            nlinarith [Nat.mul_lt_mul_left h3_pos |>.mpr ih]
          exact (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ S')).mp h_mul
      have h_g_gt : ∀ b : ℕ, 1 ≤ b → x 0 < x (b * S') := by
        intro b hb; induction hb with
        | refl => simpa using h_inc 0
        | @step m _ ihm => exact lt_trans ihm (h_inc m)
      have h_contra := h_g_gt g hg_pos
      rw [hgS', show x S = x 0 by simpa using h_per 0] at h_contra
      omega
  have h_per' : ∀ k, x (k + S') = x k := by
    intro k; induction k with
    | zero => simpa using hxS'_eq
    | succ k ih =>
      have hs1 := h_step (k + S')
      have hs2 := h_step k
      rw [Nat.add_mod_right, ih] at hs1
      rw [show k + 1 + S' = k + S' + 1 by omega]
      exact isCollatzStep_det hs1 hs2
  exact no_nontrivial_primitive_christoffel_cycle A' S' hA'_pos hAS' h_cop' h_nontriv
    x hx_pos h_per' h_step

/-!
## 5. Exact Bridge to Root Mathlib-Free `CollatzLean.ChristoffelCycles`
-/

/-- Expresses `CollatzLean.christoffelTailSum` directly as a `Finset.range` sum. -/
theorem christoffelTailSum_eq_finset_sum (A S c r : ℕ) :
    CollatzLean.christoffelTailSum A S c r =
      ∑ j ∈ Finset.range r, 3 ^ j * 2 ^ (((A - 1 - j) * S + c) / A) := by
  induction r with
  | zero => simp [CollatzLean.christoffelTailSum]
  | succ r ih =>
    simp only [CollatzLean.christoffelTailSum, Finset.sum_range_succ, ih]
    rw [add_comm]

/-- Exact equality between the Mathlib4 `Finset.range` numerator `christoffelC A S c` and the root
Mathlib-free `CollatzLean.shortcutWordDrift (CollatzLean.mechanicalWord A S (S - 1 - c))`. -/
theorem christoffelC_eq_shortcutWordDrift {A S c : ℕ}
    (hA : 1 ≤ A) (hAS : A < S) (hc : c < S) :
    christoffelC A S c =
      CollatzLean.shortcutWordDrift (CollatzLean.mechanicalWord A S (S - 1 - c)) := by
  have hdrift := (CollatzLean.mechanicalWord_shortcutOnes_and_drift hA hAS hc).2
  rw [hdrift, christoffelTailSum_eq_finset_sum]
  unfold christoffelC mechPos
  rw [← Finset.sum_range_reflect (fun j => 3 ^ j * 2 ^ (((A - 1 - j) * S + c) / A)) A]
  apply Finset.sum_congr rfl
  intro j hj
  have hj_lt : j < A := Finset.mem_range.mp hj
  have h_sub : A - 1 - (A - 1 - j) = j := by omega
  rw [h_sub]

/-- Exact equivalence between `isMechOne A S c k` and `CollatzLean.mechanicalBit A S (S - 1 - c) k = true`. -/
theorem isMechOne_iff_mechanicalBit {A S c k : ℕ}
    (hA : 1 ≤ A) (hAS : A ≤ S) (hc : c < S) (hk : k < S) :
    isMechOne A S c k ↔ CollatzLean.mechanicalBit A S (S - 1 - c) k = true := by
  rw [isMechOne_iff_mod hA hAS hc hk]
  unfold CollatzLean.mechanicalBit
  rw [decide_eq_true_iff]
  have hS0 : 0 < S := by omega
  set M := k * A + (S - 1 - c) with hM_def
  have h_dm : M = S * (M / S) + M % S := (Nat.div_add_mod M S).symm
  have h_rem_lt : M % S < S := Nat.mod_lt M hS0
  have h_succ_eq : (k + 1) * A + (S - 1 - c) = M + A := by
    rw [hM_def, Nat.add_mul, Nat.one_mul]; omega
  rw [h_succ_eq]
  constructor
  · intro h_ge
    have h_div_ge : M / S + 1 ≤ (M + A) / S := by
      have h_le : (M / S + 1) * S ≤ M + A := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (M / S) S]
        omega
      calc M / S + 1 = (M / S + 1) * S / S := (Nat.mul_div_cancel _ hS0).symm
        _ ≤ (M + A) / S := Nat.div_le_div_right h_le
    omega
  · intro h_lt
    by_contra h_not
    have h_small : M % S + A < S := by omega
    have h_eq : M + A = (M % S + A) + (M / S) * S := by
      calc M + A = S * (M / S) + M % S + A := by rw [← h_dm]
        _ = (M % S + A) + (M / S) * S := by rw [Nat.mul_comm S (M / S)]; omega
    rw [h_eq, Nat.add_mul_div_right _ _ hS0, Nat.div_eq_of_lt h_small, zero_add] at h_lt
    omega

end CollatzAnalytic.NoChristoffelCycles
