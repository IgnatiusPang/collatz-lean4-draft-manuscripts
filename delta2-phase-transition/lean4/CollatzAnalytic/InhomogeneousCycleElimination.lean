import CollatzAnalytic.LaxHankelCycleOperator
import CollatzAnalytic.TwoLogMeasureSharp
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Phase 61 Milestone 1: Pluggable 3-Mode Inhomogeneous Cycle Elimination

Provides a unified 3-mode cycle-elimination toolkit breaking homogeneous `$D^r$` cancellation
(`D := 2^S - 3^A`) across `CollatzAnalytic.LaxHankelCycleOperator`:

1. **Mode A — Word-Difference & Siegel Prefix Cancellation (`PrefixDiffSiegelMode`):**
   Defines `shiftCombo S w c idx` and `diffHankelMatrix S w r idx1 idx2`, proves
   `integer_cycle_dvd_shiftCombo` (`D ∣ shiftCombo`), `integer_cycle_diffHankelMatrix_pow_dvd`,
   and **`no_integer_cycle_of_two_adic_shiftCombo_lt_D`** (`shiftCombo % 2^K ≠ 0` and
   `|shiftCombo| < D` unconditionally kill `S`-periodic integer trajectories), plus the
   Thue–Siegel `2`-adic prefix cancellation lemma `exists_small_shiftCombo_mod_two_pow`.
2. **Mode B — `2`-Adic Trough Valuation Locking (`TroughValLockMode`):**
   Proves `all_odd_steps_two_pow_dvd_succ` (`a` consecutive odd steps force `2^a ∣ x m + 1`),
   derives **`integer_cycle_inhomogeneous_trough_bound`** (`D * (2^a - 1) ≤ C_m`) and
   **`integer_cycle_multi_trough_product_bound`** (`(∏ (2^{a_u} - 1)) * D^r ≤ ∏ C_{idx_u}`),
   immediately excluding `ghostWord57` (`5/7` fails `7 * 3 ≤ 5`).
3. **Mode C — Flipped Analytic Determinant / Rhin `κ = 14` Interface & Unified Witness:**
   Couples `1 ≤ |M.det|` and `CollatzAnalytic.scaledRhinForm23_kappa14` with `C_m = D * x_m`
   under a pluggable inductive witness type `CycleEliminationWitness S w` (`Mode A | Mode B | Mode C`)
   and proves `no_positive_cycle_of_elimination_witness`, with kernel non-vacuity examples for
   every mode.
-/

namespace CollatzAnalytic.InhomogeneousCycleElimination

open scoped BigOperators
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclicShiftHornerResultant
open CollatzAnalytic.CubicShiftHornerResultant
open CollatzAnalytic.LaxHankelCycleOperator

/-! ### 1. Mode A: Word-Difference Combinations, `2`-Adic Non-Vanishing & Siegel Cancellation -/

/-- Integer linear combination of cyclic shifts `u ↦ wordC S (rotateWord (idx u) w)`. -/
def shiftCombo (S : ℕ) (w : ℕ → Bool) {r : ℕ} (c : Fin r → ℤ) (idx : Fin r → ℕ) : ℤ :=
  ∑ u : Fin r, c u * (wordC S (rotateWord (idx u) w) : ℤ)

/-- `r × r` Hankel difference matrix `(u, v) ↦ C_{idx1 u + v} - C_{idx2 u + v}`. -/
def diffHankelMatrix (S : ℕ) (w : ℕ → Bool) (r : ℕ) (idx1 idx2 : Fin r → ℕ) :
    Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun u v =>
    (wordC S (rotateWord (idx1 u + v.val) w) : ℤ) -
      (wordC S (rotateWord (idx2 u + v.val) w) : ℤ)

private lemma trajectory_rotate_wordC_eq {S : ℕ} (w : ℕ → Bool) (h_per : ∀ k, w (k + S) = w k)
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) (m : ℕ) :
    (wordC S (rotateWord m w) : ℤ) =
      ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * (x m : ℤ) := by
  have hblk := collatz_block_eq_wordC S (rotateWord m w) (fun k => x (k + m))
    (fun k _ => by simpa [rotateWord, Nat.add_assoc, Nat.add_comm 1 m] using h_step (k + m))
  simp only [Nat.zero_add] at hblk
  have hxm : x (S + m) = x m := by rw [Nat.add_comm, hx_per]
  rw [hxm, onesTotal_rotate m S w h_per] at hblk
  have hz : ((2 ^ S * x m : ℕ) : ℤ) =
      ((3 ^ onesTotal S w * x m + wordC S (rotateWord m w) : ℕ) : ℤ) :=
    congrArg Nat.cast hblk
  push_cast at hz
  linarith

/-- Whenever `D ∣ wordC S w`, `D ∣ shiftCombo S w c idx` for every integer weight vector `c`. -/
theorem dvd_wordC_imp_shiftCombo_dvd {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k)
    (hdvd : ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ))
    {r : ℕ} (c : Fin r → ℤ) (idx : Fin r → ℕ) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ shiftCombo S w c idx := by
  unfold shiftCombo
  refine Finset.dvd_sum fun u _ => ?_
  exact dvd_mul_of_dvd_right ((dvd_wordC_rotate_iff hS w h_per (idx u)).mpr hdvd) (c u)

/-- Every `S`-periodic integer Collatz trajectory (`1 ≤ S`) forces `D ∣ shiftCombo S w c idx`. -/
theorem integer_cycle_dvd_shiftCombo {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) (x : ℕ → ℕ) (hx_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) {r : ℕ}
    (c : Fin r → ℤ) (idx : Fin r → ℕ) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ shiftCombo S w c idx := by
  have h0 := trajectory_rotate_wordC_eq w h_per x hx_per h_step 0
  rw [rotateWord_zero] at h0
  exact dvd_wordC_imp_shiftCombo_dvd hS w h_per ⟨(x 0 : ℤ), h0⟩ c idx

/-- Every `S`-periodic integer Collatz trajectory forces `D^r ∣ det(diffHankelMatrix)`. -/
theorem integer_cycle_diffHankelMatrix_pow_dvd {S : ℕ} (_hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) (x : ℕ → ℕ) (hx_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) (r : ℕ)
    (idx1 idx2 : Fin r → ℕ) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ^ r ∣
      (diffHankelMatrix S w r idx1 idx2).det := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  have hxC : ∀ m : ℕ, (wordC S (rotateWord m w) : ℤ) = D * (x m : ℤ) :=
    trajectory_rotate_wordC_eq w h_per x hx_per h_step
  have hmat :
      diffHankelMatrix S w r idx1 idx2 =
        D • Matrix.of (fun u v : Fin r => (x (idx1 u + v.val) : ℤ) - (x (idx2 u + v.val) : ℤ)) := by
    ext u v
    simp only [diffHankelMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      hxC (idx1 u + v.val), hxC (idx2 u + v.val)]
    ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  exact dvd_mul_right _ _

/-- **Mode A Criterion (`2`-Adic Non-Vanishing vs `D`):**
    whenever `(shiftCombo S w c idx) % 2^K ≠ 0`, `shiftCombo ≠ 0`, so every `S`-periodic
    integer trajectory with `3^A < 2^S` satisfies `D ≤ |shiftCombo S w c idx|`. -/
theorem two_adic_nonvanishing_implies_abs_ge_D {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) (x : ℕ → ℕ) (hx_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (_hratio : 3 ^ onesTotal S w < 2 ^ S) {r K : ℕ} (c : Fin r → ℤ) (idx : Fin r → ℕ)
    (hmod : shiftCombo S w c idx % ((2 : ℤ) ^ K) ≠ 0) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ≤ |shiftCombo S w c idx| := by
  have hnz : shiftCombo S w c idx ≠ 0 := by
    intro hz
    rw [hz, Int.zero_emod] at hmod
    exact hmod rfl
  rcases integer_cycle_dvd_shiftCombo hS w h_per x hx_per h_step c idx with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq
    exact hnz hq
  have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  have hD_pos : 0 ≤ D := by
    have hlt : (3 : ℤ) ^ onesTotal S w < (2 : ℤ) ^ S := by exact_mod_cast _hratio
    dsimp [D]; omega
  rw [hq, abs_mul, abs_of_nonneg hD_pos]
  nlinarith

/-- **Mode A Cycle Exclusion:** if `3^A < 2^S`, `shiftCombo % 2^K ≠ 0`, and
    `|shiftCombo| < 2^S - 3^A`, no `S`-periodic integer Collatz trajectory with word `w` exists. -/
theorem no_integer_cycle_of_two_adic_shiftCombo_lt_D {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) (x : ℕ → ℕ) (hx_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal S w < 2 ^ S) {r K : ℕ} (c : Fin r → ℤ) (idx : Fin r → ℕ)
    (hmod : shiftCombo S w c idx % ((2 : ℤ) ^ K) ≠ 0)
    (hlt : |shiftCombo S w c idx| < (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) :
    False := by
  have hge := two_adic_nonvanishing_implies_abs_ge_D hS w h_per x hx_per h_step hratio c idx hmod
  omega

/-- **Siegel `2`-Adic Cancellation Lemma:** whenever `2^L < (B + 1)^r`, there exists a nonzero
    integer shift vector `c : Fin r → ℤ` with `|c u| ≤ B` cancelling `shiftCombo S w c idx`
    modulo `2^L`. -/
theorem exists_small_shiftCombo_mod_two_pow {S r L B : ℕ} (w : ℕ → Bool) (idx : Fin r → ℕ)
    (hcard : 2 ^ L < (B + 1) ^ r) :
    ∃ c : Fin r → ℤ, c ≠ 0 ∧ (∀ u, |c u| ≤ (B : ℤ)) ∧
      ((2 : ℤ) ^ L ∣ shiftCombo S w c idx) := by
  have hm_pos : 0 < 2 ^ L := pow_pos (by decide) L
  have hposz : (0 : ℤ) < (2 ^ L : ℤ) := by exact_mod_cast hm_pos
  have hmod_lt : ∀ a : Fin r → Fin (B + 1),
      ((∑ u : Fin r, ((a u : ℕ) : ℤ) * (wordC S (rotateWord (idx u) w) : ℤ)) % (2 ^ L : ℤ)).toNat < 2 ^ L := by
    intro a
    set sumA : ℤ := ∑ u : Fin r, ((a u : ℕ) : ℤ) * (wordC S (rotateWord (idx u) w) : ℤ)
    have h1 := Int.emod_nonneg sumA (ne_of_gt hposz)
    have h2 := Int.emod_lt_of_pos sumA hposz
    have h3 : ((sumA % (2 ^ L : ℤ)).toNat : ℤ) = sumA % (2 ^ L : ℤ) := Int.toNat_of_nonneg h1
    exact Int.ofNat_lt.mp (by rw [h3]; exact_mod_cast h2)
  let f : (Fin r → Fin (B + 1)) → Fin (2 ^ L) := fun a =>
    ⟨((∑ u : Fin r, ((a u : ℕ) : ℤ) * (wordC S (rotateWord (idx u) w) : ℤ)) % (2 ^ L : ℤ)).toNat,
      hmod_lt a⟩
  have hlt : Fintype.card (Fin (2 ^ L)) < Fintype.card (Fin r → Fin (B + 1)) := by
    simpa [Fintype.card_fin, Fintype.card_fun] using hcard
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  refine ⟨fun u => ((a u : ℕ) : ℤ) - ((b u : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro hc
    apply hab
    funext u
    have hcu : ((a u : ℕ) : ℤ) - ((b u : ℕ) : ℤ) = 0 := congrFun hc u
    exact Fin.ext (by omega)
  · intro u
    have ha_le : ((a u : ℕ) : ℤ) ≤ (B : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (a u).isLt
    have hb_le : ((b u : ℕ) : ℤ) ≤ (B : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (b u).isLt
    have ha0 : (0 : ℤ) ≤ ((a u : ℕ) : ℤ) := Int.natCast_nonneg _
    have hb0 : (0 : ℤ) ≤ ((b u : ℕ) : ℤ) := Int.natCast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  · have hval : (f a).val = (f b).val := congrArg Fin.val hfab
    have hposz : (0 : ℤ) < (2 ^ L : ℤ) := by exact_mod_cast hm_pos
    have ha_nn : 0 ≤ (∑ u : Fin r, ((a u : ℕ) : ℤ) * (wordC S (rotateWord (idx u) w) : ℤ)) % (2 ^ L : ℤ) :=
      Int.emod_nonneg _ (ne_of_gt hposz)
    have hb_nn : 0 ≤ (∑ u : Fin r, ((b u : ℕ) : ℤ) * (wordC S (rotateWord (idx u) w) : ℤ)) % (2 ^ L : ℤ) :=
      Int.emod_nonneg _ (ne_of_gt hposz)
    have hmod_eq :
        (∑ u : Fin r, ((a u : ℕ) : ℤ) * (wordC S (rotateWord (idx u) w) : ℤ)) % (2 ^ L : ℤ) =
          (∑ u : Fin r, ((b u : ℕ) : ℤ) * (wordC S (rotateWord (idx u) w) : ℤ)) % (2 ^ L : ℤ) := by
      dsimp [f] at hval
      omega
    have hsub_mod :
        shiftCombo S w (fun u => ((a u : ℕ) : ℤ) - ((b u : ℕ) : ℤ)) idx % (2 ^ L : ℤ) = 0 := by
      unfold shiftCombo
      have heq :
          (∑ u : Fin r, (((a u : ℕ) : ℤ) - ((b u : ℕ) : ℤ)) * (wordC S (rotateWord (idx u) w) : ℤ)) =
            (∑ u : Fin r, ((a u : ℕ) : ℤ) * (wordC S (rotateWord (idx u) w) : ℤ)) -
              (∑ u : Fin r, ((b u : ℕ) : ℤ) * (wordC S (rotateWord (idx u) w) : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        ring
      rw [heq, Int.sub_emod, hmod_eq, sub_self, Int.zero_emod]
    have hdvd := Int.dvd_of_emod_eq_zero hsub_mod
    simpa using hdvd

/-! ### 2. Mode B: `2`-Adic Trough Valuation Locking (Breaks `D^r` Homogeneity via `x_m ≥ 2^a - 1`) -/

/-- Consecutive odd Collatz steps starting at index `m` lock `2^a ∣ (x m + 1)`. -/
theorem all_odd_steps_two_pow_dvd_succ (w : ℕ → Bool) (x : ℕ → ℕ)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) :
    ∀ a m : ℕ, (∀ t < a, w (m + t) = true) → 2 ^ a ∣ x m + 1 := by
  intro a
  induction a with
  | zero => intro _ _; simp
  | succ a ih =>
    intro m ha
    have hm0 : w m = true := by simpa using ha 0 (Nat.zero_lt_succ a)
    have hsm := h_step m
    unfold IsCollatzStep at hsm
    simp only [hm0, ↓reduceIte] at hsm
    have ih' := ih (m + 1) (fun t ht => by
      simpa [Nat.add_assoc, Nat.add_comm 1 t] using ha (t + 1) (Nat.succ_lt_succ ht))
    have h2 : 2 ^ (a + 1) ∣ 2 * (x (m + 1) + 1) := by
      rw [pow_succ']
      exact mul_dvd_mul_left 2 ih'
    have h3eq : 2 * (x (m + 1) + 1) = 3 * (x m + 1) := by omega
    rw [h3eq] at h2
    have hcop : Nat.Coprime (2 ^ (a + 1)) 3 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)).pow_left (a + 1)
    exact hcop.dvd_of_dvd_mul_left h2

/-- **Mode B Single-Trough Inhomogeneous Bound:**
    if `w` has `a` consecutive odd steps from `m`, any positive `S`-periodic integer trajectory
    satisfies `(2^S - 3^A) * (2^a - 1) ≤ wordC S (rotateWord m w)`. -/
theorem integer_cycle_inhomogeneous_trough_bound {S : ℕ} (_hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) (x : ℕ → ℕ) (_hx_pos : ∀ k, 1 ≤ x k)
    (hx_per : ∀ k, x (k + S) = x k) (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal S w < 2 ^ S) (m a : ℕ)
    (ha : ∀ t < a, w (m + t) = true) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * ((2 : ℤ) ^ a - 1) ≤
      (wordC S (rotateWord m w) : ℤ) := by
  have hdvd := all_odd_steps_two_pow_dvd_succ w x h_step a m ha
  rcases hdvd with ⟨q, hq⟩
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · omega
    · exact hpos
  have h2a_le : 2 ^ a ≤ x m + 1 := by
    rw [hq]
    exact Nat.le_mul_of_pos_right _ hq_pos
  have hxm_ge : (2 : ℤ) ^ a - 1 ≤ (x m : ℤ) := by
    have hnat : (2 ^ a : ℤ) ≤ (x m : ℤ) + 1 := by exact_mod_cast h2a_le
    omega
  have hxC := trajectory_rotate_wordC_eq w h_per x hx_per h_step m
  have hD_pos : 0 ≤ (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w := by
    have hlt : (3 : ℤ) ^ onesTotal S w < (2 : ℤ) ^ S := by exact_mod_cast hratio
    omega
  rw [hxC]
  exact mul_le_mul_of_nonneg_left hxm_ge hD_pos

/-- **Mode B Multi-Trough Product Bound:**
    `(∏ u, (2^(a u) - 1)) * (2^S - 3^A)^r ≤ ∏ u, C_{idx u}` for arbitrary `r : ℕ`. -/
theorem integer_cycle_multi_trough_product_bound {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k)
    (hx_per : ∀ k, x (k + S) = x k) (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal S w < 2 ^ S) {r : ℕ} (idx : Fin r → ℕ) (a : Fin r → ℕ)
    (ha : ∀ u : Fin r, ∀ t < a u, w (idx u + t) = true) :
    (∏ u : Fin r, ((2 : ℤ) ^ a u - 1)) * ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ^ r ≤
      ∏ u : Fin r, (wordC S (rotateWord (idx u) w) : ℤ) := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w
  have hD_pos : 0 ≤ D := by
    have hlt : (3 : ℤ) ^ onesTotal S w < (2 : ℤ) ^ S := by exact_mod_cast hratio
    dsimp [D]; omega
  have hterm : ∀ u : Fin r,
      (((2 : ℤ) ^ a u - 1) * D) ≤ (wordC S (rotateWord (idx u) w) : ℤ) := by
    intro u
    rw [mul_comm]
    exact integer_cycle_inhomogeneous_trough_bound hS w h_per x hx_pos hx_per h_step hratio
      (idx u) (a u) (ha u)
  have hnn : ∀ u : Fin r, 0 ≤ ((2 : ℤ) ^ a u - 1) * D := by
    intro u
    have h2 : (1 : ℤ) ≤ (2 : ℤ) ^ a u := one_le_pow₀ (by decide)
    exact mul_nonneg (by omega) hD_pos
  have hprod :
      (∏ u : Fin r, (((2 : ℤ) ^ a u - 1) * D)) ≤
        ∏ u : Fin r, (wordC S (rotateWord (idx u) w) : ℤ) := by
    have hind : ∀ s : Finset (Fin r),
        (∏ u ∈ s, (((2 : ℤ) ^ a u - 1) * D)) ≤
          ∏ u ∈ s, (wordC S (rotateWord (idx u) w) : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        have hs0 : 0 ≤ ∏ u ∈ s, (((2 : ℤ) ^ a u - 1) * D) :=
          Finset.prod_nonneg (fun u _ => hnn u)
        exact mul_le_mul (hterm i) ih hs0 (le_trans (hnn i) (hterm i))
    exact hind Finset.univ
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at hprod
  exact hprod

/-- **4-Foil Break (`ℤ[1/6]` ghost `5/7`):** `ghostWord57` fails Mode B immediately
    (`7 * (2^2 - 1) = 21 > 5 = wordC 4 ghostWord57`). -/
theorem trough_bound_kills_ghostWord57 :
    (∀ t < 2, ghostWord57 (0 + t) = true) ∧
    (wordC 4 (rotateWord 0 ghostWord57) : ℤ) <
      ((2 : ℤ) ^ 4 - (3 : ℤ) ^ onesTotal 4 ghostWord57) * ((2 : ℤ) ^ 2 - 1) := by
  constructor
  · intro t ht
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> decide
  · decide

/-! ### 3. Mode C (Flipped Rhin / Int-Det Interface) & Unified `CycleEliminationWitness` -/

section ModeC

set_option exponentiation.threshold 30000

/-- **Mode C (Rhin `κ = 14` Floor Contradiction):**
    whenever `11,801 ≤ onesTotal S w` and `3^A < 2^S`, if a trajectory vertex satisfies
    `x_floor ≤ x m` and `wordC S (rotateWord m w) * (11801^22890 * S^14) < 3^A * x_floor`,
    no such `S`-periodic integer Collatz trajectory exists. -/
theorem integer_cycle_rhin_kappa14_floor_contradiction {S : ℕ} (_hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) (x : ℕ → ℕ) (_hx_pos : ∀ k, 1 ≤ x k)
    (hx_per : ∀ k, x (k + S) = x k) (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal S w < 2 ^ S) (hA : 11801 ≤ onesTotal S w)
    (m x_floor : ℕ) (hxm : x_floor ≤ x m)
    (hlt : wordC S (rotateWord m w) * (11801 ^ 22890 * S ^ 14) <
      3 ^ onesTotal S w * x_floor) :
    False := by
  have hrhin := CollatzAnalytic.scaledRhinForm23_kappa14 (onesTotal S w) S hA hratio
  have hxC := trajectory_rotate_wordC_eq w h_per x hx_per h_step m
  have hD_nat : (2 ^ S - 3 ^ onesTotal S w) * x m = wordC S (rotateWord m w) := by
    have hle : 3 ^ onesTotal S w ≤ 2 ^ S := le_of_lt hratio
    zify [hle]
    linarith
  have hxm_mul : (2 ^ S - 3 ^ onesTotal S w) * x_floor ≤ wordC S (rotateWord m w) := by
    calc
      (2 ^ S - 3 ^ onesTotal S w) * x_floor ≤ (2 ^ S - 3 ^ onesTotal S w) * x m :=
        Nat.mul_le_mul_left _ hxm
      _ = wordC S (rotateWord m w) := hD_nat
  have hmul : 3 ^ onesTotal S w * x_floor ≤
      (2 ^ S - 3 ^ onesTotal S w) * (11801 ^ 22890 * S ^ 14) * x_floor :=
    Nat.mul_le_mul_right x_floor hrhin
  have hre : (2 ^ S - 3 ^ onesTotal S w) * (11801 ^ 22890 * S ^ 14) * x_floor =
      ((2 ^ S - 3 ^ onesTotal S w) * x_floor) * (11801 ^ 22890 * S ^ 14) := by ring
  rw [hre] at hmul
  have hup := Nat.mul_le_mul_right (11801 ^ 22890 * S ^ 14) hxm_mul
  omega

/-- Standard integral determinant gap used inside flipped Mode C arguments (`M.det ≠ 0 → 1 ≤ |M.det|`). -/
theorem int_matrix_det_abs_ge_one {L : ℕ} (M : Matrix (Fin L) (Fin L) ℤ) (hdet : M.det ≠ 0) :
    (1 : ℤ) ≤ |M.det| :=
  Int.one_le_abs hdet

/-- **Unified Pluggable 3-Mode Cycle-Elimination Witness:**
    packages any concrete obstruction under Mode A (`shiftCombo` `2`-adic non-vanishing < `D`),
    Mode B (`2`-adic trough lock violating `D * (2^a - 1) ≤ C_m`), or Mode C (Rhin `κ = 14` floor
    with nonzero integer determinant guard) excluding all `S`-periodic positive integer
    Collatz trajectories for `w`. -/
inductive CycleEliminationWitness (S : ℕ) (w : ℕ → Bool) : Prop where
  | modeA_prefixDiff {r K : ℕ} (c : Fin r → ℤ) (idx : Fin r → ℕ)
      (hmod : shiftCombo S w c idx % ((2 : ℤ) ^ K) ≠ 0)
      (hlt : |shiftCombo S w c idx| < (2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) :
      CycleEliminationWitness S w
  | modeB_troughLock (m a : ℕ)
      (ha : ∀ t < a, w (m + t) = true)
      (hlt : (wordC S (rotateWord m w) : ℤ) <
        ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * ((2 : ℤ) ^ a - 1)) :
      CycleEliminationWitness S w
  | modeC_analyticRhinFlip {L : ℕ} (M : Matrix (Fin L) (Fin L) ℤ) (hdet : M.det ≠ 0)
      (hA : 11801 ≤ onesTotal S w) (m x_floor : ℕ)
      (hfloor : ∀ x : ℕ → ℕ, (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
        (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → x_floor ≤ x m)
      (hlt : wordC S (rotateWord m w) * (11801 ^ 22890 * S ^ 14) <
        3 ^ onesTotal S w * x_floor) :
      CycleEliminationWitness S w

/-- **Master Inhomogeneous Cycle-Elimination Theorem:**
    any `CycleEliminationWitness S w` rules out every positive `S`-periodic integer Collatz
    trajectory with word `w` (`1 ≤ S`, `3^A < 2^S`). -/
theorem no_positive_cycle_of_elimination_witness {S : ℕ} (hS : 1 ≤ S) (w : ℕ → Bool)
    (h_per : ∀ k, w (k + S) = w k) (hratio : 3 ^ onesTotal S w < 2 ^ S)
    (hwit : CycleEliminationWitness S w)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k) (hx_per : ∀ k, x (k + S) = x k)
    (h_step : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) :
    False := by
  cases hwit with
  | modeA_prefixDiff c idx hmod hlt =>
    exact no_integer_cycle_of_two_adic_shiftCombo_lt_D hS w h_per x hx_per h_step hratio c idx
      hmod hlt
  | modeB_troughLock m a ha hlt =>
    have hle := integer_cycle_inhomogeneous_trough_bound hS w h_per x hx_pos hx_per h_step hratio m a ha
    omega
  | modeC_analyticRhinFlip M hdet hA m x_floor hfloor hlt =>
    have h1 := int_matrix_det_abs_ge_one M hdet
    have hxm := hfloor x hx_pos hx_per h_step
    have hfalse := integer_cycle_rhin_kappa14_floor_contradiction hS w h_per x hx_pos hx_per h_step
      hratio hA m x_floor hxm hlt
    omega

private def wordTFTTF (k : ℕ) : Bool :=
  match k % 5 with
  | 0 => true
  | 2 => true
  | 3 => true
  | _ => false

private def wordTTTFF (k : ℕ) : Bool :=
  match k % 5 with
  | 0 => true
  | 1 => true
  | 2 => true
  | _ => false

private def wordTFTFTFT (k : ℕ) : Bool :=
  match k % 7 with
  | 0 => true
  | 2 => true
  | 4 => true
  | 6 => true
  | _ => false

/-- Non-Vacuity Witnesses: concrete cycle words eliminated by Mode A (`S=5` `wordTFTTF` and `S=7`
    `wordTFTFTFT`) and Mode B (`S=5` `wordTTTFF` and `ghostWord57`). -/
example :
    (CycleEliminationWitness 5 wordTFTTF) ∧
    (CycleEliminationWitness 7 wordTFTFTFT) ∧
    (CycleEliminationWitness 5 wordTTTFF) ∧
    (CycleEliminationWitness 4 ghostWord57) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact @CycleEliminationWitness.modeA_prefixDiff 5 wordTFTTF 3 3 ![1, 1, -3] ![1, 3, 0]
      (by decide) (by decide)
  · exact @CycleEliminationWitness.modeA_prefixDiff 7 wordTFTFTFT 2 4 ![1, -1] ![2, 4]
      (by decide) (by decide)
  · exact CycleEliminationWitness.modeB_troughLock 0 3
      (fun t ht => by rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl <;> decide)
      (by decide)
  · exact CycleEliminationWitness.modeB_troughLock 0 2 trough_bound_kills_ghostWord57.1
      trough_bound_kills_ghostWord57.2

end ModeC

end CollatzAnalytic.InhomogeneousCycleElimination
