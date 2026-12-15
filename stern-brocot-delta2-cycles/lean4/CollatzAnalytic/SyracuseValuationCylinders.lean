/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseCore
import CollatzAnalytic.SyracuseCharCore
import Mathlib.Data.ZMod.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `CollatzAnalytic.SyracuseValuationCylinders`
-/

namespace CollatzAnalytic

open scoped BigOperators
open CollatzLean
noncomputable section

/-- Exact `k`-tuple of Syracuse `2`-adic valuations along the orbit starting at `x`. -/
def syracuseValTuple : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => syracuseVal x :: syracuseValTuple k (syracuseStep x)

theorem syracuseValTuple_succ (k x : ℕ) :
    syracuseValTuple (k + 1) x = syracuseVal x :: syracuseValTuple k (syracuseStep x) := rfl

@[simp] theorem syracuseValTuple_length (k x : ℕ) : (syracuseValTuple k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [syracuseValTuple, ih]

theorem syracuseValTuple_sum (k x : ℕ) : (syracuseValTuple k x).sum = sumSyracuseVal k x := by
  induction k generalizing x with
  | zero => simp [syracuseValTuple, sumSyracuseVal, sumBelow]
  | succ k ih =>
    have hcomm : ∀ j, iterSyracuse (j + 1) x = iterSyracuse j (syracuseStep x) := by
      intro j
      rfl
    have hstep : sumSyracuseVal (k + 1) x = syracuseVal x + sumSyracuseVal k (syracuseStep x) := by
      clear ih
      induction k with
      | zero => simp [sumSyracuseVal, sumBelow, iterSyracuse]
      | succ k ihk =>
        rw [sumSyracuseVal_succ, ihk, sumSyracuseVal_succ (k) (syracuseStep x)]
        have hEq : iterSyracuse (k + 1) x = iterSyracuse k (syracuseStep x) := rfl
        rw [hEq, Nat.add_assoc]
    rw [syracuseValTuple_succ, List.sum_cons, ih (syracuseStep x), hstep]

theorem syracuseValTuple_succ_right (k x : ℕ) :
    syracuseValTuple (k + 1) x = syracuseValTuple k x ++ [syracuseVal (iterSyracuse k x)] := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [syracuseValTuple_succ, ih (syracuseStep x), ← List.cons_append]
    rfl

theorem syracuseVal_pos_of_odd {x : ℕ} (hx : x % 2 = 1) : 1 ≤ syracuseVal x := by
  have hfact := two_pow_val2_mul_oddPart (3 * x + 1) (by omega)
  change 2 ^ syracuseVal x * syracuseStep x = 3 * x + 1 at hfact
  by_contra h0
  have hv0 : syracuseVal x = 0 := by omega
  rw [hv0, pow_zero, one_mul] at hfact
  have hodd := syracuseStep_odd x
  omega

theorem syracuseValTuple_pos {k x : ℕ} (hx : x % 2 = 1) :
    ∀ a ∈ syracuseValTuple k x, 1 ≤ a := by
  induction k generalizing x with
  | zero =>
    intro a ha
    simp [syracuseValTuple] at ha
  | succ k ih =>
    intro a ha
    rw [syracuseValTuple_succ, List.mem_cons] at ha
    rcases ha with rfl | hmem
    · exact syracuseVal_pos_of_odd hx
    · exact ih (syracuseStep_odd x) a hmem

theorem syracuseValTuple_cylinder_periodic (k r q : ℕ) :
    syracuseValTuple k (2 ^ (sumSyracuseVal k r + 1) * q + r) = syracuseValTuple k r := by
  induction k generalizing r q with
  | zero => rfl
  | succ k ih =>
    have h1 : sumSyracuseVal (k + 1) r = syracuseVal r + sumSyracuseVal k (syracuseStep r) := by
      have h := syracuseValTuple_sum (k + 1) r
      rw [syracuseValTuple_succ, List.sum_cons, syracuseValTuple_sum] at h
      exact h.symm
    have hv : syracuseVal r < sumSyracuseVal (k + 1) r + 1 := by omega
    have hstep := syracuseStep_two_pow_add_of_val_lt (sumSyracuseVal (k + 1) r + 1) q r hv
    have hsub : sumSyracuseVal (k + 1) r + 1 - syracuseVal r =
        sumSyracuseVal k (syracuseStep r) + 1 := by omega
    have hstep_eq :
        syracuseStep (2 ^ (sumSyracuseVal (k + 1) r + 1) * q + r) =
          2 ^ (sumSyracuseVal k (syracuseStep r) + 1) * (3 * q) + syracuseStep r := by
      rw [hstep.2, hsub]
    rw [syracuseValTuple_succ, syracuseValTuple_succ, hstep.1, hstep_eq, ih (syracuseStep r) (3 * q)]

theorem two_dvd_pow_of_pos {a : ℕ} (ha : 1 ≤ a) : ∃ t, 2 ^ a = 2 * t := by
  refine ⟨2 ^ (a - 1), ?_⟩
  rw [show 2 ^ a = 2 ^ ((a - 1) + 1) from congrArg (2 ^ ·) (by omega), pow_succ', Nat.mul_comm]

private theorem val2_oddPart_eq_of_mul_odd {a u n : ℕ} (hu : u % 2 = 1) (hn : 2 ^ a * u = n) :
    val2 n = a ∧ oddPart n = u := by
  have hpos : 0 < n := by
    have : 0 < 2 ^ a := Nat.pow_pos (by decide)
    have : 0 < u := by omega
    nlinarith
  have hfact := two_pow_val2_mul_oddPart n hpos
  have hodd_n : oddPart n % 2 = 1 := oddPart_odd n hpos
  obtain ⟨ha, hu_eq⟩ := two_pow_mul_odd_eq_cancel hodd_n hu (hfact.trans hn.symm)
  exact ⟨ha, hu_eq⟩

private theorem syracuseVal_step_mod_of_mod_eq {W x y : ℕ} (hW : syracuseVal x < W)
    (hmod : x % 2 ^ W = y % 2 ^ W) :
    syracuseVal x = syracuseVal y ∧
      syracuseStep x % 2 ^ (W - syracuseVal x) = syracuseStep y % 2 ^ (W - syracuseVal x) := by
  set qx : ℕ := x / 2 ^ W
  set qy : ℕ := y / 2 ^ W
  have hx_decomp : x = 2 ^ W * qx + x % 2 ^ W := (Nat.div_add_mod x (2 ^ W)).symm
  have hy_decomp : y = 2 ^ W * qy + y % 2 ^ W := (Nat.div_add_mod y (2 ^ W)).symm
  set a : ℕ := syracuseVal x
  set r : ℕ := x % 2 ^ W
  have hr_y : y % 2 ^ W = r := hmod.symm
  have hx_fact : 2 ^ a * syracuseStep x = 3 * x + 1 :=
    two_pow_val2_mul_oddPart (3 * x + 1) (by omega)
  have hx_odd : syracuseStep x % 2 = 1 := syracuseStep_odd x
  have hWa : W = a + (W - a) := (Nat.add_sub_cancel' hW.le).symm
  have h2W_split : 2 ^ W = 2 ^ a * 2 ^ (W - a) := by
    conv_lhs => rw [hWa, pow_add]
  have hr_mod : 2 ^ a ∣ 3 * r + 1 := by
    have h1 : 2 ^ a ∣ 3 * x + 1 := ⟨syracuseStep x, hx_fact.symm⟩
    have h2 : 3 * x + 1 = 2 ^ a * (2 ^ (W - a) * (3 * qx)) + (3 * r + 1) := by
      conv_lhs => rw [hx_decomp, h2W_split]
      ring
    have hdiv : 2 ^ a ∣ 2 ^ a * (2 ^ (W - a) * (3 * qx)) + (3 * r + 1) := h2 ▸ h1
    exact (Nat.dvd_add_right ⟨_, rfl⟩).mp hdiv
  obtain ⟨u, hu⟩ := hr_mod
  have hx_step_eq : syracuseStep x = 2 ^ (W - a) * (3 * qx) + u := by
    have hpos : 0 < 2 ^ a := Nat.pow_pos (by decide)
    have hmul : 2 ^ a * syracuseStep x = 2 ^ a * (2 ^ (W - a) * (3 * qx) + u) := by
      rw [hx_fact]
      calc
        3 * x + 1 = 3 * (2 ^ W * qx + r) + 1 := by rw [← hx_decomp]
        _ = 2 ^ a * 2 ^ (W - a) * (3 * qx) + (3 * r + 1) := by rw [h2W_split]; ring
        _ = 2 ^ a * (2 ^ (W - a) * (3 * qx) + u) := by rw [hu]; ring
    exact Nat.mul_left_cancel hpos hmul
  have hW_sub_ge1 : 1 ≤ W - a := by omega
  obtain ⟨tW, htW⟩ := two_dvd_pow_of_pos hW_sub_ge1
  have hu_odd : u % 2 = 1 := by
    rw [hx_step_eq, htW, mul_assoc] at hx_odd
    omega
  have hy_fact : 2 ^ a * (2 ^ (W - a) * (3 * qy) + u) = 3 * y + 1 := by
    calc
      2 ^ a * (2 ^ (W - a) * (3 * qy) + u)
          = 2 ^ a * 2 ^ (W - a) * (3 * qy) + 2 ^ a * u := by ring
      _ = 3 * (2 ^ W * qy + r) + 1 := by rw [← h2W_split, ← hu]; ring
      _ = 3 * y + 1 := by rw [← hr_y, ← hy_decomp]
  have hy_odd_fac : (2 ^ (W - a) * (3 * qy) + u) % 2 = 1 := by
    rw [htW, mul_assoc]; omega
  have hvo := val2_oddPart_eq_of_mul_odd hy_odd_fac hy_fact
  have hval_y : syracuseVal y = a := hvo.1
  have hstep_y : syracuseStep y = 2 ^ (W - a) * (3 * qy) + u := hvo.2
  refine ⟨hval_y.symm, ?_⟩
  rw [hx_step_eq, hstep_y]
  simp [Nat.add_mod, Nat.mul_mod_right]

theorem syracuseValTuple_eq_of_mod_eq {k W x y : ℕ} (hW : sumSyracuseVal k x < W)
    (hmod : x % 2 ^ W = y % 2 ^ W) : syracuseValTuple k x = syracuseValTuple k y := by
  induction k generalizing W x y with
  | zero => rfl
  | succ k ih =>
    have hsum_step : sumSyracuseVal (k + 1) x = syracuseVal x + sumSyracuseVal k (syracuseStep x) := by
      have h := syracuseValTuple_sum (k + 1) x
      rw [syracuseValTuple_succ, List.sum_cons, syracuseValTuple_sum] at h
      exact h.symm
    have hvx : syracuseVal x < W := by omega
    have h1 := syracuseVal_step_mod_of_mod_eq hvx hmod
    have hW_step : sumSyracuseVal k (syracuseStep x) < W - syracuseVal x := by omega
    have hrec := ih hW_step h1.2
    rw [syracuseValTuple_succ, syracuseValTuple_succ, h1.1, hrec]

theorem exists_unique_syracuse_cylinder (as : List ℕ) (has : ∀ a ∈ as, 1 ≤ a) :
    ∃! r : ℕ, r < 2 ^ (as.sum + 1) ∧ r % 2 = 1 ∧ syracuseValTuple as.length r = as := by
  induction as with
  | nil =>
    refine ⟨1, ⟨by decide, by decide, rfl⟩, ?_⟩
    rintro r ⟨hr_lt, hr_odd, _⟩
    simp only [List.sum_nil, zero_add, pow_one] at hr_lt
    omega
  | cons a as' ih =>
    have ha : 1 ≤ a := has a (by simp)
    have has' : ∀ b ∈ as', 1 ≤ b := fun b hb => has b (by simp [hb])
    obtain ⟨r', hr'_prop, hr'_uniq⟩ := ih has'
    rcases hr'_prop with ⟨hr'_lt, hr'_odd, hr'_tup⟩
    set E : ℕ := a + as'.sum + 1
    have hE_pos : 1 ≤ E := by omega
    have h2E_pos : 0 < 2 ^ E := Nat.pow_pos (by decide)
    have hcop : Nat.Coprime 3 (2 ^ E) := (by decide : Nat.Coprime 3 2).pow_right E
    let u3 : (ZMod (2 ^ E))ˣ := ZMod.unitOfCoprime 3 hcop
    let targetZ : ZMod (2 ^ E) := ((2 ^ a * r' : ℕ) : ZMod (2 ^ E)) - 1
    let rZ : ZMod (2 ^ E) := ((u3⁻¹ : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) * targetZ
    let r : ℕ := rZ.val
    have hr_lt : r < 2 ^ E := by
      have : NeZero (2 ^ E) := ⟨h2E_pos.ne'⟩
      exact ZMod.val_lt rZ
    have h3r_zmod : ((3 * r + 1 : ℕ) : ZMod (2 ^ E)) = ((2 ^ a * r' : ℕ) : ZMod (2 ^ E)) := by
      have : NeZero (2 ^ E) := ⟨h2E_pos.ne'⟩
      have hrZ_cast : (r : ZMod (2 ^ E)) = rZ := ZMod.natCast_zmod_val rZ
      have hu3_mul : (3 : ZMod (2 ^ E)) * ((u3⁻¹ : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) = 1 := by
        change ((u3 : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) * ((u3⁻¹ : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) = 1
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc
        ((3 * r + 1 : ℕ) : ZMod (2 ^ E))
            = (3 : ZMod (2 ^ E)) * (r : ZMod (2 ^ E)) + 1 := by push_cast; ring
        _ = (3 : ZMod (2 ^ E)) * (((u3⁻¹ : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) * targetZ) + 1 := by
              rw [hrZ_cast]
        _ = ((3 : ZMod (2 ^ E)) * ((u3⁻¹ : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E))) * targetZ + 1 := by
              ring
        _ = 1 * targetZ + 1 := by rw [hu3_mul]
        _ = ((2 ^ a * r' : ℕ) : ZMod (2 ^ E)) := by simp [targetZ]
    have h3r_mod : (3 * r + 1) % 2 ^ E = (2 ^ a * r') % 2 ^ E := by
      have : NeZero (2 ^ E) := ⟨h2E_pos.ne'⟩
      have hv1 : ((3 * r + 1 : ℕ) : ZMod (2 ^ E)).val = (3 * r + 1) % 2 ^ E := ZMod.val_natCast _ _
      have hv2 : ((2 ^ a * r' : ℕ) : ZMod (2 ^ E)).val = (2 ^ a * r') % 2 ^ E := ZMod.val_natCast _ _
      rw [← hv1, ← hv2, h3r_zmod]
    have hr_odd : r % 2 = 1 := by
      obtain ⟨tE, htE⟩ := two_dvd_pow_of_pos hE_pos
      obtain ⟨ta, hta⟩ := two_dvd_pow_of_pos ha
      have h2E_even : 2 ∣ 2 ^ E := ⟨tE, htE⟩
      have hmod2 : (3 * r + 1) % 2 = (2 ^ a * r') % 2 := by
        have h1 : (3 * r + 1) % 2 = ((3 * r + 1) % 2 ^ E) % 2 := (Nat.mod_mod_of_dvd _ h2E_even).symm
        have h2 : (2 ^ a * r') % 2 = ((2 ^ a * r') % 2 ^ E) % 2 := (Nat.mod_mod_of_dvd _ h2E_even).symm
        rw [h1, h3r_mod, ← h2]
      rw [hta, mul_assoc] at hmod2
      omega
    have h2E_eq : 2 ^ E = 2 ^ a * 2 ^ (as'.sum + 1) := by
      dsimp [E]
      rw [show a + as'.sum + 1 = a + (as'.sum + 1) by omega, pow_add]
    have hr'_mod_eq : (2 ^ a * r') % 2 ^ E = 2 ^ a * r' := by
      rw [Nat.mod_eq_of_lt]
      rw [h2E_eq]
      exact Nat.mul_lt_mul_of_pos_left hr'_lt (Nat.pow_pos (by decide))
    rw [hr'_mod_eq] at h3r_mod
    have h3r_eq : 3 * r + 1 = 2 ^ E * ((3 * r + 1) / 2 ^ E) + 2 ^ a * r' := by
      rw [← h3r_mod, Nat.div_add_mod]
    set q : ℕ := (3 * r + 1) / 2 ^ E
    have hstep_fac : 2 ^ a * (2 ^ (as'.sum + 1) * q + r') = 3 * r + 1 := by
      rw [h3r_eq, h2E_eq]; ring
    have hodd_step : (2 ^ (as'.sum + 1) * q + r') % 2 = 1 := by
      obtain ⟨ts, hts⟩ := two_dvd_pow_of_pos (show 1 ≤ as'.sum + 1 by omega)
      rw [hts, mul_assoc]; omega
    have hval_r : syracuseVal r = a ∧ syracuseStep r = 2 ^ (as'.sum + 1) * q + r' :=
      val2_oddPart_eq_of_mul_odd hodd_step hstep_fac
    have htup_r : syracuseValTuple (a :: as').length r = a :: as' := by
      rw [List.length_cons, syracuseValTuple_succ, hval_r.1, hval_r.2]
      have hsum_r' : sumSyracuseVal as'.length r' = as'.sum := by
        rw [← syracuseValTuple_sum, hr'_tup]
      have hper := syracuseValTuple_cylinder_periodic as'.length r' q
      rw [hsum_r'] at hper
      rw [hper, hr'_tup]
    refine ⟨r, ⟨by simpa [E, List.sum_cons, add_assoc] using hr_lt, hr_odd, htup_r⟩, ?_⟩
    rintro s ⟨hs_lt, hs_odd, hs_tup⟩
    have hs_lt' : s < 2 ^ E := by simpa [E, List.sum_cons, add_assoc] using hs_lt
    have hs_head : syracuseVal s = a := by
      rw [List.length_cons, syracuseValTuple_succ, List.cons.injEq] at hs_tup
      exact hs_tup.1
    have hs_tail : syracuseValTuple as'.length (syracuseStep s) = as' := by
      rw [List.length_cons, syracuseValTuple_succ, List.cons.injEq] at hs_tup
      exact hs_tup.2
    set u' : ℕ := syracuseStep s % 2 ^ (as'.sum + 1)
    have hu'_lt : u' < 2 ^ (as'.sum + 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hu'_odd : u' % 2 = 1 := by
      have hodd_s : syracuseStep s % 2 = 1 := syracuseStep_odd s
      obtain ⟨ts, hts⟩ := two_dvd_pow_of_pos (show 1 ≤ as'.sum + 1 by omega)
      have h2div : 2 ∣ 2 ^ (as'.sum + 1) := ⟨ts, hts⟩
      rw [show u' % 2 = syracuseStep s % 2 from Nat.mod_mod_of_dvd _ h2div]
      exact hodd_s
    have hu'_tup : syracuseValTuple as'.length u' = as' := by
      have hsum_step : sumSyracuseVal as'.length (syracuseStep s) < as'.sum + 1 := by
        rw [← syracuseValTuple_sum, hs_tail]
        omega
      have hmod_u : syracuseStep s % 2 ^ (as'.sum + 1) = u' % 2 ^ (as'.sum + 1) := by
        simp [u', Nat.mod_eq_of_lt hu'_lt]
      rw [← syracuseValTuple_eq_of_mod_eq hsum_step hmod_u, hs_tail]
    have hu'_eq : u' = r' := hr'_uniq u' ⟨hu'_lt, hu'_odd, hu'_tup⟩
    have hs_fact : 3 * s + 1 = 2 ^ a * syracuseStep s := by
      have hm := two_pow_val2_mul_oddPart (3 * s + 1) (by omega)
      change 2 ^ syracuseVal s * syracuseStep s = 3 * s + 1 at hm
      rw [hs_head] at hm
      exact hm.symm
    have hs_mod : (3 * s + 1) % 2 ^ E = 2 ^ a * r' := by
      rw [hs_fact, h2E_eq, Nat.mul_mod_mul_left, ← hu'_eq]
    have : NeZero (2 ^ E) := ⟨h2E_pos.ne'⟩
    have hs_zmod : ((3 * s + 1 : ℕ) : ZMod (2 ^ E)) = ((2 ^ a * r' : ℕ) : ZMod (2 ^ E)) := by
      rw [← ZMod.natCast_mod, hs_mod, ← ZMod.natCast_mod, hr'_mod_eq]
    have hdiff : ((3 : ZMod (2 ^ E)) * (s : ZMod (2 ^ E))) = (3 : ZMod (2 ^ E)) * (r : ZMod (2 ^ E)) := by
      have hs1 : ((3 : ZMod (2 ^ E)) * (s : ZMod (2 ^ E)) + 1) = ((2 ^ a * r' : ℕ) : ZMod (2 ^ E)) := by
        simpa [Nat.cast_add, Nat.cast_mul] using hs_zmod
      have hr1 : ((3 : ZMod (2 ^ E)) * (r : ZMod (2 ^ E)) + 1) = ((2 ^ a * r' : ℕ) : ZMod (2 ^ E)) := by
        simpa [Nat.cast_add, Nat.cast_mul] using h3r_zmod
      exact add_right_cancel (hs1.trans hr1.symm)
    have hs_r_zmod : (s : ZMod (2 ^ E)) = (r : ZMod (2 ^ E)) := by
      have hu3_eq : ((u3 : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) = 3 := rfl
      calc
        (s : ZMod (2 ^ E)) = ((u3⁻¹ : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) * (3 * (s : ZMod (2 ^ E))) := by
          rw [← mul_assoc, ← hu3_eq, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        _ = ((u3⁻¹ : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) * (3 * (r : ZMod (2 ^ E))) := by rw [hdiff]
        _ = (r : ZMod (2 ^ E)) := by
          rw [← mul_assoc, ← hu3_eq, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    have hval_eq := congrArg ZMod.val hs_r_zmod
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hs_lt', Nat.mod_eq_of_lt hr_lt] at hval_eq
    exact hval_eq

theorem card_syracuse_cylinder_eq_two_pow (as : List ℕ) (has : ∀ a ∈ as, 1 ≤ a) (K : ℕ)
    (hK : as.sum ≤ K) :
    ((Finset.range (2 ^ (K + 1))).filter
      (fun n => n % 2 = 1 ∧ syracuseValTuple as.length n = as)).card = 2 ^ (K - as.sum) := by
  obtain ⟨r₀, ⟨hr₀_lt, hr₀_odd, hr₀_tup⟩, hr₀_uniq⟩ := exists_unique_syracuse_cylinder as has
  set S : Finset ℕ := (Finset.range (2 ^ (K + 1))).filter
    (fun n => n % 2 = 1 ∧ syracuseValTuple as.length n = as)
  let f : ℕ → ℕ := fun q => 2 ^ (as.sum + 1) * q + r₀
  have hpow_split : 2 ^ (K + 1) = 2 ^ (as.sum + 1) * 2 ^ (K - as.sum) := by
    rw [← pow_add, show as.sum + 1 + (K - as.sum) = K + 1 by omega]
  have hsum_r₀ : sumSyracuseVal as.length r₀ = as.sum := by
    rw [← syracuseValTuple_sum, hr₀_tup]
  have hf_mem : ∀ q ∈ Finset.range (2 ^ (K - as.sum)), f q ∈ S := by
    intro q hq
    have hq_lt : q < 2 ^ (K - as.sum) := Finset.mem_range.mp hq
    have hfq_lt : f q < 2 ^ (K + 1) := by
      dsimp [f]
      rw [hpow_split]
      calc
        2 ^ (as.sum + 1) * q + r₀ < 2 ^ (as.sum + 1) * q + 2 ^ (as.sum + 1) := by omega
        _ = 2 ^ (as.sum + 1) * (q + 1) := by ring
        _ ≤ 2 ^ (as.sum + 1) * 2 ^ (K - as.sum) := Nat.mul_le_mul_left _ hq_lt
    have hfq_odd : f q % 2 = 1 := by
      dsimp [f]
      obtain ⟨ts, hts⟩ := two_dvd_pow_of_pos (show 1 ≤ as.sum + 1 by omega)
      rw [hts, mul_assoc]; omega
    have hfq_tup : syracuseValTuple as.length (f q) = as := by
      dsimp [f]
      have hper := syracuseValTuple_cylinder_periodic as.length r₀ q
      rw [hsum_r₀] at hper
      rw [hper, hr₀_tup]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hfq_lt, hfq_odd, hfq_tup⟩
  have hf_inj : ∀ q₁ ∈ Finset.range (2 ^ (K - as.sum)), ∀ q₂ ∈ Finset.range (2 ^ (K - as.sum)),
      f q₁ = f q₂ → q₁ = q₂ := by
    intro q₁ _ q₂ _ h
    dsimp [f] at h
    have hpos2 : 0 < (2 : ℕ) ^ (as.sum + 1) := Nat.pow_pos (by decide)
    exact Nat.mul_left_cancel hpos2 (Nat.add_right_cancel h)
  have hf_surj : ∀ n ∈ S, ∃ q ∈ Finset.range (2 ^ (K - as.sum)), f q = n := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_rng, hn_odd, hn_tup⟩
    have hn_lt : n < 2 ^ (K + 1) := Finset.mem_range.mp hn_rng
    set q : ℕ := n / 2 ^ (as.sum + 1)
    set r : ℕ := n % 2 ^ (as.sum + 1)
    have hr_lt : r < 2 ^ (as.sum + 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hr_odd : r % 2 = 1 := by
      obtain ⟨ts, hts⟩ := two_dvd_pow_of_pos (show 1 ≤ as.sum + 1 by omega)
      have h2div : 2 ∣ 2 ^ (as.sum + 1) := ⟨ts, hts⟩
      rw [show r % 2 = n % 2 from Nat.mod_mod_of_dvd _ h2div]
      exact hn_odd
    have hr_tup : syracuseValTuple as.length r = as := by
      have hsum_n : sumSyracuseVal as.length n < as.sum + 1 := by
        rw [← syracuseValTuple_sum, hn_tup]
        omega
      have hmod_nr : n % 2 ^ (as.sum + 1) = r % 2 ^ (as.sum + 1) := by
        simp [r, Nat.mod_eq_of_lt hr_lt]
      rw [← syracuseValTuple_eq_of_mod_eq hsum_n hmod_nr, hn_tup]
    have hr_eq : r = r₀ := hr₀_uniq r ⟨hr_lt, hr_odd, hr_tup⟩
    have hq_lt : q < 2 ^ (K - as.sum) := by
      rw [hpow_split] at hn_lt
      exact Nat.div_lt_of_lt_mul hn_lt
    refine ⟨q, Finset.mem_range.mpr hq_lt, ?_⟩
    dsimp [f]
    rw [← hr_eq]
    exact Nat.div_add_mod n (2 ^ (as.sum + 1))
  calc
    S.card = (Finset.image f (Finset.range (2 ^ (K - as.sum)))).card := by
      congr 1
      ext n
      constructor
      · intro hn
        obtain ⟨q, hq, hfq⟩ := hf_surj n hn
        exact Finset.mem_image.mpr ⟨q, hq, hfq⟩
      · intro hn
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
        exact hf_mem q hq
    _ = (Finset.range (2 ^ (K - as.sum))).card := Finset.card_image_of_injOn hf_inj
    _ = 2 ^ (K - as.sum) := Finset.card_range _

theorem iterSyracuse_le_affine (m n : ℕ) :
    2 ^ sumSyracuseVal m n * iterSyracuse m n ≤ 3 ^ m * n + 3 ^ m * 2 ^ sumSyracuseVal m n := by
  induction m generalizing n with
  | zero =>
    simp [sumSyracuseVal, sumBelow, iterSyracuse]
  | succ m ih =>
    have hsum_comm : sumSyracuseVal (m + 1) n = syracuseVal n + sumSyracuseVal m (syracuseStep n) := by
      have h := syracuseValTuple_sum (m + 1) n
      rw [syracuseValTuple_succ, List.sum_cons, syracuseValTuple_sum] at h
      exact h.symm
    have hstep_fac : 2 ^ syracuseVal n * syracuseStep n = 3 * n + 1 :=
      two_pow_val2_mul_oddPart (3 * n + 1) (by omega)
    have hiter_comm : iterSyracuse (m + 1) n = iterSyracuse m (syracuseStep n) := rfl
    have h1 : 2 ^ sumSyracuseVal (m + 1) n * iterSyracuse (m + 1) n =
        2 ^ syracuseVal n * (2 ^ sumSyracuseVal m (syracuseStep n) * iterSyracuse m (syracuseStep n)) := by
      rw [hsum_comm, pow_add, mul_assoc, hiter_comm]
    have h2 := Nat.mul_le_mul_left (2 ^ syracuseVal n) (ih (syracuseStep n))
    have h3 : 2 ^ syracuseVal n * (3 ^ m * syracuseStep n + 3 ^ m * 2 ^ sumSyracuseVal m (syracuseStep n)) =
        3 ^ m * (2 ^ syracuseVal n * syracuseStep n) + 3 ^ m * 2 ^ sumSyracuseVal (m + 1) n := by
      rw [hsum_comm, pow_add]
      ring
    have h4 : 1 ≤ 2 ^ sumSyracuseVal (m + 1) n := Nat.one_le_pow _ 2 (by decide)
    have h4_3 : 1 ≤ 3 ^ m := Nat.one_le_pow _ 3 (by decide)
    have h5 : 3 ^ m * (3 * n + 1) + 3 ^ m * 2 ^ sumSyracuseVal (m + 1) n ≤
        3 ^ (m + 1) * n + 3 ^ (m + 1) * 2 ^ sumSyracuseVal (m + 1) n := by
      rw [pow_succ']
      nlinarith
    exact le_trans (le_trans (le_of_eq h1) h2) (le_trans (le_of_eq h3) (le_trans (by rw [hstep_fac]) h5))

/-- Forward Syracuse offset map `F(a₁..a_n) = ∑_{i=1}^n 3^(i-1) * h^(a₁+..+a_i)` over a ring `R`. -/
def syracIterOffset {R : Type*} [CommRing R] (h : R) : List ℕ → R
  | [] => 0
  | a :: l => h ^ a * (1 + 3 * syracIterOffset h l)

theorem syracIterOffset_cons {R : Type*} [CommRing R] (h : R) (a : ℕ) (l : List ℕ) :
    syracIterOffset h (a :: l) = h ^ a * (1 + 3 * syracIterOffset h l) := rfl

theorem map_syracIterOffset {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (h : R)
    (l : List ℕ) :
    f (syracIterOffset h l) = syracIterOffset (f h) l := by
  induction l with
  | nil => simp [syracIterOffset]
  | cons a l ih => simp [syracIterOffset_cons, ih, map_ofNat]

theorem syracIterOffset_append {R : Type*} [CommRing R] (h : R) (l₁ l₂ : List ℕ) :
    syracIterOffset h (l₁ ++ l₂) =
      syracIterOffset h l₁ + 3 ^ l₁.length * h ^ l₁.sum * syracIterOffset h l₂ := by
  induction l₁ with
  | nil => simp [syracIterOffset]
  | cons a l₁ ih =>
    simp only [List.cons_append, syracIterOffset_cons, ih, List.length_cons, List.sum_cons,
      pow_add, pow_succ]
    ring

private theorem iterSyracuse_succ_left (k x : ℕ) :
    iterSyracuse (k + 1) x = syracuseStep (iterSyracuse k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (syracuseStep x)

/-- Exact congruence `(iterSyracuse n x : ZMod (3 ^ n)) = syracIterOffset (halfMod3Pow n) (syracuseValTuple n x).reverse`. -/
theorem iterSyracuse_zmod_three_pow (n x : ℕ) :
    (iterSyracuse n x : ZMod (3 ^ n)) =
      syracIterOffset (halfMod3Pow n) (syracuseValTuple n x).reverse := by
  induction n generalizing x with
  | zero =>
    change ((iterSyracuse 0 x : ℕ) : ZMod 1) = syracIterOffset (halfMod3Pow 0) (syracuseValTuple 0 x).reverse
    exact Subsingleton.elim _ _
  | succ k ih =>
    have hsucc : iterSyracuse (k + 1) x = syracuseStep (iterSyracuse k x) :=
      iterSyracuse_succ_left k x
    have hfac : 2 ^ syracuseVal (iterSyracuse k x) * iterSyracuse (k + 1) x =
        3 * iterSyracuse k x + 1 := by
      rw [hsucc]
      exact two_pow_val2_mul_oddPart (3 * iterSyracuse k x + 1) (by omega)
    have htup : (syracuseValTuple (k + 1) x).reverse =
        syracuseVal (iterSyracuse k x) :: (syracuseValTuple k x).reverse := by
      rw [syracuseValTuple_succ_right, List.reverse_append]
      rfl
    let φ : ZMod (3 ^ (k + 1)) →+* ZMod (3 ^ k) :=
      ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k))
    have hφ_half : φ (halfMod3Pow (k + 1)) = halfMod3Pow k := by
      have hmul : φ (2 * halfMod3Pow (k + 1)) = φ 1 := congrArg φ (two_mul_halfMod3Pow (k + 1))
      rw [map_mul, map_ofNat, map_one] at hmul
      calc
        φ (halfMod3Pow (k + 1)) = (halfMod3Pow k * 2) * φ (halfMod3Pow (k + 1)) := by
          rw [mul_comm (halfMod3Pow k) 2, two_mul_halfMod3Pow, one_mul]
        _ = halfMod3Pow k * (2 * φ (halfMod3Pow (k + 1))) := mul_assoc _ _ _
        _ = halfMod3Pow k := by rw [hmul, mul_one]
    have h3_cong : ((3 * iterSyracuse k x : ℕ) : ZMod (3 ^ (k + 1))) =
        3 * syracIterOffset (halfMod3Pow (k + 1)) (syracuseValTuple k x).reverse := by
      set lhsZ : ZMod (3 ^ (k + 1)) := (iterSyracuse k x : ZMod (3 ^ (k + 1)))
      set rhsZ : ZMod (3 ^ (k + 1)) := syracIterOffset (halfMod3Pow (k + 1)) (syracuseValTuple k x).reverse
      have hdiff_mod : φ (lhsZ - rhsZ) = 0 := by
        rw [map_sub, show φ lhsZ = (iterSyracuse k x : ZMod (3 ^ k)) from map_natCast φ _,
          map_syracIterOffset, hφ_half, ih x, sub_self]
      have hdvd_diff : ((3 ^ k : ℕ) : ℤ) ∣ (lhsZ.val : ℤ) - (rhsZ.val : ℤ) := by
        have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
        have : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by decide)⟩
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have h1 : φ (lhsZ.val : ZMod (3 ^ (k + 1))) = (lhsZ.val : ZMod (3 ^ k)) := map_natCast φ _
        have h2 : φ (rhsZ.val : ZMod (3 ^ (k + 1))) = (rhsZ.val : ZMod (3 ^ k)) := map_natCast φ _
        rw [ZMod.natCast_zmod_val] at h1 h2
        rw [← h1, ← h2, ← map_sub]
        exact hdiff_mod
      obtain ⟨c, hc⟩ := hdvd_diff
      have hmul3 : ((3 ^ (k + 1) : ℕ) : ℤ) ∣ 3 * (lhsZ.val : ℤ) - 3 * (rhsZ.val : ℤ) := by
        refine ⟨c, ?_⟩
        have : 3 * (lhsZ.val : ℤ) - 3 * (rhsZ.val : ℤ) = 3 * ((lhsZ.val : ℤ) - (rhsZ.val : ℤ)) := by ring
        rw [this, hc, pow_succ']
        push_cast; ring
      have : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by decide)⟩
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ (k + 1))).mpr hmul3
      push_cast at hz
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
      have heq := sub_eq_zero.mp hz
      simpa [lhsZ, rhsZ, Nat.cast_mul] using heq
    have hfac_z : (2 : ZMod (3 ^ (k + 1))) ^ syracuseVal (iterSyracuse k x) *
        (iterSyracuse (k + 1) x : ZMod (3 ^ (k + 1))) =
        3 * syracIterOffset (halfMod3Pow (k + 1)) (syracuseValTuple k x).reverse + 1 := by
      have hcast_fac : ((2 ^ syracuseVal (iterSyracuse k x) * iterSyracuse (k + 1) x : ℕ) : ZMod (3 ^ (k + 1))) =
          ((3 * iterSyracuse k x + 1 : ℕ) : ZMod (3 ^ (k + 1))) := congrArg Nat.cast hfac
      push_cast at hcast_fac
      rw [hcast_fac, ← show ((3 * iterSyracuse k x : ℕ) : ZMod (3 ^ (k + 1))) =
        3 * (iterSyracuse k x : ZMod (3 ^ (k + 1))) from Nat.cast_mul 3 _, ← h3_cong]
    rw [htup, syracIterOffset_cons]
    have hinv : (halfMod3Pow (k + 1)) ^ syracuseVal (iterSyracuse k x) *
        (2 : ZMod (3 ^ (k + 1))) ^ syracuseVal (iterSyracuse k x) = 1 := by
      rw [← mul_pow, mul_comm (halfMod3Pow (k + 1)) 2, two_mul_halfMod3Pow, one_pow]
    calc
      (iterSyracuse (k + 1) x : ZMod (3 ^ (k + 1)))
          = ((halfMod3Pow (k + 1)) ^ syracuseVal (iterSyracuse k x) *
              (2 : ZMod (3 ^ (k + 1))) ^ syracuseVal (iterSyracuse k x)) *
              (iterSyracuse (k + 1) x : ZMod (3 ^ (k + 1))) := by rw [hinv, one_mul]
      _ = (halfMod3Pow (k + 1)) ^ syracuseVal (iterSyracuse k x) *
            ((2 : ZMod (3 ^ (k + 1))) ^ syracuseVal (iterSyracuse k x) *
              (iterSyracuse (k + 1) x : ZMod (3 ^ (k + 1)))) := mul_assoc _ _ _
      _ = (halfMod3Pow (k + 1)) ^ syracuseVal (iterSyracuse k x) *
            (1 + 3 * syracIterOffset (halfMod3Pow (k + 1)) (syracuseValTuple k x).reverse) := by
          rw [hfac_z]; ring

end
end CollatzAnalytic

/- APAF Bioinformatics | SyracuseValuationCylinders.lean | Approved | 2026-12-07 -/
