/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KirchhoffHolderJacobianDichotomyAndP5TwinCore
import CollatzAnalytic.PadicMellinFactorisationBase

/-!
# Signed Fixed-Total Shell Base (`SB-734` Pillar C)

Unconditional, non-closing exact integer identities for fixed-`(n, s)` Syracuse shell counts
and their `V_n` discrepancies across all odd primes `p ≥ 3`, all `p ∤ c`, and all `s ≥ n`
(`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`; zero `MeasureTheory`,
zero `Padic`, zero legacy `#613`/`#614`/`#689` hub imports, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats`).

Boundary separation:
- For `n ≥ 4`, `n - 2 ≥ 2`, so the fibre shift vanishes mod `p^2` and the pure `U_{n-2}` 2-step
  signed expansion holds (`shellDiscrepancy_two_step_exact`).
- At `n = 3`, `n - 2 = 1`, so `u = 0 mod p` enters via `deltaTildeOne` on `ZMod p`
  (`shellDiscrepancy_n3_boundary_exact`).
-/

namespace CollatzAnalytic.SignedFixedTotalShellBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.KirchhoffHolderJacobianDichotomyAndP5TwinCore
open CollatzAnalytic.PadicMellinFactorisationBase

/-! ## 1. Additive Fibre Action, Inverse Syracuse Step, and Shell Discrepancy -/

/-- Inverse Syracuse valuation step mod `p^n`: `2^a * r ≡ c + p * q (mod p^n)`, `p ∤ q` (`n ≥ 2`). -/
def invSyrStep (p : ℕ) (c : ℤ) (n : ℕ) [NeZero (p ^ n)] (r : ZMod (p ^ n)) (a : ℕ) : Option (ZMod (p ^ (n - 1))) :=
  let diff := ((2 : ZMod (p ^ n)) ^ a * r - (c : ZMod (p ^ n))).val
  if diff % p = 0 then
    let q := diff / p
    if 2 ≤ n then if q % p ≠ 0 then some (q : ZMod (p ^ (n - 1))) else none else some (q : ZMod (p ^ (n - 1)))
  else none

/-- Boundary-extended inverse step from `ZMod (p^2)` into `ZMod p` (allows `u = 0 mod p`). -/
def invSyrStepMod2Raw (p : ℕ) (c : ℤ) [NeZero (p ^ 2)] (r : ZMod (p ^ 2)) (a : ℕ) : Option (ZMod p) :=
  let diff := ((2 : ZMod (p ^ 2)) ^ a * r - (c : ZMod (p ^ 2))).val
  if diff % p = 0 then some ((diff / p : ℕ) : ZMod p) else none

/-- Admissible first-step valuations `a ∈ [1, s - (n - 1)]` with `invSyrStep = some _`. -/
def admValuations (p : ℕ) (c : ℤ) (n s : ℕ) [NeZero (p ^ n)] (r : ZMod (p ^ n)) : Finset ℕ :=
  (Finset.Icc 1 (s - (n - 1))).filter (fun a => (invSyrStep p c n r a).isSome)

private lemma pow_split {p k : ℕ} (hk : 1 ≤ k) : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ']; congr 1; omega

private lemma coprime_two_odd_prime {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) : Nat.Coprime 2 p :=
  (hp.coprime_iff_not_dvd.mpr fun hd => by have := hp.two_le; have := Nat.le_of_dvd (by decide) hd; omega).symm

/-- Additive fibre shift `u ↦ u + j * p^(k-1)` preserves units in `ZMod (p^k)` (`k ≥ 2`). -/
lemma isUnit_fiberShiftVal {p k : ℕ} (hk : 2 ≤ k) [NeZero (p ^ k)] (hp : p.Prime)
    (u : (ZMod (p ^ k))ˣ) (j : ZMod p) :
    IsUnit ((u : ZMod (p ^ k)) + ((j.val * p ^ (k - 1) : ℕ) : ZMod (p ^ k))) := by
  rw [show (u : ZMod (p ^ k)) + ((j.val * p ^ (k - 1) : ℕ) : ZMod (p ^ k)) =
    ((u.val.val + j.val * p ^ (k - 1) : ℕ) : ZMod (p ^ k)) by push_cast; simp]
  have hu_cop : p.Coprime u.val.val :=
    ((ZMod.isUnit_iff_coprime u.val.val (p ^ k)).mp (by simp)).symm.coprime_dvd_left (dvd_pow_self p (by omega))
  exact (ZMod.isUnit_iff_coprime _ _).mpr <| (hp.coprime_iff_not_dvd.mpr fun hd =>
    (hp.coprime_iff_not_dvd.mp hu_cop) ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega : k - 1 ≠ 0)) _)).mp hd)).symm.pow_right k

/-- Additive fibre shift `u ↦ u + j * p^(k-1)` on `(ZMod (p^k))ˣ` (`k ≥ 2`). -/
def unitFiberShift (p k : ℕ) (hk : 2 ≤ k) [NeZero (p ^ k)] (hp : p.Prime)
    (u : (ZMod (p ^ k))ˣ) (j : ZMod p) : (ZMod (p ^ k))ˣ := (isUnit_fiberShiftVal hk hp u j).unit

lemma unitFiberShift_val (p k : ℕ) (hk : 2 ≤ k) [NeZero (p ^ k)] (hp : p.Prime) (u : (ZMod (p ^ k))ˣ) (j : ZMod p) :
    ((unitFiberShift p k hk hp u j : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
      (u : ZMod (p ^ k)) + ((j.val * p ^ (k - 1) : ℕ) : ZMod (p ^ k)) := IsUnit.unit_spec _

lemma unitFiberShift_cast (p k : ℕ) (hk : 2 ≤ k) [NeZero (p ^ k)] (hp : p.Prime) (u : (ZMod (p ^ k))ˣ) (j : ZMod p) :
    (ZMod.cast (unitFiberShift p k hk hp u j : ZMod (p ^ k)) : ZMod (p ^ (k - 1))) =
      (ZMod.cast (u : ZMod (p ^ k)) : ZMod (p ^ (k - 1))) := by
  have hdvd : p ^ (k - 1) ∣ p ^ k := pow_dvd_pow p (Nat.sub_le k 1)
  change ZMod.castHom hdvd (ZMod (p ^ (k - 1))) _ = ZMod.castHom hdvd (ZMod (p ^ (k - 1))) _
  rw [unitFiberShift_val, map_add, map_natCast]; simp [Nat.cast_mul]

lemma unitFiberShift_injective {p k : ℕ} (hk : 2 ≤ k) [NeZero (p ^ k)] (hp : p.Prime)
    (u : (ZMod (p ^ k))ˣ) : Function.Injective (unitFiberShift p k hk hp u) := by
  have : NeZero p := ⟨hp.pos.ne'⟩; intro j₁ j₂ heq; have hsub : ((j₁.val * p ^ (k - 1) : ℕ) : ZMod (p ^ k)) = ((j₂.val * p ^ (k - 1) : ℕ) : ZMod (p ^ k)) :=
    add_left_cancel (a := (u : ZMod (p ^ k))) (by simpa [unitFiberShift_val] using congrArg Units.val heq)
  have hz : ((((j₁.val : ℤ) - j₂.val) * ((p ^ (k - 1) : ℕ) : ℤ) : ℤ) : ZMod (p ^ k)) = 0 := by
    rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, sub_mul,
      show (j₁.val : ZMod (p ^ k)) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) = ((j₁.val * p ^ (k - 1) : ℕ) : ZMod (p ^ k)) by push_cast; rfl,
      show (j₂.val : ZMod (p ^ k)) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) = ((j₂.val * p ^ (k - 1) : ℕ) : ZMod (p ^ k)) by push_cast; rfl,
      hsub, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hsp : ((p ^ k : ℕ) : ℤ) = (p : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) := by rw [pow_split (by omega)]; push_cast; rfl
  obtain ⟨t, ht⟩ : (p : ℤ) ∣ (j₁.val : ℤ) - j₂.val :=
    ⟨q, mul_right_cancel₀ (by exact_mod_cast (pow_pos hp.pos (k - 1)).ne' : ((p ^ (k - 1) : ℕ) : ℤ) ≠ 0) (by rw [hsp] at hq; linarith)⟩
  have h1 : (j₁.val : ℤ) < p := by exact_mod_cast ZMod.val_lt j₁
  have h2 : (j₂.val : ℤ) < p := by exact_mod_cast ZMod.val_lt j₂
  have ht0 : t = 0 := by nlinarith
  exact ZMod.val_injective p (by exact_mod_cast (by rw [ht0, mul_zero] at ht; linarith : (j₁.val : ℤ) = j₂.val))

lemma unitFiberShift_image_eq_fiber {p k : ℕ} (hk : 2 ≤ k) [NeZero (p ^ k)] [NeZero p] (hp : p.Prime) (u : (ZMod (p ^ k))ˣ) :
    Finset.univ.image (unitFiberShift p k hk hp u) =
      Finset.univ.filter (fun x : (ZMod (p ^ k))ˣ => (ZMod.cast (x : ZMod (p ^ k)) : ZMod (p ^ (k - 1))) = (ZMod.cast (u : ZMod (p ^ k)) : ZMod (p ^ (k - 1)))) := by
  have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩; have hsp : ((p ^ k : ℕ) : ℤ) = (p : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) := by rw [pow_split (by omega)]; push_cast; rfl
  ext x; constructor
  · intro hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, unitFiberShift_cast p k hk hp u j⟩
  · intro hx; have hc := (Finset.mem_filter.mp hx).2
    have hzd : (((x.val.val : ℤ) - u.val.val : ℤ) : ZMod (p ^ (k - 1))) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← ZMod.cast_natCast (pow_dvd_pow p (Nat.sub_le k 1)) x.val.val,
        ← ZMod.cast_natCast (pow_dvd_pow p (Nat.sub_le k 1)) u.val.val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hc, sub_self]
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzd
    refine Finset.mem_image.mpr ⟨(q : ZMod p), Finset.mem_univ _, Units.ext ?_⟩; rw [unitFiberShift_val]
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (((q : ZMod p).val : ℤ) - q) p).mp
      (by rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self])
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mpr
      (⟨t, by rw [hsp]; linear_combination -hq + ht * ((p ^ (k - 1) : ℕ) : ℤ)⟩ :
        ((p ^ k : ℕ) : ℤ) ∣ ((u.val.val : ℤ) + ((q : ZMod p).val : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) - x.val.val))
    rw [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
    simpa [Nat.cast_mul] using sub_eq_zero.mp hz

/-- Canonical unit lift of `r₀ : (ZMod (p^(n-1)))ˣ` into `(ZMod (p^n))ˣ`. -/
def zeroLiftUnit (p n : ℕ) (hn : 2 ≤ n) [NeZero (p ^ (n - 1))] [NeZero (p ^ n)] (_hp : p.Prime)
    (r₀ : (ZMod (p ^ (n - 1)))ˣ) : (ZMod (p ^ n))ˣ :=
  ((ZMod.isUnit_iff_coprime r₀.val.val (p ^ n)).mpr <|
    (((ZMod.isUnit_iff_coprime r₀.val.val (p ^ (n - 1))).mp (by simp)).symm.coprime_dvd_left
      (dvd_pow_self p (by omega : n - 1 ≠ 0))).symm.pow_right n).unit

lemma zeroLiftUnit_cast (p n : ℕ) (hn : 2 ≤ n) [NeZero (p ^ (n - 1))] [NeZero (p ^ n)] (hp : p.Prime)
    (r₀ : (ZMod (p ^ (n - 1)))ˣ) :
    (ZMod.cast (zeroLiftUnit p n hn hp r₀ : ZMod (p ^ n)) : ZMod (p ^ (n - 1))) = (r₀ : ZMod (p ^ (n - 1))) := by
  change (ZMod.cast (r₀.val.val : ZMod (p ^ n)) : ZMod (p ^ (n - 1))) = _
  rw [ZMod.cast_natCast (pow_dvd_pow p (Nat.sub_le n 1)), ZMod.natCast_zmod_val]

/-- Exact shell count `S_{n, s}(r)` of length-`n` valuation words of total `s` landing on `r`. -/
def shellCount (p : ℕ) (c : ℤ) (hp : p.Prime) : ∀ (n : ℕ), ℕ → ZMod (p ^ n) → ℤ
  | 0, _, _ => 0
  | 1, s, r =>
    have : NeZero (p ^ 1) := ⟨by simpa using hp.pos.ne'⟩
    if 1 ≤ s ∧ (2 : ZMod (p ^ 1)) ^ s * r = (c : ZMod (p ^ 1)) then 1 else 0
  | n + 2, s, r =>
    have : NeZero (p ^ (n + 2)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
    ∑ a ∈ Finset.Icc 1 (s - (n + 1)),
      match invSyrStep p c (n + 2) r a with | some r1 => shellCount p c hp (n + 1) (s - a) r1 | none => 0

/-- Exact signed shell discrepancy `Δ_{n, s}(r) = p * S_{n, s}(r) - ∑_{x in fibre(r)} S_{n, s}(x)`. -/
def shellDiscrepancy (p : ℕ) (c : ℤ) (hp : p.Prime) (n s : ℕ) [NeZero (p ^ n)] (r : (ZMod (p ^ n))ˣ) : ℤ :=
  if 2 ≤ n then
    let r0 : ZMod (p ^ (n - 1)) := ZMod.cast (r : ZMod (p ^ n))
    (p : ℤ) * shellCount p c hp n s r -
      ∑ x ∈ Finset.univ.filter (fun x : (ZMod (p ^ n))ˣ => (ZMod.cast (x : ZMod (p ^ n)) : ZMod (p ^ (n - 1))) = r0),
        shellCount p c hp n s x
  else 0

/-- Boundary-extended level-1 discrepancy `widetilde{Δ}_{1, t}(u) = p * 1_{p ∤ u} S_{1, t}(u) - 1`. -/
def deltaTildeOne (p : ℕ) (c : ℤ) (t : ℕ) (u : ZMod p) : ℤ :=
  (p : ℤ) * (if u ≠ 0 ∧ (2 : ZMod p) ^ t * u = (c : ZMod p) then 1 else 0) - 1

/-- Exact membership `shellDiscrepancy ∈ V_n` for all `n ≥ 2` and all `s : ℕ`. -/
theorem shellDiscrepancy_mem_inVM {p n s : ℕ} {c : ℤ} (hp : p.Prime) (hn : 2 ≤ n) [NeZero (p ^ n)] :
    inVM p n (fun r => (shellDiscrepancy p c hp n s r : ℂ)) := by
  have : NeZero p := ⟨hp.pos.ne'⟩; have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩; unfold inVM; rw [dite_eq_left hn]; dsimp only; intro r₀
  let u := zeroLiftUnit p n hn hp r₀; set F := Finset.univ.filter (fun r : (ZMod (p ^ n))ˣ => (ZMod.cast (r : ZMod (p ^ n)) : ZMod (p ^ (n - 1))) = (r₀ : ZMod (p ^ (n - 1))))
  have hF : F = Finset.univ.image (unitFiberShift p n hn hp u) := by rw [unitFiberShift_image_eq_fiber hn hp u, zeroLiftUnit_cast]
  have hcard : F.card = p := by rw [hF, Finset.card_image_of_injective _ (unitFiberShift_injective hn hp u), Finset.card_univ, ZMod.card]
  have hsum : ∑ r ∈ F, shellDiscrepancy p c hp n s r = 0 := by
    have hrew : ∀ r ∈ F, shellDiscrepancy p c hp n s r =
        (p : ℤ) * shellCount p c hp n s r - ∑ x ∈ F, shellCount p c hp n s x := fun r hr => by
      have hcast : (ZMod.cast (r : ZMod (p ^ n)) : ZMod (p ^ (n - 1))) = (r₀ : ZMod (p ^ (n - 1))) :=
        (Finset.mem_filter.mp hr).2
      unfold shellDiscrepancy; rw [ite_eq_left hn]; dsimp only
      congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hcast]
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard, sub_self]
  exact_mod_cast hsum

/-! ## 2. Exact Inverse-Step Shift Algebra (`n ≥ 3` and `n = 2`) -/
private lemma invSyrStep_eq_some_iff {p n a : ℕ} {c : ℤ} (hp : p.Prime) (hn : 2 ≤ n) [NeZero (p ^ n)]
    (r : ZMod (p ^ n)) (q : ZMod (p ^ (n - 1))) : invSyrStep p c n r a = some q ↔
      IsUnit q ∧ (2 : ZMod (p ^ n)) ^ a * r = (c : ZMod (p ^ n)) + (p : ZMod (p ^ n)) * (q.val : ZMod (p ^ n)) := by
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩; have hsp : p ^ n = p * p ^ (n - 1) := pow_split (by omega)
  unfold invSyrStep; set diff := ((2 : ZMod (p ^ n)) ^ a * r - (c : ZMod (p ^ n))).val
  constructor
  · intro h; by_cases hd : diff % p = 0
    · rw [ite_eq_left hd, ite_eq_left hn] at h; by_cases hq0 : (diff / p) % p ≠ 0
      · rw [ite_eq_left hq0] at h; have hq_eq : ((diff / p : ℕ) : ZMod (p ^ (n - 1))) = q := Option.some.inj h
        have hqv : q.val = diff / p := by rw [← hq_eq, ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (hsp ▸ ZMod.val_lt _))]
        refine ⟨hq_eq ▸ (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr fun hdvd => hq0 (Nat.mod_eq_zero_of_dvd hdvd)).symm.pow_right (n - 1)), ?_⟩
        rw [hqv, show (p : ZMod (p ^ n)) * ((diff / p : ℕ) : ZMod (p ^ n)) = (diff : ZMod (p ^ n)) by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)], ZMod.natCast_zmod_val]; ring
      · rw [ite_eq_right hq0] at h; cases h
    · rw [ite_eq_right hd] at h; cases h
  · rintro ⟨hu, heq⟩
    have hdiff_eq : diff = p * q.val := by
      dsimp only [diff]; rw [show (2 : ZMod (p ^ n)) ^ a * r - (c : ZMod (p ^ n)) = ((p * q.val : ℕ) : ZMod (p ^ n)) by rw [Nat.cast_mul]; linear_combination heq,
        ZMod.val_natCast_of_lt (by rw [hsp]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt q) hp.pos)]
    rw [hdiff_eq, ite_eq_left (Nat.mul_mod_right p q.val), ite_eq_left hn, Nat.mul_div_cancel_left q.val hp.pos,
      ite_eq_left (fun hm => (hp.coprime_iff_not_dvd.mp (((ZMod.isUnit_iff_coprime q.val (p ^ (n - 1))).mp
        (by simpa [ZMod.natCast_zmod_val] using hu)).coprime_dvd_right (dvd_pow_self p (by omega : n - 1 ≠ 0))).symm) (Nat.dvd_of_mod_eq_zero hm)),
      ZMod.natCast_zmod_val]

private lemma invSyrStepMod2Raw_eq_some_iff {p a : ℕ} {c : ℤ} (hp : p.Prime) [NeZero p] [NeZero (p ^ 2)]
    (r : ZMod (p ^ 2)) (u : ZMod p) : invSyrStepMod2Raw p c r a = some u ↔
      (2 : ZMod (p ^ 2)) ^ a * r = (c : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (u.val : ZMod (p ^ 2)) := by
  have hsp : p ^ 2 = p * p := by ring
  unfold invSyrStepMod2Raw; set diff := ((2 : ZMod (p ^ 2)) ^ a * r - (c : ZMod (p ^ 2))).val
  constructor
  · intro h; by_cases hd : diff % p = 0
    · rw [ite_eq_left hd] at h; rw [← Option.some.inj h,
        ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (hsp ▸ ZMod.val_lt _)), ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd), ZMod.natCast_zmod_val]; ring
    · rw [ite_eq_right hd] at h; cases h
  · intro heq
    have hdiff_eq : diff = p * u.val := by
      dsimp only [diff]; rw [show (2 : ZMod (p ^ 2)) ^ a * r - (c : ZMod (p ^ 2)) = ((p * u.val : ℕ) : ZMod (p ^ 2)) by rw [Nat.cast_mul]; linear_combination heq,
        ZMod.val_natCast_of_lt (by rw [hsp]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt u) hp.pos)]
    rw [hdiff_eq, ite_eq_left (Nat.mul_mod_right p u.val), Nat.mul_div_cancel_left u.val hp.pos, ZMod.natCast_zmod_val]

private lemma invSyrStep_mul_shift_mod {p n a : ℕ} (hp : p.Prime) (hn : 2 ≤ n) [NeZero (p ^ n)] (j : ZMod p) :
    (2 : ZMod (p ^ n)) ^ a * ((j.val * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) =
      (p : ZMod (p ^ n)) * ((((2 : ZMod p) ^ a * j).val * p ^ (n - 2) : ℕ) : ZMod (p ^ n)) := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (((2 ^ a * j.val : ℕ) : ℤ) - ((2 : ZMod p) ^ a * j).val) p).mp
    (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self])
  have hsp : ((p ^ n : ℕ) : ℤ) = (p : ℤ) * ((p ^ (n - 1) : ℕ) : ℤ) := by rw [pow_split (by omega)]; push_cast; rfl
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ n)).mpr
    (⟨q, by rw [hsp]; linear_combination hq * ((p ^ (n - 1) : ℕ) : ℤ)⟩ :
      ((p ^ n : ℕ) : ℤ) ∣ (((2 ^ a * j.val : ℕ) : ℤ) - ((2 : ZMod p) ^ a * j).val) * ((p ^ (n - 1) : ℕ) : ℤ))
  rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at hd; rw [show (2 : ZMod (p ^ n)) ^ a * ((j.val * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) =
      ((2 ^ a * j.val : ℕ) : ZMod (p ^ n)) * ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) by push_cast; ring,
    show (p : ZMod (p ^ n)) * ((((2 : ZMod p) ^ a * j).val * p ^ (n - 2) : ℕ) : ZMod (p ^ n)) =
      (((2 : ZMod p) ^ a * j).val : ZMod (p ^ n)) * ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) by
        rw [pow_split (by omega : 1 ≤ n - 1), show n - 1 - 1 = n - 2 by omega]; push_cast; ring]
  linear_combination hd

private lemma p_mul_add_mod_cancel {p n : ℕ} (hn : 2 ≤ n) [NeZero (p ^ n)] (a b : ℕ) :
    (p : ZMod (p ^ n)) * (((a + b) % p ^ (n - 1) : ℕ) : ZMod (p ^ n)) = (p : ZMod (p ^ n)) * ((a + b : ℕ) : ZMod (p ^ n)) := by
  have hz : (p : ZMod (p ^ n)) * ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) = 0 := by
    rw [← Nat.cast_mul, ← pow_split (by omega : 1 ≤ n), ZMod.natCast_self]
  conv_rhs => rw [← Nat.div_add_mod (a + b) (p ^ (n - 1))]
  rw [Nat.cast_add, Nat.cast_mul, mul_add]; linear_combination -(((a + b) / p ^ (n - 1) : ℕ) : ZMod (p ^ n)) * hz

private lemma isUnit_add_p_mul_iff {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) [NeZero (p ^ (n - 1))]
    (r1 : ZMod (p ^ (n - 1))) (m : ℕ) : IsUnit (r1 + ((m * p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) ↔ IsUnit r1 := by
  have : NeZero p := ⟨hp.pos.ne'⟩; have hiff : ∀ x : ZMod (p ^ (n - 1)), IsUnit x ↔ ¬ p ∣ x.val := fun x => by
    have hx := ZMod.isUnit_iff_coprime x.val (p ^ (n - 1)); rw [ZMod.natCast_zmod_val] at hx; rw [hx]
    exact ⟨fun hc => hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_right (dvd_pow_self p (by omega))).symm,
      fun hnd => (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right (n - 1)⟩
  have hmod : (r1 + ((m * p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))).val % p = r1.val % p := by
    have hd : p ∣ p ^ (n - 1) := dvd_pow_self p (by omega); rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hd, Nat.add_mod, Nat.mod_mod_of_dvd _ hd,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _), add_zero, Nat.mod_mod]
  rw [hiff, hiff, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod]

private lemma invSyrStep_unitFiberShift {p n a : ℕ} {c : ℤ} (hp : p.Prime) (hn : 3 ≤ n)
    [NeZero (p ^ (n - 1))] [NeZero (p ^ n)] (u : (ZMod (p ^ n))ˣ) (j : ZMod p) :
    invSyrStep p c n (unitFiberShift p n (by omega) hp u j) a =
      match invSyrStep p c n u a with
      | some r1 => some (r1 + ((((2 : ZMod p) ^ a * j).val * p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))))
      | none => none := by
  have hsh : ∀ r1 : ZMod (p ^ (n - 1)),
      (2 : ZMod (p ^ n)) ^ a * (unitFiberShift p n (by omega) hp u j : ZMod (p ^ n)) =
        (c : ZMod (p ^ n)) + (p : ZMod (p ^ n)) * ((r1 + ((((2 : ZMod p) ^ a * j).val * p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))).val : ZMod (p ^ n)) ↔
      (2 : ZMod (p ^ n)) ^ a * (u : ZMod (p ^ n)) = (c : ZMod (p ^ n)) + (p : ZMod (p ^ n)) * (r1.val : ZMod (p ^ n)) := fun r1 => by
    rw [show (r1 + ((((2 : ZMod p) ^ a * j).val * p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))).val =
      (r1.val + ((2 : ZMod p) ^ a * j).val * p ^ (n - 2)) % p ^ (n - 1) by rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod],
      p_mul_add_mod_cancel (by omega : 2 ≤ n), Nat.cast_add, mul_add, unitFiberShift_val, mul_add, invSyrStep_mul_shift_mod hp (by omega : 2 ≤ n) j]
    constructor <;> intro h <;> linear_combination h
  cases hs : invSyrStep p c n u a with
  | some r1 =>
    have ⟨hur1, heq1⟩ := (invSyrStep_eq_some_iff hp (by omega) _ r1).mp hs
    exact (invSyrStep_eq_some_iff hp (by omega) _ _).mpr ⟨(isUnit_add_p_mul_iff hp hn r1 _).mpr hur1, (hsh r1).mpr heq1⟩
  | none =>
    cases hs2 : invSyrStep p c n (unitFiberShift p n (by omega) hp u j) a with
    | none => rfl
    | some q =>
      exfalso; have ⟨huq, heqq⟩ := (invSyrStep_eq_some_iff hp (by omega) _ q).mp hs2
      let r1 : ZMod (p ^ (n - 1)) := q - ((((2 : ZMod p) ^ a * j).val * p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))
      have hq : r1 + ((((2 : ZMod p) ^ a * j).val * p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) = q := by dsimp [r1]; ring
      rw [← hq] at huq heqq; have := (invSyrStep_eq_some_iff hp (by omega) _ r1).mpr ⟨(isUnit_add_p_mul_iff hp hn r1 _).mp huq, (hsh r1).mp heqq⟩; rw [hs] at this; cases this

private lemma invSyrStepMod2Raw_unitFiberShift {p a : ℕ} {c : ℤ} (hp : p.Prime)
    [NeZero p] [NeZero (p ^ 2)] (u : (ZMod (p ^ 2))ˣ) (j : ZMod p) :
    invSyrStepMod2Raw p c (unitFiberShift p 2 (by decide) hp u j) a =
      match invSyrStepMod2Raw p c u a with | some u₀ => some (u₀ + (2 : ZMod p) ^ a * j) | none => none := by
  have hsh : ∀ u₀ : ZMod p,
      (2 : ZMod (p ^ 2)) ^ a * (unitFiberShift p 2 (by decide) hp u j : ZMod (p ^ 2)) =
        (c : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * ((u₀ + (2 : ZMod p) ^ a * j).val : ZMod (p ^ 2)) ↔
      (2 : ZMod (p ^ 2)) ^ a * (u : ZMod (p ^ 2)) = (c : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (u₀.val : ZMod (p ^ 2)) := fun u₀ => by
    have hsm := invSyrStep_mul_shift_mod (p := p) (n := 2) (a := a) hp (by decide) j; simp only [Nat.sub_self, pow_zero, mul_one] at hsm
    rw [ZMod.val_add, show (p : ZMod (p ^ 2)) * (((u₀.val + ((2 : ZMod p) ^ a * j).val) % p : ℕ) : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) * ((u₀.val + ((2 : ZMod p) ^ a * j).val : ℕ) : ZMod (p ^ 2)) by
        simpa using p_mul_add_mod_cancel (p := p) (n := 2) (by decide) u₀.val ((2 : ZMod p) ^ a * j).val,
      Nat.cast_add, mul_add, unitFiberShift_val, mul_add, hsm]
    constructor <;> intro h <;> linear_combination h
  cases hs : invSyrStepMod2Raw p c u a with
  | some u₀ => exact (invSyrStepMod2Raw_eq_some_iff hp _ _).mpr ((hsh u₀).mpr ((invSyrStepMod2Raw_eq_some_iff hp _ u₀).mp hs))
  | none =>
    cases hs2 : invSyrStepMod2Raw p c (unitFiberShift p 2 (by decide) hp u j) a with
    | none => rfl
    | some v =>
      exfalso; let u₀ : ZMod p := v - (2 : ZMod p) ^ a * j
      have heq := (invSyrStepMod2Raw_eq_some_iff hp _ v).mp hs2; rw [show v = u₀ + (2 : ZMod p) ^ a * j by dsimp [u₀]; ring] at heq
      have := (invSyrStepMod2Raw_eq_some_iff hp _ u₀).mpr ((hsh u₀).mp heq); rw [hs] at this; cases this

private lemma invSyrStep_two_eq_raw {p a : ℕ} {c : ℤ} [NeZero p] [NeZero (p ^ 2)] (r : ZMod (p ^ 2)) :
    invSyrStep p c 2 r a =
      match invSyrStepMod2Raw p c r a with
      | some u => if u ≠ 0 then some (ZMod.ringEquivCongr (pow_one p).symm u) else none | none => none := by
  unfold invSyrStep invSyrStepMod2Raw; set diff := ((2 : ZMod (p ^ 2)) ^ a * r - (c : ZMod (p ^ 2))).val
  by_cases hd : diff % p = 0
  · have hlt : diff / p < p := Nat.div_lt_of_lt_mul ((show p ^ 2 = p * p by ring) ▸ ZMod.val_lt ((2 : ZMod (p ^ 2)) ^ a * r - (c : ZMod (p ^ 2))))
    have hne : (diff / p) % p ≠ 0 ↔ ((diff / p : ℕ) : ZMod p) ≠ 0 := by
      rw [Nat.mod_eq_of_lt hlt]
      exact ⟨fun h hz => h (by have := congrArg ZMod.val hz; rwa [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at this),
        fun h hz => h (by rw [hz]; simp)⟩
    simp only [ite_eq_left hd, ite_eq_left (by decide : 2 ≤ 2)]
    by_cases hq : (diff / p) % p ≠ 0
    · rw [ite_eq_left hq, ite_eq_left (hne.mp hq)]; exact congrArg some (by simp)
    · rw [ite_eq_right hq, ite_eq_right (mt hne.mpr hq)]
  · simp only [ite_eq_right hd]

/-- **Exact 1-step signed discrepancy recurrence (`n ≥ 3`, all odd `p`, `p ∤ c`, `s ≥ n`).** -/
theorem shellDiscrepancy_step_one_exact {p n s : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hn : 3 ≤ n) (hs : n ≤ s)
    [NeZero (p ^ (n - 1))] [NeZero (p ^ n)] (u : (ZMod (p ^ n))ˣ) (j : ZMod p) :
    shellDiscrepancy p c hp n s (unitFiberShift p n (by omega) hp u j) =
      ∑ a ∈ admValuations p c n s u,
        match invSyrStep p c n u a with
        | some r1 => if hu1 : IsUnit r1 then shellDiscrepancy p c hp (n - 1) (s - a)
            (unitFiberShift p (n - 1) (by omega) hp hu1.unit ((2 : ZMod p) ^ a * j)) else 0
        | none => 0 := by
  have : NeZero p := ⟨hp.pos.ne'⟩; have hpow_bij : ∀ a : ℕ, Function.Bijective (fun j' : ZMod p => (2 : ZMod p) ^ a * j') := fun a => by
    let t : (ZMod p)ˣ := ((ZMod.isUnit_iff_coprime 2 p).mpr (coprime_two_odd_prime hp hp_odd)).pow a |>.unit
    exact ⟨fun x y h => by
        have h' : (t : ZMod p) * x = (t : ZMod p) * y := by simpa [t] using h
        have := congrArg (fun z => ((t⁻¹ : (ZMod p)ˣ) : ZMod p) * z) h'
        simpa [← mul_assoc, ← Units.val_mul] using this,
      fun y => ⟨((t⁻¹ : (ZMod p)ˣ) : ZMod p) * y, by
        show (2 : ZMod p) ^ a * (((t⁻¹ : (ZMod p)ˣ) : ZMod p) * y) = y
        rw [show (2 : ZMod p) ^ a = (t : ZMod p) by simp [t], ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩⟩
  have hsc : ∀ j' : ZMod p, shellCount p c hp n s (unitFiberShift p n (by omega) hp u j') =
      ∑ a ∈ admValuations p c n s u, match invSyrStep p c n u a with
        | some r1 => if hu1 : IsUnit r1 then shellCount p c hp (n - 1) (s - a)
            (unitFiberShift p (n - 1) (by omega) hp hu1.unit ((2 : ZMod p) ^ a * j')) else 0
        | none => 0 := fun j' => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [shellCount]; unfold admValuations; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_; rw [invSyrStep_unitFiberShift hp (by omega) u j']
    cases hst : invSyrStep p c (m + 3) u a with
    | none => simp
    | some r1 =>
      have hur1 := ((invSyrStep_eq_some_iff hp (by omega) _ r1).mp hst).1; simp only [Option.isSome_some, ↓reduceIte, dite_eq_left hur1]
      exact congrArg (shellCount p c hp (m + 2) (s - a))
        ((unitFiberShift_val p (m + 2) (by omega) hp hur1.unit ((2 : ZMod p) ^ a * j')).trans
          (unitFiberShift_val p (m + 3 - 1) (by omega) hp hur1.unit ((2 : ZMod p) ^ a * j')).symm)
  unfold shellDiscrepancy; rw [ite_eq_left (by omega : 2 ≤ n)]; dsimp only
  rw [unitFiberShift_cast p n (by omega) hp u j, ← unitFiberShift_image_eq_fiber (p := p) (k := n) (by omega) hp u,
    Finset.sum_image (fun _ _ _ _ h => unitFiberShift_injective (by omega) hp u h)]
  simp_rw [hsc]; rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases hst : invSyrStep p c n u a with
  | none => simp
  | some r1 =>
    have hur1 := ((invSyrStep_eq_some_iff hp (by omega) _ r1).mp hst).1; simp only [dite_eq_left hur1, ite_eq_left (by omega : 2 ≤ n - 1)]
    rw [unitFiberShift_cast p (n - 1) (by omega) hp hur1.unit ((2 : ZMod p) ^ a * j),
      ← unitFiberShift_image_eq_fiber (p := p) (k := n - 1) (by omega) hp hur1.unit,
      Finset.sum_image (fun _ _ _ _ h => unitFiberShift_injective (by omega) hp hur1.unit h)]
    congr 1; exact Equiv.sum_comp (Equiv.ofBijective _ (hpow_bij a))
      (fun j' => shellCount p c hp (n - 1) (s - a) (unitFiberShift p (n - 1) (by omega) hp hur1.unit j'))

/-! ## 3. Exact 2-Step Expansion (`n ≥ 4`), Shift Multiplicity, `T_2step`, and `syrWordNum` Bridge -/

/-- Exact 2-step shift multiplicity `M_2(r₀, a)[u]` on `(ZMod (p^(n-2)))ˣ` (`n ≥ 4`). -/
def shiftMultiplicityM2 (p : ℕ) (c : ℤ) (n : ℕ) [NeZero (p ^ (n - 1))] [NeZero (p ^ n)]
    (r₀ : (ZMod (p ^ n))ˣ) (a : ℕ) (u : (ZMod (p ^ (n - 2)))ˣ) : ℕ :=
  ((Finset.Icc 1 (a - 1)).filter (fun a₁ =>
    match invSyrStep p c n r₀ a₁ with
    | some r1 => invSyrStep p c (n - 1) r1 (a - a₁) = some (u : ZMod (p ^ (n - 2))) | none => false)).card

/-- Exact fixed-`(r₀, t, j)` two-step block on `U_{n-2}` (`n ≥ 4`). -/
def shellTwoStepBlock (p : ℕ) (c : ℤ) (hp : p.Prime) (n s t : ℕ)
    [NeZero p] [NeZero (p ^ (n - 2))] [NeZero (p ^ (n - 1))] [NeZero (p ^ n)]
    (r₀ : (ZMod (p ^ n))ˣ) (j : ZMod p) : ℤ :=
  if h : 4 ≤ n then
    ∑ u : (ZMod (p ^ (n - 2)))ˣ, (shiftMultiplicityM2 p c n r₀ (s - t) u : ℤ) *
      shellDiscrepancy p c hp (n - 2) t (unitFiberShift p (n - 2) (by omega) hp u ((2 : ZMod p) ^ (s - t) * j))
  else 0

/-- Exact `T_2step_same_t` norm bound on `U_n` (`n ≥ 4`). -/
def t2StepSameT (p : ℕ) (c : ℤ) (hp : p.Prime) (n s : ℕ)
    [NeZero p] [NeZero (p ^ (n - 2))] [NeZero (p ^ (n - 1))] [NeZero (p ^ n)] : ℕ :=
  Finset.univ.sup (fun r₀ : (ZMod (p ^ n))ˣ => ∑ t ∈ Finset.Icc (n - 2) (s - 2),
    Finset.univ.sup (fun j : ZMod p => (shellTwoStepBlock p c hp n s t r₀ j).natAbs))

/-- Exact `T_2step_tri` triangle bound on `U_n` (`n ≥ 4`). -/
def t2StepTri (p : ℕ) (c : ℤ) (hp : p.Prime) (n s : ℕ)
    [NeZero p] [NeZero (p ^ (n - 2))] [NeZero (p ^ (n - 1))] [NeZero (p ^ n)] : ℕ :=
  Finset.univ.sup (fun r₀ : (ZMod (p ^ n))ˣ => ∑ t ∈ Finset.Icc (n - 2) (s - 2),
    (∑ u : (ZMod (p ^ (n - 2)))ˣ, shiftMultiplicityM2 p c n r₀ (s - t) u) *
      Finset.univ.sup (fun v : (ZMod (p ^ (n - 2)))ˣ => (shellDiscrepancy p c hp (n - 2) t v).natAbs))

/-- **Exact 2-step algebraic bridge to `SB-730` `syrWordNum`:**
`2^{a₁+a₂} * r₀ ≡ c * syrWordNum p [a₂, a₁] + p^2 * u (mod p^n)`. -/
theorem two_step_word_bridge_syrWordNum {p n : ℕ} {c : ℤ} {a₁ a₂ : ℕ+}
    (hp : p.Prime) (hn : 4 ≤ n) [NeZero (p ^ (n - 2))] [NeZero (p ^ (n - 1))] [NeZero (p ^ n)]
    (r₀ : ZMod (p ^ n)) (r₁ : ZMod (p ^ (n - 1))) (u : ZMod (p ^ (n - 2)))
    (h1 : invSyrStep p c n r₀ a₁ = some r₁) (h2 : invSyrStep p c (n - 1) r₁ a₂ = some u) :
    (2 : ZMod (p ^ n)) ^ ((a₁ : ℕ) + (a₂ : ℕ)) * r₀ =
      (c : ZMod (p ^ n)) * (syrWordNum p [a₂, a₁] : ZMod (p ^ n)) + (p : ZMod (p ^ n)) ^ 2 * (u.val : ZMod (p ^ n)) := by
  have ⟨_, heq1⟩ := (invSyrStep_eq_some_iff hp (by omega) r₀ r₁).mp h1; have ⟨_, heq2⟩ := (invSyrStep_eq_some_iff hp (by omega) r₁ u).mp h2
  have hlift2 : (p : ZMod (p ^ n)) * ((2 : ZMod (p ^ n)) ^ (a₂ : ℕ) * (r₁.val : ZMod (p ^ n))) =
      (p : ZMod (p ^ n)) * ((c : ZMod (p ^ n)) + (p : ZMod (p ^ n)) * (u.val : ZMod (p ^ n))) := by
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (((2 ^ (a₂ : ℕ) : ℕ) : ℤ) * r₁.val - (c + (p : ℤ) * u.val)) (p ^ (n - 1))).mp
      (by rw [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
            Int.cast_natCast, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]; linear_combination heq2)
    have hsp : ((p ^ n : ℕ) : ℤ) = (p : ℤ) * ((p ^ (n - 1) : ℕ) : ℤ) := by rw [pow_split (by omega)]; push_cast; rfl
    have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ n)).mpr
      (⟨t, by rw [hsp]; linear_combination (p : ℤ) * ht⟩ : ((p ^ n : ℕ) : ℤ) ∣ (p : ℤ) * (((2 ^ (a₂ : ℕ) : ℕ) : ℤ) * r₁.val - (c + (p : ℤ) * u.val)))
    push_cast at hz'; linear_combination hz'
  rw [show syrWordNum p [a₂, a₁] = p + 2 ^ (a₂ : ℕ) by simp [syrWordNum], pow_add]
  calc (2 : ZMod (p ^ n)) ^ (a₁ : ℕ) * (2 : ZMod (p ^ n)) ^ (a₂ : ℕ) * r₀
      = (2 : ZMod (p ^ n)) ^ (a₂ : ℕ) * ((2 : ZMod (p ^ n)) ^ (a₁ : ℕ) * r₀) := by ring
    _ = (2 : ZMod (p ^ n)) ^ (a₂ : ℕ) * ((c : ZMod (p ^ n)) + (p : ZMod (p ^ n)) * (r₁.val : ZMod (p ^ n))) := by rw [heq1]
    _ = (c : ZMod (p ^ n)) * (2 : ZMod (p ^ n)) ^ (a₂ : ℕ) + (p : ZMod (p ^ n)) * ((2 : ZMod (p ^ n)) ^ (a₂ : ℕ) * (r₁.val : ZMod (p ^ n))) := by ring
    _ = (c : ZMod (p ^ n)) * (2 : ZMod (p ^ n)) ^ (a₂ : ℕ) + (p : ZMod (p ^ n)) * ((c : ZMod (p ^ n)) + (p : ZMod (p ^ n)) * (u.val : ZMod (p ^ n))) := by rw [hlift2]
    _ = _ := by push_cast; ring

private lemma sum_Icc_nested_eq_sum_fiber {s k : ℕ} (hk : 1 ≤ k) (F : ℕ × ℕ → ℤ) :
    ∑ a₁ ∈ Finset.Icc 1 (s - (k + 1)), ∑ a₂ ∈ Finset.Icc 1 (s - a₁ - k), F (a₁, a₂) =
      ∑ t ∈ Finset.Icc k (s - 2), ∑ a₁ ∈ Finset.Icc 1 (s - t - 1), F (a₁, s - t - a₁) := by
  have hsum_eq : ∑ a₁ ∈ Finset.Icc 1 (s - (k + 1)), ∑ a₂ ∈ Finset.Icc 1 (s - a₁ - k), F (a₁, a₂) =
      ∑ ab ∈ (Finset.Icc 1 (s - (k + 1)) ×ˢ Finset.Icc 1 (s - (k + 1))).filter (fun ab => k ≤ s - ab.1 - ab.2), F ab := by
    rw [Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun a₁ ha₁ => by
      rw [← Finset.sum_filter]; congr 1; ext a₂; simp only [Finset.mem_Icc, Finset.mem_filter]
      have := Finset.mem_Icc.mp ha₁; omega
  rw [hsum_eq, ← Finset.sum_fiberwise_of_maps_to (g := fun ab : ℕ × ℕ => s - ab.1 - ab.2) (t := Finset.Icc k (s - 2))
    (fun ab hab => by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab ⊢; omega)]
  refine Finset.sum_congr rfl fun t ht => (Finset.sum_nbij (fun a₁ => (a₁, s - t - a₁))
    (fun a₁ ha₁ => by have := Finset.mem_Icc.mp ht; have := Finset.mem_Icc.mp ha₁; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega)
    (fun _ _ _ _ h => (Prod.mk.inj h).1)
    (fun ⟨a₁, a₂⟩ hab => by
      have hab' := hab; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab'
      exact ⟨a₁, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Prod.ext rfl (by dsimp only; omega)⟩)
    (fun _ _ => rfl)).symm

/-- **Pure `U_{n-2}` 2-step signed shell expansion for all `n ≥ 4`, odd `p`, `p ∤ c`, `s ≥ n`.** -/
theorem shellDiscrepancy_two_step_exact {p n s : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hn : 4 ≤ n) (hs : n ≤ s)
    [NeZero p] [NeZero (p ^ (n - 2))] [NeZero (p ^ (n - 1))] [NeZero (p ^ n)]
    (r₀ : (ZMod (p ^ n))ˣ) (j : ZMod p) :
    shellDiscrepancy p c hp n s (unitFiberShift p n (by omega) hp r₀ j) =
      ∑ t ∈ Finset.Icc (n - 2) (s - 2), shellTwoStepBlock p c hp n s t r₀ j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  let F : ℕ × ℕ → ℤ := fun ab =>
    match invSyrStep p c (m + 4) r₀ ab.1 with
    | some r1 => match invSyrStep p c (m + 3) r1 ab.2 with
      | some u => if hu : IsUnit u then shellDiscrepancy p c hp (m + 2) (s - ab.1 - ab.2)
          (unitFiberShift p (m + 2) (by omega) hp hu.unit ((2 : ZMod p) ^ (ab.1 + ab.2) * j)) else 0
      | none => 0
    | none => 0
  rw [shellDiscrepancy_step_one_exact (c := c) hp hp_odd (by omega : 3 ≤ m + 4) hs r₀ j]; unfold admValuations; rw [Finset.sum_filter]
  refine (Finset.sum_congr rfl fun a₁ ha₁ => ?_).trans ((sum_Icc_nested_eq_sum_fiber (s := s) (k := m + 2) (by omega) F).trans ?_)
  · cases h1 : invSyrStep p c (m + 4) r₀ a₁ with
    | none => simp [F, h1]
    | some r1 =>
      have hur1 := ((invSyrStep_eq_some_iff hp (by omega) _ r1).mp h1).1; simp only [Option.isSome_some, ↓reduceIte, dite_eq_left hur1]
      have hst := shellDiscrepancy_step_one_exact (p := p) (n := m + 3) (s := s - a₁) (c := c) hp hp_odd (by omega)
        (by have := (Finset.mem_Icc.mp ha₁).2; omega) hur1.unit ((2 : ZMod p) ^ a₁ * j)
      change shellDiscrepancy p c hp (m + 3) (s - a₁) (unitFiberShift p (m + 3) (by omega) hp hur1.unit ((2 : ZMod p) ^ a₁ * j)) = _
      rw [hst]; unfold admValuations; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      dsimp only [F]; rw [h1, hur1.unit_spec, show (2 : ZMod p) ^ a₂ * ((2 : ZMod p) ^ a₁ * j) = (2 : ZMod p) ^ (a₁ + a₂) * j by rw [pow_add]; ring]
      cases h2 : invSyrStep p c (m + 3) r1 a₂ <;> simp [h2]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have htI := Finset.mem_Icc.mp ht; unfold shellTwoStepBlock; rw [dite_eq_left (by omega : 4 ≤ m + 4)]; let G : (ZMod (p ^ (m + 2)))ˣ → ℤ := fun u =>
      shellDiscrepancy p c hp (m + 2) t (unitFiberShift p (m + 2) (by omega) hp u ((2 : ZMod p) ^ (s - t) * j))
    have hpt : ∀ a₁ ∈ Finset.Icc 1 (s - t - 1), F (a₁, s - t - a₁) = ∑ u : (ZMod (p ^ (m + 2)))ˣ,
        if (match invSyrStep p c (m + 4) r₀ a₁ with
            | some r1 => invSyrStep p c (m + 3) r1 (s - t - a₁) = some (u : ZMod (p ^ (m + 2))) | none => false) then G u else 0 := fun a₁ ha₁ => by
      have ha1 := Finset.mem_Icc.mp ha₁; dsimp only [F, G]
      cases h1 : invSyrStep p c (m + 4) r₀ a₁ with
      | none => simp
      | some r1 => cases h2 : invSyrStep p c (m + 3) r1 (s - t - a₁) with
        | none => simp [h2]
        | some w =>
          have huw := ((invSyrStep_eq_some_iff hp (by omega) _ w).mp h2).1; simp only [h2, dite_eq_left huw]
          rw [show s - a₁ - (s - t - a₁) = t by omega, show a₁ + (s - t - a₁) = s - t by omega]
          let wu : (ZMod (p ^ (m + 2)))ˣ := huw.unit; have hwu : (wu : ZMod (p ^ (m + 2))) = w := huw.unit_spec
          change G wu = ∑ u : (ZMod (p ^ (m + 2)))ˣ, if some w = some (u : ZMod (p ^ (m + 2))) then G u else 0
          have hsum_wu : ∑ u : (ZMod (p ^ (m + 2)))ˣ, (if some w = some (u : ZMod (p ^ (m + 2))) then G u else 0) =
              if some w = some (wu : ZMod (p ^ (m + 2))) then G wu else 0 :=
            Fintype.sum_eq_single wu fun u hne => ite_eq_right fun heq => hne (Units.ext ((Option.some.inj heq).symm.trans hwu))
          rw [hsum_wu, ite_eq_left (congrArg some hwu.symm)]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact congrArg₂ (· * ·) (congrArg (Nat.cast (R := ℤ)) (by unfold shiftMultiplicityM2; congr 1; exact Finset.filter_congr fun a _ => by cases invSyrStep p c (m + 4) r₀ a <;> rfl)) rfl

/-- **Sharp `L^∞` triangle chain:** `‖Δ_{n, s}‖_∞ ≤ T_2step_same_t ≤ T_2step_tri` for all `n ≥ 4`. -/
theorem shellDiscrepancy_linf_le_t2StepSameT_le_t2StepTri {p n s : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hn : 4 ≤ n) (hs : n ≤ s)
    [NeZero p] [NeZero (p ^ (n - 2))] [NeZero (p ^ (n - 1))] [NeZero (p ^ n)] :
    Finset.univ.sup (fun r : (ZMod (p ^ n))ˣ => (shellDiscrepancy p c hp n s r).natAbs) ≤ t2StepSameT p c hp n s ∧
      t2StepSameT p c hp n s ≤ t2StepTri p c hp n s := by
  constructor
  · refine Finset.sup_le fun r _ => ?_
    have h := shellDiscrepancy_two_step_exact (c := c) hp hp_odd hn hs r 0; rw [show unitFiberShift p n (by omega) hp r 0 = r from
      Units.ext (by rw [unitFiberShift_val, ZMod.val_zero, zero_mul, Nat.cast_zero, add_zero])] at h; rw [h]
    exact ((Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
      Finset.le_sup (f := fun j' : ZMod p => (shellTwoStepBlock p c hp n s t r j').natAbs) (Finset.mem_univ 0))).trans
      (Finset.le_sup (f := fun r₀' : (ZMod (p ^ n))ˣ => ∑ t ∈ Finset.Icc (n - 2) (s - 2),
        Finset.univ.sup (fun j' : ZMod p => (shellTwoStepBlock p c hp n s t r₀' j').natAbs)) (Finset.mem_univ r))
  · refine Finset.sup_le fun r₀ _ => (Finset.sum_le_sum fun t _ => Finset.sup_le fun j _ => by
      unfold shellTwoStepBlock; rw [dite_eq_left hn]
      calc (∑ u : (ZMod (p ^ (n - 2)))ˣ, (shiftMultiplicityM2 p c n r₀ (s - t) u : ℤ) *
              shellDiscrepancy p c hp (n - 2) t (unitFiberShift p (n - 2) (by omega) hp u ((2 : ZMod p) ^ (s - t) * j))).natAbs
          ≤ ∑ u : (ZMod (p ^ (n - 2)))ˣ, shiftMultiplicityM2 p c n r₀ (s - t) u *
              (shellDiscrepancy p c hp (n - 2) t (unitFiberShift p (n - 2) (by omega) hp u ((2 : ZMod p) ^ (s - t) * j))).natAbs :=
            (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => by rw [Int.natAbs_mul, Int.natAbs_natCast])
        _ ≤ ∑ u : (ZMod (p ^ (n - 2)))ˣ, shiftMultiplicityM2 p c n r₀ (s - t) u *
              Finset.univ.sup (fun v : (ZMod (p ^ (n - 2)))ˣ => (shellDiscrepancy p c hp (n - 2) t v).natAbs) :=
            Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _
              (Finset.le_sup (f := fun v : (ZMod (p ^ (n - 2)))ˣ => (shellDiscrepancy p c hp (n - 2) t v).natAbs) (Finset.mem_univ _))
        _ = _ := by rw [← Finset.sum_mul]).trans
      (Finset.le_sup (f := fun r₀' : (ZMod (p ^ n))ˣ => ∑ t ∈ Finset.Icc (n - 2) (s - 2),
        (∑ u : (ZMod (p ^ (n - 2)))ˣ, shiftMultiplicityM2 p c n r₀' (s - t) u) *
          Finset.univ.sup (fun v : (ZMod (p ^ (n - 2)))ˣ => (shellDiscrepancy p c hp (n - 2) t v).natAbs)) (Finset.mem_univ r₀))

/-! ## 4. Separate Boundary-Extended `n = 3` Theorem over `ZMod p` -/

/-- **Boundary-extended 2-step identity at `n = 3`:** includes `u = 0 mod p` via `deltaTildeOne`. -/
theorem shellDiscrepancy_n3_boundary_exact {p s : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hs : 3 ≤ s)
    [NeZero p] [NeZero (p ^ 2)] [NeZero (p ^ 3)] (r₀ : (ZMod (p ^ 3))ˣ) (j : ZMod p) :
    shellDiscrepancy p c hp 3 s (unitFiberShift p 3 (by decide) hp r₀ j) =
      ∑ t ∈ Finset.Icc 1 (s - 2), ∑ a₁ ∈ Finset.Icc 1 (s - t - 1),
        match invSyrStep p c 3 r₀ a₁ with
        | some r1 => match invSyrStepMod2Raw p c r1 (s - t - a₁) with
          | some u₀ => deltaTildeOne p c t (u₀ + (2 : ZMod p) ^ (s - t) * j) | none => 0
        | none => 0 := by
  have hlevel2 : ∀ (t : ℕ) (_ : 2 ≤ t) (r1u : (ZMod (p ^ 2))ˣ) (j1 : ZMod p),
      shellDiscrepancy p c hp 2 t (unitFiberShift p 2 (by decide) hp r1u j1) =
        ∑ a₂ ∈ Finset.Icc 1 (t - 1), match invSyrStepMod2Raw p c r1u a₂ with
          | some u₀ => deltaTildeOne p c (t - a₂) (u₀ + (2 : ZMod p) ^ a₂ * j1) | none => 0 := fun t _ r1u j1 => by
    unfold shellDiscrepancy; rw [ite_eq_left (by decide : 2 ≤ 2)]; dsimp only
    rw [unitFiberShift_cast p 2 (by decide) hp r1u j1, ← unitFiberShift_image_eq_fiber (p := p) (k := 2) (by decide) hp r1u,
      Finset.sum_image (fun _ _ _ _ h => unitFiberShift_injective (by decide) hp r1u h)]
    have hsc2 : ∀ j' : ZMod p, shellCount p c hp 2 t (unitFiberShift p 2 (by decide) hp r1u j') =
        ∑ a₂ ∈ Finset.Icc 1 (t - 1), match invSyrStepMod2Raw p c r1u a₂ with
          | some u₀ => if u₀ + (2 : ZMod p) ^ a₂ * j' ≠ 0 ∧ (2 : ZMod p) ^ (t - a₂) * (u₀ + (2 : ZMod p) ^ a₂ * j') = (c : ZMod p) then 1 else 0
          | none => 0 := fun j' => by
      change ∑ a₂ ∈ Finset.Icc 1 (t - 1), _ = _; refine Finset.sum_congr rfl fun a₂ ha₂ => ?_
      have hts : 1 ≤ t - a₂ := by have := (Finset.mem_Icc.mp ha₂).2; omega
      rw [invSyrStep_two_eq_raw, invSyrStepMod2Raw_unitFiberShift hp r1u j']
      cases invSyrStepMod2Raw p c r1u a₂ with
      | none => rfl
      | some u₀ =>
        dsimp only; by_cases hne : u₀ + (2 : ZMod p) ^ a₂ * j' ≠ 0
        · rw [ite_eq_left hne]; dsimp only; let φ : ZMod p ≃+* ZMod (p ^ 1) := ZMod.ringEquivCongr (pow_one p).symm
          have hcast : (2 : ZMod (p ^ 1)) ^ (t - a₂) * φ (u₀ + (2 : ZMod p) ^ a₂ * j') = (c : ZMod (p ^ 1)) ↔
              (2 : ZMod p) ^ (t - a₂) * (u₀ + (2 : ZMod p) ^ a₂ * j') = (c : ZMod p) :=
            ⟨fun h => φ.injective (by simpa [map_mul, map_pow, map_ofNat, map_intCast] using h),
             fun h => by simpa [map_mul, map_pow, map_ofNat, map_intCast] using congrArg φ h⟩
          simp only [shellCount, hts, true_and]
          exact if_congr ⟨fun h => ⟨hne, hcast.mp (by simpa [map_add, map_mul, map_pow] using h)⟩,
            fun h => by simpa [map_add, map_mul, map_pow] using hcast.mpr h.2⟩ rfl rfl
        · rw [ite_eq_right hne]; simp [hne]
    simp_rw [hsc2]; rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    cases invSyrStepMod2Raw p c r1u a₂ with
    | none => simp
    | some u₀ =>
      dsimp only; unfold deltaTildeOne; have h2u : IsUnit ((2 : ZMod p) ^ a₂) := ((ZMod.isUnit_iff_coprime 2 p).mpr (coprime_two_odd_prime hp hp_odd)).pow a₂
      have h2tu : IsUnit ((2 : ZMod p) ^ (t - a₂)) := ((ZMod.isUnit_iff_coprime 2 p).mpr (coprime_two_odd_prime hp hp_odd)).pow (t - a₂)
      have hbij : Function.Bijective (fun j' : ZMod p => u₀ + (2 : ZMod p) ^ a₂ * j') :=
        ⟨fun x y h => by
            have h1 : (h2u.unit : ZMod p) * x = (h2u.unit : ZMod p) * y := by rw [h2u.unit_spec]; exact add_left_cancel h
            have h2 := congrArg (fun z => ((h2u.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * z) h1
            rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, one_mul] at h2; exact h2,
         fun y => ⟨((h2u.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * (y - u₀), by
            calc u₀ + (2 : ZMod p) ^ a₂ * (((h2u.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * (y - u₀))
                = u₀ + ((h2u.unit : ZMod p) * ((h2u.unit⁻¹ : (ZMod p)ˣ) : ZMod p)) * (y - u₀) := by rw [h2u.unit_spec]; ring
              _ = y := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, add_sub_cancel]⟩⟩
      let uStar : ZMod p := ((h2tu.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * (c : ZMod p)
      have hcu : (c : ZMod p) ≠ 0 := fun h0 => hc (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
      have huStar_eq : (2 : ZMod p) ^ (t - a₂) * uStar = (c : ZMod p) := by
        calc (2 : ZMod p) ^ (t - a₂) * (((h2tu.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * (c : ZMod p))
            = ((h2tu.unit : ZMod p) * ((h2tu.unit⁻¹ : (ZMod p)ˣ) : ZMod p)) * (c : ZMod p) := by rw [h2tu.unit_spec]; ring
          _ = (c : ZMod p) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      have huStar_ne : uStar ≠ 0 := fun h0 => hcu (by rw [← huStar_eq, h0, mul_zero])
      congr 1
      calc ∑ x : ZMod p, (if u₀ + (2 : ZMod p) ^ a₂ * x ≠ 0 ∧ (2 : ZMod p) ^ (t - a₂) * (u₀ + (2 : ZMod p) ^ a₂ * x) = (c : ZMod p) then (1 : ℤ) else 0)
          = ∑ u : ZMod p, (if u ≠ 0 ∧ (2 : ZMod p) ^ (t - a₂) * u = (c : ZMod p) then (1 : ℤ) else 0) :=
            Fintype.sum_equiv (Equiv.ofBijective _ hbij) _ _ (fun _ => rfl)
        _ = 1 := by
            rw [Finset.sum_eq_single uStar (fun u _ hne => ite_eq_right fun ⟨_, heq⟩ => hne (h2tu.mul_left_cancel (heq.trans huStar_eq.symm)))
              (fun h => absurd (Finset.mem_univ uStar) h)]
            simp [huStar_ne, huStar_eq]
  let F : ℕ × ℕ → ℤ := fun ab =>
    match invSyrStep p c 3 r₀ ab.1 with
    | some r1 => match invSyrStepMod2Raw p c r1 ab.2 with
      | some u₀ => deltaTildeOne p c (s - ab.1 - ab.2) (u₀ + (2 : ZMod p) ^ (ab.1 + ab.2) * j) | none => 0
    | none => 0
  rw [shellDiscrepancy_step_one_exact (c := c) hp hp_odd (by decide : 3 ≤ 3) hs r₀ j]; unfold admValuations; rw [Finset.sum_filter]
  refine (Finset.sum_congr rfl fun a₁ ha₁ => ?_).trans ((sum_Icc_nested_eq_sum_fiber (s := s) (k := 1) le_rfl F).trans ?_)
  · cases h1 : invSyrStep p c 3 r₀ a₁ with
    | none => simp [F, h1]
    | some r1 =>
      have hur1 := ((invSyrStep_eq_some_iff hp (by decide) _ r1).mp h1).1; simp only [Option.isSome_some, ↓reduceIte, dite_eq_left hur1]
      rw [hlevel2 (s - a₁) (by have := (Finset.mem_Icc.mp ha₁).2; omega) hur1.unit ((2 : ZMod p) ^ a₁ * j)]
      exact Finset.sum_congr rfl fun a₂ _ => by
        dsimp only [F]; rw [h1, show (hur1.unit : ZMod (p ^ 2)) = r1 from hur1.unit_spec,
          show (2 : ZMod p) ^ a₂ * ((2 : ZMod p) ^ a₁ * j) = (2 : ZMod p) ^ (a₁ + a₂) * j by rw [pow_add]; ring]
  · refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun a₁ ha₁ => ?_
    have := Finset.mem_Icc.mp ht; have := Finset.mem_Icc.mp ha₁; dsimp only [F]; rw [show s - a₁ - (s - t - a₁) = t by omega, show a₁ + (s - t - a₁) = s - t by omega]

/-! ## 5. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness at `p = 3, c = -1, n = 4, s = 4` (Wave 66 oracle: `linf = 2`). -/
example :
    let hp : Nat.Prime 3 := by decide
    shellCount 3 (-1) hp 4 4 (1 : ZMod (3 ^ 4)) = 1 ∧
      inVM 3 4 (fun r => (shellDiscrepancy 3 (-1) hp 4 4 r : ℂ)) := by
  intro hp; refine ⟨?_, shellDiscrepancy_mem_inVM hp (by decide)⟩; simp only [shellCount, Finset.Icc_self, Finset.sum_singleton, invSyrStep]; decide

/-- Non-vacuity witness at `p = 5, c = 2, n = 4, s = 5` (Wave 66 oracle). -/
example :
    let hp : Nat.Prime 5 := by decide
    inVM 5 4 (fun r => (shellDiscrepancy 5 2 hp 4 5 r : ℂ)) ∧
      syrWordNum 5 [⟨2, by decide⟩, ⟨1, by decide⟩] = 9 := by
  intro hp; exact ⟨shellDiscrepancy_mem_inVM hp (by decide), by decide⟩

/-- Non-vacuity witness at `p = 3, c = 1, n = 3, s = 4` (`n = 3` boundary-extended model). -/
example :
    let hp : Nat.Prime 3 := by decide
    inVM 3 3 (fun r => (shellDiscrepancy 3 1 hp 3 4 r : ℂ)) ∧
      deltaTildeOne 3 1 1 2 = 2 ∧ deltaTildeOne 3 1 1 0 = -1 := by
  intro hp; refine ⟨shellDiscrepancy_mem_inVM hp (by decide), ?_, by unfold deltaTildeOne; simp⟩; unfold deltaTildeOne; simp [show (2 : ZMod 3) ≠ 0 by decide]; decide

end

end CollatzAnalytic.SignedFixedTotalShellBase

/- APAF Bioinformatics | SignedFixedTotalShellBase.lean | Approved | 2026-12-29 -/
