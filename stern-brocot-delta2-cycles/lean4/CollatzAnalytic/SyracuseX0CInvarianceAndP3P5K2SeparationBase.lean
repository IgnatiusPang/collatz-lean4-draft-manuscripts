import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Syracuse `x_0 = 0` `c`-Invariance and `p = 3` vs `p = 5` (`k = 2`) Prime Separation
Lightweight finite-ring module for milestone `SB-738` (zero `MeasureTheory`, zero `Padic`,
zero legacy hub imports, zero `native_decide`, zero `maxHeartbeats` overrides):
1. Exact `x_0 = 0` unit-scaling `c`-invariance (`syrWordRemX0_zero_eq_c_mul`, `oWindowX0_zero_c_invariant`).
2. Certified `x_0 = 1` positivity witnesses at `p = 3, c ∈ {-1, 1}`: `+15/128`, `+1953/16384`, `+2061/16384`.
3. Exact mod-`M_1` folded `k = 2, d = 1` prime separation (`DE-0641`): `-34280/203889` (`p = 3`, mod-`18`) vs
   `7450671364286837230852381839200 / 141784184334327002098603260114783 > 0` (`p = 5`, mod-`100`),
   plus exact truncated `s_hi = 14` numerator `+14342480 / 4^14 = 896405 / 16777216 > 0`.
-/
namespace CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase
open scoped BigOperators

/-! ## Section 1: Syracuse Word Evaluation and `x_0 = 0` `c`-Invariance -/

/-- Syracuse remainder evolution along a step-length word `w` in `ZMod m`. -/
def syrWordRemX0 (p m : ℕ) (c x0 : ZMod m) : List ℕ → ZMod m
  | [] => x0 | a :: rest => syrWordRemX0 p m c (((p : ZMod m) * x0 + c) * ((2 : ZMod m)⁻¹) ^ a) rest

/-- All positive integer words of length `b` and sum `s`. -/
def posWordsLenSum : ℕ → ℕ → Finset (List ℕ)
  | 0, 0 => {[]} | 0, _ + 1 => ∅ | _ + 1, 0 => ∅
  | b + 1, s + 1 => (Finset.Icc 1 (s + 1)).biUnion fun a => (posWordsLenSum b (s + 1 - a)).image (a :: ·)

/-- Positive integer words of length `b` whose total sum lies in `win`. -/
def syrWords (b : ℕ) (win : Finset ℕ) : Finset (List ℕ) := win.biUnion (posWordsLenSum b)

/-- Geometric step-sum weight `(1 - q)^b * q^(s - b)` (equals `2^(-s)` at `q = 1/2`, `b ≤ s`). -/
def wordWt (q : ℚ) (b s : ℕ) : ℚ := (1 - q) ^ b * q ^ (s - b)

/-- Word-level window objective `O_W(x_0; c, b, d; p, q)` with exact diagonal subtraction. -/
def oWindowX0 (p : ℕ) (q : ℚ) (c x0 : ℤ) (b d : ℕ) (win : Finset ℕ) : ℚ :=
  let m := p ^ (b + d); let mb := p ^ b; let W := syrWords b win
  let cf := ∑ x ∈ Finset.range m, (∑ w ∈ W with syrWordRemX0 p m (c : ZMod m) (x0 : ZMod m) w = (x : ZMod m), wordWt q b w.sum) ^ 2
  let cs := ∑ y ∈ Finset.range mb, (∑ w ∈ W with syrWordRemX0 p mb (c : ZMod mb) (x0 : ZMod mb) w = (y : ZMod mb), wordWt q b w.sum) ^ 2
  ((p - 1 : ℚ) / p) * ((m : ℚ) * cf - (mb : ℚ) * cs - ((m : ℚ) - (mb : ℚ)) * ∑ w ∈ W, (wordWt q b w.sum) ^ 2)
private lemma unit_mul_eq_iff {m : ℕ} (u : (ZMod m)ˣ) (x y : ZMod m) :
    (u : ZMod m) * x = y ↔ x = ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * y :=
  ⟨fun h => by rw [← h, ← mul_assoc]; simp, fun h => by rw [h, ← mul_assoc]; simp⟩
private lemma inv2_mul_two {M : ℕ} [NeZero M] (hodd : Nat.Coprime 2 M) : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := by
  rcases (ZMod.isUnit_iff_coprime 2 M).2 hodd with ⟨u, hu⟩
  have h1 : (2 : ZMod M) = (u : ZMod M) := hu.symm
  rw [h1, ZMod.inv_coe_unit u, Units.mul_inv]
private lemma inv2_eq_nat (M invN : ℕ) [NeZero M] (hodd : Nat.Coprime 2 M) (h : (2 * invN) % M = 1 % M) :
    (invN : ZMod M) = (2 : ZMod M)⁻¹ := by
  have h1 : (2 : ZMod M) * (invN : ZMod M) = 1 := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff (2 * invN) 1 M).2 h
  calc (invN : ZMod M) = (2 : ZMod M)⁻¹ * ((2 : ZMod M) * (invN : ZMod M)) := by rw [← mul_assoc, mul_comm (2 : ZMod M)⁻¹, inv2_mul_two hodd, one_mul]
    _ = (2 : ZMod M)⁻¹ := by rw [h1, mul_one]
private lemma sum_ite_zmod_val (M : ℕ) [NeZero M] (a : ZMod M) (c : ℚ) :
    (∑ w ∈ Finset.range M, if a = (w : ZMod M) then c else 0) = c := by
  have hs : (∑ w ∈ Finset.range M, if a = (w : ZMod M) then c else 0) = ∑ w ∈ Finset.range M, if w = a.val then c else 0 :=
    Finset.sum_congr rfl fun w hw => if_congr ⟨fun h => by rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hw)],
      fun h => by rw [h, ZMod.natCast_zmod_val]⟩ rfl rfl
  rw [hs, Finset.sum_ite_eq']; simp only [Finset.mem_range.2 (ZMod.val_lt a), ↓reduceIte]
private lemma sum_sq_of_inj {α : Type*} [DecidableEq α] (s : Finset α) (P : α → Prop) [DecidablePred P] (f : α → ℚ)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, P a → P b → a = b) :
    (∑ a ∈ s, if P a then f a else 0) ^ 2 = ∑ a ∈ s, if P a then (f a) ^ 2 else 0 := by
  by_cases hex : ∃ a0 ∈ s, P a0
  · rcases hex with ⟨a0, ha0, hP0⟩
    have hu : ∀ a ∈ s, P a ↔ a = a0 := fun a ha => ⟨fun h => hinj a ha a0 ha0 h hP0, fun h => h ▸ hP0⟩
    have h1 : (∑ a ∈ s, if P a then f a else 0) = f a0 := by rw [Finset.sum_congr rfl fun a ha => if_congr (hu a ha) rfl rfl, Finset.sum_ite_eq']; simp only [ha0, ↓reduceIte]
    have h2 : (∑ a ∈ s, if P a then (f a) ^ 2 else 0) = (f a0) ^ 2 := by rw [Finset.sum_congr rfl fun a ha => if_congr (hu a ha) rfl rfl, Finset.sum_ite_eq']; simp only [ha0, ↓reduceIte]
    rw [h1, h2]
  · push Not at hex
    rw [Finset.sum_eq_zero fun a ha => by simp only [hex a ha, ↓reduceIte], Finset.sum_eq_zero fun a ha => by simp only [hex a ha, ↓reduceIte], zero_pow (by decide)]
private lemma sum_range_zmod_unit_mul (M : ℕ) [NeZero M] (u : (ZMod M)ˣ) (f : ZMod M → ℚ) :
    (∑ v ∈ Finset.range M, f (v : ZMod M)) = ∑ w ∈ Finset.range M, f ((u : ZMod M) * (w : ZMod M)) :=
  Finset.sum_bij (fun v _ => (((u⁻¹ : (ZMod M)ˣ) : ZMod M) * (v : ZMod M)).val) (fun _ _ => Finset.mem_range.2 (ZMod.val_lt _))
    (fun a ha b hb he => by
      have h1 := congrArg ((u : ZMod M) * ·) (ZMod.val_injective M he); simp only [← mul_assoc, Units.mul_inv, one_mul] at h1
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 ha), Nat.mod_eq_of_lt (Finset.mem_range.1 hb)] using congrArg ZMod.val h1)
    (fun w hw => ⟨((u : ZMod M) * (w : ZMod M)).val, Finset.mem_range.2 (ZMod.val_lt _), by
      rw [ZMod.natCast_zmod_val, ← mul_assoc, Units.inv_mul, one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hw)]⟩)
    (fun _ _ => by rw [ZMod.natCast_zmod_val, ← mul_assoc, Units.mul_inv, one_mul])

/-- Scaling both `c` and `x_0` by `u` scales `syrWordRemX0` by `u`. -/
theorem syrWordRemX0_mul_eq (p m : ℕ) (u c x0 : ZMod m) (w : List ℕ) :
    syrWordRemX0 p m (u * c) (u * x0) w = u * syrWordRemX0 p m c x0 w := by
  induction w generalizing x0 with
  | nil => rfl
  | cons a rest ih => simp only [syrWordRemX0]; rw [show ((p : ZMod m) * (u * x0) + u * c) * ((2 : ZMod m)⁻¹) ^ a = u * (((p : ZMod m) * x0 + c) * ((2 : ZMod m)⁻¹) ^ a) by ring, ih]

/-- At `x_0 = 0`, the Syracuse remainder is homogeneous of degree `1` in `c`. -/
theorem syrWordRemX0_zero_eq_c_mul (p m : ℕ) (c : ZMod m) (w : List ℕ) :
    syrWordRemX0 p m c 0 w = c * syrWordRemX0 p m 1 0 w := by simpa using syrWordRemX0_mul_eq p m c 1 0 w
private lemma collision_zero_c_inv (p m : ℕ) [NeZero m] (W : Finset (List ℕ)) (wt : List ℕ → ℚ) (c : ZMod m) (hc : IsUnit c) :
    (∑ x ∈ Finset.range m, (∑ w ∈ W with syrWordRemX0 p m c 0 w = (x : ZMod m), wt w) ^ 2) =
    (∑ x ∈ Finset.range m, (∑ w ∈ W with syrWordRemX0 p m 1 0 w = (x : ZMod m), wt w) ^ 2) := by
  rcases hc with ⟨u, rfl⟩; rw [sum_range_zmod_unit_mul m u (fun z => (∑ w ∈ W with syrWordRemX0 p m (u : ZMod m) 0 w = z, wt w) ^ 2)]
  refine Finset.sum_congr rfl fun x _ => congrArg (· ^ 2) (by
    rw [show (W.filter fun w => syrWordRemX0 p m (u : ZMod m) 0 w = (u : ZMod m) * (x : ZMod m)) =
      (W.filter fun w => syrWordRemX0 p m 1 0 w = (x : ZMod m)) by
      ext w; simp only [Finset.mem_filter, and_congr_right_iff]; intro _; rw [syrWordRemX0_zero_eq_c_mul, unit_mul_eq_iff, ← mul_assoc, Units.inv_mul, one_mul]])

/-- Exact `x_0 = 0` `c`-invariance of `oWindowX0` for all primes `p`, coprime `c`, `b, d ≥ 1`, `q : ℚ`. -/
theorem oWindowX0_zero_c_invariant (p : ℕ) (hp : Nat.Prime p) (q : ℚ) (c : ℤ)
    (hc : Nat.Coprime c.natAbs p) (b d : ℕ) (_hb : 1 ≤ b) (_hd : 1 ≤ d) (win : Finset ℕ) :
    oWindowX0 p q c 0 b d win = oWindowX0 p q 1 0 b d win := by
  have : NeZero (p ^ (b + d)) := ⟨pow_ne_zero _ hp.ne_zero⟩; have : NeZero (p ^ b) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hu : ∀ n, IsUnit (c : ZMod (p ^ n)) := fun n => by
    have h1 := (ZMod.isUnit_iff_coprime c.natAbs (p ^ n)).2 (hc.pow_right n)
    rcases Int.natAbs_eq c with he | he
    · rw [show (c : ZMod (p ^ n)) = (c.natAbs : ZMod (p ^ n)) by conv_lhs => rw [he]; exact Int.cast_natCast c.natAbs]; exact h1
    · rw [show (c : ZMod (p ^ n)) = -(c.natAbs : ZMod (p ^ n)) by conv_lhs => rw [he]; rw [Int.cast_neg, Int.cast_natCast]]; exact h1.neg
  unfold oWindowX0; simp only [Int.cast_zero, Int.cast_one]
  rw [collision_zero_c_inv p (p ^ (b + d)) _ _ _ (hu (b + d)), collision_zero_c_inv p (p ^ b) _ _ _ (hu b)]

/-! ## Section 2: `Nat`-Bucket Accumulator and Exact `x_0 = 1` Positivity Witnesses -/

/-- Accumulated weight at key `k` inside an association list. -/
def bucketVal (k : ℕ) : List (ℕ × ℕ) → ℕ | [] => 0 | (k', v') :: r => (if k = k' then v' else 0) + bucketVal k r

/-- Insert-add `(k, v)` into an association list with distinct keys. -/
def addBucket (k v : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(k, v)] | (k', v') :: r => if k = k' then (k', v' + v) :: r else (k', v') :: addBucket k v r

/-- Compress an association list by summing weights sharing the same key. -/
def bucketSum : List (ℕ × ℕ) → List (ℕ × ℕ) | [] => [] | (k, v) :: r => addBucket k v (bucketSum r)
private lemma bv_add (k k0 v0 : ℕ) (xs : List (ℕ × ℕ)) :
    bucketVal k (addBucket k0 v0 xs) = (if k = k0 then v0 else 0) + bucketVal k xs := by
  induction xs with
  | nil => simp [addBucket, bucketVal]
  | cons kv r ih =>
    by_cases h : k0 = kv.1
    · by_cases hk : k = kv.1 <;> (simp only [addBucket, h, ↓reduceIte, bucketVal, hk]; omega)
    · simp only [addBucket, h, ↓reduceIte, bucketVal, ih]; ring
private lemma bv_sum (k : ℕ) (xs : List (ℕ × ℕ)) : bucketVal k (bucketSum xs) = bucketVal k xs := by
  induction xs with
  | nil => rfl | cons kv r ih => simp [bucketSum, bv_add, bucketVal, ih]
private lemma add_keys (k0 v0 : ℕ) (xs : List (ℕ × ℕ)) {k : ℕ} (hk : k ∈ (addBucket k0 v0 xs).map Prod.fst) :
    k = k0 ∨ k ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simpa [addBucket] using hk
  | cons kv r ih =>
    by_cases h : k0 = kv.1
    · simp only [addBucket, h, ↓reduceIte, List.map_cons, List.mem_cons] at hk ⊢; exact Or.inr hk
    · simp only [addBucket, h, ↓reduceIte, List.map_cons, List.mem_cons] at hk ⊢
      exact hk.elim (fun he => Or.inr (Or.inl he)) (fun hr => (ih hr).elim Or.inl (fun h2 => Or.inr (Or.inr h2)))
private lemma bs_nodup (xs : List (ℕ × ℕ)) : ((bucketSum xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [bucketSum]
  | cons kv r ih =>
    dsimp only [bucketSum]; generalize bucketSum r = ys at ih ⊢
    induction ys with
    | nil => simp [addBucket]
    | cons ab tl ihtl =>
      simp only [List.map_cons, List.nodup_cons] at ih
      by_cases h : kv.1 = ab.1
      · simp [addBucket, h, ih.1, ih.2]
      · simp only [addBucket, h, ↓reduceIte, List.map_cons, List.nodup_cons]
        exact ⟨fun hm => (add_keys kv.1 kv.2 tl hm).elim (fun he => h he.symm) ih.1, ihtl ih.2⟩
private lemma bv_zero (k : ℕ) (xs : List (ℕ × ℕ)) (h : k ∉ xs.map Prod.fst) : bucketVal k xs = 0 := by
  induction xs with
  | nil => rfl | cons kv r ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp [bucketVal, h.1, ih h.2]
private lemma sum_sq_bv_eq (m : ℕ) (xs : List (ℕ × ℕ)) (hk : ∀ kv ∈ xs, kv.1 < m) :
    (∑ k ∈ Finset.range m, (bucketVal k xs) ^ 2) = ((bucketSum xs).map (fun kv => kv.2 ^ 2)).sum := by
  have hm : ∀ (ys : List (ℕ × ℕ)), (∀ kv ∈ ys, kv.1 < m) → ∀ k ∈ (bucketSum ys).map Prod.fst, k < m := by
    intro ys hys; induction ys with
    | nil => simp [bucketSum]
    | cons kv r ih => exact fun k hk' => (add_keys kv.1 kv.2 (bucketSum r) hk').elim (fun he => he ▸ hys kv (List.mem_cons_self ..)) (ih (fun a ha => hys a (List.mem_cons_of_mem _ ha)) k)
  have haux : ∀ (ys : List (ℕ × ℕ)), (ys.map Prod.fst).Nodup → (∑ k ∈ (ys.map Prod.fst).toFinset, (bucketVal k ys) ^ 2) = (ys.map (fun kv => kv.2 ^ 2)).sum := by
    intro ys hy; induction ys with
    | nil => simp
    | cons kv r ih =>
      simp only [List.map_cons, List.nodup_cons] at hy
      have hnot : kv.1 ∉ (r.map Prod.fst).toFinset := fun h => hy.1 (List.mem_toFinset.1 h)
      simp only [List.map_cons, List.toFinset_cons]; rw [Finset.sum_insert hnot]
      have htail : ∀ k ∈ (r.map Prod.fst).toFinset, bucketVal k (kv :: r) ^ 2 = bucketVal k r ^ 2 := fun k hk => by
        have hne : k ≠ kv.1 := fun h => hnot (h ▸ hk); simp [bucketVal, hne]
      rw [show bucketVal kv.1 (kv :: r) = kv.2 by simp [bucketVal, bv_zero kv.1 r hy.1], Finset.sum_congr rfl htail, ih hy.2]; simp
  rw [Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) (bv_sum k xs).symm,
      ← Finset.sum_subset (fun k h => Finset.mem_range.2 (hm xs hk k (List.mem_toFinset.1 h)))
        (fun k _ h => by rw [bv_zero k _ (fun hh => h (List.mem_toFinset.2 hh))]; norm_num)]
  exact haux _ (bs_nodup xs)

/-- Fast `Nat` Syracuse remainder evolution modulo `m`. -/
def syrWordRemNat (p m inv2 c x0 : ℕ) : List ℕ → ℕ
  | [] => x0 % m | a :: rest => syrWordRemNat p m inv2 c (((p * x0 + c) * inv2 ^ a) % m) rest
private lemma syrWordRemX0_val_eq (p m inv2 : ℕ) [NeZero m] (hi : (inv2 : ZMod m) = (2 : ZMod m)⁻¹)
    (c : ℤ) (cN : ℕ) (hc : (cN : ZMod m) = (c : ZMod m)) (x0 : ZMod m) (x0N : ℕ) (hx : (x0N : ZMod m) = x0) (w : List ℕ) :
    (syrWordRemX0 p m (c : ZMod m) x0 w).val = syrWordRemNat p m inv2 cN x0N w := by
  induction w generalizing x0 x0N with
  | nil => simp [syrWordRemX0, syrWordRemNat, ← hx, ZMod.val_natCast]
  | cons a rest ih => simp only [syrWordRemX0, syrWordRemNat]; exact ih _ _ (by rw [ZMod.natCast_mod]; push_cast; rw [hi, hc, hx])
private lemma sum_nodup_toFinset_sq (sHi : ℕ) (ys : List (List ℕ)) (hy : ys.Nodup) :
    (∑ w ∈ ys.toFinset, ((2 ^ (sHi - w.sum) : ℕ) : ℚ) ^ 2) = (((ys.map fun w => (2 ^ (sHi - w.sum)) ^ 2).sum : ℕ) : ℚ) := by
  induction ys with
  | nil => simp
  | cons a r ih => simp only [List.nodup_cons] at hy; rw [List.toFinset_cons, Finset.sum_insert (fun hm => hy.1 (List.mem_toFinset.1 hm)), ih hy.2]; simp [pow_two]
private lemma word_scale_oWindow_half_b2 (p : ℕ) (hp : Nat.Prime p) (c x0 : ℤ) (d sHi : ℕ)
    (win : Finset ℕ) (l : List (List ℕ)) (hnd : l.Nodup) (hl : l.toFinset = syrWords 2 win)
    (hsum : ∀ w ∈ l, 2 ≤ w.sum ∧ w.sum ≤ sHi) (invF invS cF cS xF xS cfN csN diagN : ℕ)
    (hiF : (invF : ZMod (p ^ (2 + d))) = (2 : ZMod (p ^ (2 + d)))⁻¹) (hiS : (invS : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2))⁻¹)
    (hcF : (cF : ZMod (p ^ (2 + d))) = (c : ZMod (p ^ (2 + d)))) (hcS : (cS : ZMod (p ^ 2)) = (c : ZMod (p ^ 2)))
    (hxF : (xF : ZMod (p ^ (2 + d))) = (x0 : ZMod (p ^ (2 + d)))) (hxS : (xS : ZMod (p ^ 2)) = (x0 : ZMod (p ^ 2)))
    (hcf : ((bucketSum (l.map fun w => (syrWordRemNat p (p ^ (2 + d)) invF cF xF w, 2 ^ (sHi - w.sum)))).map (fun kv => kv.2 ^ 2)).sum = cfN)
    (hcs : ((bucketSum (l.map fun w => (syrWordRemNat p (p ^ 2) invS cS xS w, 2 ^ (sHi - w.sum)))).map (fun kv => kv.2 ^ 2)).sum = csN)
    (hdiag : (l.map fun w => (2 ^ (sHi - w.sum)) ^ 2).sum = diagN) :
    oWindowX0 p (1 / 2) c x0 2 d win = ((p - 1 : ℚ) / p) * (((p ^ (2 + d) : ℕ) : ℚ) * cfN -
      ((p ^ 2 : ℕ) : ℚ) * csN - (((p ^ (2 + d) : ℕ) : ℚ) - ((p ^ 2 : ℕ) : ℚ)) * diagN) / ((2 : ℚ) ^ (2 * sHi)) := by
  have : NeZero (p ^ (2 + d)) := ⟨pow_ne_zero _ hp.ne_zero⟩; have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hwt : ∀ w ∈ l, wordWt (1 / 2) 2 w.sum = ((2 ^ (sHi - w.sum) : ℕ) : ℚ) / ((2 : ℚ) ^ sHi) := fun w hw => by
    rcases hsum w hw with ⟨h2, hhi⟩; unfold wordWt; rw [show (1 - (1 / 2 : ℚ)) = (1 / 2 : ℚ) by norm_num, one_div, inv_pow, inv_pow]; push_cast
    have h1 : (2 : ℚ) ^ w.sum * (2 : ℚ) ^ (sHi - w.sum) = (2 : ℚ) ^ sHi := by rw [← pow_add, Nat.add_sub_of_le hhi]
    have h2' : (2 : ℚ) ^ 2 * (2 : ℚ) ^ (w.sum - 2) = (2 : ℚ) ^ w.sum := by rw [← pow_add, Nat.add_sub_of_le h2]
    field_simp; rw [← h1, ← h2']
  have hcoll : ∀ (m invN cN xN target : ℕ) [NeZero m], (invN : ZMod m) = (2 : ZMod m)⁻¹ →
      (cN : ZMod m) = (c : ZMod m) → (xN : ZMod m) = (x0 : ZMod m) →
      ((bucketSum (l.map fun w => (syrWordRemNat p m invN cN xN w, 2 ^ (sHi - w.sum)))).map (fun kv => kv.2 ^ 2)).sum = target →
      (∑ x ∈ Finset.range m, (∑ w ∈ l.toFinset with syrWordRemX0 p m (c : ZMod m) (x0 : ZMod m) w = (x : ZMod m), wordWt (1 / 2) 2 w.sum) ^ 2) = (target : ℚ) / ((2 : ℚ) ^ (2 * sHi)) := by
    intro m invN cN xN target _ hI hC hX hT
    have haux : ∀ (x : ℕ) (_hx : x < m) (ys : List (List ℕ)), ys.Nodup →
        (∑ w ∈ ys.toFinset, if syrWordRemX0 p m (c : ZMod m) (x0 : ZMod m) w = (x : ZMod m) then ((2 ^ (sHi - w.sum) : ℕ) : ℚ) else 0) =
        ((bucketVal x (ys.map fun w => (syrWordRemNat p m invN cN xN w, 2 ^ (sHi - w.sum))) : ℕ) : ℚ) := by
      intro x hx ys hys; induction ys with
      | nil => simp [bucketVal]
      | cons a r ih =>
        simp only [List.nodup_cons] at hys
        rw [List.toFinset_cons, Finset.sum_insert (fun hm => hys.1 (List.mem_toFinset.1 hm)), List.map_cons, bucketVal, ih hys.2]
        have hiff : syrWordRemX0 p m (c : ZMod m) (x0 : ZMod m) a = (x : ZMod m) ↔ x = syrWordRemNat p m invN cN xN a := by
          rw [← syrWordRemX0_val_eq p m invN hI c cN hC (x0 : ZMod m) xN hX a]
          exact ⟨fun h => by rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt hx], fun h => ZMod.val_injective m (by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx, h])⟩
        by_cases ha : syrWordRemX0 p m (c : ZMod m) (x0 : ZMod m) a = (x : ZMod m)
        · simp [ha, hiff.1 ha]
        · simp [ha, show x ≠ syrWordRemNat p m invN cN xN a from fun h => ha (hiff.2 h)]
    have hf : ∀ x ∈ Finset.range m,
        (∑ w ∈ l.toFinset with syrWordRemX0 p m (c : ZMod m) (x0 : ZMod m) w = (x : ZMod m), wordWt (1 / 2) 2 w.sum) ^ 2 =
        ((bucketVal x (l.map fun w => (syrWordRemNat p m invN cN xN w, 2 ^ (sHi - w.sum))) : ℕ) : ℚ) ^ 2 / ((2 : ℚ) ^ (2 * sHi)) := fun x hx => by
      rw [Finset.sum_congr rfl fun w hw => hwt w (List.mem_toFinset.1 (Finset.mem_filter.1 hw).1), ← Finset.sum_div, Finset.sum_filter,
          haux x (Finset.mem_range.1 hx) l hnd, div_pow, show ((2 : ℚ) ^ sHi) ^ 2 = (2 : ℚ) ^ (2 * sHi) by rw [← pow_mul, mul_comm]]
    rw [Finset.sum_congr rfl hf, ← Finset.sum_div]; congr 1
    have hsum_z := sum_sq_bv_eq m (l.map fun w => (syrWordRemNat p m invN cN xN w, 2 ^ (sHi - w.sum))) fun kv hkv => by
      rcases List.mem_map.1 hkv with ⟨w, _, rfl⟩; rw [← syrWordRemX0_val_eq p m invN hI c cN hC (x0 : ZMod m) xN hX w]; exact ZMod.val_lt _
    rw [hT] at hsum_z; exact_mod_cast hsum_z
  have hdiag_eq : (∑ w ∈ l.toFinset, (wordWt (1 / 2) 2 w.sum) ^ 2) = (diagN : ℚ) / ((2 : ℚ) ^ (2 * sHi)) := by
    rw [Finset.sum_congr rfl fun w hw => by rw [hwt w (List.mem_toFinset.1 hw), div_pow], ← Finset.sum_div,
        show ((2 : ℚ) ^ sHi) ^ 2 = (2 : ℚ) ^ (2 * sHi) by rw [← pow_mul, mul_comm], sum_nodup_toFinset_sq sHi l hnd, hdiag]
  unfold oWindowX0; simp only [← hl]
  rw [hcoll (p ^ (2 + d)) invF cF xF cfN hiF hcF hxF hcf, hcoll (p ^ 2) invS cS xS csN hiS hcS hxS hcs, hdiag_eq]; ring
private def wordsW35 : List (List ℕ) := [[1,2],[2,1],[1,3],[2,2],[3,1],[1,4],[2,3],[3,2],[4,1]]
private def wordsW48 : List (List ℕ) :=
  [[1,3],[2,2],[3,1],[1,4],[2,3],[3,2],[4,1],[1,5],[2,4],[3,3],[4,2],[5,1],
   [1,6],[2,5],[3,4],[4,3],[5,2],[6,1],[1,7],[2,6],[3,5],[4,4],[5,3],[6,2],[7,1]]

/-- Certified `x_0 = 1` positivity witness: `p = 3, c = -1, b = 2, d = 1, W = {3,4,5}`. -/
theorem x0_one_positivity_p3_cm1_b2_d1_W3_5 : oWindowX0 3 (1 / 2) (-1) 1 2 1 {3, 4, 5} = 15 / 128 ∧ (0 : ℚ) < oWindowX0 3 (1 / 2) (-1) 1 2 1 {3, 4, 5} := by
  have hv : oWindowX0 3 (1 / 2) (-1) 1 2 1 {3, 4, 5} = 15 / 128 := by rw [word_scale_oWindow_half_b2 3 (by decide) (-1) 1 1 5 {3, 4, 5} wordsW35 (by decide) (by decide) (by decide) 14 5 26 8 1 1 68 88 48 (inv2_eq_nat 27 14 (by decide) (by decide)) (inv2_eq_nat 9 5 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; norm_num
  exact ⟨hv, by rw [hv]; norm_num⟩
/-- Certified `x_0 = 1` positivity witness: `p = 3, c = -1, b = 2, d = 2, W = {4..8}`. -/
theorem x0_one_positivity_p3_cm1_b2_d2_W4_8 : oWindowX0 3 (1 / 2) (-1) 1 2 2 {4, 5, 6, 7, 8} = 1953 / 16384 ∧ (0 : ℚ) < oWindowX0 3 (1 / 2) (-1) 1 2 2 {4, 5, 6, 7, 8} := by
  have hv : oWindowX0 3 (1 / 2) (-1) 1 2 2 {4, 5, 6, 7, 8} = 1953 / 16384 := by rw [word_scale_oWindow_half_b2 3 (by decide) (-1) 1 2 8 {4, 5, 6, 7, 8} wordsW48 (by decide) (by decide) (by decide) 41 5 80 8 1 1 1475 2893 1135 (inv2_eq_nat 81 41 (by decide) (by decide)) (inv2_eq_nat 9 5 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; norm_num
  exact ⟨hv, by rw [hv]; norm_num⟩
/-- Certified `x_0 = 1` positivity witness: `p = 3, c = 1, b = 2, d = 2, W = {4..8}`. -/
theorem x0_one_positivity_p3_cp1_b2_d2_W4_8 : oWindowX0 3 (1 / 2) 1 1 2 2 {4, 5, 6, 7, 8} = 2061 / 16384 ∧ (0 : ℚ) < oWindowX0 3 (1 / 2) 1 1 2 2 {4, 5, 6, 7, 8} := by
  have hv : oWindowX0 3 (1 / 2) 1 1 2 2 {4, 5, 6, 7, 8} = 2061 / 16384 := by rw [word_scale_oWindow_half_b2 3 (by decide) 1 1 2 8 {4, 5, 6, 7, 8} wordsW48 (by decide) (by decide) (by decide) 41 5 1 1 1 1 1483 2893 1135 (inv2_eq_nat 81 41 (by decide) (by decide)) (inv2_eq_nat 9 5 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; norm_num
  exact ⟨hv, by rw [hv]; norm_num⟩

/-! ## Section 3: Period-Folded `k = 2` Operator and 1D Convolution Factorisation -/

/-- Mod-`M` folded `k = 2` self-correlation minus diagonal. -/
noncomputable def corrFolded (p M d1 md : ℕ) (q : ℚ) : ℚ :=
  let inv2 : ZMod M := (2 : ZMod M)⁻¹; let pMod (i : ℕ) : ℚ := (1 - q) * q ^ i / (1 - q ^ md); let pDiag (i : ℕ) : ℚ := ((1 - q) * q ^ i) ^ 2 / (1 - q ^ (2 * md))
  let dVec (i2 : ℕ) (v : ZMod M) : ℚ := ∑ i1 ∈ Finset.range md, if inv2 ^ (i2 + 1) * (1 + (p : ZMod M) * inv2 ^ (i1 + 1)) = v then pMod i1 else 0
  ∑ i2 ∈ Finset.range md, ∑ i2p ∈ Finset.range md, if i2 % d1 = i2p % d1 then
    (pMod i2 * pMod i2p - if i2 = i2p then pDiag i2 else 0) * ∑ v ∈ Finset.range M, dVec i2 (v : ZMod M) * dVec i2p (v : ZMod M) else 0

/-- Period-folded mod-`M_d` `k = 2` off-diagonal numerator `O_full(ell_suf = 0; 2, d; p, q)`. -/
noncomputable def k2ModMFoldedO (p d : ℕ) (q : ℚ) : ℚ :=
  let m := p ^ (d + 2); let mSub := p ^ 2; let d1 := orderOf (2 : ZMod p); let md := orderOf (2 : ZMod m)
  ((p - 1 : ℚ) / p) * ((m : ℚ) * corrFolded p m d1 md q - (mSub : ℚ) * corrFolded p mSub d1 md q)
private lemma geom_period_fold (q : ℚ) (k a : ℕ) (hq : q ^ a ≠ 1) (f : ℕ → ℚ) (hp : ∀ i, f (i + a) = f i) :
    (∑ i ∈ Finset.range (k * a), q ^ i * f i) = ((1 - q ^ (k * a)) / (1 - q ^ a)) * ∑ r ∈ Finset.range a, q ^ r * f r := by
  have hs : ∀ s r, f (r + s * a) = f r := fun s r => by induction s with
  | zero => simp | succ s ih => rw [show r + (s + 1) * a = r + s * a + a by ring, hp, ih]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * a = k * a + a by ring, Finset.sum_range_add, ih,
        show (∑ r ∈ Finset.range a, q ^ (k * a + r) * f (k * a + r)) = q ^ (k * a) * ∑ r ∈ Finset.range a, q ^ r * f r by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [show k * a + r = r + k * a by ring, hs k r, pow_add]; ring]
    have : 1 - q ^ a ≠ 0 := sub_ne_zero.2 hq.symm; field_simp; ring
private lemma sum_q_pow_two (q : ℚ) (n : ℕ) (hq : q ^ 2 ≠ 1) : (∑ r ∈ Finset.range n, (q ^ r) ^ 2) = (1 - q ^ (2 * n)) / (1 - q ^ 2) := by
  simp_rw [show ∀ r, (q ^ r) ^ 2 = (q ^ 2) ^ r from fun r => by rw [← pow_mul, ← pow_mul, mul_comm]]
  rw [geom_sum_eq hq, ← pow_mul]; have h1 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hq; have h2 : 1 - q ^ 2 ≠ 0 := sub_ne_zero.2 hq.symm; field_simp; ring
private lemma inv2_pow_inj_gen (M d L : ℕ) [NeZero M] (hodd : Nat.Coprime 2 M) (hd : 0 < d) (ho : orderOf (2 : ZMod M) = L * d)
    (k1 k2 : ℕ) (h1 : k1 < L) (h2 : k2 < L) (he : ((2 : ZMod M)⁻¹) ^ (k1 * d) = ((2 : ZMod M)⁻¹) ^ (k2 * d)) : k1 = k2 := by
  have h2i := inv2_mul_two hodd
  have hs : ∀ a b, a ≤ b → b < L → ((2 : ZMod M)⁻¹) ^ (a * d) = ((2 : ZMod M)⁻¹) ^ (b * d) → a = b := fun a b hab hb heq => by
    have hm : (2 : ZMod M) ^ (b * d) * ((2 : ZMod M)⁻¹) ^ (a * d) = 1 := by rw [heq, ← mul_pow, h2i, one_pow]
    rw [show b * d = (b - a) * d + a * d by rw [← add_mul, Nat.sub_add_cancel hab], pow_add, mul_assoc, ← mul_pow, h2i, one_pow, mul_one] at hm
    rcases (ho ▸ orderOf_dvd_of_pow_eq_one hm) with ⟨c, hc⟩
    have := Nat.eq_zero_of_dvd_of_lt (⟨c, Nat.eq_of_mul_eq_mul_right hd (by linarith)⟩ : L ∣ b - a) (by omega); omega
  rcases le_total k1 k2 with h | h; exact hs k1 k2 h h2 he; exact (hs k2 k1 h h1 he.symm).symm
private lemma p_mul_inv2_iff (p M M' : ℕ) [NeZero M] [NeZero M'] (hp : 0 < p) (hM : M = p * M')
    (hodd : Nat.Coprime 2 M) (hodd' : Nat.Coprime 2 M') (a b : ℕ) :
    (p : ZMod M) * ((2 : ZMod M)⁻¹) ^ a = (p : ZMod M) * ((2 : ZMod M)⁻¹) ^ b ↔ ((2 : ZMod M')⁻¹) ^ a = ((2 : ZMod M')⁻¹) ^ b := by
  by_cases hM1 : M = 1
  · have hM'1 : M' = 1 := by subst hM1; nlinarith
    have : Subsingleton (ZMod M) := by rw [hM1]; infer_instance
    have : Subsingleton (ZMod M') := by rw [hM'1]; infer_instance
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  have : Fact (1 < M) := ⟨lt_of_le_of_ne (NeZero.pos M) (Ne.symm hM1)⟩
  set inv2 : ZMod M := (2 : ZMod M)⁻¹; have h2i := inv2_mul_two hodd; have h2i' := inv2_mul_two hodd'
  have hinv_cast : ((inv2.val : ZMod M')) = (2 : ZMod M')⁻¹ := by
    have h1 : (2 * inv2.val) % M = 1 % M := by
      have hv := congrArg ZMod.val h2i; rw [ZMod.val_mul, ZMod.val_one, show (2 : ZMod M).val = 2 % M from ZMod.val_natCast M 2, Nat.mod_mul_mod] at hv
      rw [Nat.mod_eq_of_lt (lt_of_le_of_ne (NeZero.pos M) (Ne.symm hM1))]; exact hv
    have h2 : (2 : ZMod M') * (inv2.val : ZMod M') = 1 := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff (2 * inv2.val) 1 M').2 (Nat.ModEq.of_dvd ⟨p, by rw [hM, mul_comm]⟩ h1)
    calc (inv2.val : ZMod M') = (2 : ZMod M')⁻¹ * ((2 : ZMod M') * (inv2.val : ZMod M')) := by rw [← mul_assoc, mul_comm (2 : ZMod M')⁻¹, h2i', one_mul]
      _ = (2 : ZMod M')⁻¹ := by rw [h2, mul_one]
  have hcast : ∀ n, ((inv2 ^ n).val : ZMod M') = ((2 : ZMod M')⁻¹) ^ n := fun n => by
    rw [← hinv_cast, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    rw [← show ((inv2.val ^ n : ℕ) : ZMod M) = inv2 ^ n by push_cast; simp, ZMod.val_natCast]
    exact Nat.ModEq.of_dvd ⟨p, by rw [hM, mul_comm]⟩ (Nat.mod_modEq _ _)
  rw [← hcast a, ← hcast b, ZMod.natCast_eq_natCast_iff _ _ M']
  have hL : (p : ZMod M) * inv2 ^ a = (p : ZMod M) * inv2 ^ b ↔ (p * (inv2 ^ a).val) % M = (p * (inv2 ^ b).val) % M := by
    have hme := ZMod.natCast_eq_natCast_iff (p * (inv2 ^ a).val) (p * (inv2 ^ b).val) M
    rw [show ((p * (inv2 ^ a).val : ℕ) : ZMod M) = (p : ZMod M) * inv2 ^ a by simp only [Nat.cast_mul, ZMod.natCast_zmod_val],
        show ((p * (inv2 ^ b).val : ℕ) : ZMod M) = (p : ZMod M) * inv2 ^ b by simp only [Nat.cast_mul, ZMod.natCast_zmod_val]] at hme; exact hme
  rw [hL]; change (p * (inv2 ^ a).val) % M = (p * (inv2 ^ b).val) % M ↔ (inv2 ^ a).val % M' = (inv2 ^ b).val % M'
  rw [show ∀ x y : ℕ, (p * x) % M = (p * y) % M ↔ x % M' = y % M' from fun x y => by
    rw [hM, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]; exact ⟨Nat.eq_of_mul_eq_mul_left hp, congrArg (p * ·)⟩]

/-- 1D factorisation of `corrFolded` via `Mm`- and `oM`-periodicity. -/
theorem corrFolded_eq_factored (p M M' d1 md oM Mm : ℕ) [NeZero M] [NeZero M']
    (hp : 0 < p) (hM : M = p * M') (hodd : Nat.Coprime 2 M) (hodd' : Nat.Coprime 2 M')
    (hd1 : 0 < d1) (hmd : 0 < md) (hMm : 0 < Mm) (hoM : 0 < oM) (hoM_eq : orderOf (2 : ZMod M) = oM)
    (hMm_eq : orderOf (2 : ZMod M') = Mm) (hMm_dvd : Mm ∣ md) (hoM_dvd : oM ∣ md) (hd1_dvd : d1 ∣ oM)
    (q : ℚ) (hq0 : 0 < q) (hq1 : q < 1) :
    corrFolded p M d1 md q = ((1 - q ^ (2 * d1)) / (1 - q ^ 2)) *
      (((1 - q) ^ 2 / ((1 - q ^ oM) * (1 - q ^ Mm))) ^ 2 *
        ∑ z ∈ Finset.range M, (∑ u ∈ Finset.range (oM / d1), ∑ j ∈ Finset.range Mm,
          if ((2 : ZMod M)⁻¹) ^ (u * d1) * (1 + (p : ZMod M) * ((2 : ZMod M)⁻¹) ^ (j + 1)) = (z : ZMod M)
          then q ^ (u * d1 + j) else 0) ^ 2) - ((1 - q) / (1 + q)) ^ 2 * ((1 + q ^ Mm) / (1 - q ^ Mm)) := by
  set inv2 : ZMod M := (2 : ZMod M)⁻¹; have h2i := inv2_mul_two hodd; have h2i' := inv2_mul_two hodd'
  have hinv_u : IsUnit inv2 := ⟨⟨inv2, 2, by rw [mul_comm, h2i], h2i⟩, rfl⟩
  have hinv_oM : inv2 ^ oM = 1 := by simpa [hoM_eq ▸ pow_orderOf_eq_one (2 : ZMod M)] using (show (2 : ZMod M) ^ oM * inv2 ^ oM = 1 by rw [← mul_pow, h2i, one_pow])
  have hp_per : ∀ i, (p : ZMod M) * inv2 ^ (i + Mm + 1) = (p : ZMod M) * inv2 ^ (i + 1) := fun i => by
    rw [p_mul_inv2_iff p M M' hp hM hodd hodd', show i + Mm + 1 = (i + 1) + Mm by ring, pow_add,
        show ((2 : ZMod M')⁻¹) ^ Mm = 1 by simpa [hMm_eq ▸ pow_orderOf_eq_one (2 : ZMod M')] using (show (2 : ZMod M') ^ Mm * ((2 : ZMod M')⁻¹) ^ Mm = 1 by rw [← mul_pow, h2i', one_pow]), mul_one]
  have hp_inj : ∀ j1 j2, j1 < Mm → j2 < Mm → (p : ZMod M) * inv2 ^ (j1 + 1) = (p : ZMod M) * inv2 ^ (j2 + 1) → j1 = j2 := fun j1 j2 h1 h2 he =>
    inv2_pow_inj_gen M' 1 Mm hodd' (by decide) (by simpa using hMm_eq) j1 j2 h1 h2 (by simpa [pow_succ', ← mul_assoc, h2i'] using congrArg ((2 : ZMod M') * ·) ((p_mul_inv2_iff p M M' hp hM hodd hodd' _ _).1 he))
  have hqn : ∀ n, 0 < n → q ^ n ≠ 1 := fun n hn => ne_of_lt (pow_lt_one₀ hq0.le hq1 hn.ne')
  rcases hMm_dvd with ⟨km, hkm⟩; rcases hoM_dvd with ⟨ko, hko⟩; rcases hd1_dvd with ⟨L, hL⟩
  have hq_md : 1 - q ^ md ≠ 0 := sub_ne_zero.2 (hqn md hmd).symm; have hq_Mm : 1 - q ^ Mm ≠ 0 := sub_ne_zero.2 (hqn Mm hMm).symm
  have hq_oM : 1 - q ^ oM ≠ 0 := sub_ne_zero.2 (hqn oM hoM).symm; have hq_2 : q ^ 2 ≠ 1 := hqn 2 (by decide)
  have hq_2md : 1 - q ^ (2 * md) ≠ 0 := sub_ne_zero.2 (hqn (2 * md) (by omega)).symm; have hq_p1 : 1 + q ≠ 0 := ne_of_gt (by linarith); have hq_m1 : 1 - q ≠ 0 := ne_of_gt (by linarith)
  let wVec (i2 : ℕ) (v : ZMod M) : ℚ := ∑ j ∈ Finset.range Mm, if inv2 ^ (i2 + 1) * (1 + (p : ZMod M) * inv2 ^ (j + 1)) = v then q ^ j else 0
  have hd_fold : ∀ i2 v, (∑ i1 ∈ Finset.range md, if inv2 ^ (i2 + 1) * (1 + (p : ZMod M) * inv2 ^ (i1 + 1)) = v
        then (1 - q) * q ^ i1 / (1 - q ^ md) else 0) = ((1 - q) / (1 - q ^ Mm)) * wVec i2 v := fun i2 v => by
    rw [Finset.sum_congr rfl fun i1 _ => show (if inv2 ^ (i2 + 1) * (1 + (p : ZMod M) * inv2 ^ (i1 + 1)) = v
        then (1 - q) * q ^ i1 / (1 - q ^ md) else 0) = ((1 - q) / (1 - q ^ md)) * (q ^ i1 *
        if inv2 ^ (i2 + 1) * (1 + (p : ZMod M) * inv2 ^ (i1 + 1)) = v then 1 else 0) from by split_ifs <;> ring, ← Finset.mul_sum,
        show md = km * Mm by rw [hkm, mul_comm], geom_period_fold q km Mm (hqn Mm hMm) _ (fun i => by simp only [hp_per i]),
        show km * Mm = md by rw [hkm, mul_comm], show (∑ r ∈ Finset.range Mm, q ^ r * if inv2 ^ (i2 + 1) * (1 + (p : ZMod M) * inv2 ^ (r + 1)) = v then 1 else 0) =
          wVec i2 v from Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring]; field_simp
  unfold corrFolded
  have hcf_rw : ∀ i2 i2p, (∑ v ∈ Finset.range M,
      (∑ i1 ∈ Finset.range md, if inv2 ^ (i2 + 1) * (1 + (p : ZMod M) * inv2 ^ (i1 + 1)) = (v : ZMod M) then (1 - q) * q ^ i1 / (1 - q ^ md) else 0) *
      (∑ i1 ∈ Finset.range md, if inv2 ^ (i2p + 1) * (1 + (p : ZMod M) * inv2 ^ (i1 + 1)) = (v : ZMod M) then (1 - q) * q ^ i1 / (1 - q ^ md) else 0)) =
      ∑ v ∈ Finset.range M, ((1 - q) / (1 - q ^ Mm) * wVec i2 (v : ZMod M)) * ((1 - q) / (1 - q ^ Mm) * wVec i2p (v : ZMod M)) :=
    fun i2 i2p => Finset.sum_congr rfl fun v _ => by rw [hd_fold i2 (v : ZMod M), hd_fold i2p (v : ZMod M)]
  rw [Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i2p _ => by rw [hcf_rw i2 i2p]]
  have hsplit : ∀ i2 i2p, (if i2 % d1 = i2p % d1 then
        (((1 - q) * q ^ i2 / (1 - q ^ md)) * ((1 - q) * q ^ i2p / (1 - q ^ md)) - if i2 = i2p then ((1 - q) * q ^ i2) ^ 2 / (1 - q ^ (2 * md)) else 0) *
          ∑ v ∈ Finset.range M, ((1 - q) / (1 - q ^ Mm) * wVec i2 (v : ZMod M)) * ((1 - q) / (1 - q ^ Mm) * wVec i2p (v : ZMod M)) else 0) =
      (if i2 % d1 = i2p % d1 then ((1 - q) ^ 2 / ((1 - q ^ md) * (1 - q ^ Mm))) ^ 2 * (q ^ i2 * q ^ i2p * ∑ v ∈ Finset.range M, wVec i2 (v : ZMod M) * wVec i2p (v : ZMod M)) else 0) -
      (if i2 = i2p then (((1 - q) * q ^ i2) ^ 2 / (1 - q ^ (2 * md))) * (((1 - q) / (1 - q ^ Mm)) ^ 2 * ∑ v ∈ Finset.range M, (wVec i2 (v : ZMod M)) ^ 2) else 0) := fun i2 i2p => by
    rw [show (∑ v ∈ Finset.range M, ((1 - q) / (1 - q ^ Mm) * wVec i2 (v : ZMod M)) * ((1 - q) / (1 - q ^ Mm) * wVec i2p (v : ZMod M))) =
      ((1 - q) / (1 - q ^ Mm)) ^ 2 * ∑ v ∈ Finset.range M, wVec i2 (v : ZMod M) * wVec i2p (v : ZMod M) by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    by_cases he : i2 = i2p
    · subst he; simp only [↓reduceIte]; rw [Finset.sum_congr rfl fun _ _ => pow_two _]; field_simp
    · by_cases hm : i2 % d1 = i2p % d1
      · simp only [he, hm, ↓reduceIte]; field_simp; ring
      · simp only [he, hm, ↓reduceIte]; ring
  rw [Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i2p _ => hsplit i2 i2p]; simp_rw [Finset.sum_sub_distrib]
  have hdiag_v : ∀ i2, (∑ v ∈ Finset.range M, (wVec i2 (v : ZMod M)) ^ 2) = (1 - q ^ (2 * Mm)) / (1 - q ^ 2) := fun i2 => by
    rcases hinv_u.pow (i2 + 1) with ⟨ui, hui⟩; rw [sum_range_zmod_unit_mul M ui (fun z => (wVec i2 z) ^ 2)]
    have hdi : ∀ w ∈ Finset.range M, (wVec i2 ((ui : ZMod M) * (w : ZMod M))) ^ 2 =
        ∑ j ∈ Finset.range Mm, if 1 + (p : ZMod M) * inv2 ^ (j + 1) = (w : ZMod M) then (q ^ j) ^ 2 else 0 := fun w _ => by
      have hv : wVec i2 ((ui : ZMod M) * (w : ZMod M)) = ∑ j ∈ Finset.range Mm, if 1 + (p : ZMod M) * inv2 ^ (j + 1) = (w : ZMod M) then q ^ j else 0 :=
        Finset.sum_congr rfl fun _ _ => if_congr (by rw [← hui, unit_mul_eq_iff, ← mul_assoc, Units.inv_mul, one_mul]) rfl rfl
      rw [hv]; exact sum_sq_of_inj (Finset.range Mm) (fun j => 1 + (p : ZMod M) * inv2 ^ (j + 1) = (w : ZMod M)) (fun j => q ^ j)
        fun j1 hj1 j2 hj2 e1 e2 => hp_inj j1 j2 (Finset.mem_range.1 hj1) (Finset.mem_range.1 hj2) (add_left_cancel (e1.trans e2.symm))
    rw [Finset.sum_congr rfl hdi, Finset.sum_comm, Finset.sum_congr rfl fun j _ => sum_ite_zmod_val M (1 + (p : ZMod M) * inv2 ^ (j + 1)) ((q ^ j) ^ 2)]
    exact sum_q_pow_two q Mm hq_2
  rw [show (∑ i2 ∈ Finset.range md, ∑ i2p ∈ Finset.range md, if i2 = i2p then (((1 - q) * q ^ i2) ^ 2 / (1 - q ^ (2 * md))) *
        (((1 - q) / (1 - q ^ Mm)) ^ 2 * ∑ v ∈ Finset.range M, (wVec i2 (v : ZMod M)) ^ 2) else 0) = ((1 - q) / (1 + q)) ^ 2 * ((1 + q ^ Mm) / (1 - q ^ Mm)) by
    simp_rw [hdiag_v, Finset.sum_ite_eq]
    have hrem : (∑ i2 ∈ Finset.range md, if i2 ∈ Finset.range md then (((1 - q) * q ^ i2) ^ 2 / (1 - q ^ (2 * md))) *
        (((1 - q) / (1 - q ^ Mm)) ^ 2 * ((1 - q ^ (2 * Mm)) / (1 - q ^ 2))) else 0) =
      ∑ i2 ∈ Finset.range md, (((1 - q) * q ^ i2) ^ 2 / (1 - q ^ (2 * md))) * (((1 - q) / (1 - q ^ Mm)) ^ 2 * ((1 - q ^ (2 * Mm)) / (1 - q ^ 2))) :=
      Finset.sum_congr rfl fun i2 hi2 => by simp only [hi2, ↓reduceIte]
    rw [hrem, Finset.sum_congr rfl fun i2 _ => show (((1 - q) * q ^ i2) ^ 2 / (1 - q ^ (2 * md))) * (((1 - q) / (1 - q ^ Mm)) ^ 2 * ((1 - q ^ (2 * Mm)) / (1 - q ^ 2))) =
          ((1 - q) ^ 2 / (1 - q ^ (2 * md)) * (((1 - q) / (1 - q ^ Mm)) ^ 2 * ((1 - q ^ (2 * Mm)) / (1 - q ^ 2)))) * (q ^ i2) ^ 2 by ring,
        ← Finset.mul_sum, sum_q_pow_two q md hq_2, show 1 - q ^ (2 * Mm) = (1 - q ^ Mm) * (1 + q ^ Mm) by rw [mul_comm 2 Mm, pow_mul]; ring]; field_simp; ring]
  congr 1
  have hmain_grp : (∑ i2 ∈ Finset.range md, ∑ i2p ∈ Finset.range md, if i2 % d1 = i2p % d1 then ((1 - q) ^ 2 / ((1 - q ^ md) * (1 - q ^ Mm))) ^ 2 *
        (q ^ i2 * q ^ i2p * ∑ v ∈ Finset.range M, wVec i2 (v : ZMod M) * wVec i2p (v : ZMod M)) else 0) =
      ((1 - q) ^ 2 / ((1 - q ^ md) * (1 - q ^ Mm))) ^ 2 * ∑ t ∈ Finset.range d1, ∑ v ∈ Finset.range M,
        (∑ i2 ∈ Finset.range md, if i2 % d1 = t then q ^ i2 * wVec i2 (v : ZMod M) else 0) ^ 2 := by
    have hpt : ∀ i2 i2p, (if i2 % d1 = i2p % d1 then ((1 - q) ^ 2 / ((1 - q ^ md) * (1 - q ^ Mm))) ^ 2 *
          (q ^ i2 * q ^ i2p * ∑ v ∈ Finset.range M, wVec i2 (v : ZMod M) * wVec i2p (v : ZMod M)) else 0) =
        ((1 - q) ^ 2 / ((1 - q ^ md) * (1 - q ^ Mm))) ^ 2 * ∑ t ∈ Finset.range d1, ∑ v ∈ Finset.range M,
          (if i2 % d1 = t then q ^ i2 * wVec i2 (v : ZMod M) else 0) * (if i2p % d1 = t then q ^ i2p * wVec i2p (v : ZMod M) else 0) := fun i2 i2p => by
      by_cases hm : i2 % d1 = i2p % d1
      · simp only [hm, ↓reduceIte]; congr 1
        have hs : ∀ t ∈ Finset.range d1, (∑ v ∈ Finset.range M, (if i2p % d1 = t then q ^ i2 * wVec i2 (v : ZMod M) else 0) * (if i2p % d1 = t then q ^ i2p * wVec i2p (v : ZMod M) else 0)) =
            if i2p % d1 = t then q ^ i2 * q ^ i2p * ∑ v ∈ Finset.range M, wVec i2 (v : ZMod M) * wVec i2p (v : ZMod M) else 0 := fun t _ => by
          by_cases ht : i2p % d1 = t
          · simp only [ht, ↓reduceIte]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          · simp only [ht, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl hs, Finset.sum_ite_eq]; simp only [Finset.mem_range.2 (Nat.mod_lt i2p hd1), ↓reduceIte]
      · simp only [hm, ↓reduceIte]
        have hz : (∑ t ∈ Finset.range d1, ∑ v ∈ Finset.range M, (if i2 % d1 = t then q ^ i2 * wVec i2 (v : ZMod M) else 0) * (if i2p % d1 = t then q ^ i2p * wVec i2p (v : ZMod M) else 0)) = 0 :=
          Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun _ _ => by
            by_cases h1 : i2 % d1 = t
            · simp only [h1, show i2p % d1 ≠ t from fun h2 => hm (h1.trans h2.symm), ↓reduceIte, mul_zero]
            · simp only [h1, ↓reduceIte, zero_mul]
        rw [hz, mul_zero]
    rw [Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i2p _ => hpt i2 i2p]; simp_rw [← Finset.mul_sum]; congr 1
    calc (∑ i2 ∈ Finset.range md, ∑ i2p ∈ Finset.range md, ∑ t ∈ Finset.range d1, ∑ v ∈ Finset.range M,
          (if i2 % d1 = t then q ^ i2 * wVec i2 (v : ZMod M) else 0) * (if i2p % d1 = t then q ^ i2p * wVec i2p (v : ZMod M) else 0))
        = ∑ i2 ∈ Finset.range md, ∑ t ∈ Finset.range d1, ∑ i2p ∈ Finset.range md, ∑ v ∈ Finset.range M,
          (if i2 % d1 = t then q ^ i2 * wVec i2 (v : ZMod M) else 0) * (if i2p % d1 = t then q ^ i2p * wVec i2p (v : ZMod M) else 0) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t ∈ Finset.range d1, ∑ i2 ∈ Finset.range md, ∑ i2p ∈ Finset.range md, ∑ v ∈ Finset.range M,
          (if i2 % d1 = t then q ^ i2 * wVec i2 (v : ZMod M) else 0) * (if i2p % d1 = t then q ^ i2p * wVec i2p (v : ZMod M) else 0) := Finset.sum_comm
      _ = ∑ t ∈ Finset.range d1, ∑ v ∈ Finset.range M, (∑ i2 ∈ Finset.range md, if i2 % d1 = t then q ^ i2 * wVec i2 (v : ZMod M) else 0) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  rw [hmain_grp, Finset.sum_congr rfl fun t ht => show
      (∑ v ∈ Finset.range M, (∑ i2 ∈ Finset.range md, if i2 % d1 = t then q ^ i2 * wVec i2 (v : ZMod M) else 0) ^ 2) =
      (q ^ t) ^ 2 * ((1 - q ^ md) / (1 - q ^ oM)) ^ 2 * ∑ z ∈ Finset.range M,
        (∑ u ∈ Finset.range L, ∑ j ∈ Finset.range Mm, if inv2 ^ (u * d1) * (1 + (p : ZMod M) * inv2 ^ (j + 1)) = (z : ZMod M) then q ^ (u * d1 + j) else 0) ^ 2 by
    have ht_lt := Finset.mem_range.1 ht; rcases hinv_u.pow (t + 1) with ⟨ut, hut⟩
    rw [sum_range_zmod_unit_mul M ut (fun z => (∑ i2 ∈ Finset.range md, if i2 % d1 = t then q ^ i2 * wVec i2 z else 0) ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hbi : (∑ i2 ∈ Finset.range md, if i2 % d1 = t then q ^ i2 * wVec i2 ((ut : ZMod M) * (z : ZMod M)) else 0) =
        q ^ t * ∑ s ∈ Finset.range (ko * L), (q ^ d1) ^ s * ∑ j ∈ Finset.range Mm, if inv2 ^ (s * d1) * (1 + (p : ZMod M) * inv2 ^ (j + 1)) = (z : ZMod M) then q ^ j else 0 := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun i2 _ => i2 / d1)
        (fun i2 h => Finset.mem_range.2 (Nat.div_lt_of_lt_mul (by rw [mul_comm, ← show md = (ko * L) * d1 by rw [hko, hL]; ring]; exact Finset.mem_range.1 (Finset.mem_filter.1 h).1)))
        (fun a ha b hb he => by have ha' := Nat.div_add_mod a d1; have hb' := Nat.div_add_mod b d1; have hma := (Finset.mem_filter.1 ha).2; have hmb := (Finset.mem_filter.1 hb).2; rw [hma] at ha'; rw [hmb] at hb'; rw [he] at ha'; omega)
        (fun s hs => ⟨t + s * d1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := Finset.mem_range.1 hs; rw [show md = (ko * L) * d1 by rw [hko, hL]; ring]; nlinarith),
          by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht_lt]⟩, by rw [Nat.add_mul_div_right _ _ hd1, Nat.div_eq_of_lt ht_lt, zero_add]⟩)
        (fun i2 hi2 => by
          have hdm : t + (i2 / d1) * d1 = i2 := by have := Nat.div_add_mod i2 d1; rw [(Finset.mem_filter.1 hi2).2] at this; linarith
          rw [show q ^ i2 = q ^ t * (q ^ d1) ^ (i2 / d1) by rw [← pow_mul, mul_comm d1, ← pow_add, hdm], mul_assoc]; congr 1
          exact congrArg _ (Finset.sum_congr rfl fun _ _ => if_congr (by
            have hp1 : inv2 ^ (i2 + 1) = (ut : ZMod M) * inv2 ^ (i2 / d1 * d1) := by rw [hut, ← pow_add, show t + 1 + i2 / d1 * d1 = i2 + 1 by omega]
            rw [hp1, mul_assoc, unit_mul_eq_iff, ← mul_assoc, Units.inv_mul, one_mul]) rfl rfl))
    have hind : ∀ n, (∑ s ∈ Finset.range (n * L), (q ^ d1) ^ s * ∑ j ∈ Finset.range Mm, if inv2 ^ (s * d1) * (1 + (p : ZMod M) * inv2 ^ (j + 1)) = (z : ZMod M) then q ^ j else 0) =
      ((1 - q ^ (n * oM)) / (1 - q ^ oM)) * ∑ u ∈ Finset.range L, ∑ j ∈ Finset.range Mm, if inv2 ^ (u * d1) * (1 + (p : ZMod M) * inv2 ^ (j + 1)) = (z : ZMod M) then q ^ (u * d1 + j) else 0 := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [show (n + 1) * L = n * L + L by ring, Finset.sum_range_add, ih,
            show (∑ u ∈ Finset.range L, (q ^ d1) ^ (n * L + u) * ∑ j ∈ Finset.range Mm, if inv2 ^ ((n * L + u) * d1) * (1 + (p : ZMod M) * inv2 ^ (j + 1)) = (z : ZMod M) then q ^ j else 0) =
            q ^ (n * oM) * ∑ u ∈ Finset.range L, ∑ j ∈ Finset.range Mm, if inv2 ^ (u * d1) * (1 + (p : ZMod M) * inv2 ^ (j + 1)) = (z : ZMod M) then q ^ (u * d1 + j) else 0 by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
              have hp : inv2 ^ ((n * L + u) * d1) = inv2 ^ (u * d1) := by rw [show (n * L + u) * d1 = u * d1 + oM * n by rw [hL]; ring, pow_add, pow_mul inv2 oM n, hinv_oM, one_pow, mul_one]
              rw [hp, pow_add, show (q ^ d1) ^ (n * L) = q ^ (n * oM) by rw [← pow_mul, hL]; ring, mul_assoc, Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> [rw [← pow_mul, mul_comm d1 u, pow_add]; ring],
            show (n + 1) * oM = n * oM + oM by ring, pow_add]; field_simp; ring
    rw [hbi, hind ko, show ko * oM = md by rw [hko, mul_comm]]; ring,
    ← Finset.sum_mul, ← Finset.sum_mul, sum_q_pow_two q d1 hq_2, show oM / d1 = L by rw [hL, Nat.mul_div_cancel_left L hd1]]
  field_simp
private def convEntry (d1 L r : ℕ) : List ℕ → ℕ | [] => 0 | c :: cs => 2 ^ (d1 * (L - 1 - (r + L - c) % L) + cs.length) + convEntry d1 L r cs
private def dlogConvSqSum (d1 L : ℕ) (cs : List ℕ) : ℕ := ((List.range L).map fun r => (convEntry d1 L r cs) ^ 2).sum
private def checkDlog (p M invN d1 L : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true | j, c :: cs => decide (c < L ∧ (invN ^ (c * d1)) % M = (1 + p * invN ^ (j + 1)) % M) && checkDlog p M invN d1 L (j + 1) cs
private lemma checkDlog_getD (p M invN d1 L off : ℕ) (cs : List ℕ) (h : checkDlog p M invN d1 L off cs = true) (j : ℕ) (hj : j < cs.length) :
    cs.getD j 0 < L ∧ (invN ^ (cs.getD j 0 * d1)) % M = (1 + p * invN ^ (off + j + 1)) % M := by
  induction cs generalizing off j with
  | nil => simp at hj
  | cons c cs ih =>
    simp only [checkDlog, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => simpa using h.1 | succ j => simpa [show off + 1 + j + 1 = off + (j + 1) + 1 by omega] using ih (off + 1) h.2 j (by simpa using hj)
private lemma convEntry_eq_sum (d1 L r : ℕ) (cs : List ℕ) :
    convEntry d1 L r cs = ∑ j ∈ Finset.range cs.length, 2 ^ (d1 * (L - 1 - (r + L - cs.getD j 0) % L) + (cs.length - 1 - j)) := by
  induction cs with
  | nil => simp [convEntry]
  | cons c cs ih =>
    simp only [convEntry, List.length_cons, Finset.sum_range_succ', Nat.add_sub_cancel]; rw [ih, add_comm]; congr 1
    exact Finset.sum_congr rfl fun j _ => by simp [show cs.length - (j + 1) = cs.length - 1 - j by omega]
private lemma gSum_sq_eq_dlog_sq (p M invN d1 L Mm : ℕ) [NeZero M] (hL : 0 < L)
    (hi : (invN : ZMod M) = (2 : ZMod M)⁻¹) (cs : List ℕ) (hlen : cs.length = Mm) (hcs_ok : checkDlog p M invN d1 L 0 cs = true)
    (hinj : ∀ k1 k2, k1 < L → k2 < L → ((2 : ZMod M)⁻¹) ^ (k1 * d1) = ((2 : ZMod M)⁻¹) ^ (k2 * d1) → k1 = k2) (hpowL : (invN ^ (L * d1)) % M = 1 % M) :
    (∑ z ∈ Finset.range M, (∑ u ∈ Finset.range L, ∑ j ∈ Finset.range Mm,
      if ((2 : ZMod M)⁻¹) ^ (u * d1) * (1 + (p : ZMod M) * ((2 : ZMod M)⁻¹) ^ (j + 1)) = (z : ZMod M) then (1 / 2 : ℚ) ^ (u * d1 + j) else 0) ^ 2) =
    (dlogConvSqSum d1 L cs : ℚ) / ((2 : ℚ) ^ (2 * (d1 * (L - 1) + (Mm - 1)))) := by
  set inv2 : ZMod M := (2 : ZMod M)⁻¹; let g (r : ℕ) : ZMod M := inv2 ^ (r * d1)
  have hcj : ∀ j, j < Mm → cs.getD j 0 < L ∧ inv2 ^ (cs.getD j 0 * d1) = 1 + (p : ZMod M) * inv2 ^ (j + 1) := fun j hj => by
    have hok := checkDlog_getD p M invN d1 L 0 cs hcs_ok j (hlen ▸ hj)
    refine ⟨hok.1, ?_⟩; have hz := (ZMod.natCast_eq_natCast_iff _ _ M).2 (show invN ^ (cs.getD j 0 * d1) ≡ 1 + p * invN ^ (j + 1) [MOD M] by change _ % M = _ % M; simpa only [zero_add] using hok.2)
    rw [← hi]; simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hz
  have hg_per : ∀ a, inv2 ^ ((a % L) * d1) = inv2 ^ (a * d1) := fun a => by
    have hpL : inv2 ^ (L * d1) = 1 := by rw [← hi]; simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ M).2 hpowL
    conv_rhs => rw [← Nat.div_add_mod a L]
    rw [show (L * (a / L) + a % L) * d1 = a % L * d1 + (L * d1) * (a / L) by ring, pow_add, pow_mul inv2 (L * d1) (a / L), hpL, one_pow, mul_one]
  have hterm : ∀ z ∈ Finset.range M, (∑ u ∈ Finset.range L, ∑ j ∈ Finset.range Mm,
      if inv2 ^ (u * d1) * (1 + (p : ZMod M) * inv2 ^ (j + 1)) = (z : ZMod M) then (1 / 2 : ℚ) ^ (u * d1 + j) else 0) =
      ∑ r ∈ Finset.range L, if g r = (z : ZMod M) then (convEntry d1 L r cs : ℚ) / (2 : ℚ) ^ (d1 * (L - 1) + (Mm - 1)) else 0 := fun z _ => by
    by_cases hex : ∃ r ∈ Finset.range L, g r = (z : ZMod M)
    · rcases hex with ⟨r0, hr0, hgr0⟩; have hr0_lt := Finset.mem_range.1 hr0
      rw [Finset.sum_congr rfl fun r hr => if_congr (⟨fun h => hinj r r0 (Finset.mem_range.1 hr) hr0_lt (h.trans hgr0.symm), fun h => by rw [h, hgr0]⟩ : g r = (z : ZMod M) ↔ r = r0) rfl rfl,
          Finset.sum_ite_eq', show (if r0 ∈ Finset.range L then (convEntry d1 L r0 cs : ℚ) / (2 : ℚ) ^ (d1 * (L - 1) + (Mm - 1)) else 0) = (convEntry d1 L r0 cs : ℚ) / (2 : ℚ) ^ (d1 * (L - 1) + (Mm - 1)) by simp only [hr0, ↓reduceIte],
          Finset.sum_comm, convEntry_eq_sum, hlen]; push_cast; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rcases hcj j (Finset.mem_range.1 hj) with ⟨hcj_lt, hcj_eq⟩
      set cj := cs.getD j 0; set u0 := (r0 + L - cj) % L; have hu0_lt : u0 < L := Nat.mod_lt _ hL
      have hu : ∀ u ∈ Finset.range L, (inv2 ^ (u * d1) * (1 + (p : ZMod M) * inv2 ^ (j + 1)) = (z : ZMod M)) ↔ u = u0 := fun u hu => by
        have hu_lt := Finset.mem_range.1 hu; rw [← hcj_eq, ← pow_add, show u * d1 + cj * d1 = (u + cj) * d1 by ring, ← hgr0]
        change inv2 ^ ((u + cj) * d1) = inv2 ^ (r0 * d1) ↔ u = u0; rw [← hg_per (u + cj)]
        exact ⟨fun he => by
            have hm : (u + cj + (L - cj)) % L = (r0 + (L - cj)) % L := Nat.ModEq.add_right (L - cj) (show (u + cj) % L = r0 % L by rw [hinj _ _ (Nat.mod_lt _ hL) hr0_lt he, Nat.mod_eq_of_lt hr0_lt])
            rwa [show (u + cj + (L - cj)) % L = u by rw [show u + cj + (L - cj) = u + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt], show (r0 + (L - cj)) % L = u0 by dsimp only [u0]; rw [show r0 + (L - cj) = r0 + L - cj by omega]] at hm,
          fun h => by rw [h, show (u0 + cj) % L = r0 by dsimp only [u0]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show r0 + L - cj + cj = r0 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr0_lt]]⟩
      rw [Finset.sum_congr rfl fun u hu' => if_congr (hu u hu') rfl rfl, Finset.sum_ite_eq', show (if u0 ∈ Finset.range L then (1 / 2 : ℚ) ^ (u0 * d1 + j) else 0) = (1 / 2 : ℚ) ^ (u0 * d1 + j) by simp only [Finset.mem_range.2 hu0_lt, ↓reduceIte]]
      have hne : (2 : ℚ) ^ (d1 * (L - 1) + (Mm - 1)) ≠ 0 := by positivity
      have hj_lt : j < Mm := Finset.mem_range.1 hj
      have hexp : u0 * d1 + j + (d1 * (L - 1 - u0) + (Mm - 1 - j)) = d1 * (L - 1) + (Mm - 1) := by
        calc u0 * d1 + j + (d1 * (L - 1 - u0) + (Mm - 1 - j)) = (d1 * u0 + d1 * (L - 1 - u0)) + (j + (Mm - 1 - j)) := by ring
          _ = d1 * (L - 1) + (Mm - 1) := by rw [← mul_add, Nat.add_sub_of_le (by omega), Nat.add_sub_of_le (by omega)]
      rw [one_div, inv_pow]; field_simp; exact_mod_cast (by rw [← pow_add, hexp] : (2 : ℚ) ^ (u0 * d1 + j) * (2 : ℚ) ^ (d1 * (L - 1 - u0) + (Mm - 1 - j)) = (2 : ℚ) ^ (d1 * (L - 1) + (Mm - 1))).symm
    · push Not at hex
      have hL0 : (∑ u ∈ Finset.range L, ∑ j ∈ Finset.range Mm, if inv2 ^ (u * d1) * (1 + (p : ZMod M) * inv2 ^ (j + 1)) = (z : ZMod M) then (1 / 2 : ℚ) ^ (u * d1 + j) else 0) = 0 :=
        Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun j hj => by
          rcases hcj j (Finset.mem_range.1 hj) with ⟨_, hcj_eq⟩
          have hne : inv2 ^ (u * d1) * (1 + (p : ZMod M) * inv2 ^ (j + 1)) ≠ (z : ZMod M) := fun he =>
            hex ((u + cs.getD j 0) % L) (Finset.mem_range.2 (Nat.mod_lt _ hL)) (by dsimp only [g]; rw [hg_per, ← he, ← hcj_eq, ← pow_add, show (u + cs.getD j 0) * d1 = u * d1 + cs.getD j 0 * d1 by ring])
          simp only [hne, ↓reduceIte]
      have hR0 : (∑ r ∈ Finset.range L, if g r = (z : ZMod M) then (convEntry d1 L r cs : ℚ) / (2 : ℚ) ^ (d1 * (L - 1) + (Mm - 1)) else 0) = 0 :=
        Finset.sum_eq_zero fun r hr => by simp only [hex r hr, ↓reduceIte]
      rw [hL0, hR0]
  rw [Finset.sum_congr rfl fun z hz => by
      rw [hterm z hz, sum_sq_of_inj (Finset.range L) (fun r => g r = (z : ZMod M)) (fun r => (convEntry d1 L r cs : ℚ) / (2 : ℚ) ^ (d1 * (L - 1) + (Mm - 1)))
        fun r1 hr1 r2 hr2 e1 e2 => hinj r1 r2 (Finset.mem_range.1 hr1) (Finset.mem_range.1 hr2) (e1.trans e2.symm)],
      Finset.sum_comm, Finset.sum_congr rfl fun r _ => by
        rw [sum_ite_zmod_val M (g r), div_pow, show ((2 : ℚ) ^ (d1 * (L - 1) + (Mm - 1))) ^ 2 = (2 : ℚ) ^ (2 * (d1 * (L - 1) + (Mm - 1))) by rw [← pow_mul, mul_comm]],
      ← Finset.sum_div]; congr 1
  unfold dlogConvSqSum; rw [← List.sum_toFinset _ List.nodup_range]; simp only [List.toFinset_range, Nat.cast_sum, Nat.cast_pow]

/-! ## Section 4: Certified `p = 3` vs `p = 5` (`k = 2, d = 1`) Prime Separation -/
private lemma orderOf_two_zmod_eq (M o : ℕ) [NeZero M] (ho : 0 < o) (h1 : (2 ^ o) % M = 1 % M)
    (hmin : ((List.range (o - 1)).all fun k => decide ((2 ^ (k + 1)) % M ≠ 1 % M)) = true) : orderOf (2 : ZMod M) = o := by
  have hz : (2 : ZMod M) ^ o = 1 := by simpa [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff (2 ^ o) 1 M).2 h1
  have hpos : 0 < orderOf (2 : ZMod M) := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨o, ho, hz⟩)
  by_contra hne; have hlt : orderOf (2 : ZMod M) < o := lt_of_le_of_ne (Nat.le_of_dvd ho (orderOf_dvd_of_pow_eq_one hz)) hne
  have h1' : 1 ≤ orderOf (2 : ZMod M) := hpos; have hok := of_decide_eq_true (List.all_eq_true.1 hmin _ (List.mem_range.2 (Nat.sub_lt_sub_right h1' hlt)))
  rw [Nat.sub_add_cancel h1'] at hok; exact hok ((ZMod.natCast_eq_natCast_iff _ _ M).1 (by push_cast; exact pow_orderOf_eq_one _))

/-- Exact zero-truncation mod-`18` `k = 2, d = 1` value at `p = 3, q = 1/2`. -/
theorem k2_p3_d1_mod18_eq_neg_34280_203889 : k2ModMFoldedO 3 1 (1 / 2) = -34280 / 203889 := by
  have hd1 := orderOf_two_zmod_eq 3 2 (by decide) (by decide) (by decide); have ho9 := orderOf_two_zmod_eq 9 6 (by decide) (by decide) (by decide); have ho27 := orderOf_two_zmod_eq 27 18 (by decide) (by decide) (by decide)
  unfold k2ModMFoldedO; simp only [show 3 ^ (1 + 2) = 27 by decide, show 3 ^ 2 = 9 by decide, hd1, ho27]
  rw [corrFolded_eq_factored 3 27 9 2 18 18 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ho27 ho9 (by decide) (dvd_refl 18) (by decide) (1 / 2) (by norm_num) (by norm_num), corrFolded_eq_factored 3 9 3 2 18 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ho9 hd1 (by decide) (by decide) (by decide) (1 / 2) (by norm_num) (by norm_num), show (18 : ℕ) / 2 = 9 by decide, show (6 : ℕ) / 2 = 3 by decide, gSum_sq_eq_dlog_sq 3 27 14 2 9 6 (by decide) (inv2_eq_nat 27 14 (by decide) (by decide)) [7, 2, 4, 5, 1, 8] rfl (by decide) (inv2_pow_inj_gen 27 2 9 (by decide) (by decide) (by simpa using ho27)) (by decide), gSum_sq_eq_dlog_sq 3 9 5 2 3 2 (by decide) (inv2_eq_nat 9 5 (by decide) (by decide)) [1, 2] rfl (by decide) (inv2_pow_inj_gen 9 2 3 (by decide) (by decide) (by simpa using ho9)) (by decide), show dlogConvSqSum 2 9 [7, 2, 4, 5, 1, 8] = 6705968949477 by decide, show dlogConvSqSum 2 3 [1, 2] = 1701 by decide]; norm_num
/-- Exact zero-truncation mod-`100` `k = 2, d = 1` value at `p = 5, q = 1/2` (strictly positive). -/
theorem k2_p5_d1_mod100_pos : k2ModMFoldedO 5 1 (1 / 2) = 7450671364286837230852381839200 / 141784184334327002098603260114783 ∧ (0 : ℚ) < k2ModMFoldedO 5 1 (1 / 2) := by
  have hd1 := orderOf_two_zmod_eq 5 4 (by decide) (by decide) (by decide); have ho25 := orderOf_two_zmod_eq 25 20 (by decide) (by decide) (by decide); have ho125 := orderOf_two_zmod_eq 125 100 (by decide) (by decide) (by decide)
  have hv : k2ModMFoldedO 5 1 (1 / 2) = 7450671364286837230852381839200 / 141784184334327002098603260114783 := by
    let cs125 : List ℕ := [4, 22, 16, 3, 19, 17, 1, 8, 9, 12, 11, 13, 24, 7, 21, 18, 14, 2, 6, 23]
    unfold k2ModMFoldedO; simp only [show 5 ^ (1 + 2) = 125 by decide, show 5 ^ 2 = 25 by decide, hd1, ho125]
    rw [corrFolded_eq_factored 5 125 25 4 100 100 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ho125 ho25 (by decide) (dvd_refl 100) (by decide) (1 / 2) (by norm_num) (by norm_num), corrFolded_eq_factored 5 25 5 4 100 20 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ho25 hd1 (by decide) (by decide) (by decide) (1 / 2) (by norm_num) (by norm_num), show (100 : ℕ) / 4 = 25 by decide, show (20 : ℕ) / 4 = 5 by decide, gSum_sq_eq_dlog_sq 5 125 63 4 25 20 (by decide) (inv2_eq_nat 125 63 (by decide) (by decide)) cs125 rfl (by decide) (inv2_pow_inj_gen 125 4 25 (by decide) (by decide) (by simpa using ho125)) (by decide), gSum_sq_eq_dlog_sq 5 25 13 4 5 4 (by decide) (inv2_eq_nat 25 13 (by decide) (by decide)) [4, 2, 1, 3] rfl (by decide) (inv2_pow_inj_gen 25 4 5 (by decide) (by decide) (by simpa using ho25)) (by decide), show dlogConvSqSum 4 5 [4, 2, 1, 3] = 379075591125 by decide, show dlogConvSqSum 4 25 cs125 = 2338485432147667285344020547195667409491119397714749101240835591703125 by unfold dlogConvSqSum cs125; norm_num [convEntry, List.range_succ, List.range_zero]]; norm_num
  exact ⟨hv, by rw [hv]; norm_num⟩

/-- Exact truncated `s_hi = 14` numerator at `p = 5, k = 2, d = 1, q = 1/2`. -/
theorem k2_p5_d1_sh14_exact_num_pos :
    let pairs := (List.range 13).flatMap fun i1 => (List.range (14 - (i1 + 1))).map fun i2 => (i1 + 1, i2 + 1)
    let fMod (m inv2 : ℕ) (st : ℕ × ℕ) : ℕ := (inv2 ^ st.2 * (1 + 5 * inv2 ^ st.1)) % m
    let bSq (xs : List (ℕ × ℕ)) : ℕ := ((bucketSum xs).map (fun kv => kv.2 ^ 2)).sum
    let totF := bSq (pairs.map fun st => (fMod 125 63 st, 2 ^ (14 - (st.1 + st.2))))
    let totS := bSq (pairs.map fun st => (fMod 25 13 st, 2 ^ (14 - (st.1 + st.2))))
    let byS2F := ((List.range 13).map fun i2 => bSq ((pairs.filter fun st => st.2 = i2 + 1).map fun st => (fMod 125 63 st, 2 ^ (14 - (st.1 + st.2))))).sum
    let byS2S := ((List.range 13).map fun i2 => bSq ((pairs.filter fun st => st.2 = i2 + 1).map fun st => (fMod 25 13 st, 2 ^ (14 - (st.1 + st.2))))).sum
    let oFullNum : ℤ := 4 * (25 * ((totF : ℤ) - byS2F) - 5 * ((totS : ℤ) - byS2S))
    oFullNum = 14342480 ∧ (oFullNum : ℚ) / (4 : ℚ) ^ 14 = 896405 / 16777216 ∧ (0 : ℚ) < (oFullNum : ℚ) / (4 : ℚ) ^ 14 := by
  intro pairs fMod bSq totF totS byS2F byS2S oFullNum
  have hn : oFullNum = 14342480 := by decide
  exact ⟨hn, by rw [hn]; norm_num, by rw [hn]; norm_num⟩

/-- Certified opposite-sign prime separation at `k = 2, d = 1, q = 1/2`: `p = 3 < 0 < p = 5`. -/
theorem p3_p5_k2_d1_prime_separation : k2ModMFoldedO 3 1 (1 / 2) < 0 ∧ (0 : ℚ) < k2ModMFoldedO 5 1 (1 / 2) :=
  ⟨by rw [k2_p3_d1_mod18_eq_neg_34280_203889]; norm_num, k2_p5_d1_mod100_pos.2⟩

end CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase
