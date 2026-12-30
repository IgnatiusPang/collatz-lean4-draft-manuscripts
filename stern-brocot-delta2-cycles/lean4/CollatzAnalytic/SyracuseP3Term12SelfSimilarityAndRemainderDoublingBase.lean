/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseP3AllQBernsteinCertBase
import CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase
/-!
# `p = 3` `Term_(1,2)` Self-Similarity, Remainder Doubling, and Seed Distinction (`SB-741` M1)
Standalone finite-algebra module (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`; zero `MeasureTheory`, zero `Padic`, zero legacy hub imports,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`).
-/
namespace CollatzAnalytic.SyracuseP3Term12SelfSimilarityAndRemainderDoublingBase
noncomputable section
open scoped BigOperators Classical
open CollatzAnalytic.SyracuseP3AllQBernsteinCertBase
open CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase
/-! ## 1. Order of `2` Modulo `3^m`, Operators, and Seeded `p = 3` Chain -/

/-- Exact multiplicative order `orderOf (2 : ZMod (3 ^ m)) = 2 * 3 ^ (m - 1)` for all `m ≥ 1`. -/
theorem orderOf_two_mod_three_pow {m : ℕ} (hm : 1 ≤ m) :
    orderOf (2 : ZMod (3 ^ m)) = 2 * 3 ^ (m - 1) := by
  have hord3 : orderOf (2 : ZMod 3) = 2 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩; exact orderOf_eq_prime (by decide) (by decide)
  have h := ord_two_mod_prime_pow_eq_of_non_wieferich (p := 3) (by decide) (by decide) (by decide) (m - 1)
  rwa [Nat.sub_add_cancel hm, hord3, mul_comm] at h

/-- Exact finite-group `p = 3` Haar inner product on `(ZMod (3 ^ m))ˣ`. -/
def p3Inner3 (m : ℕ) (f g : ℕ → ℝ) : ℝ :=
  (∑ r ∈ Finset.range (3 ^ m), if r % 3 ≠ 0 then f r * g r else 0) / (2 * 3 ^ (m - 1) : ℝ)

/-- Exact finite-group `p = 3` affine correlator masking non-units `((a * r + b) % 3 ^ m) % 3 = 0`. -/
def p3AffineCorr (m a b : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ r ∈ Finset.range (3 ^ m),
    if r % 3 ≠ 0 ∧ ((a * r + b) % 3 ^ m) % 3 ≠ 0 then f r * f ((a * r + b) % 3 ^ m) else 0) /
    (2 * 3 ^ (m - 1) : ℝ)

/-- Exact `SB-741` recursion multiplier `λ_k(q) = 3 (1 - q)² / (1 - q^{2 · 3^k})²`. -/
def p3LambdaK (k : ℕ) (q : ℝ) : ℝ := 3 * (1 - q) ^ 2 / (1 - q ^ (2 * 3 ^ k)) ^ 2

/-- Recursive `p = 3` chain seeded with public `g12Real3` (index `k` lives at level `m = k + 1`). -/
def gP3Seq (q : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0 | 1, r => g12Real3 q r | k + 2, r => kpReal3 (k + 2) q (gP3Seq q (k + 1)) r
@[simp] theorem gP3Seq_one (q : ℝ) : gP3Seq q 1 = g12Real3 q := rfl
@[simp] theorem gP3Seq_two (q : ℝ) : gP3Seq q 2 = g23Real3 q := rfl
@[simp] theorem gP3Seq_three (q : ℝ) : gP3Seq q 3 = g34Real3 q := rfl
/-- Exact lag-`1` shift autocorrelation `⟨g_{k, k+1}, T_{k+1} g_{k, k+1}⟩` via `y ↦ 1 + 4y`. -/
def p3Lag1 (k : ℕ) (q : ℝ) : ℝ := p3AffineCorr (k + 1) 4 1 (gP3Seq q k)
/-- Individual `(s₁, s₂)` mode contribution in the expansion of `p3Lag1 k q` for `k ≥ 2`. -/
def p3PairTerm (k s₁ s₂ : ℕ) (q : ℝ) : ℝ :=
  let M := 3 ^ (k + 1); let g := gP3Seq q (k - 1)
  p3LambdaK k q * q ^ (s₁ + s₂) * ((∑ r ∈ Finset.range M,
    if r % 3 = 1 then
      let z1 := (2 ^ (s₁ + 1) * r) % M; let z2 := (2 ^ (s₂ + 1) * ((4 * r + 1) % M)) % M
      if z1 % 3 = 1 ∧ (z1 / 3) % 3 ≠ 0 ∧ z2 % 3 = 1 ∧ (z2 / 3) % 3 ≠ 0 then
        g (z1 / 3) * g (z2 / 3) else 0 else 0) / (2 * 3 ^ (k - 1) : ℝ))
/-- Exact leading `(s₁, s₂) = (1, 0)` (1-indexed `(2, 1)`) mode term of `p3Lag1 k q`. -/
def p3Term12 (k : ℕ) (q : ℝ) : ℝ := p3PairTerm k 1 0 q
/-- Exact non-leading remainder sum over all `(s₁, s₂) ≠ (1, 0)` with `s₁` odd and `s₂` even. -/
def p3RemK (k : ℕ) (q : ℝ) : ℝ :=
  ∑ s₁ ∈ Finset.range (2 * 3 ^ k), ∑ s₂ ∈ Finset.range (2 * 3 ^ k),
    if s₁ % 2 = 1 ∧ s₂ % 2 = 0 ∧ ¬(s₁ = 1 ∧ s₂ = 0) then p3PairTerm k s₁ s₂ q else 0
/-- Exact total positive weight `W_rem(k, q)` of the non-leading `(s₁, s₂)` remainder pairs. -/
def p3WRem (k : ℕ) (q : ℝ) : ℝ :=
  p3LambdaK k q * ∑ s₁ ∈ Finset.range (2 * 3 ^ k), ∑ s₂ ∈ Finset.range (2 * 3 ^ k),
    if s₁ % 2 = 1 ∧ s₂ % 2 = 0 ∧ ¬(s₁ = 1 ∧ s₂ = 0) then q ^ (s₁ + s₂) else 0
/-- Contrast `K_3`-seeded level-`2` shell `K_3(H_1^{(1)}) - H_1^{(1)}` (distinct from `g12Real3`). -/
def g12KpReal3 (q : ℝ) (r : ℕ) : ℝ := kpReal3 1 q (h1Real3 1 q) r - h1Real3 1 q (r % 3)
/-- Next iterate `K_3(g12KpReal3)` on `(ZMod 27)ˣ`. -/
def g23KpReal3 (q : ℝ) (r : ℕ) : ℝ := kpReal3 2 q (g12KpReal3 q) r

/-! ## 2. Shift Formula and Modular-Arithmetic Helpers -/

/-- Exact arithmetic match for `shift_3_1_2`: `shiftQuot 3 2 = 1`, `y ↦ (1 + 4y) mod 3^m`,
`3(1 + 4y) + 1 = 4(3y + 1)`, and unit filter `y % 3 ≠ 2`. -/
theorem shift_3_1_2_formula (m y : ℕ) (hm : 1 ≤ m) :
    ((2 ^ 2 - 1) / 3 + 2 ^ 2 * y) % 3 ^ m = (1 + 4 * y) % 3 ^ m ∧
    3 * (1 + 4 * y) + 1 = 4 * (3 * y + 1) ∧
    (((1 + 4 * y) % 3 ^ m) % 3 ≠ 0 ↔ y % 3 ≠ 2) :=
  ⟨by norm_num, by ring, by rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; omega⟩

private lemma kpReal3_mod (m : ℕ) (q : ℝ) (f : ℕ → ℝ) (r : ℕ) :
    kpReal3 m q f (r % 3 ^ (m + 1)) = kpReal3 m q f r := by
  unfold kpReal3; dsimp only; congr 1; exact Finset.sum_congr rfl fun s _ => by
    simp only [show (2 ^ (s + 1) * (r % 3 ^ (m + 1))) % 3 ^ (m + 1) = (2 ^ (s + 1) * r) % 3 ^ (m + 1) by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]]
private lemma h1Real3_mod (m : ℕ) (q : ℝ) (r : ℕ) : h1Real3 m q (r % 3 ^ m) = h1Real3 m q r := by
  unfold h1Real3; dsimp only; congr 1; exact Finset.sum_congr rfl fun _ _ => by rw [ZMod.natCast_mod]
private lemma pow3_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with | zero => decide | succ _ ih => rw [pow_succ, Nat.mul_mod, ih]
private lemma two_mul_inv2_mod {M : ℕ} (hM : 3 ≤ M) (hodd : M % 2 = 1) : (2 * ((M + 1) / 2)) % M = 1 := by
  rw [show 2 * ((M + 1) / 2) = M + 1 by omega, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
private lemma pow_two_mod_three (n : ℕ) : (2 ^ n) % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with | zero => decide | succ _ ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega
private lemma z_mod_three_of_unit (m s r : ℕ) (hm : 1 ≤ m) :
    ((2 ^ (s + 1) * r) % 3 ^ m) % 3 = 1 ↔ (r % 3 = 1 ∧ s % 2 = 1) ∨ (r % 3 = 2 ∧ s % 2 = 0) := by
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)), Nat.mul_mod, pow_two_mod_three]
  by_cases he : (s + 1) % 2 = 0 <;> simp [he] <;> omega
private lemma sum_range_shift_mul {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (f g : ℕ → ℝ)
    (hshift : ∀ s < n - 1, f s = c * g (s + 1)) (hf0 : f (n - 1) = 0) (hg0 : g 0 = 0) :
    ∑ s ∈ Finset.range n, f s = c * ∑ t ∈ Finset.range n, g t := by
  rw [show ∑ s ∈ Finset.range n, f s = ∑ s ∈ Finset.range (n - 1), f s by conv_lhs => rw [← Nat.sub_add_cancel hn, Finset.sum_range_succ, hf0, add_zero],
      show ∑ t ∈ Finset.range n, g t = ∑ s ∈ Finset.range (n - 1), g (s + 1) by conv_lhs => rw [← Nat.sub_add_cancel hn, Finset.sum_range_succ', hg0, add_zero], Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs => hshift s (Finset.mem_range.mp hs)
private lemma sum_split_pair_10 {dm : ℕ} (hdm : 2 ≤ dm) (F : ℕ → ℕ → ℝ) :
    (∑ s₁ ∈ Finset.range dm, ∑ s₂ ∈ Finset.range dm, if s₁ % 2 = 1 ∧ s₂ % 2 = 0 then F s₁ s₂ else 0) =
      F 1 0 + ∑ s₁ ∈ Finset.range dm, ∑ s₂ ∈ Finset.range dm, if s₁ % 2 = 1 ∧ s₂ % 2 = 0 ∧ ¬(s₁ = 1 ∧ s₂ = 0) then F s₁ s₂ else 0 := by
  have hd : (∑ s₁ ∈ Finset.range dm, ∑ s₂ ∈ Finset.range dm, if s₁ % 2 = 1 ∧ s₂ % 2 = 0 then F s₁ s₂ else 0) -
      (∑ s₁ ∈ Finset.range dm, ∑ s₂ ∈ Finset.range dm, if s₁ % 2 = 1 ∧ s₂ % 2 = 0 ∧ ¬(s₁ = 1 ∧ s₂ = 0) then F s₁ s₂ else 0) = F 1 0 := by
    rw [← Finset.sum_sub_distrib]; trans ∑ s₁ ∈ Finset.range dm, if s₁ = 1 then F 1 0 else 0
    · refine Finset.sum_congr rfl fun s₁ _ => ?_; rw [← Finset.sum_sub_distrib]
      by_cases hs1 : s₁ = 1
      · subst hs1; trans ∑ s₂ ∈ Finset.range dm, if s₂ = 0 then F 1 0 else 0
        · exact Finset.sum_congr rfl fun s₂ _ => by by_cases hs2 : s₂ = 0 <;> [subst hs2; skip] <;> simp_all
        · simp [Finset.mem_range.mpr (by omega : 0 < dm)]
      · simp [hs1]
    · simp [Finset.mem_range.mpr (by omega : 1 < dm)]
  linarith
private lemma pow3_ge3 {k : ℕ} (hk : 1 ≤ k) : 3 ≤ 3 ^ k := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
private lemma sum_range_double_bij {k : ℕ} (hk : 1 ≤ k) (F G : ℕ → ℝ) (hstep : ∀ y, y % 3 = 1 → F y = G ((2 * y) % 3 ^ k)) :
    ∑ y ∈ Finset.range (3 ^ k), (if y % 3 = 1 then F y else 0) = ∑ z ∈ Finset.range (3 ^ k), (if z % 3 = 2 then G z else 0) := by
  set N := 3 ^ k; set a := (N + 1) / 2; have hNpos : 0 < N := pow_pos (by decide) k
  have hinv2 : (2 * a) % N = 1 := two_mul_inv2_mod (pow3_ge3 hk) (pow3_mod_two k)
  exact Finset.sum_nbij' (fun y => (2 * y) % N) (fun z => (a * z) % N)
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hNpos)) (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hNpos))
    (fun y hy => by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, mul_comm a 2, Nat.mul_mod, hinv2, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hy)])
    (fun z hz => by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod, hinv2, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hz)])
    (fun y _ => by
      have hz3 : ((2 * y) % N) % 3 = 2 ↔ y % 3 = 1 := by rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; omega
      simp only [hz3]; split_ifs with hy1 <;> [exact hstep y hy1; rfl])
private lemma p3AffineCorr_filter_eq {k a b c : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) (hiff : ∀ r, (r % 3 ≠ 0 ∧ (a * r + b) % 3 ≠ 0) ↔ r % 3 = c) :
    p3AffineCorr k a b f = (∑ r ∈ Finset.range (3 ^ k), if r % 3 = c then f r * f ((a * r + b) % 3 ^ k) else 0) / (2 * 3 ^ (k - 1) : ℝ) := by
  unfold p3AffineCorr; congr 1; refine Finset.sum_congr rfl fun r _ => ?_
  have hm : ((a * r + b) % 3 ^ k) % 3 = (a * r + b) % 3 := Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))
  simp only [hm, hiff r]
private lemma zmod_two_isUnit_pow3 (m : ℕ) : IsUnit (2 : ZMod (3 ^ m)) :=
  (ZMod.isUnit_iff_coprime 2 (3 ^ m)).mpr ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr fun hd => by have := (by decide : Nat.Prime 2).dvd_of_dvd_pow hd; omega)

/-! ## 3. All-`k`, All-`q` Doubling Identities (`g(2y) = q⁻¹ g(y)` on `y % 3 = 1`) -/

/-- Exact doubling identity for `kpReal3` for all `m ≥ 1`, `f`, `q ≠ 0`, and `y % 3 = 1`. -/
theorem kpReal3_doubling_eq_inv_q_mul {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℝ)
    {q : ℝ} (hq : q ≠ 0) {y : ℕ} (hy : y % 3 = 1) :
    kpReal3 m q f ((2 * y) % 3 ^ (m + 1)) = q⁻¹ * kpReal3 m q f y := by
  rw [kpReal3_mod]; unfold kpReal3; dsimp only
  set M := 3 ^ (m + 1); set om := orderOf (2 : ZMod M)
  have : NeZero M := ⟨(pow_pos (by decide) (m + 1)).ne'⟩
  have hom_pos : 1 ≤ om := by
    rw [show om = 2 * 3 ^ m from orderOf_two_mod_three_pow (by omega)]; exact Nat.mul_pos (by decide) (pow_pos (by decide) m)
  rw [mul_left_comm q⁻¹]; congr 1; refine sum_range_shift_mul hom_pos q⁻¹ _ _ (fun s _ => ?_) ?_ ?_
  · rw [show (2 ^ (s + 1) * (2 * y)) % M = (2 ^ (s + 1 + 1) * y) % M by congr 1; ring]
    split_ifs <;> [ (rw [pow_succ]; field_simp [hq]; ring); simp ]
  · have hz : (2 ^ (om - 1 + 1) * (2 * y)) % M = (2 * y) % M := by
      rw [Nat.sub_add_cancel hom_pos]
      simpa only [ZMod.val_natCast] using congrArg ZMod.val
        (show ((2 ^ om * (2 * y) : ℕ) : ZMod M) = ((2 * y : ℕ) : ZMod M) by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_orderOf_eq_one, one_mul])
    rw [hz, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; simp [show (2 * y) % 3 ≠ 1 by omega]
  · rw [show (2 ^ (0 + 1) * y) % M = (2 * y) % M by norm_num, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
    simp [show (2 * y) % 3 ≠ 1 by omega]

/-- Exact doubling identity for `h1Real3` for all `m ≥ 1`, `q ≠ 0`, and `y % 3 = 1`. -/
theorem h1Real3_doubling_eq_inv_q_mul {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : q ≠ 0) {y : ℕ} (hy : y % 3 = 1) :
    h1Real3 m q ((2 * y) % 3 ^ m) = q⁻¹ * h1Real3 m q y := by
  rw [h1Real3_mod]; unfold h1Real3; dsimp only
  set M := 3 ^ m; set om := orderOf (2 : ZMod M); have hM3 : 3 ≤ M := pow3_ge3 hm
  have : NeZero M := ⟨by omega⟩; have : Fact (1 < M) := ⟨by omega⟩
  have hom_pos : 1 ≤ om := by
    rw [show om = 2 * 3 ^ (m - 1) from orderOf_two_mod_three_pow hm]; exact Nat.mul_pos (by decide) (pow_pos (by decide) (m - 1))
  have h2u : IsUnit (2 : ZMod M) := zmod_two_isUnit_pow3 m
  have hinv_ne : (2 : ZMod M)⁻¹ ≠ (y : ZMod M) := fun heq => by
    have hmul := congrArg (fun x : ZMod M => (2 : ZMod M) * x) heq
    rw [ZMod.mul_inv_of_unit _ h2u] at hmul
    have hmod := congrArg (fun z : ZMod M => z.val % 3) hmul.symm
    rw [show ((2 : ZMod M) * (y : ZMod M)) = ((2 * y : ℕ) : ZMod M) by push_cast; rfl,
      ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)), ZMod.val_one] at hmod; omega
  have hinv_pow_om : ((2 : ZMod M)⁻¹) ^ om = 1 := by
    have h1 : ((2 : ZMod M)⁻¹) ^ om * (2 : ZMod M) ^ om = 1 := by rw [← mul_pow, ZMod.inv_mul_of_unit _ h2u, one_pow]
    rwa [pow_orderOf_eq_one, mul_one] at h1
  rw [mul_left_comm q⁻¹]; congr 1
  refine sum_range_shift_mul hom_pos q⁻¹ _ _ (fun s _ => ?_) ?_ (by simp [hinv_ne])
  · have heq : (((2 : ZMod M)⁻¹) ^ (s + 1) = ((2 * y : ℕ) : ZMod M)) ↔ (((2 : ZMod M)⁻¹) ^ (s + 1 + 1) = (y : ZMod M)) :=
      ⟨fun h => by rw [pow_succ, h, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ZMod M), mul_assoc, ZMod.mul_inv_of_unit _ h2u, mul_one],
       fun h => by
          have hm2 := congrArg (fun x : ZMod M => (2 : ZMod M) * x) h
          rw [pow_succ, mul_comm _ (2 : ZMod M)⁻¹, ← mul_assoc, ZMod.mul_inv_of_unit _ h2u, one_mul] at hm2
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm2⟩
    simp only [heq]; split_ifs <;> [ (rw [pow_succ]; field_simp [hq]); simp ]
  · exact ite_eq_right fun h => by
      rw [Nat.sub_add_cancel hom_pos, hinv_pow_om] at h
      have hm2 := congrArg (fun x : ZMod M => (2 : ZMod M)⁻¹ * x) h
      rw [mul_one, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, ZMod.inv_mul_of_unit _ h2u, one_mul] at hm2
      exact hinv_ne hm2

/-- Exact doubling identity for the seeded `gP3Seq` chain for all `k ≥ 1`, `q ≠ 0`, `y % 3 = 1`. -/
theorem gP3Seq_doubling_eq_inv_q_mul {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq : q ≠ 0) {y : ℕ} (hy : y % 3 = 1) :
    gP3Seq q k ((2 * y) % 3 ^ (k + 1)) = q⁻¹ * gP3Seq q k y := by
  cases k with | zero => omega | succ k' => cases k' with
    | zero =>
      simp only [gP3Seq, g12Real3]
      rw [h1Real3_doubling_eq_inv_q_mul (by decide) hq hy, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 3 ^ 2),
        show (2 * y) % 3 = (2 * (y % 3)) % 3 ^ 1 by omega, h1Real3_doubling_eq_inv_q_mul (by decide) hq (by omega)]; ring
    | succ _ => exact kpReal3_doubling_eq_inv_q_mul (by omega) _ hq hy

/-! ## 4. `Term_(1,2)` Self-Similarity Recursion and Full Pair-Sum Decomposition -/

/-- Exact self-similarity recursion `Term_(1,2)(k, q) = λ_k(q) · Lag_1(k - 1, q)` for all `k ≥ 2`. -/
theorem p3Term12_eq_lambda_mul_lag1_prev {k : ℕ} (hk : 2 ≤ k) {q : ℝ} (hq : q ≠ 0) :
    p3Term12 k q = p3LambdaK k q * p3Lag1 (k - 1) q := by
  unfold p3Term12 p3PairTerm p3Lag1; dsimp only
  set N := 3 ^ k; set M := 3 ^ (k + 1); set inv2M := (M + 1) / 2
  have hMN : M = 3 * N := by dsimp [M, N]; rw [pow_succ']
  have hNpos : 0 < N := pow_pos (by decide) k; have hMpos : 0 < M := by omega
  have h3N : 3 ∣ N := dvd_pow_self 3 (by omega); have h3M : 3 ∣ M := by rw [hMN]; exact dvd_mul_right 3 N
  have hNeq : 3 ^ (k - 1 + 1) = N := by rw [Nat.sub_add_cancel (by omega)]
  rw [p3AffineCorr_filter_eq (c := 1) (by omega) _ (fun _ => by omega), hNeq, Nat.add_sub_cancel,
    mul_assoc, pow_one, mul_div_assoc']; congr 1; congr 1
  have h2invM : (2 * inv2M) % M = 1 := two_mul_inv2_mod (pow3_ge3 (by omega)) (pow3_mod_two (k + 1))
  have h4invM : (4 * (inv2M * inv2M)) % M = 1 := by
    rw [show 4 * (inv2M * inv2M) = (2 * inv2M) * (2 * inv2M) by ring, Nat.mul_mod, h2invM]
    exact Nat.mod_eq_of_lt (by have := pow3_ge3 (k := k + 1) (by omega); omega)
  have hbw : ∀ u < N, (4 * ((inv2M * inv2M * (3 * u + 1)) % M)) % M = 3 * u + 1 := fun u huN => by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show 4 * (inv2M * inv2M * (3 * u + 1)) = (4 * (inv2M * inv2M)) * (3 * u + 1) by ring,
      Nat.mul_mod, h4invM, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hstep1 :
      ∑ r ∈ Finset.range M, (if r % 3 = 1 then
        let z1 := (2 ^ 2 * r) % M; let z2 := (2 ^ 1 * ((4 * r + 1) % M)) % M
        if z1 % 3 = 1 ∧ (z1 / 3) % 3 ≠ 0 ∧ z2 % 3 = 1 ∧ (z2 / 3) % 3 ≠ 0 then
          gP3Seq q (k - 1) (z1 / 3) * gP3Seq q (k - 1) (z2 / 3) else 0 else 0) =
      ∑ u ∈ Finset.range N, (if u % 3 = 2 then gP3Seq q (k - 1) u * gP3Seq q (k - 1) ((2 * u + 1) % N) else 0) := by
    trans ∑ r ∈ Finset.range M with r % 3 = 1,
        (let u := ((4 * r) % M) / 3
         if u % 3 = 2 then gP3Seq q (k - 1) u * gP3Seq q (k - 1) ((2 * u + 1) % N) else 0)
    · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => ?_; by_cases hr1 : r % 3 = 1
      · simp only [hr1, ↓reduceIte]; have hz1_3 : ((4 * r) % M) % 3 = 1 := by rw [Nat.mod_mod_of_dvd _ h3M]; omega
        set u := ((4 * r) % M) / 3
        have hz2_eq : (2 ^ 1 * ((4 * r + 1) % M)) % M = (3 * (2 * u + 1) + 1) % M := by
          rw [pow_one, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, show 2 * (4 * r + 1) = 2 * (4 * r) + 2 by ring]
          calc (2 * (4 * r) + 2) % M = (2 * ((4 * r) % M) + 2) % M := by simp only [Nat.add_mod, Nat.mul_mod 2, Nat.mod_mod]
            _ = (3 * (2 * u + 1) + 1) % M := by rw [show (4 * r) % M = 3 * u + 1 by omega]; congr 1; ring
        have hz2_div : ((3 * (2 * u + 1) + 1) % M) / 3 = (2 * u + 1) % N := by
          have hq_eq : 3 * (2 * u + 1) + 1 = M * ((2 * u + 1) / N) + (3 * ((2 * u + 1) % N) + 1) := by rw [hMN]; linarith [Nat.div_add_mod (2 * u + 1) N]
          rw [hq_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [hMN]; have := Nat.mod_lt (2 * u + 1) hNpos; omega)]; omega
        have hz2_3 : (3 * (2 * u + 1) + 1) % M % 3 = 1 := by rw [Nat.mod_mod_of_dvd _ h3M]; omega
        rw [show (2 ^ 2 * r) % M = (4 * r) % M by norm_num, hz2_eq, hz2_div]; simp only [hz1_3, hz2_3, true_and]
        have hu_iff : (u % 3 ≠ 0 ∧ (2 * u + 1) % N % 3 ≠ 0) ↔ u % 3 = 2 := by rw [Nat.mod_mod_of_dvd _ h3N]; omega
        change (if u % 3 ≠ 0 ∧ (2 * u + 1) % N % 3 ≠ 0 then _ else 0) = _; simp only [hu_iff]; rfl
      · simp [hr1]
    · refine Finset.sum_nbij' (fun r => ((4 * r) % M) / 3) (fun u => (inv2M * inv2M * (3 * u + 1)) % M)
        (fun r _ => Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [mul_comm N 3, ← hMN]; exact Nat.mod_lt _ hMpos)))
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hMpos), by
          have hb : (4 * ((inv2M * inv2M * (3 * u + 1)) % M)) % 3 = 1 := by rw [← Nat.mod_mod_of_dvd _ h3M, hbw u (Finset.mem_range.mp hu)]; omega
          omega⟩)
        (fun r hr => by
          rcases Finset.mem_filter.mp hr with ⟨hrM, hr1⟩
          have hz1_3 : ((4 * r) % M) % 3 = 1 := by rw [Nat.mod_mod_of_dvd _ h3M]; omega
          rw [show 3 * (((4 * r) % M) / 3) + 1 = (4 * r) % M by omega, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
            show inv2M * inv2M * (4 * r) = (4 * (inv2M * inv2M)) * r by ring, Nat.mul_mod, h4invM, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hrM)])
        (fun u hu => by rw [hbw u (Finset.mem_range.mp hu)]; omega) (fun _ _ => rfl)
  rw [hstep1, show q * ∑ u ∈ Finset.range N, (if u % 3 = 2 then gP3Seq q (k - 1) u * gP3Seq q (k - 1) ((2 * u + 1) % N) else 0) =
    ∑ u ∈ Finset.range N, (if u % 3 = 2 then q * (gP3Seq q (k - 1) u * gP3Seq q (k - 1) ((2 * u + 1) % N)) else 0) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring]; symm
  exact sum_range_double_bij (k := k) (by omega)
    (fun y => gP3Seq q (k - 1) y * gP3Seq q (k - 1) ((4 * y + 1) % N))
    (fun u => q * (gP3Seq q (k - 1) u * gP3Seq q (k - 1) ((2 * u + 1) % N))) fun y hy1 => by
    have hdoub : gP3Seq q (k - 1) ((2 * y) % N) = q⁻¹ * gP3Seq q (k - 1) y := by
      rw [show N = 3 ^ ((k - 1) + 1) from hNeq.symm]; exact gP3Seq_doubling_eq_inv_q_mul (by omega) hq hy1
    rw [hdoub, show (2 * ((2 * y) % N) + 1) % N = (4 * y + 1) % N by
      rw [Nat.add_mod, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]; congr 1; ring]; field_simp [hq]

/-- Exact full pair-sum decomposition `Lag_1(k, q) = Term_(1,2)(k, q) + Rem_k(k, q)` for `k ≥ 2`. -/
theorem p3Lag1_eq_term12_add_rem {k : ℕ} (hk : 2 ≤ k) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    p3Lag1 k q = p3Term12 k q + p3RemK k q := by
  set M := 3 ^ (k + 1); set dm := 2 * 3 ^ k
  have h3M : 3 ∣ M := dvd_pow_self 3 (by omega)
  have hom : orderOf (2 : ZMod M) = dm := orderOf_two_mod_three_pow (by omega)
  have hgk : gP3Seq q k = kpReal3 k q (gP3Seq q (k - 1)) := by
    cases k with | zero => omega | succ k' => cases k' with | zero => omega | succ _ => rfl
  have h1mqd : 1 - q ^ dm ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by dsimp [dm]; positivity))).ne'
  have hfull : p3Lag1 k q = ∑ s₁ ∈ Finset.range dm, ∑ s₂ ∈ Finset.range dm,
      if s₁ % 2 = 1 ∧ s₂ % 2 = 0 then p3PairTerm k s₁ s₂ q else 0 := by
    unfold p3Lag1; rw [p3AffineCorr_filter_eq (c := 1) (by omega) _ (fun _ => by omega), hgk]
    have hcoeff : (3 * (1 - q) / (1 - q ^ dm)) ^ 2 / (2 * 3 ^ k : ℝ) = p3LambdaK k q / (2 * 3 ^ (k - 1) : ℝ) := by
      unfold p3LambdaK; change _ = 3 * (1 - q) ^ 2 / (1 - q ^ dm) ^ 2 / _
      rw [show (3 ^ k : ℝ) = 3 * 3 ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; field_simp [h1mqd]
    have hpair_prod : ∀ r, r % 3 = 1 → ∀ s₁ s₂,
        (if (2 ^ (s₁ + 1) * r) % M % 3 = 1 ∧ (2 ^ (s₁ + 1) * r) % M / 3 % 3 ≠ 0 then
            q ^ s₁ * gP3Seq q (k - 1) ((2 ^ (s₁ + 1) * r) % M / 3) else 0) *
        (if (2 ^ (s₂ + 1) * ((4 * r + 1) % M)) % M % 3 = 1 ∧ (2 ^ (s₂ + 1) * ((4 * r + 1) % M)) % M / 3 % 3 ≠ 0 then
            q ^ s₂ * gP3Seq q (k - 1) ((2 ^ (s₂ + 1) * ((4 * r + 1) % M)) % M / 3) else 0) =
        if s₁ % 2 = 1 ∧ s₂ % 2 = 0 then q ^ (s₁ + s₂) *
          (let z1 := (2 ^ (s₁ + 1) * r) % M; let z2 := (2 ^ (s₂ + 1) * ((4 * r + 1) % M)) % M
           if z1 % 3 = 1 ∧ (z1 / 3) % 3 ≠ 0 ∧ z2 % 3 = 1 ∧ (z2 / 3) % 3 ≠ 0 then
             gP3Seq q (k - 1) (z1 / 3) * gP3Seq q (k - 1) (z2 / 3) else 0) else 0 := fun r hr1 s₁ s₂ => by
      have hz1_p := z_mod_three_of_unit (k + 1) s₁ r (by omega); have hz2_p := z_mod_three_of_unit (k + 1) s₂ ((4 * r + 1) % M) (by omega)
      have h4r2 : ((4 * r + 1) % M) % 3 = 2 := by rw [Nat.mod_mod_of_dvd _ h3M]; omega
      set p1a := (2 ^ (s₁ + 1) * r) % M % 3 = 1; set p1b := (2 ^ (s₁ + 1) * r) % M / 3 % 3 ≠ 0
      set p2a := (2 ^ (s₂ + 1) * ((4 * r + 1) % M)) % M % 3 = 1; set p2b := (2 ^ (s₂ + 1) * ((4 * r + 1) % M)) % M / 3 % 3 ≠ 0
      have hz1_iff : p1a ↔ s₁ % 2 = 1 := by rw [hz1_p]; omega
      have hz2_iff : p2a ↔ s₂ % 2 = 0 := by rw [hz2_p]; omega
      dsimp only; by_cases h1 : s₁ % 2 = 1 <;> by_cases h2 : s₂ % 2 = 0
      · rw [ite_eq_left (c := s₁ % 2 = 1 ∧ s₂ % 2 = 0) ⟨h1, h2⟩]; by_cases c1 : p1a ∧ p1b <;> by_cases c2 : p2a ∧ p2b
        · rw [ite_eq_left (c := p1a ∧ p1b) c1, ite_eq_left (c := p2a ∧ p2b) c2, ite_eq_left (c := p1a ∧ p1b ∧ p2a ∧ p2b) ⟨c1.1, c1.2, c2.1, c2.2⟩, pow_add]; ring
        · rw [ite_eq_left (c := p1a ∧ p1b) c1, ite_eq_right (c := p2a ∧ p2b) c2, ite_eq_right (c := p1a ∧ p1b ∧ p2a ∧ p2b) (fun h => c2 ⟨h.2.2.1, h.2.2.2⟩), mul_zero, mul_zero]
        · rw [ite_eq_right (c := p1a ∧ p1b) c1, ite_eq_right (c := p1a ∧ p1b ∧ p2a ∧ p2b) (fun h => c1 ⟨h.1, h.2.1⟩), zero_mul, mul_zero]
        · rw [ite_eq_right (c := p1a ∧ p1b) c1, ite_eq_right (c := p1a ∧ p1b ∧ p2a ∧ p2b) (fun h => c1 ⟨h.1, h.2.1⟩), zero_mul, mul_zero]
      · rw [ite_eq_right (c := s₁ % 2 = 1 ∧ s₂ % 2 = 0) (fun h => h2 h.2), ite_eq_right (c := p2a ∧ p2b) (fun hp => h2 (hz2_iff.mp hp.1)), mul_zero]
      · rw [ite_eq_right (c := s₁ % 2 = 1 ∧ s₂ % 2 = 0) (fun h => h1 h.1), ite_eq_right (c := p1a ∧ p1b) (fun hp => h1 (hz1_iff.mp hp.1)), zero_mul]
      · rw [ite_eq_right (c := s₁ % 2 = 1 ∧ s₂ % 2 = 0) (fun h => h1 h.1), ite_eq_right (c := p1a ∧ p1b) (fun hp => h1 (hz1_iff.mp hp.1)), zero_mul]
    have hsum : ∑ r ∈ Finset.range M, (if r % 3 = 1 then
          kpReal3 k q (gP3Seq q (k - 1)) r * kpReal3 k q (gP3Seq q (k - 1)) ((4 * r + 1) % M) else 0) =
        (3 * (1 - q) / (1 - q ^ dm)) ^ 2 * ∑ s₁ ∈ Finset.range dm, ∑ s₂ ∈ Finset.range dm,
          if s₁ % 2 = 1 ∧ s₂ % 2 = 0 then q ^ (s₁ + s₂) * ∑ r ∈ Finset.range M,
            if r % 3 = 1 then
              let z1 := (2 ^ (s₁ + 1) * r) % M; let z2 := (2 ^ (s₂ + 1) * ((4 * r + 1) % M)) % M
              if z1 % 3 = 1 ∧ (z1 / 3) % 3 ≠ 0 ∧ z2 % 3 = 1 ∧ (z2 / 3) % 3 ≠ 0 then
                gP3Seq q (k - 1) (z1 / 3) * gP3Seq q (k - 1) (z2 / 3) else 0 else 0 else 0 := by
      trans ∑ r ∈ Finset.range M, (3 * (1 - q) / (1 - q ^ dm)) ^ 2 *
          ∑ s₁ ∈ Finset.range dm, ∑ s₂ ∈ Finset.range dm,
            if r % 3 = 1 ∧ s₁ % 2 = 1 ∧ s₂ % 2 = 0 then q ^ (s₁ + s₂) *
              (let z1 := (2 ^ (s₁ + 1) * r) % M; let z2 := (2 ^ (s₂ + 1) * ((4 * r + 1) % M)) % M
               if z1 % 3 = 1 ∧ (z1 / 3) % 3 ≠ 0 ∧ z2 % 3 = 1 ∧ (z2 / 3) % 3 ≠ 0 then
                 gP3Seq q (k - 1) (z1 / 3) * gP3Seq q (k - 1) (z2 / 3) else 0) else 0
      · refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr1 : r % 3 = 1
        · simp only [hr1, true_and, ↓reduceIte]; unfold kpReal3; dsimp only; rw [hom]
          have hsq : ∀ (a x y : ℝ), (a * x) * (a * y) = a ^ 2 * (x * y) := fun _ _ _ => by ring
          rw [hsq]; congr 1; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s₁ _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s₂ _ => hpair_prod r hr1 s₁ s₂
        · simp [hr1]
      · rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₂ _ => ?_
        by_cases hp : s₁ % 2 = 1 ∧ s₂ % 2 = 0
        · simp only [hp, and_true, ↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        · simp [hp]
    rw [Nat.add_sub_cancel, hsum, mul_div_right_comm, hcoeff, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> [unfold p3PairTerm; skip] <;> ring
  rw [hfull]; exact sum_split_pair_10 (by dsimp [dm]; have := pow_pos (by decide : 0 < 3) k; omega) (fun s₁ s₂ => p3PairTerm k s₁ s₂ q)

/-! ## 5. Weight Closed Form, Positivity, Strict Monotonicity, and Asymptotic Limit -/

/-- Exact closed form `W_rem(k, q) / λ_k(q) = q * (((1 - q^{2 · 3^k}) / (1 - q²))² - 1)`. -/
theorem p3WRem_div_lambda_eq_closed_form (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    p3WRem k q / p3LambdaK k q = q * (((1 - q ^ (2 * 3 ^ k)) / (1 - q ^ 2)) ^ 2 - 1) := by
  set n := 3 ^ k; set dm := 2 * n
  have h1mq2 : 1 - q ^ 2 ≠ 0 := by nlinarith
  have h1mqd : 1 - q ^ dm ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by change 2 * 3 ^ k ≠ 0; positivity))).ne'
  have hlam_pos : 0 < p3LambdaK k q := by
    unfold p3LambdaK; change 0 < 3 * (1 - q) ^ 2 / (1 - q ^ dm) ^ 2
    exact div_pos (mul_pos (by norm_num) (pow_pos (by linarith) 2)) (sq_pos_of_ne_zero h1mqd)
  unfold p3WRem; rw [mul_div_cancel_left₀ _ hlam_pos.ne']
  have hdm2 : 2 ≤ dm := by have := pow_pos (by decide : 0 < 3) k; omega
  have hsp := sum_split_pair_10 hdm2 (fun s₁ s₂ => q ^ (s₁ + s₂))
  have hodd : ∑ s₁ ∈ Finset.range dm, (if s₁ % 2 = 1 then q ^ s₁ else 0) = q * ∑ j ∈ Finset.range n, (q ^ 2) ^ j := by
    rw [← Finset.sum_filter, Finset.mul_sum]; exact (Finset.sum_nbij' (fun j => 2 * j + 1) (fun s => s / 2)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by omega⟩)
      (fun s hs => Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hs).1; omega))
      (fun j _ => by omega) (fun s hs => by have := (Finset.mem_filter.mp hs).2; omega) (fun j _ => by rw [← pow_mul, mul_comm 2 j, ← pow_succ'])).symm
  have heven : ∑ s₂ ∈ Finset.range dm, (if s₂ % 2 = 0 then q ^ s₂ else 0) = ∑ j ∈ Finset.range n, (q ^ 2) ^ j := by
    rw [← Finset.sum_filter]; exact (Finset.sum_nbij' (fun j => 2 * j) (fun s => s / 2)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by omega⟩)
      (fun s hs => Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hs).1; omega))
      (fun j _ => by omega) (fun s hs => by have := (Finset.mem_filter.mp hs).2; omega) (fun j _ => by rw [← pow_mul])).symm
  have hfact : (∑ s₁ ∈ Finset.range dm, ∑ s₂ ∈ Finset.range dm, if s₁ % 2 = 1 ∧ s₂ % 2 = 0 then q ^ (s₁ + s₂) else 0) =
      (∑ s₁ ∈ Finset.range dm, if s₁ % 2 = 1 then q ^ s₁ else 0) * (∑ s₂ ∈ Finset.range dm, if s₂ % 2 = 0 then q ^ s₂ else 0) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₂ _ => ?_
    by_cases h1 : s₁ % 2 = 1 <;> by_cases h2 : s₂ % 2 = 0 <;> simp [h1, h2, pow_add]
  have htot : (∑ s₁ ∈ Finset.range dm, ∑ s₂ ∈ Finset.range dm, if s₁ % 2 = 1 ∧ s₂ % 2 = 0 then q ^ (s₁ + s₂) else 0) = q * ((1 - q ^ dm) / (1 - q ^ 2)) ^ 2 := by
    rw [hfact, hodd, heven, geom_sum_eq (by nlinarith : q ^ 2 ≠ 1), ← pow_mul]
    have hq2m1 : q ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [h1mq2, hq2m1]; ring
  rw [hsp] at htot; have h1 : q ^ (1 + 0) = q := by norm_num
  change ∑ s₁ ∈ Finset.range dm, ∑ s₂ ∈ Finset.range dm,
    (if s₁ % 2 = 1 ∧ s₂ % 2 = 0 ∧ ¬(s₁ = 1 ∧ s₂ = 0) then q ^ (s₁ + s₂) else 0) =
    q * (((1 - q ^ dm) / (1 - q ^ 2)) ^ 2 - 1); linarith

/-- Strict positivity and strict monotonicity of `W_rem(k, q) / λ_k(q)` on `(0, 1)` for `k ≥ 1`. -/
theorem p3WRem_div_lambda_pos_and_strictMono_q {k : ℕ} (hk : 1 ≤ k) :
    (∀ q ∈ Set.Ioo (0 : ℝ) 1, 0 < p3WRem k q / p3LambdaK k q) ∧
    StrictMonoOn (fun q => p3WRem k q / p3LambdaK k q) (Set.Ioo (0 : ℝ) 1) := by
  have hdm : 4 ≤ 2 * 3 ^ k := le_trans (by decide : 4 ≤ 2 * 3 ^ 1) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hk))
  have hsum_eq : ∀ q ∈ Set.Ioo (0 : ℝ) 1, p3WRem k q / p3LambdaK k q =
      ∑ s₁ ∈ Finset.range (2 * 3 ^ k), ∑ s₂ ∈ Finset.range (2 * 3 ^ k),
        if s₁ % 2 = 1 ∧ s₂ % 2 = 0 ∧ ¬(s₁ = 1 ∧ s₂ = 0) then q ^ (s₁ + s₂) else 0 := fun q ⟨hq0, hq1⟩ => by
    unfold p3WRem; have h1mqd : 1 - q ^ (2 * 3 ^ k) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).ne'
    exact mul_div_cancel_left₀ _ (div_pos (mul_pos (by norm_num) (pow_pos (by linarith) 2)) (sq_pos_of_ne_zero h1mqd)).ne'
  refine ⟨fun q hq => by
    rw [hsum_eq q hq]; exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact pow_nonneg hq.1.le _; exact le_rfl)
      ⟨3, Finset.mem_range.mpr (by omega), Finset.sum_pos' (fun _ _ => by split_ifs; exact pow_nonneg hq.1.le _; exact le_rfl)
        ⟨0, Finset.mem_range.mpr (by omega), by simp [pow_pos hq.1 3]⟩⟩,
    fun a ha b hb hab => by
      dsimp only; rw [hsum_eq a ha, hsum_eq b hb]
      exact Finset.sum_lt_sum (fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs; exact pow_le_pow_left₀ ha.1.le hab.le _; exact le_rfl)
        ⟨3, Finset.mem_range.mpr (by omega), Finset.sum_lt_sum (fun _ _ => by split_ifs; exact pow_le_pow_left₀ ha.1.le hab.le _; exact le_rfl)
          ⟨0, Finset.mem_range.mpr (by omega), by simp [pow_lt_pow_left₀ hab ha.1.le (by decide : 3 ≠ 0)]⟩⟩⟩

/-- Exact `Filter.Tendsto` limit `W_rem(k, q) / λ_k(q) → q³ (2 - q²) / (1 - q²)²` as `k → ∞`. -/
theorem p3WRem_div_lambda_tendsto_asymp {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Filter.Tendsto (fun k : ℕ => p3WRem k q / p3LambdaK k q) Filter.atTop
      (nhds (q ^ 3 * (2 - q ^ 2) / (1 - q ^ 2) ^ 2)) := by
  rw [show (fun k : ℕ => p3WRem k q / p3LambdaK k q) = (fun k : ℕ => q * (((1 - q ^ (2 * 3 ^ k)) / (1 - q ^ 2)) ^ 2 - 1)) by
    ext k; exact p3WRem_div_lambda_eq_closed_form k hq0 hq1]
  have hpow0 : Filter.Tendsto (fun k : ℕ => q ^ (2 * 3 ^ k)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp <| Filter.tendsto_atTop_mono
      (fun k => le_trans (Nat.lt_pow_self (by decide : 1 < 3)).le (Nat.le_mul_of_pos_left _ (by decide))) Filter.tendsto_id
  have hlim : Filter.Tendsto (fun k : ℕ => q * (((1 - q ^ (2 * 3 ^ k)) / (1 - q ^ 2)) ^ 2 - 1))
      Filter.atTop (nhds (q * (((1 - 0) / (1 - q ^ 2)) ^ 2 - 1))) :=
    (((tendsto_const_nhds (x := (1 : ℝ)).sub hpow0).div_const (1 - q ^ 2)).pow 2
      |>.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul q
  have h1mq2 : 1 - q ^ 2 ≠ 0 := by nlinarith
  rwa [show q * (((1 - 0) / (1 - q ^ 2)) ^ 2 - 1) = q ^ 3 * (2 - q ^ 2) / (1 - q ^ 2) ^ 2 by field_simp [h1mq2]; ring] at hlim

/-! ## 6. Exact `(1, 4)` and `(3, 2)` Affine Doubling Reductions -/

/-- Exact `(1, 4)` doubling reduction: `corr14 = q · T_{-1}` for all `k ≥ 2` and `q ≠ 0`. -/
theorem p3_corr14_eq_q_mul_shift_m1 {k : ℕ} (hk : 2 ≤ k) {q : ℝ} (hq : q ≠ 0) :
    let N := 3 ^ k; let a := (N + 1) / 2
    p3AffineCorr k a a (gP3Seq q (k - 1)) = q * p3AffineCorr k 1 (N - 1) (gP3Seq q (k - 1)) := by
  dsimp only; set N := 3 ^ k; set a := (N + 1) / 2; set g := gP3Seq q (k - 1)
  have hNpos : 0 < N := pow_pos (by decide) k; have h3N : 3 ∣ N := dvd_pow_self 3 (by omega)
  have h2a : (2 * a) % N = 1 := two_mul_inv2_mod (pow3_ge3 (by omega)) (pow3_mod_two k)
  have ha3 : a % 3 = 2 := by
    have h : (2 * a) % 3 = 1 := by rw [← Nat.mod_mod_of_dvd _ h3N, h2a]
    rw [Nat.mul_mod] at h; omega
  have hNeq : 3 ^ (k - 1 + 1) = N := by rw [Nat.sub_add_cancel (by omega)]
  rw [p3AffineCorr_filter_eq (c := 1) (by omega) _ (fun r => by rw [Nat.add_mod, Nat.mul_mod, ha3]; omega),
      p3AffineCorr_filter_eq (c := 2) (by omega) _ (fun z => by rw [one_mul, Nat.add_mod, show (N - 1) % 3 = 2 by have := Nat.mod_eq_zero_of_dvd h3N; omega]; omega),
      mul_div_assoc']; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_nbij' (fun r => (r + 1) % N) (fun z => (z + (N - 1)) % N)
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hNpos)) (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hNpos))
    (fun r hr => by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show r + 1 + (N - 1) = r + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)])
    (fun z hz => by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show z + (N - 1) + 1 = z + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hz)])
    (fun r hr => by
      have hzm1 : (1 * ((r + 1) % N) + (N - 1)) % N = r := by
        rw [one_mul, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show r + 1 + (N - 1) = r + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
      have hz3 : ((r + 1) % N) % 3 = 2 ↔ r % 3 = 1 := by rw [Nat.mod_mod_of_dvd _ h3N]; omega
      simp only [hz3]; split_ifs with hr1
      · set u := (a * r + a) % N
        have hu1 : u % 3 = 1 := by rw [Nat.mod_mod_of_dvd _ h3N, Nat.add_mod, Nat.mul_mod, ha3, hr1]
        have h2u : (2 * u) % N = (r + 1) % N := by
          rw [Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, show 2 * (a * r + a) = (2 * a) * (r + 1) by ring, Nat.mul_mod, h2a, one_mul, Nat.mod_mod]
        have hdoub : g ((r + 1) % N) = q⁻¹ * g u := by rw [← h2u, show N = 3 ^ ((k - 1) + 1) from hNeq.symm]; exact gP3Seq_doubling_eq_inv_q_mul (by omega) hq hu1
        rw [show (1 * ((r + 1) % N) + (N - 1)) % 3 ^ k = r from hzm1, hdoub]; field_simp [hq]
      · simp)
/-- Exact `(3, 2)` doubling reductions to `4z + 5` (times `q`) and `8z + 10` (times `q²`). -/
theorem p3_corr32_eq_doubling_4z5_and_8z10 {k : ℕ} (hk : 2 ≤ k) {q : ℝ} (hq : q ≠ 0) :
    p3AffineCorr k 8 5 (gP3Seq q (k - 1)) = q * p3AffineCorr k 4 5 (gP3Seq q (k - 1)) ∧
    p3AffineCorr k 8 5 (gP3Seq q (k - 1)) = q ^ 2 * p3AffineCorr k 8 10 (gP3Seq q (k - 1)) := by
  set N := 3 ^ k; set g := gP3Seq q (k - 1); have h3N : 3 ∣ N := dvd_pow_self 3 (by omega)
  have hNeq : 3 ^ (k - 1 + 1) = N := by rw [Nat.sub_add_cancel (by omega)]
  have h1 : p3AffineCorr k 8 5 g = q * p3AffineCorr k 4 5 g := by
    rw [p3AffineCorr_filter_eq (c := 1) (by omega) _ (fun _ => by omega), p3AffineCorr_filter_eq (c := 2) (by omega) _ (fun _ => by omega), mul_div_assoc']; congr 1
    rw [show q * ∑ z ∈ Finset.range N, (if z % 3 = 2 then g z * g ((4 * z + 5) % N) else 0) =
      ∑ z ∈ Finset.range N, (if z % 3 = 2 then q * (g z * g ((4 * z + 5) % N)) else 0) by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring]
    exact sum_range_double_bij (k := k) (by omega) (fun y => g y * g ((8 * y + 5) % N)) (fun z => q * (g z * g ((4 * z + 5) % N))) fun y hy1 => by
      have hdoub : g ((2 * y) % N) = q⁻¹ * g y := by rw [show N = 3 ^ ((k - 1) + 1) from hNeq.symm]; exact gP3Seq_doubling_eq_inv_q_mul (by omega) hq hy1
      rw [hdoub, show (4 * ((2 * y) % N) + 5) % N = (8 * y + 5) % N by rw [Nat.add_mod, Nat.mul_mod 4, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]; congr 1; ring]; field_simp [hq]
  refine ⟨h1, ?_⟩; rw [h1, show q ^ 2 * p3AffineCorr k 8 10 g = q * (q * p3AffineCorr k 8 10 g) by ring]; congr 1
  rw [p3AffineCorr_filter_eq (c := 2) (by omega) _ (fun _ => by omega), p3AffineCorr_filter_eq (c := 2) (by omega) _ (fun _ => by omega), mul_div_assoc']; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with hz2
  · have hdoub : g ((2 * ((4 * z + 5) % N)) % N) = q⁻¹ * g ((4 * z + 5) % N) := by
      have h4m : ((4 * z + 5) % 3 ^ (k - 1 + 1)) % 3 = 1 := by rw [hNeq, Nat.mod_mod_of_dvd _ h3N]; omega
      rw [show N = 3 ^ ((k - 1) + 1) from hNeq.symm]; exact gP3Seq_doubling_eq_inv_q_mul (by omega) hq h4m
    rw [show (2 * ((4 * z + 5) % N)) % N = (8 * z + 10) % N by rw [Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ring] at hdoub
    change g z * g ((4 * z + 5) % N) = _; rw [hdoub]; field_simp [hq]
  · simp

/-! ## 7. Exact `q = 1/2` Seed Distinction: `g12Real3` vs `g12KpReal3` -/

private def kpSumGo (M : ℕ) (tab : ℕ → ℤ) (r : ℕ) : ℕ → ℕ → ℤ → ℤ
  | 0, _, acc => acc
  | n + 1, p2, acc => let z := (p2 * r) % M; kpSumGo M tab r n ((2 * p2) % M)
      (acc + if z % 3 = 1 ∧ (z / 3) % 3 ≠ 0 then (2 ^ n : ℤ) * tab (z / 3) else 0)

private lemma kpSumGo_eq_add_sum (M : ℕ) (tab : ℕ → ℤ) (r : ℕ) :
    ∀ (n p2 : ℕ) (acc : ℤ), kpSumGo M tab r n p2 acc = acc + ∑ s ∈ Finset.range n,
      let z := (2 ^ s * p2 * r) % M
      if z % 3 = 1 ∧ (z / 3) % 3 ≠ 0 then (2 ^ (n - 1 - s) : ℤ) * tab (z / 3) else 0
  | 0, _, _ => by simp [kpSumGo]
  | n + 1, p2, acc => by
    rw [kpSumGo, kpSumGo_eq_add_sum M tab r n ((2 * p2) % M), Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul]
    rw [Finset.sum_congr rfl fun s _ => show (let z := (2 ^ s * ((2 * p2) % M) * r) % M
        if z % 3 = 1 ∧ (z / 3) % 3 ≠ 0 then (2 ^ (n - 1 - s) : ℤ) * tab (z / 3) else 0) =
      (let z := (2 ^ (s + 1) * p2 * r) % M
        if z % 3 = 1 ∧ (z / 3) % 3 ≠ 0 then (2 ^ (n - (s + 1)) : ℤ) * tab (z / 3) else 0) from by
      simp only [show (2 ^ s * ((2 * p2) % M) * r) % M = (2 ^ (s + 1) * p2 * r) % M by
        rw [show 2 ^ s * ((2 * p2) % M) * r = (2 ^ s * r) * ((2 * p2) % M) by ring,
          Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ring,
        show n - 1 - s = n - (s + 1) by omega]]; ring

private lemma kpReal3_half_eq_kpSumGo {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℝ) (tab : ℕ → ℤ) (D : ℝ)
    (hD : D ≠ 0) (hf : ∀ u < 3 ^ m, u % 3 ≠ 0 → f u = (tab u : ℝ) / D) (r : ℕ) :
    kpReal3 m (1 / 2) f r =
      (3 / ((2 ^ (2 * 3 ^ m) - 1 : ℝ) * D)) * (kpSumGo (3 ^ (m + 1)) tab r (2 * 3 ^ m) 2 0 : ℝ) := by
  set M := 3 ^ (m + 1); set om := 2 * 3 ^ m; have hom_pos : 1 ≤ om := Nat.mul_pos (by decide) (pow_pos (by decide) m)
  rw [kpSumGo_eq_add_sum, zero_add]; unfold kpReal3; dsimp only
  rw [orderOf_two_mod_three_pow (by omega), Nat.add_sub_cancel,
    show 3 * (1 - (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ) ^ om) = (3 / ((2 ^ om - 1 : ℝ) * D)) * ((2 ^ (om - 1) : ℝ) * D) by
      have h2om : (2 : ℝ) ^ om - 1 ≠ 0 := by
        linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ om by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hom_pos]
      rw [show 1 - (1 / 2 : ℝ) ^ om = ((2 : ℝ) ^ om - 1) / (2 : ℝ) ^ om by rw [one_div_pow]; field_simp]
      field_simp [h2om, hD]; rw [← pow_succ', Nat.sub_add_cancel hom_pos]; ring,
    mul_assoc]; congr 1; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_lt : s < om := Finset.mem_range.mp hs
  simp only [show (2 ^ s * 2 * r) % M = (2 ^ (s + 1) * r) % M by rw [← pow_succ]]
  split_ifs with hcond
  · have hu_lt : ((2 ^ (s + 1) * r) % M) / 3 < 3 ^ m := by
      have : (2 ^ (s + 1) * r) % M < 3 * 3 ^ m := by rw [← pow_succ']; exact Nat.mod_lt _ (pow_pos (by decide) (m + 1))
      omega
    rw [hf _ hu_lt hcond.2]; field_simp [hD]
    rw [show (2 : ℝ) ^ (om - 1) = (2 : ℝ) ^ s * (2 : ℝ) ^ (om - 1 - s) by
      rw [← pow_add, show s + (om - 1 - s) = om - 1 by omega], one_div_pow]; field_simp
  · ring

private def normSqKpIntGo (M om : ℕ) (tab : ℕ → ℤ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | r + 1, acc => let v := if r % 3 ≠ 0 then kpSumGo M tab r om 2 0 else 0; normSqKpIntGo M om tab r (acc + v * v)

private lemma normSqKpIntGo_eq_add_sum (M om : ℕ) (tab : ℕ → ℤ) :
    ∀ (n : ℕ) (acc : ℤ), normSqKpIntGo M om tab n acc =
      acc + ∑ r ∈ Finset.range n, if r % 3 ≠ 0 then (kpSumGo M tab r om 2 0) ^ 2 else 0
  | 0, _ => by simp [normSqKpIntGo]
  | n + 1, acc => by rw [normSqKpIntGo, normSqKpIntGo_eq_add_sum M om tab n, Finset.sum_range_succ]; split_ifs <;> ring

private def g12H1Tab : ℕ → ℤ | 1 => -4 | 2 => -8 | 4 => -2 | 5 => 12 | 7 => 6 | 8 => -4 | _ => 0
private def g12KpTab : ℕ → ℤ | 1 => 2 | 2 => 4 | 4 => 8 | 5 => -20 | 7 => -10 | 8 => 16 | _ => 0
private def h1_1Tab : ℕ → ℤ | 1 => 2 | 2 => 4 | _ => 0

private lemma normSq_g23_of_tab (f : ℕ → ℝ) (tab : ℕ → ℤ) (D : ℝ) (hD : D ≠ 0)
    (hf : ∀ u < 9, u % 3 ≠ 0 → f u = (tab u : ℝ) / D) :
    haarNormSq3 3 (kpReal3 2 (1 / 2) f) =
      (3 / ((2 ^ 18 - 1 : ℝ) * D)) ^ 2 * ((normSqKpIntGo 27 18 tab 27 0 : ℤ) : ℝ) / 18 := by
  unfold haarNormSq3
  have hS : ((normSqKpIntGo 27 18 tab 27 0 : ℤ) : ℝ) =
      ∑ r ∈ Finset.range 27, if r % 3 ≠ 0 then (kpSumGo 27 tab r 18 2 0 : ℝ) ^ 2 else 0 := by
    rw [normSqKpIntGo_eq_add_sum, zero_add, Int.cast_sum]
    exact Finset.sum_congr rfl fun r _ => by by_cases hr : r % 3 ≠ 0 <;> [rw [ite_eq_left hr, ite_eq_left hr, Int.cast_pow]; rw [ite_eq_right hr, ite_eq_right hr, Int.cast_zero]]
  rw [hS, show (3 / ((2 ^ 18 - 1 : ℝ) * D)) ^ 2 * _ / 18 = ((3 / ((2 ^ 18 - 1 : ℝ) * D)) ^ 2 *
    ∑ r ∈ Finset.range 27, if r % 3 ≠ 0 then (kpSumGo 27 tab r 18 2 0 : ℝ) ^ 2 else 0) / 18 from rfl,
    show 3 ^ 3 = 27 by decide, show (2 * 3 ^ (3 - 1) : ℝ) = 18 by norm_num]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by by_cases hr : r % 3 ≠ 0 <;>
    [ (rw [ite_eq_left hr, ite_eq_left hr, kpReal3_half_eq_kpSumGo (m := 2) (by decide) f tab D hD hf r]; norm_num; rw [mul_pow]);
      (rw [ite_eq_right hr, ite_eq_right hr]; norm_num) ]
private lemma zmod_two_inv_pow3_eq {m k : ℕ} (hk : (2 : ZMod (3 ^ m)) * (k : ZMod (3 ^ m)) = 1) :
    (2 : ZMod (3 ^ m))⁻¹ = (k : ZMod (3 ^ m)) :=
  calc (2 : ZMod (3 ^ m))⁻¹ = (2 : ZMod (3 ^ m))⁻¹ * ((2 : ZMod (3 ^ m)) * (k : ZMod (3 ^ m))) := by rw [hk, mul_one]
    _ = ((2 : ZMod (3 ^ m))⁻¹ * (2 : ZMod (3 ^ m))) * (k : ZMod (3 ^ m)) := (mul_assoc _ _ _).symm
    _ = (k : ZMod (3 ^ m)) := by rw [ZMod.inv_mul_of_unit _ (zmod_two_isUnit_pow3 m), one_mul]
private lemma norm_g12H1_int : normSqKpIntGo 27 18 g12H1Tab 27 0 = 5281499878200 := by decide
private lemma norm_g12Kp_int : normSqKpIntGo 27 18 g12KpTab 27 0 = 18650729963880 := by decide
/-- Certified `q = 1/2` distinction between `g12Real3` (`20/21`, `53300/67963`) and
`g12KpReal3` (`20/63`, `62740/203889`). -/
theorem p3_g12_seed_vs_primShell_distinction_q_half :
    haarNormSq3 2 (g12Real3 (1 / 2)) = 20 / 21 ∧ haarNormSq3 3 (g23Real3 (1 / 2)) = 53300 / 67963 ∧
    haarNormSq3 2 (g12KpReal3 (1 / 2)) = 20 / 63 ∧ haarNormSq3 3 (g23KpReal3 (1 / 2)) = 62740 / 203889 := by
  have hi1 : (2 : ZMod 3)⁻¹ = 2 := zmod_two_inv_pow3_eq (m := 1) (k := 2) (by decide)
  have hi2 : (2 : ZMod 9)⁻¹ = 5 := zmod_two_inv_pow3_eq (m := 2) (k := 5) (by decide)
  have hh1_1 : ∀ u < 3, u % 3 ≠ 0 → h1Real3 1 (1 / 2) u = (h1_1Tab u : ℝ) / 3 := fun u hu hu3 => by
    unfold h1Real3; dsimp only; rw [orderOf_two_mod_three_pow (by decide), show 2 * 3 ^ (1 - 1) = 2 by decide, hi1]
    simp only [show ∀ s : ℕ, ((2 : ZMod 3) ^ (s + 1) = (u : ZMod 3)) ↔ ((2 ^ (s + 1)) % 3 = u % 3) from
      fun s => by rw [show (2 : ZMod 3) ^ (s + 1) = ((2 ^ (s + 1) : ℕ) : ZMod 3) by rw [Nat.cast_pow]; rfl, ZMod.natCast_eq_natCast_iff']]
    rcases (by omega : u = 1 ∨ u = 2) with rfl | rfl <;> (simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [h1_1Tab])
  have hh1_1_mod : ∀ r : ℕ, r % 3 ≠ 0 → h1Real3 1 (1 / 2) (r % 3) = (h1_1Tab (r % 3) : ℝ) / 3 :=
    fun r hr => hh1_1 (r % 3) (Nat.mod_lt r (by decide)) (by omega)
  have hg12H : ∀ u < 9, u % 3 ≠ 0 → g12Real3 (1 / 2) u = (g12H1Tab u : ℝ) / 7 := fun u hu hu3 => by
    unfold g12Real3; rw [hh1_1_mod u hu3]; unfold h1Real3; dsimp only
    rw [orderOf_two_mod_three_pow (by decide), show 2 * 3 ^ (2 - 1) = 6 by decide, hi2]
    simp only [show ∀ s : ℕ, ((5 : ZMod 9) ^ (s + 1) = (u : ZMod 9)) ↔ ((5 ^ (s + 1)) % 9 = u % 9) from
      fun s => by rw [show (5 : ZMod 9) ^ (s + 1) = ((5 ^ (s + 1) : ℕ) : ZMod 9) by rw [Nat.cast_pow]; rfl, ZMod.natCast_eq_natCast_iff']]
    rcases (by omega : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [g12H1Tab, h1_1Tab])
  have hg12K : ∀ u < 9, u % 3 ≠ 0 → g12KpReal3 (1 / 2) u = (g12KpTab u : ℝ) / 21 := fun u hu hu3 => by
    unfold g12KpReal3; rw [kpReal3_half_eq_kpSumGo (m := 1) (by decide) _ h1_1Tab 3 (by norm_num) hh1_1 u, hh1_1_mod u hu3]
    rcases (by omega : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8) with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [g12KpTab, h1_1Tab, kpSumGo]
  refine ⟨?_, by unfold g23Real3; rw [normSq_g23_of_tab _ g12H1Tab 7 (by norm_num) hg12H, norm_g12H1_int]; norm_num,
    ?_, by unfold g23KpReal3; rw [normSq_g23_of_tab _ g12KpTab 21 (by norm_num) hg12K, norm_g12Kp_int]; norm_num⟩
  · unfold haarNormSq3; rw [show 3 ^ 2 = 9 by decide]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hg12H 1 (by decide) (by decide), hg12H 2 (by decide) (by decide), hg12H 4 (by decide) (by decide),
      hg12H 5 (by decide) (by decide), hg12H 7 (by decide) (by decide), hg12H 8 (by decide) (by decide)]; norm_num [g12H1Tab]
  · unfold haarNormSq3; rw [show 3 ^ 2 = 9 by decide]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hg12K 1 (by decide) (by decide), hg12K 2 (by decide) (by decide), hg12K 4 (by decide) (by decide),
      hg12K 5 (by decide) (by decide), hg12K 7 (by decide) (by decide), hg12K 8 (by decide) (by decide)]; norm_num [g12KpTab]

end

end CollatzAnalytic.SyracuseP3Term12SelfSimilarityAndRemainderDoublingBase

/- APAF Bioinformatics | SyracuseP3Term12SelfSimilarityAndRemainderDoublingBase.lean | Approved | 2026-12-29 -/
