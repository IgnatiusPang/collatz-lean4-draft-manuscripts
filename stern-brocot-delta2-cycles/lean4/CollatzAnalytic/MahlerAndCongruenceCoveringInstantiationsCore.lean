/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.MahlerAndCongruenceCoveringInstantiationsBase

/-!
# Disjoint Congruence Coverings, Cross-Modulus Equilibrium, & `#642` (Facade)

Re-exports `CollatzAnalytic.MahlerAndCongruenceCoveringInstantiationsBase` (Part A:
composite-radix `m`-regular Mahler-Cartier branch operators and balanced nilpotency)
inside the same namespace, and proves Part B (Korec-Znam / Erdos-Selfridge disjoint
congruence coverings), Part C (cross-modulus semidirect operator and commutator
equilibrium), and principal bundle `#642`.
-/

namespace CollatzAnalytic.MahlerAndCongruenceCoveringInstantiationsCore

open scoped BigOperators
open CollatzAnalytic.ProjectiveDigitErasureAlgebraBase
open CollatzAnalytic.GeneralBaseDisjointForestAndKirchhoffBase

/-! ## Part B. Disjoint Congruence-Tree Coverings (Korec-Znám / Erdős-Selfridge) -/

/-- Congruence class `{n : ℕ | n % mod = rem % mod}`. -/
def congrClass (rem mod : ℕ) : Set ℕ := {n : ℕ | n % mod = rem % mod}

private lemma card_filter_congrClass_range {M mod rem : ℕ} (hmod : 1 ≤ mod) (hdvd : mod ∣ M) :
    ((Finset.range M).filter (fun n => n % mod = rem % mod)).card = M / mod := by
  obtain ⟨q, rfl⟩ := hdvd
  have hdiv : mod * q / mod = q := Nat.mul_div_cancel_left q (by omega)
  rw [hdiv]
  let φ : Fin q → ℕ := fun k => rem % mod + k.val * mod
  have heq : (Finset.range (mod * q)).filter (fun n => n % mod = rem % mod) =
      Finset.univ.image φ := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hrm⟩
      have hk : n / mod < q := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
      refine ⟨⟨n / mod, hk⟩, ?_⟩
      dsimp only [φ]; rw [← hrm, mul_comm, Nat.mod_add_div]
    · rintro ⟨k, rfl⟩
      have hrlt : rem % mod < mod := Nat.mod_lt rem (by omega)
      refine ⟨by dsimp only [φ]; have hk : k.val + 1 ≤ q := k.isLt; nlinarith, ?_⟩
      dsimp only [φ]; rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
  have hinj : Function.Injective φ := fun k1 k2 h =>
    Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < mod) (by dsimp only [φ] at h; omega))
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Universal Korec-Znám / Erdős-Selfridge packing bound, exact-covering iff, and `1/M` floor. -/
theorem disjoint_congr_packing_and_exact_cover {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (rem mod : ι → ℕ) (M : ℕ) (hM : 1 ≤ M)
    (hmod : ∀ i ∈ I, 1 ≤ mod i ∧ mod i ∣ M)
    (hdisj : (I : Set ι).PairwiseDisjoint (fun i => congrClass (rem i) (mod i))) :
    ∑ i ∈ I, (1 / (mod i : ℝ)) ≤ 1 ∧
      ((⋃ i ∈ I, congrClass (rem i) (mod i)) = Set.univ ↔ ∑ i ∈ I, (1 / (mod i : ℝ)) = 1) ∧
      (∑ i ∈ I, (1 / (mod i : ℝ)) < 1 → 1 / (M : ℝ) ≤ 1 - ∑ i ∈ I, (1 / (mod i : ℝ))) := by
  classical
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let S : ι → Finset ℕ := fun i => (Finset.range M).filter (fun n => n % mod i = rem i % mod i)
  have hS_disj : (I : Set ι).PairwiseDisjoint S := fun i hi j hj hne => by
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]; intro n hni hnj
    exact Set.disjoint_left.mp (hdisj hi hj hne)
      (Finset.mem_filter.mp hni).2 (Finset.mem_filter.mp hnj).2
  have hcard_union : (I.biUnion S).card = ∑ i ∈ I, M / mod i := by
    rw [Finset.card_biUnion hS_disj]
    exact Finset.sum_congr rfl fun i hi =>
      card_filter_congrClass_range (hmod i hi).1 (hmod i hi).2
  have hsub_range : I.biUnion S ⊆ Finset.range M :=
    Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
  have hcard_le : ∑ i ∈ I, M / mod i ≤ M := by
    rw [← hcard_union]; exact (Finset.card_le_card hsub_range).trans (by simp)
  have hsum_eq : (∑ i ∈ I, (M / mod i : ℕ) : ℝ) = (M : ℝ) * ∑ i ∈ I, (1 / (mod i : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by
      have hm_ne : (mod i : ℝ) ≠ 0 := by exact_mod_cast (by have := (hmod i hi).1; omega : mod i ≠ 0)
      have hcast : ((M / mod i : ℕ) : ℝ) = (M : ℝ) / (mod i : ℝ) :=
        Nat.cast_div (hmod i hi).2 hm_ne
      rw [hcast]; ring
  have hpack : ∑ i ∈ I, (1 / (mod i : ℝ)) ≤ 1 := by
    have : (M : ℝ) * ∑ i ∈ I, (1 / (mod i : ℝ)) ≤ (M : ℝ) * 1 := by
      rw [← hsum_eq, mul_one]; exact_mod_cast hcard_le
    exact le_of_mul_le_mul_left this hMR
  have hiff : (⋃ i ∈ I, congrClass (rem i) (mod i)) = Set.univ ↔ ∑ i ∈ I, (1 / (mod i : ℝ)) = 1 := by
    constructor
    · intro huniv
      have hfull : I.biUnion S = Finset.range M := by
        apply Finset.Subset.antisymm hsub_range
        intro n hn
        have hmem : n ∈ ⋃ i ∈ I, congrClass (rem i) (mod i) := by rw [huniv]; trivial
        obtain ⟨i, hi, hni⟩ := Set.mem_iUnion₂.mp hmem
        exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hn, hni⟩⟩
      have hce : ∑ i ∈ I, M / mod i = M := by rw [← hcard_union, hfull, Finset.card_range]
      have : (M : ℝ) * ∑ i ∈ I, (1 / (mod i : ℝ)) = (M : ℝ) * 1 := by
        rw [← hsum_eq, mul_one]; exact_mod_cast hce
      exact mul_left_cancel₀ hMR.ne' this
    · intro hsum1
      have hce : (∑ i ∈ I, M / mod i : ℕ) = M := by
        have : (∑ i ∈ I, (M / mod i : ℕ) : ℝ) = (M : ℝ) := by rw [hsum_eq, hsum1, mul_one]
        exact_mod_cast this
      have hfull : I.biUnion S = Finset.range M :=
        Finset.eq_of_subset_of_card_le hsub_range (by rw [hcard_union, hce, Finset.card_range])
      ext n; simp only [Set.mem_univ, iff_true]
      have hrm : n % M ∈ Finset.range M := Finset.mem_range.mpr (Nat.mod_lt n (by omega))
      rw [← hfull] at hrm
      obtain ⟨i, hi, hni⟩ := Finset.mem_biUnion.mp hrm
      have hmod_eq : (n % M) % mod i = rem i % mod i := (Finset.mem_filter.mp hni).2
      rw [Nat.mod_mod_of_dvd n (hmod i hi).2] at hmod_eq
      exact Set.mem_iUnion₂.mpr ⟨i, hi, hmod_eq⟩
  have hfloor : ∑ i ∈ I, (1 / (mod i : ℝ)) < 1 → 1 / (M : ℝ) ≤ 1 - ∑ i ∈ I, (1 / (mod i : ℝ)) := by
    intro hlt
    have hlt_nat : ∑ i ∈ I, M / mod i < M := by
      have : ((∑ i ∈ I, M / mod i : ℕ) : ℝ) < (M : ℝ) := by
        rw [Nat.cast_sum, hsum_eq]; nlinarith
      exact_mod_cast this
    have hstep : ((∑ i ∈ I, M / mod i : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hlt_nat
    rw [Nat.cast_sum, hsum_eq] at hstep
    rw [div_le_iff₀ hMR]; linarith
  exact ⟨hpack, hiff, hfloor⟩

/-- Mixed-modulus pairwise-disjoint covering witness `{(0, 2), (1, 6), (5, 6), (3, 12), (9, 12)}`. -/
theorem korec_znam_mod12_covering_witness :
    let pairs : Finset (ℕ × ℕ) := {(0, 2), (1, 6), (5, 6), (3, 12), (9, 12)}
    (pairs : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => congrClass p.1 p.2) ∧
      (⋃ p ∈ pairs, congrClass p.1 p.2) = Set.univ ∧
      ∑ p ∈ pairs, (1 / (p.2 : ℝ)) = 1 := by
  intro pairs
  have hdisj : (pairs : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => congrClass p.1 p.2) := by
    intro p hp q hq hne
    change Disjoint (congrClass p.1 p.2) (congrClass q.1 q.2)
    rw [Set.disjoint_left]; intro n hnp hnq
    simp only [pairs, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
    dsimp only [congrClass, Set.mem_setOf_eq] at hnp hnq
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      first | exact hne rfl | (norm_num at hnp hnq; omega)
  have hsum : ∑ p ∈ pairs, (1 / (p.2 : ℝ)) = 1 := by
    simp only [pairs]; norm_num
  have huniv := (disjoint_congr_packing_and_exact_cover pairs Prod.fst Prod.snd 12 (by decide)
    (by intro p hp; simp only [pairs, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide) hdisj).2.1.mpr hsum
  exact ⟨hdisj, huniv, hsum⟩

/-! ## Part C. Cross-Modulus Semidirect Operator & Commutator Equilibrium -/

/-- Bijective affine backward permutation `v ↦ m⁻¹ (b^a v - c)` on `ZMod q`. -/
def genModQPerm (m q : ℕ) (hmq : Nat.Coprime m q) {b : ℕ} (hbq : Nat.Coprime b q)
    (c : ℤ) (a : ℕ) : Equiv.Perm (ZMod q) :=
  let mInv : ZMod q := ↑((ZMod.unitOfCoprime m hmq)⁻¹)
  let baInv : ZMod q := ↑(((ZMod.unitOfCoprime b hbq) ^ a)⁻¹)
  { toFun := fun v => mInv * ((b : ZMod q) ^ a * v - (c : ZMod q))
    invFun := fun w => baInv * ((m : ZMod q) * w + (c : ZMod q))
    left_inv := fun v => by
      have hm1 : (m : ZMod q) * mInv = 1 := by simp [mInv, ZMod.coe_unitOfCoprime]
      have hb1 : baInv * (b : ZMod q) ^ a = 1 := by
        change (((ZMod.unitOfCoprime b hbq) ^ a)⁻¹ : (ZMod q)ˣ).val *
          ((ZMod.unitOfCoprime b hbq : (ZMod q)ˣ).val) ^ a = 1
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc baInv * ((m : ZMod q) * (mInv * ((b : ZMod q) ^ a * v - (c : ZMod q))) + (c : ZMod q))
          = baInv * (((m : ZMod q) * mInv) * ((b : ZMod q) ^ a * v - (c : ZMod q)) + (c : ZMod q)) := by ring
        _ = (baInv * (b : ZMod q) ^ a) * v := by rw [hm1]; ring
        _ = v := by rw [hb1, one_mul]
    right_inv := fun w => by
      have hm1 : mInv * (m : ZMod q) = 1 := by simp [mInv, ZMod.coe_unitOfCoprime]
      have hb1 : (b : ZMod q) ^ a * baInv = 1 := by
        change ((ZMod.unitOfCoprime b hbq : (ZMod q)ˣ).val) ^ a *
          (((ZMod.unitOfCoprime b hbq) ^ a)⁻¹ : (ZMod q)ˣ).val = 1
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc mInv * ((b : ZMod q) ^ a * (baInv * ((m : ZMod q) * w + (c : ZMod q))) - (c : ZMod q))
          = mInv * (((b : ZMod q) ^ a * baInv) * ((m : ZMod q) * w + (c : ZMod q)) - (c : ZMod q)) := by ring
        _ = (mInv * (m : ZMod q)) * w := by rw [hb1]; ring
        _ = w := by rw [hm1, one_mul] }

/-- Universal 4-step commutator law: `(τ_1⁻¹ τ_2 τ_1 τ_2⁻¹)(v) = v - m⁻¹ (b - 1) c`. -/
theorem genModQ_four_step_commutator (m q b : ℕ) (hmq : Nat.Coprime m q)
    (hbq : Nat.Coprime b q) (c : ℤ) (v : ZMod q) :
    ((genModQPerm m q hmq hbq c 1)⁻¹ * genModQPerm m q hmq hbq c 2 *
      genModQPerm m q hmq hbq c 1 * (genModQPerm m q hmq hbq c 2)⁻¹) v =
      v - (↑((ZMod.unitOfCoprime m hmq)⁻¹) : ZMod q) * ((b : ZMod q) - 1) * (c : ZMod q) := by
  let mInv : ZMod q := ↑((ZMod.unitOfCoprime m hmq)⁻¹)
  let bInv1 : ZMod q := ↑(((ZMod.unitOfCoprime b hbq) ^ 1)⁻¹)
  let bInv2 : ZMod q := ↑(((ZMod.unitOfCoprime b hbq) ^ 2)⁻¹)
  have hm1 : mInv * (m : ZMod q) = 1 := by simp [mInv, ZMod.coe_unitOfCoprime]
  have hm2 : (m : ZMod q) * mInv = 1 := by simp [mInv, ZMod.coe_unitOfCoprime]
  have hb1 : bInv1 * (b : ZMod q) = 1 := by
    change (((ZMod.unitOfCoprime b hbq) ^ 1)⁻¹ : (ZMod q)ˣ).val *
      (ZMod.unitOfCoprime b hbq : (ZMod q)ˣ).val = 1
    rw [pow_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hb2 : (b : ZMod q) ^ 2 * bInv2 = 1 := by
    change ((ZMod.unitOfCoprime b hbq : (ZMod q)ˣ).val) ^ 2 *
      (((ZMod.unitOfCoprime b hbq) ^ 2)⁻¹ : (ZMod q)ˣ).val = 1
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  change bInv1 * ((m : ZMod q) *
    (mInv * ((b : ZMod q) ^ 2 *
      (mInv * ((b : ZMod q) ^ 1 *
        (bInv2 * ((m : ZMod q) * v + (c : ZMod q))) - (c : ZMod q))) - (c : ZMod q))) + (c : ZMod q)) =
    v - mInv * ((b : ZMod q) - 1) * (c : ZMod q)
  rw [pow_one]
  calc bInv1 * ((m : ZMod q) *
        (mInv * ((b : ZMod q) ^ 2 *
          (mInv * ((b : ZMod q) * (bInv2 * ((m : ZMod q) * v + (c : ZMod q))) - (c : ZMod q))) - (c : ZMod q))) + (c : ZMod q))
      = bInv1 * (((m : ZMod q) * mInv) *
          (mInv * (((b : ZMod q) ^ 2 * bInv2) * (b : ZMod q) * ((m : ZMod q) * v + (c : ZMod q)) -
            (b : ZMod q) ^ 2 * (c : ZMod q)) - (c : ZMod q)) + (c : ZMod q)) := by ring
    _ = bInv1 * (mInv * ((b : ZMod q) * ((m : ZMod q) * v + (c : ZMod q)) -
          (b : ZMod q) ^ 2 * (c : ZMod q)) - (c : ZMod q) + (c : ZMod q)) := by rw [hm2, hb2]; ring
    _ = (bInv1 * (b : ZMod q)) * ((mInv * (m : ZMod q)) * v - mInv * ((b : ZMod q) - 1) * (c : ZMod q)) := by ring
    _ = v - mInv * ((b : ZMod q) - 1) * (c : ZMod q) := by rw [hb1, hm1]; ring

/-- Explicit composite `m = 6` balanced zero-sum Mahler-Cartier instantiation (`5` vs `1`). -/
theorem mahler_composite_mod6_instantiation :
    let hm6 : 2 ≤ 6 := by decide
    let I : Finset Bool := Finset.univ
    let mult : Bool → ℕ := fun flag => if flag then 5 else 1
    let offset : Bool → ℤ := fun flag => if flag then 1 else 0
    let wt : Bool → ℝ := fun flag => if flag then 1 else -1
    let M6 := sumFamily I (fun i => smulFamily (wt i)
      (mahlerCartierBranchOp 6 hm6 (mult i) (offset i)))
    IsDigitErasureFamily (fullRadixProj 6 hm6) 6 M6 ∧
      digitChar M6 = 0 ∧
      (∀ r f x, ((M6 r)^[r + 2] f) x = 0) ∧
      (∀ r f x,
        polyResolvent M6 r f x - M6 r (polyResolvent M6 r f) x = f x ∧
        polyResolvent M6 r (fun z => f z - M6 r f z) x = f x) := by
  have hm6 : 2 ≤ 6 := by decide
  have hcop : ∀ i ∈ (Finset.univ : Finset Bool), Nat.Coprime (if i then 5 else 1) 6 := by
    intro i _; cases i <;> decide
  have h := mahler_weighted_resolvent_and_balanced_nilpotent hm6
    (Finset.univ : Finset Bool) (fun i => if i then 5 else 1) hcop
    (fun i => if i then 1 else 0) (fun i => if i then 1 else -1)
  have hsum0 : ∑ i : Bool, (if i then (1 : ℝ) else -1) = 0 := by simp
  have hdiv0 : (∑ i : Bool, (if i then (1 : ℝ) else -1)) / ((6 : ℕ) : ℝ) = 0 := by
    rw [hsum0, zero_div]
  refine ⟨h.1, by rw [h.2.1, hdiv0], h.2.2.1 hsum0, h.2.2.2 (by rw [hdiv0]; norm_num)⟩

/-- Law 5 instantiation on `FullRadixTower m r × ZMod q`: unique uniform mod-`q` equilibrium
when `(b - 1)` and `c` are units in `ZMod q`, plus both sharp degenerate splittings. -/
theorem genModQ_semidirect_equilibrium_and_splittings {m q b : ℕ} (hm : 2 ≤ m)
    [NeZero q] (hmq : Nat.Coprime m q) (hbq : Nat.Coprime b q) (c : ℤ) :
    let hm_ne : NeZero m := ⟨by omega⟩
    let S : Fin 2 → ∀ r, (FullRadixTower m r → ℝ) → (FullRadixTower m r → ℝ) :=
      fun _ => smulFamily ((m : ℝ) / 2) (mahlerCartierBranchOp m hm 1 0)
    let τ : Fin 2 → Equiv.Perm (ZMod q) :=
      fun i => genModQPerm m q hmq hbq c (if i = 0 then 1 else 2)
    (IsUnit ((b : ZMod q) - 1) → IsUnit (c : ZMod q) →
      ∀ (r : ℕ) (f : FullRadixTower m r × ZMod q → ℝ),
        (∀ xy, semidirectOp (Finset.univ : Finset (Fin 2)) S τ r f xy = f xy) →
        ∀ xy : FullRadixTower m r × ZMod q,
          f xy = towerMean r (fun x' => f (x', 0)) *
            ((sumXOp (Finset.univ : Finset (Fin 2)) S r)^[r + 1] (fun _ => 1) xy.1)) ∧
    ((c : ZMod q) = 0 →
      ∀ (r : ℕ) (g : FullRadixTower m r → ℝ) (xy : FullRadixTower m r × ZMod q),
        semidirectOp (Finset.univ : Finset (Fin 2)) S τ r
          (fun p => if p.2 = 0 then g p.1 else 0) xy =
          (if xy.2 = 0 then sumXOp (Finset.univ : Finset (Fin 2)) S r g xy.1 else 0) ∧
        semidirectOp (Finset.univ : Finset (Fin 2)) S τ r
          (fun p => if p.2 ≠ 0 then g p.1 else 0) xy =
          (if xy.2 ≠ 0 then sumXOp (Finset.univ : Finset (Fin 2)) S r g xy.1 else 0)) ∧
    ((b : ZMod q) = 1 → (m : ZMod q) = 1 → (c : ZMod q) = 0 →
      ∀ (r : ℕ) (y₀ : ZMod q) (g : FullRadixTower m r → ℝ) (xy : FullRadixTower m r × ZMod q),
        semidirectOp (Finset.univ : Finset (Fin 2)) S τ r
          (fun p => if p.2 = y₀ then g p.1 else 0) xy =
          (if xy.2 = y₀ then sumXOp (Finset.univ : Finset (Fin 2)) S r g xy.1 else 0)) := by
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  intro hm_ne S τ
  have hS : ∀ i ∈ (Finset.univ : Finset (Fin 2)), IsDigitErasureFamily (fullRadixProj m hm) m (S i) :=
    fun _ _ => (mahlerCartierBranchOp_isDigitErasureFamily hm (Nat.coprime_one_left m) 0).smul _ _ _
  have hchar_i : ∀ i : Fin 2, digitChar (S i) = 1 / 2 := fun _ => by
    dsimp only [S]
    rw [digitChar_smul, digitChar_mahlerCartierBranchOp hm (Nat.coprime_one_left m) 0]
    field_simp [hmR_pos.ne']
  have hpos : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < digitChar (S i) := fun i _ => by
    rw [hchar_i i]; norm_num
  have hsum1 : ∑ i ∈ (Finset.univ : Finset (Fin 2)), digitChar (S i) = 1 := by
    simp_rw [hchar_i]; norm_num
  have hS_zero : ∀ (i : Fin 2) (r : ℕ) (x : FullRadixTower m r), S i r (fun _ => 0) x = 0 :=
    fun i r x => by
      have hsm := (hS i (Finset.mem_univ _)).map_smul r 0 (fun _ => 0) x
      simpa using hsm
  refine ⟨?_, ?_, ?_⟩
  · intro hb_u hc_u r f hfix xy
    let mInvU : (ZMod q)ˣ := (ZMod.unitOfCoprime m hmq)⁻¹
    let δ : ZMod q := (mInvU : ZMod q) * ((b : ZMod q) - 1) * (c : ZMod q)
    have hδ_u : IsUnit δ := ((mInvU.isUnit).mul hb_u).mul hc_u
    set γ : Equiv.Perm (ZMod q) := (τ 0)⁻¹ * τ 1 * τ 0 * (τ 1)⁻¹
    have hγ_step : ∀ v : ZMod q, γ v = v - δ := fun v => by
      have := genModQ_four_step_commutator m q b hmq hbq c v
      simpa [γ, τ, δ, mInvU] using this
    have hγ_iter : ∀ (k : ℕ) (v : ZMod q), (γ^[k]) v = v - (k : ZMod q) * δ := fun k => by
      induction k with
      | zero => intro v; simp
      | succ k ih =>
          intro v; rw [Function.iterate_succ_apply', ih v, hγ_step]
          push_cast; ring
    have htrans : ∀ y : ZMod q, ∃ k : ℕ, (γ^[k]) 0 = y := fun y => by
      let δInv : ZMod q := ↑(hδ_u.unit⁻¹)
      let kZ : ZMod q := -(δInv * y)
      refine ⟨kZ.val, ?_⟩
      rw [hγ_iter, ZMod.natCast_zmod_val]; dsimp only [kZ]
      have hmul : δInv * δ = 1 := by simp [δInv, hδ_u.unit_spec]
      calc 0 - -(δInv * y) * δ = (δInv * δ) * y := by ring
        _ = y := by rw [hmul, one_mul]
    exact semidirect_commutator_equilibrium (fullRadixProj m hm) m (Finset.univ : Finset (Fin 2))
      S τ (fullRadix_fiber_card hm) hS hpos hsum1 (Finset.mem_univ (0 : Fin 2))
      (Finset.mem_univ (1 : Fin 2)) 0 htrans r f hfix xy
  · intro hc0 r g xy
    have hτ0 : ∀ i : Fin 2, τ i 0 = 0 := fun i => by
      dsimp only [τ, genModQPerm]
      simp [hc0]
    have hτ_iff : ∀ i : Fin 2, τ i xy.2 = 0 ↔ xy.2 = 0 := fun i => by
      constructor
      · intro h; exact (τ i).injective (h.trans (hτ0 i).symm)
      · intro h; rw [h, hτ0 i]
    constructor
    · unfold semidirectOp sumXOp
      by_cases hy : xy.2 = 0
      · simp only [hy, ↓reduceIte]
        exact Finset.sum_congr rfl fun i _ => by
          have hi : τ i 0 = 0 := hτ0 i
          simp only [hi, ↓reduceIte]
      · simp only [hy, ↓reduceIte]
        exact Finset.sum_eq_zero fun i _ => by
          have hne : τ i xy.2 ≠ 0 := mt (hτ_iff i).mp hy
          simp only [hne, ↓reduceIte]; exact hS_zero i r xy.1
    · unfold semidirectOp sumXOp
      by_cases hy : xy.2 = 0
      · simp only [ne_eq, hy, not_true_eq_false, ↓reduceIte]
        exact Finset.sum_eq_zero fun i _ => by
          have hi : τ i 0 = 0 := hτ0 i
          simp only [hi, not_true_eq_false, ↓reduceIte]; exact hS_zero i r xy.1
      · simp only [ne_eq, hy, not_false_eq_true, ↓reduceIte]
        exact Finset.sum_congr rfl fun i _ => by
          have hne : τ i xy.2 ≠ 0 := mt (hτ_iff i).mp hy
          simp only [hne, not_false_eq_true, ↓reduceIte]
  · intro hb1 hm1 hc0 r y₀ g xy
    have hτ_id : ∀ (i : Fin 2) (v : ZMod q), τ i v = v := fun i v => by
      have hmInv1 : (↑((ZMod.unitOfCoprime m hmq)⁻¹) : ZMod q) = 1 := by
        have := ZMod.mul_inv_of_unit (m : ZMod q) (by rw [hm1]; exact isUnit_one)
        have hm_eq : (↑((ZMod.unitOfCoprime m hmq)⁻¹) : ZMod q) * (m : ZMod q) = 1 := by
          simp [ZMod.coe_unitOfCoprime]
        rw [hm1, mul_one] at hm_eq; exact hm_eq
      dsimp only [τ, genModQPerm]
      simp [hb1, hc0, hmInv1]
    unfold semidirectOp sumXOp
    by_cases hy : xy.2 = y₀
    · simp only [hy, ↓reduceIte]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [hτ_id i y₀, ↓reduceIte]
    · simp only [hy, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ => by
        simp only [hτ_id i xy.2, hy, ↓reduceIte]; exact hS_zero i r xy.1

/-- **Principal `#642` Bundle (Standalone Pure Mathlib, Zero Collatz Imports):**
Combines all three pillars: (1) axiomatic projective digit-erasure algebra laws,
(2) abstract forest antichains, arbitrary-base spines/Pillai locks, & `(p, b)` Kirchhoff
base-flip/Kakutani threshold, and (3) composite-radix Mahler-Cartier operators (including
explicit `m = 6`), Korec-Znám/Erdős-Selfridge disjoint congruence coverings, & cross-modulus
commutator equilibrium with both degenerate splittings. -/
theorem projective_digit_erasure_general_base_mahler_and_covering_core :
    (∀ (m : ℕ) (hm : 2 ≤ m),
      haveI : NeZero m := ⟨by omega⟩
      ∀ {ι : Type*} (I : Finset ι) (mult : ι → ℕ) (hcop : ∀ i ∈ I, Nat.Coprime (mult i) m)
        (offset : ι → ℤ) (wt : ι → ℝ),
        let M := sumFamily I (fun i => smulFamily (wt i)
          (mahlerCartierBranchOp m hm (mult i) (offset i)))
        IsDigitErasureFamily (fullRadixProj m hm) m M ∧
        digitChar M = (∑ i ∈ I, wt i) / (m : ℝ) ∧
        ((∑ i ∈ I, wt i) = 0 → ∀ r f x, ((M r)^[r + 2] f) x = 0)) ∧
    (let hm6 : 2 ≤ 6 := by decide;
      let M6 := sumFamily (Finset.univ : Finset Bool) (fun i =>
        smulFamily (if i then (1 : ℝ) else -1)
          (mahlerCartierBranchOp 6 hm6 (if i then 5 else 1) (if i then 1 else 0)));
      IsDigitErasureFamily (fullRadixProj 6 hm6) 6 M6 ∧
      digitChar M6 = 0 ∧
      (∀ r f x, ((M6 r)^[r + 2] f) x = 0)) ∧
    (∀ {α : Type*} {T : α → α} {W : Set α},
      W.PairwiseDisjoint (reachesSet T) ↔ ∀ u ∈ W, ∀ v ∈ W, reaches T v u → u = v) ∧
    (∀ (m b_v c : ℤ) (x : ℕ → ℤ) (L : ℕ),
      (∀ k < L, m * x k + c = b_v * x (k + 1)) →
      b_v ^ L * ((m - b_v) * x L + c) = m ^ L * ((m - b_v) * x 0 + c)) ∧
    (orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 7)) = 3 ∧
      orderOf (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 7)) = 6 ∧
      orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 11)) = 10 ∧
      orderOf (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 11)) = 5) ∧
    (∀ {p b : ℕ}, 2 ≤ p → 2 ≤ b → ∀ s : ℝ,
      1 < (p : ℝ) * (1 - (b : ℝ) ^ (-s)) ↔
        Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log (b : ℝ) < s) ∧
    (let pairs : Finset (ℕ × ℕ) := {(0, 2), (1, 6), (5, 6), (3, 12), (9, 12)};
      (pairs : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => congrClass p.1 p.2) ∧
      (⋃ p ∈ pairs, congrClass p.1 p.2) = Set.univ ∧
      ∑ p ∈ pairs, (1 / (p.2 : ℝ)) = 1) ∧
    (∀ (m q b : ℕ) (hmq : Nat.Coprime m q) (hbq : Nat.Coprime b q) (c : ℤ) (v : ZMod q),
      ((genModQPerm m q hmq hbq c 1)⁻¹ * genModQPerm m q hmq hbq c 2 *
        genModQPerm m q hmq hbq c 1 * (genModQPerm m q hmq hbq c 2)⁻¹) v =
        v - (↑((ZMod.unitOfCoprime m hmq)⁻¹) : ZMod q) * ((b : ZMod q) - 1) * (c : ZMod q)) ∧
    (∀ (m q b : ℕ) (hm : 2 ≤ m) [NeZero q] (hmq : Nat.Coprime m q) (hbq : Nat.Coprime b q)
        (c : ℤ),
      haveI : NeZero m := ⟨by omega⟩
      let S : Fin 2 → ∀ r, (FullRadixTower m r → ℝ) → (FullRadixTower m r → ℝ) :=
        fun _ => smulFamily ((m : ℝ) / 2) (mahlerCartierBranchOp m hm 1 0)
      let τ : Fin 2 → Equiv.Perm (ZMod q) :=
        fun i => genModQPerm m q hmq hbq c (if i = 0 then 1 else 2)
      IsUnit ((b : ZMod q) - 1) → IsUnit (c : ZMod q) →
        ∀ (r : ℕ) (f : FullRadixTower m r × ZMod q → ℝ),
          (∀ xy, semidirectOp (Finset.univ : Finset (Fin 2)) S τ r f xy = f xy) →
          ∀ xy : FullRadixTower m r × ZMod q,
            f xy = towerMean r (fun x' => f (x', 0)) *
              ((sumXOp (Finset.univ : Finset (Fin 2)) S r)^[r + 1] (fun _ => 1) xy.1)) :=
  ⟨fun _ hm _ I mult hcop offset wt => by
      have h := mahler_weighted_resolvent_and_balanced_nilpotent hm I mult hcop offset wt
      exact ⟨h.1, h.2.1, h.2.2.1⟩,
    by
      have h6 := mahler_composite_mod6_instantiation
      exact ⟨h6.1, h6.2.1, h6.2.2.1⟩,
    pairwiseDisjoint_reachesSet_iff_antichain,
    const_val_rational_centre_identity,
    genBase_base_flip_witnesses,
    fun hp hb s => genBase_kakutani_threshold_iff hp hb s,
    korec_znam_mod12_covering_witness,
    genModQ_four_step_commutator,
    fun _ _ _ hm _ hmq hbq c => (genModQ_semidirect_equilibrium_and_splittings hm hmq hbq c).1⟩

end CollatzAnalytic.MahlerAndCongruenceCoveringInstantiationsCore

/- APAF Bioinformatics | MahlerAndCongruenceCoveringInstantiationsCore.lean | Approved | 2026-12-26 -/
