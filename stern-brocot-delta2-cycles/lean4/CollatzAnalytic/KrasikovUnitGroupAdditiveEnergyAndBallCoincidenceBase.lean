/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Unit-Group Additive Energy & `p`-Adic Ball Coincidence (`SB #694` Base)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; pure Mathlib, zero legacy
`#613`/`#614`/`#689` hub imports) foundational definitions, unit-group additive and
multiplicative energy closed forms, and simultaneous additive/multiplicative `p`-adic
ball coincidence (`DE-0528`). Paired with
`KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceCore.lean`.
-/

namespace CollatzAnalytic.KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceCore

open scoped BigOperators

/-! ## 1. Core Definitions -/

/-- Additive energy of `A ⊆ ZMod N` as the sum of squared representation counts. -/
def addEnergyMod (N : ℕ) [NeZero N] (A : Finset (ZMod N)) : ℕ :=
  ∑ s : ZMod N, ((A ×ˢ A).filter fun ab => ab.1 + ab.2 = s).card ^ 2

/-- Multiplicative energy of `A ⊆ ZMod N` as the sum of squared representation counts. -/
def mulEnergyMod (N : ℕ) [NeZero N] (A : Finset (ZMod N)) : ℕ :=
  ∑ t : ZMod N, ((A ×ˢ A).filter fun ab => ab.1 * ab.2 = t).card ^ 2

/-- Additive sumset `A + A ⊆ ZMod N`. -/
def addSumset (N : ℕ) [NeZero N] (A : Finset (ZMod N)) : Finset (ZMod N) :=
  (A ×ˢ A).image fun ab => ab.1 + ab.2

/-- Multiplicative product set `A · A ⊆ ZMod N`. -/
def mulProdset (N : ℕ) [NeZero N] (A : Finset (ZMod N)) : Finset (ZMod N) :=
  (A ×ˢ A).image fun ab => ab.1 * ab.2

/-- Random-normalised additive energy `E_2^+(A) · p^M / |A|^4`. -/
def normAddEnergyRand (p M : ℕ) [NeZero (p ^ M)] (A : Finset (ZMod (p ^ M))) : ℚ :=
  (addEnergyMod (p ^ M) A : ℚ) * (p ^ M : ℚ) / (A.card : ℚ) ^ 4

/-- Random-normalised multiplicative energy `E_2^×(A) · φ(p^M) / |A|^4`. -/
def normMulEnergyRand (p M : ℕ) [NeZero (p ^ M)] (A : Finset (ZMod (p ^ M))) : ℚ :=
  (mulEnergyMod (p ^ M) A : ℚ) * (Nat.totient (p ^ M) : ℚ) / (A.card : ℚ) ^ 4

/-- The unit group `U_M = (ℤ/p^Mℤ)ˣ` as a computable `Finset (ZMod (p ^ M))`. -/
def unitGroupFinset (p M : ℕ) [NeZero (p ^ M)] : Finset (ZMod (p ^ M)) :=
  Finset.univ.filter fun u => Nat.Coprime u.val (p ^ M)

/-- Additive `p`-adic ball `u₀ + p^k ℤ/p^Mℤ`. -/
def addPadicBall (p M k : ℕ) [NeZero (p ^ M)] (u₀ : ZMod (p ^ M)) : Finset (ZMod (p ^ M)) :=
  Finset.univ.filter fun x => ∃ t : ZMod (p ^ M), x = u₀ + (p ^ k : ZMod (p ^ M)) * t

/-- Multiplicative `p`-adic ball `u₀ (1 + p^k ℤ/p^Mℤ)`. -/
def mulPadicBall (p M k : ℕ) [NeZero (p ^ M)] (u₀ : ZMod (p ^ M)) : Finset (ZMod (p ^ M)) :=
  Finset.univ.filter fun x => ∃ t : ZMod (p ^ M), x = u₀ * (1 + (p ^ k : ZMod (p ^ M)) * t)

/-- Projection `ZMod (p ^ M) →+* ZMod (p ^ r)` for `r ≤ M`. -/
def modProj (p M r : ℕ) (h : r ≤ M) : ZMod (p ^ M) →+* ZMod (p ^ r) :=
  ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ r))

/-! ## 2. Quadruple Equivalence & Fibre Helpers -/

lemma zmod_cast_zero_iff {N a : ℕ} : (a : ZMod N) = 0 ↔ N ∣ a :=
  CharP.cast_eq_zero_iff (ZMod N) N a

private lemma isUnit_iff_coprime_val {N : ℕ} [NeZero N] (x : ZMod N) :
    IsUnit x ↔ Nat.Coprime x.val N := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact ZMod.isUnit_iff_coprime x.val N

lemma mem_unitGroupFinset {p M : ℕ} [NeZero (p ^ M)] (u : ZMod (p ^ M)) :
    u ∈ unitGroupFinset p M ↔ IsUnit u := by simp [unitGroupFinset, isUnit_iff_coprime_val]

lemma zmod_mul_inv_eq_one {N : ℕ} [NeZero N] {c : ZMod N} (hc : IsUnit c) :
    c * (hc.unit⁻¹ : (ZMod N)ˣ) = 1 := by
  change (hc.unit : ZMod N) * (hc.unit⁻¹ : (ZMod N)ˣ) = 1; exact hc.unit.mul_inv

private lemma coprime_prime_pow_iff {p n k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.Coprime n (p ^ k) ↔ ¬ p ∣ n :=
  ⟨fun hc hd => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_pow_self p (by omega))),
   fun hnd => (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right k⟩

private lemma pow_div_self_pred {p M : ℕ} (hp : 0 < p) (hM : 1 ≤ M) : p ^ M / p = p ^ (M - 1) := by
  rw [show p ^ M = p * p ^ (M - 1) by conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ'],
    Nat.mul_div_cancel_left _ hp]

lemma pow_split_pred_rat {p M : ℕ} (hM : 1 ≤ M) :
    (p : ℚ) ^ M = (p : ℚ) ^ (M - 1) * (p : ℚ) := by
  conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ]

private lemma sum_ite_mem_const {α : Type*} [DecidableEq α] [Fintype α] (T : Finset α) (c : ℕ) :
    ∑ s : α, (if s ∈ T then c else 0) = T.card * c := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma sum_sq_filter_eq_quad_card {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
    (S : Finset α) (f : α → β) :
    ∑ b : β, (S.filter fun a => f a = b).card ^ 2 =
      ((S ×ˢ S).filter fun q => f q.1 = f q.2).card := by
  have hpart : ((S ×ˢ S).filter fun q => f q.1 = f q.2) =
      Finset.univ.biUnion fun b : β => (S.filter fun a => f a = b) ×ˢ (S.filter fun a => f a = b) := by
    ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨hx, hy⟩, hxy⟩ => ⟨f x, ⟨hx, rfl⟩, ⟨hy, hxy.symm⟩⟩,
           fun ⟨_, ⟨hx, hxb⟩, ⟨hy, hyb⟩⟩ => ⟨⟨hx, hy⟩, hxb.trans hyb.symm⟩⟩
  rw [hpart, Finset.card_biUnion]
  · simp [sq, Finset.card_product]
  · intro _ _ _ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro ⟨_, _⟩ h1 h2; simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
    exact hne (h1.1.2.symm.trans h2.1.2)

lemma sum_sq_filter_eq_sum_image {α β : Type*} [DecidableEq β] [Fintype β]
    (T : Finset α) (f : α → β) :
    ∑ b : β, (T.filter fun a => f a = b).card ^ 2 =
      ∑ b ∈ T.image f, (T.filter fun a => f a = b).card ^ 2 := by
  symm; refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
  have hemp : T.filter (fun a => f a = b) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro a ha hEq; exact hb (Finset.mem_image.mpr ⟨a, ha, hEq⟩)
  simp [hemp]

/-- `addEnergyMod` equals the count of additive quadruples `a + b = c + d` in `A⁴`. -/
theorem addEnergyMod_eq_quad_card (N : ℕ) [NeZero N] (A : Finset (ZMod N)) :
    addEnergyMod N A = (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2).card :=
  sum_sq_filter_eq_quad_card (A ×ˢ A) (fun ab => ab.1 + ab.2)

/-- `mulEnergyMod` equals the count of multiplicative quadruples `a * b = c * d` in `A⁴`. -/
theorem mulEnergyMod_eq_quad_card (N : ℕ) [NeZero N] (A : Finset (ZMod N)) :
    mulEnergyMod N A = (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q => q.1.1 * q.1.2 = q.2.1 * q.2.2).card :=
  sum_sq_filter_eq_quad_card (A ×ˢ A) (fun ab => ab.1 * ab.2)

private lemma card_castHom_fiber {N d : ℕ} [NeZero N] [NeZero d] (hd : d ∣ N) (y : ZMod d) :
    (Finset.univ.filter fun x : ZMod N => ZMod.castHom hd (ZMod d) x = y).card = N / d := by
  let π := ZMod.castHom hd (ZMod d)
  have hsurj : Function.Surjective π := ZMod.castHom_surjective hd
  have hker : ∀ y₁ y₂ : ZMod d, (Finset.univ.filter fun x : ZMod N => π x = y₁).card =
      (Finset.univ.filter fun x : ZMod N => π x = y₂).card := fun y₁ y₂ => by
    obtain ⟨x₁, hx₁⟩ := hsurj y₁; obtain ⟨x₂, hx₂⟩ := hsurj y₂
    refine Finset.card_bij (fun x _ => x + (x₂ - x₁))
      (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                      rw [map_add, map_sub, hx, hx₁, hx₂]; ring)
      (fun _ _ _ _ => add_right_cancel)
      (fun z hz => ⟨z - (x₂ - x₁), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                                      rw [map_sub, map_sub, hz, hx₁, hx₂]; ring, by ring⟩)
  have hbi : (Finset.univ : Finset (ZMod N)) =
      Finset.univ.biUnion fun z : ZMod d => Finset.univ.filter fun x : ZMod N => π x = z := by ext x; simp
  have hcard := congrArg Finset.card hbi; rw [Finset.card_biUnion] at hcard
  · have hsum : ∑ z : ZMod d, (Finset.univ.filter fun x : ZMod N => π x = z).card =
        d * (Finset.univ.filter fun x : ZMod N => π x = y).card := by
      rw [Finset.sum_congr rfl fun z _ => hker z y]; simp [ZMod.card]
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos d)
      (by rw [← hsum, ← hcard, Finset.card_univ, ZMod.card, Nat.mul_div_cancel' hd])
  · intro _ _ _ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro x h1 h2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

/-- Every fibre of `modProj p M r hrM` has cardinality `p ^ (M - r)`. -/
lemma card_modProj_fiber {p M r : ℕ} [NeZero (p ^ M)] [NeZero (p ^ r)]
    (hp : 0 < p) (hrM : r ≤ M) (y : ZMod (p ^ r)) :
    (Finset.univ.filter fun x : ZMod (p ^ M) => modProj p M r hrM x = y).card = p ^ (M - r) := by
  unfold modProj; rw [card_castHom_fiber (Nat.pow_dvd_pow p hrM) y,
    show p ^ M = p ^ r * p ^ (M - r) by rw [← pow_add, Nat.add_sub_of_le hrM],
    Nat.mul_div_cancel_left _ (pow_pos hp r)]

lemma isUnit_zmod_pow_iff_modProj {p M r : ℕ} [NeZero (p ^ M)] [NeZero (p ^ r)]
    (hp : p.Prime) (hr : 1 ≤ r) (hrM : r ≤ M) (x : ZMod (p ^ M)) :
    IsUnit x ↔ IsUnit (modProj p M r hrM x) := by
  rw [isUnit_iff_coprime_val, isUnit_iff_coprime_val,
    show (modProj p M r hrM x).val = x.val % p ^ r by
      change (ZMod.cast x : ZMod (p ^ r)).val = _; rw [ZMod.cast_eq_val, ZMod.val_natCast],
    coprime_prime_pow_iff hp (le_trans hr hrM), coprime_prime_pow_iff hp hr,
    Nat.dvd_mod_iff (dvd_pow_self p (by omega : r ≠ 0))]

private lemma isUnit_zmod_pow_iff_modP_ne_zero {p M : ℕ} [NeZero (p ^ M)] [NeZero p]
    (hp : p.Prime) (hM : 1 ≤ M) (x : ZMod (p ^ M)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p) x ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isUnit_iff_coprime_val, ← isUnit_iff_ne_zero, isUnit_iff_coprime_val,
    show (ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p) x).val = x.val % p by
      change (ZMod.cast x : ZMod p).val = _; rw [ZMod.cast_eq_val, ZMod.val_natCast],
    coprime_prime_pow_iff hp hM,
    show Nat.Coprime (x.val % p) p ↔ ¬ p ∣ x.val % p by
      simpa [pow_one] using coprime_prime_pow_iff (n := x.val % p) hp le_rfl,
    Nat.dvd_mod_iff dvd_rfl]

/-- Cardinality of `U_M = (ℤ/p^Mℤ)ˣ` for prime `p` and `M ≥ 1`. -/
lemma card_unitGroupFinset {p M : ℕ} [NeZero (p ^ M)] (hp : p.Prime) (hM : 1 ≤ M) :
    (unitGroupFinset p M).card = p ^ (M - 1) * (p - 1) := by
  have h1 : (unitGroupFinset p M).card = Fintype.card (ZMod (p ^ M))ˣ :=
    Finset.card_bij (fun u hu => ((mem_unitGroupFinset u).mp hu).unit)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ hab => by simpa using congrArg Units.val hab)
      (fun u _ => ⟨(u : ZMod (p ^ M)), (mem_unitGroupFinset _).mpr u.isUnit, Units.ext (by simp)⟩)
  rw [h1, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]

/-! ## 3. Exact Additive & Multiplicative Energy of `U_M` -/

/-- Exact additive representation count `r^+(s)` inside `U_M = (ℤ/p^Mℤ)ˣ`. -/
theorem addRepCount_unitGroupFinset {p M : ℕ} [NeZero (p ^ M)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hM : 1 ≤ M) (s : ZMod (p ^ M)) :
    ((unitGroupFinset p M ×ˢ unitGroupFinset p M).filter fun ab => ab.1 + ab.2 = s).card =
      if p ∣ s.val then p ^ (M - 1) * (p - 1) else p ^ (M - 1) * (p - 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hd : p ∣ p ^ M := dvd_pow_self p (by omega); let π := ZMod.castHom hd (ZMod p)
  have hbij : ((unitGroupFinset p M ×ˢ unitGroupFinset p M).filter fun ab => ab.1 + ab.2 = s).card =
      (Finset.univ.filter fun a : ZMod (p ^ M) => π a ≠ 0 ∧ π a ≠ π s).card :=
    Finset.card_bij (fun ab _ => ab.1)
      (fun ⟨a, b⟩ hab => by
        simp only [Finset.mem_filter, Finset.mem_product, mem_unitGroupFinset, Finset.mem_univ, true_and] at hab ⊢
        have hb := (isUnit_zmod_pow_iff_modP_ne_zero hp hM b).mp hab.1.2
        exact ⟨(isUnit_zmod_pow_iff_modP_ne_zero hp hM a).mp hab.1.1, fun heq => hb (by
          rw [eq_sub_of_add_eq' (show π a + π b = π s by rw [← map_add, hab.2]), heq, sub_self])⟩)
      (fun ⟨_, _⟩ h1 ⟨_, _⟩ h2 ha => by
        simp only [Finset.mem_filter] at h1 h2; dsimp only at ha; subst ha
        have := add_left_cancel (h1.2.trans h2.2.symm); subst this; rfl)
      (fun a ha => ⟨(a, s - a), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [Finset.mem_filter, Finset.mem_product, mem_unitGroupFinset, add_sub_cancel, and_true]
        exact ⟨(isUnit_zmod_pow_iff_modP_ne_zero hp hM a).mpr ha.1,
               (isUnit_zmod_pow_iff_modP_ne_zero hp hM (s - a)).mpr (by rw [map_sub]; exact sub_ne_zero.mpr ha.2.symm)⟩, rfl⟩)
  rw [hbij]; let allowed : Finset (ZMod p) := Finset.univ.filter fun r => r ≠ 0 ∧ r ≠ π s
  have hbi : (Finset.univ.filter fun a : ZMod (p ^ M) => π a ≠ 0 ∧ π a ≠ π s) =
      allowed.biUnion fun r => Finset.univ.filter fun a : ZMod (p ^ M) => π a = r := by ext a; simp [allowed]
  rw [hbi, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun r _ => by rw [card_castHom_fiber hd r, pow_div_self_pred hp.pos hM],
      Finset.sum_const, smul_eq_mul]
    have hzero : π s = 0 ↔ p ∣ s.val := by
      change (ZMod.cast s : ZMod p) = 0 ↔ p ∣ s.val; rw [ZMod.cast_eq_val, zmod_cast_zero_iff]
    by_cases hds : p ∣ s.val
    · simp only [hds, ↓reduceIte]
      rw [show allowed = Finset.univ.erase 0 by ext r; simp [allowed, hzero.mpr hds],
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; ring
    · simp only [hds, ↓reduceIte]
      rw [show allowed = (Finset.univ.erase 0).erase (π s) by ext r; simp [allowed, and_comm],
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hds (hzero.mp h), Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
        show p - 1 - 1 = p - 2 by omega]; ring
  · intro _ _ _ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro a h1 h2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

/-- Exact closed-form additive energy of `U_M = (ℤ/p^Mℤ)ˣ` for all odd primes `p ≥ 3`, `M ≥ 1`. -/
theorem unitGroup_addEnergy_eq {p M : ℕ} [NeZero (p ^ M)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hM : 1 ≤ M) :
    addEnergyMod (p ^ M) (unitGroupFinset p M) =
      p ^ (3 * M - 3) * (p - 1) * (p ^ 2 - 3 * p + 3) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hd : p ∣ p ^ M := dvd_pow_self p (by omega); let π := ZMod.castHom hd (ZMod p)
  unfold addEnergyMod
  simp_rw [show ∀ s : ZMod (p ^ M),
      ((unitGroupFinset p M ×ˢ unitGroupFinset p M).filter fun ab => ab.1 + ab.2 = s).card ^ 2 =
        if p ∣ s.val then (p ^ (M - 1) * (p - 1)) ^ 2 else (p ^ (M - 1) * (p - 2)) ^ 2 from fun s => by
    rw [addRepCount_unitGroupFinset hp hp3 hM s]; split_ifs <;> rfl,
    Finset.sum_ite, Finset.sum_const, smul_eq_mul]
  have hc0 : (Finset.univ.filter fun s : ZMod (p ^ M) => p ∣ s.val).card = p ^ (M - 1) := by
    rw [show (Finset.univ.filter fun s : ZMod (p ^ M) => p ∣ s.val) =
        Finset.univ.filter fun s : ZMod (p ^ M) => π s = 0 by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change p ∣ s.val ↔ (ZMod.cast s : ZMod p) = 0
      rw [ZMod.cast_eq_val, zmod_cast_zero_iff],
      card_castHom_fiber hd 0, pow_div_self_pred hp.pos hM]
  have hc1 : (Finset.univ.filter fun s : ZMod (p ^ M) => ¬ p ∣ s.val).card = p ^ (M - 1) * (p - 1) := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ZMod (p ^ M)))) (p := fun s => p ∣ s.val)
    rw [hc0, Finset.card_univ, ZMod.card] at hcomp
    have hsplit : p ^ M = p ^ (M - 1) + p ^ (M - 1) * (p - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ]
      zify [hp.one_le]; ring
    omega
  rw [hc0, hc1, show p ^ (3 * M - 3) = (p ^ (M - 1)) ^ 3 by
    rw [← pow_mul, show (M - 1) * 3 = 3 * M - 3 by omega]]
  zify [hp.one_le, show 2 ≤ p by omega, show 3 * p ≤ p ^ 2 by nlinarith]; ring

/-- Exact multiplicative energy of `U_M = (ℤ/p^Mℤ)ˣ`: `E_2^×(U_M) = p^(3M-3) (p-1)^3`. -/
theorem unitGroup_mulEnergy_eq {p M : ℕ} [NeZero (p ^ M)] (hp : p.Prime) (hM : 1 ≤ M) :
    mulEnergyMod (p ^ M) (unitGroupFinset p M) = p ^ (3 * M - 3) * (p - 1) ^ 3 := by
  unfold mulEnergyMod
  simp_rw [show ∀ t : ZMod (p ^ M),
      ((unitGroupFinset p M ×ˢ unitGroupFinset p M).filter fun ab => ab.1 * ab.2 = t).card ^ 2 =
        if t ∈ unitGroupFinset p M then (unitGroupFinset p M).card ^ 2 else 0 from fun t => by
    by_cases ht : t ∈ unitGroupFinset p M
    · have htu : IsUnit t := (mem_unitGroupFinset t).mp ht
      simp only [ht, ↓reduceIte]; congr 1
      refine Finset.card_bij (fun ab _ => ab.1)
        (fun _ hab => (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1)
        (fun ⟨_, _⟩ h1 ⟨_, _⟩ h2 ha => by
          simp only [Finset.mem_filter, Finset.mem_product, mem_unitGroupFinset] at h1 h2
          dsimp only at ha; subst ha
          have := h1.1.1.mul_left_cancel (h1.2.trans h2.2.symm); subst this; rfl)
        (fun a ha => by
          have hau : IsUnit a := (mem_unitGroupFinset a).mp ha
          exact ⟨(a, ↑hau.unit⁻¹ * t), by
            simp only [Finset.mem_filter, Finset.mem_product, mem_unitGroupFinset]
            exact ⟨⟨hau, hau.unit⁻¹.isUnit.mul htu⟩, by rw [← mul_assoc, zmod_mul_inv_eq_one hau, one_mul]⟩, rfl⟩)
    · simp only [ht, ↓reduceIte]
      have hemp : ((unitGroupFinset p M ×ˢ unitGroupFinset p M).filter fun ab => ab.1 * ab.2 = t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ⟨a, b⟩ hab hEq
        simp only [Finset.mem_product, mem_unitGroupFinset] at hab
        exact ht ((mem_unitGroupFinset t).mpr (hEq ▸ hab.1.mul hab.2))
      simp [hemp]]
  rw [sum_ite_mem_const, show (unitGroupFinset p M).card * (unitGroupFinset p M).card ^ 2 =
      (unitGroupFinset p M).card ^ 3 by ring, card_unitGroupFinset hp hM,
    mul_pow, ← pow_mul, show (M - 1) * 3 = 3 * M - 3 by omega]

/-- Exact random-normalised additive energy of `U_M`: `p(p^2 - 3p + 3)/(p-1)^3 = 1 + 1/(p-1)^3`. -/
theorem unitGroup_normAddEnergyRand_eq {p M : ℕ} [NeZero (p ^ M)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hM : 1 ≤ M) :
    normAddEnergyRand p M (unitGroupFinset p M) =
      (p : ℚ) * ((p : ℚ) ^ 2 - 3 * p + 3) / ((p : ℚ) - 1) ^ 3 ∧
    normAddEnergyRand p M (unitGroupFinset p M) = 1 + 1 / ((p : ℚ) - 1) ^ 3 := by
  unfold normAddEnergyRand; rw [unitGroup_addEnergy_eq hp hp3 hM, card_unitGroupFinset hp hM]
  have hp1_ne : (p : ℚ) - 1 ≠ 0 := by
    have : (3 : ℚ) ≤ p := by exact_mod_cast hp3
    linarith
  have hpm_ne : (p : ℚ) ^ (M - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hform : (((p ^ (3 * M - 3) * (p - 1) * (p ^ 2 - 3 * p + 3) : ℕ) : ℚ)) * (p ^ M : ℚ) /
      (((p ^ (M - 1) * (p - 1) : ℕ) : ℚ)) ^ 4 =
      (p : ℚ) * ((p : ℚ) ^ 2 - 3 * p + 3) / ((p : ℚ) - 1) ^ 3 := by
    push_cast [hp.one_le, show 3 * p ≤ p ^ 2 by nlinarith]
    rw [pow_split_pred_rat hM, show 3 * M - 3 = (M - 1) * 3 by omega, pow_mul]; field_simp [hpm_ne, hp1_ne]
  exact ⟨hform, by rw [hform]; field_simp [hp1_ne]; ring⟩

/-- Exact random-normalised multiplicative energy of `U_M`: identically `1`. -/
theorem unitGroup_normMulEnergyRand_eq {p M : ℕ} [NeZero (p ^ M)] (hp : p.Prime) (hM : 1 ≤ M) :
    normMulEnergyRand p M (unitGroupFinset p M) = 1 := by
  unfold normMulEnergyRand
  rw [unitGroup_mulEnergy_eq hp hM, card_unitGroupFinset hp hM, Nat.totient_prime_pow hp (by omega),
    show p ^ (3 * M - 3) * (p - 1) ^ 3 = (p ^ (M - 1) * (p - 1)) ^ 3 by
      rw [mul_pow, ← pow_mul, show (M - 1) * 3 = 3 * M - 3 by omega]]
  have hne : ((p ^ (M - 1) * (p - 1) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)).ne'
  rw [show (((p ^ (M - 1) * (p - 1)) ^ 3 : ℕ) : ℚ) * ((p ^ (M - 1) * (p - 1) : ℕ) : ℚ) =
      ((p ^ (M - 1) * (p - 1) : ℕ) : ℚ) ^ 4 by push_cast; ring, div_self (pow_ne_zero 4 hne)]

/-- Concrete specialisations of `normAddEnergyRand p M U_M`: `9/8`, `65/64`, `217/216`. -/
theorem unitGroup_normAddEnergyRand_p3_p5_p7 {M : ℕ} (hM : 1 ≤ M) :
    have : NeZero (3 ^ M) := ⟨pow_ne_zero M (by norm_num)⟩
    have : NeZero (5 ^ M) := ⟨pow_ne_zero M (by norm_num)⟩
    have : NeZero (7 ^ M) := ⟨pow_ne_zero M (by norm_num)⟩
    normAddEnergyRand 3 M (unitGroupFinset 3 M) = 9 / 8 ∧
    normAddEnergyRand 5 M (unitGroupFinset 5 M) = 65 / 64 ∧
    normAddEnergyRand 7 M (unitGroupFinset 7 M) = 217 / 216 := by
  have : NeZero (3 ^ M) := ⟨pow_ne_zero M (by norm_num)⟩
  have : NeZero (5 ^ M) := ⟨pow_ne_zero M (by norm_num)⟩
  have : NeZero (7 ^ M) := ⟨pow_ne_zero M (by norm_num)⟩
  exact ⟨by rw [(unitGroup_normAddEnergyRand_eq (by norm_num) (by norm_num) hM).2]; norm_num,
         by rw [(unitGroup_normAddEnergyRand_eq (by norm_num) (by norm_num) hM).2]; norm_num,
         by rw [(unitGroup_normAddEnergyRand_eq (by norm_num) (by norm_num) hM).2]; norm_num⟩

/-! ## 4. Simultaneous Additive & Multiplicative `p`-Adic Ball Coincidence -/

/-- Exact coincidence `u₀ + p^k ℤ/p^Mℤ = u₀ (1 + p^k ℤ/p^Mℤ)` for every unit `u₀ ∈ U_M`. -/
theorem addPadicBall_eq_mulPadicBall {p M k : ℕ} [NeZero (p ^ M)]
    {u₀ : ZMod (p ^ M)} (hu₀ : IsUnit u₀) :
    addPadicBall p M k u₀ = mulPadicBall p M k u₀ := by
  ext x; simp only [addPadicBall, mulPadicBall, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨t, hx⟩ => ⟨↑hu₀.unit⁻¹ * t, by
      rw [hx, mul_add, mul_one, ← mul_assoc u₀ (p ^ k : ZMod (p ^ M)),
        mul_comm u₀ (p ^ k : ZMod (p ^ M)), mul_assoc, ← mul_assoc u₀,
        zmod_mul_inv_eq_one hu₀, one_mul]⟩,
    fun ⟨t, hx⟩ => ⟨u₀ * t, by rw [hx]; ring⟩⟩

/-- Membership in `addPadicBall p M k u₀` is equivalent to `x - u₀ ∈ (p^k)`. -/
lemma mem_addPadicBall_iff_ideal {p M k : ℕ} [NeZero (p ^ M)] (u₀ x : ZMod (p ^ M)) :
    x ∈ addPadicBall p M k u₀ ↔ x - u₀ ∈ Ideal.span {(p ^ k : ZMod (p ^ M))} := by
  simp only [addPadicBall, Finset.mem_filter, Finset.mem_univ, true_and, Ideal.mem_span_singleton,
    dvd_iff_exists_eq_mul_right]
  exact ⟨fun ⟨t, hx⟩ => ⟨t, by rw [hx]; ring⟩, fun ⟨t, ht⟩ => ⟨t, eq_add_of_sub_eq' ht⟩⟩

/-- Exact cardinality `|u₀ + p^k ℤ/p^Mℤ| = p ^ (M - k)` for `0 < p` and `k ≤ M`. -/
lemma card_addPadicBall {p M k : ℕ} [NeZero (p ^ M)] (hp : 0 < p) (hkM : k ≤ M)
    (u₀ : ZMod (p ^ M)) : (addPadicBall p M k u₀).card = p ^ (M - k) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne'⟩
  have hbij : (addPadicBall p M k u₀).card =
      (Finset.univ.filter fun y : ZMod (p ^ M) => modProj p M k hkM y = 0).card :=
    Finset.card_bij (fun x _ => x - u₀)
      (fun x hx => by simp only [addPadicBall, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                      rcases hx with ⟨t, rfl⟩
                      rw [add_sub_cancel_left, map_mul, map_pow, map_natCast,
                        show (p : ZMod (p ^ k)) ^ k = 0 by rw [← Nat.cast_pow, zmod_cast_zero_iff], zero_mul])
      (fun _ _ _ _ => sub_left_inj.mp)
      (fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rcases zmod_cast_zero_iff.mp (by change (ZMod.cast y : ZMod (p ^ k)) = 0 at hy; rwa [ZMod.cast_eq_val] at hy)
          with ⟨t, ht⟩
        exact ⟨u₀ + y, by
          simp only [addPadicBall, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(t : ZMod (p ^ M)), by congr 1; rw [← ZMod.natCast_zmod_val y, ht, Nat.cast_mul, Nat.cast_pow]⟩, by ring⟩)
  rw [hbij, card_modProj_fiber hp hkM 0]

private lemma isUnit_one_add_pow_mul {p M k : ℕ} [NeZero (p ^ M)]
    (hp : p.Prime) (hM : 1 ≤ M) (hk1 : 1 ≤ k) (t : ZMod (p ^ M)) :
    IsUnit (1 + (p ^ k : ZMod (p ^ M)) * t) := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : Fact p.Prime := ⟨hp⟩
  refine (isUnit_zmod_pow_iff_modP_ne_zero hp hM _).mpr ?_
  rw [map_add, map_one, map_mul, map_pow, map_natCast,
    zmod_cast_zero_iff.mpr dvd_rfl, zero_pow (by omega), zero_mul, add_zero]; exact one_ne_zero

lemma energy_ratio_eq_of_eq {p M : ℕ} [NeZero (p ^ M)] (hp : p.Prime) (hM : 1 ≤ M)
    {A : Finset (ZMod (p ^ M))} (hE : addEnergyMod (p ^ M) A = mulEnergyMod (p ^ M) A)
    (hE_pos : 0 < mulEnergyMod (p ^ M) A) (hA_pos : 0 < A.card) :
    normAddEnergyRand p M A / normMulEnergyRand p M A = (p : ℚ) / ((p : ℚ) - 1) := by
  have hE_ne : (mulEnergyMod (p ^ M) A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hE_pos.ne'
  have hAc_ne : (A.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hA_pos.ne'
  have hpm_ne : (p : ℚ) ^ (M - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hp1_ne : (p : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  unfold normAddEnergyRand normMulEnergyRand
  rw [hE, Nat.totient_prime_pow hp (by omega), pow_split_pred_rat hM,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
  field_simp [hE_ne, hAc_ne, hpm_ne, hp1_ne]

/-- Simultaneous unit-coset energy, doubling, and normalised ratio for all `1 ≤ k ≤ M`. -/
theorem padicBall_energy_and_doubling_eq {p M k : ℕ} [NeZero (p ^ M)]
    (hp : p.Prime) (hM : 1 ≤ M) (hk1 : 1 ≤ k) (hkM : k ≤ M)
    {u₀ : ZMod (p ^ M)} (hu₀ : IsUnit u₀) :
    let B := addPadicBall p M k u₀
    B.card = p ^ (M - k) ∧ addEnergyMod (p ^ M) B = B.card ^ 3 ∧
    mulEnergyMod (p ^ M) B = B.card ^ 3 ∧ (addSumset (p ^ M) B).card = B.card ∧
    (mulProdset (p ^ M) B).card = B.card ∧
    normAddEnergyRand p M B / normMulEnergyRand p M B = (p : ℚ) / ((p : ℚ) - 1) := by
  intro B
  have hBcard : B.card = p ^ (M - k) := card_addPadicBall hp.pos hkM u₀
  have hBmul : B = mulPadicBall p M k u₀ := addPadicBall_eq_mulPadicBall hu₀
  have hB_unit : ∀ a ∈ B, IsUnit a := fun a ha => by
    rcases (Finset.mem_filter.mp (hBmul ▸ ha)).2 with ⟨t, rfl⟩
    exact hu₀.mul (isUnit_one_add_pow_mul hp hM hk1 t)
  have hsum_eq : addSumset (p ^ M) B = addPadicBall p M k (2 * u₀) := by
    ext s; simp only [addSumset, Finset.mem_image, Finset.mem_product, B, addPadicBall,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨⟨t₁, h1⟩, ⟨t₂, h2⟩⟩, hs⟩ => ⟨t₁ + t₂, by rw [← hs, h1, h2]; ring⟩,
           fun ⟨t, hs⟩ => ⟨(u₀, u₀ + (p ^ k : ZMod (p ^ M)) * t), ⟨⟨0, by ring⟩, ⟨t, rfl⟩⟩, by rw [hs]; ring⟩⟩
  have hprod_eq : mulProdset (p ^ M) B = mulPadicBall p M k (u₀ ^ 2) := by
    ext s; simp only [mulProdset, Finset.mem_image, Finset.mem_product, hBmul, mulPadicBall,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨⟨t₁, h1⟩, ⟨t₂, h2⟩⟩, hs⟩ =>
        ⟨t₁ + t₂ + (p ^ k : ZMod (p ^ M)) * t₁ * t₂, by rw [← hs, h1, h2]; ring⟩,
      fun ⟨t, hs⟩ => ⟨(u₀, u₀ * (1 + (p ^ k : ZMod (p ^ M)) * t)), ⟨⟨0, by ring⟩, ⟨t, rfl⟩⟩, by rw [hs]; ring⟩⟩
  have hEadd : addEnergyMod (p ^ M) B = B.card ^ 3 := by
    unfold addEnergyMod
    simp_rw [show ∀ s : ZMod (p ^ M), ((B ×ˢ B).filter fun ab => ab.1 + ab.2 = s).card ^ 2 =
        if s ∈ addPadicBall p M k (2 * u₀) then B.card ^ 2 else 0 from fun s => by
      by_cases hs : s ∈ addPadicBall p M k (2 * u₀)
      · simp only [hs, ↓reduceIte]; congr 1
        rcases (Finset.mem_filter.mp hs).2 with ⟨t, rfl⟩
        exact Finset.card_bij (fun ab _ => ab.1)
          (fun _ hab => (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1)
          (fun ⟨_, _⟩ h1 ⟨_, _⟩ h2 ha => by
            simp only [Finset.mem_filter] at h1 h2; dsimp only at ha; subst ha
            have := add_left_cancel (h1.2.trans h2.2.symm); subst this; rfl)
          (fun a ha => by
            rcases (Finset.mem_filter.mp ha).2 with ⟨t₁, rfl⟩
            exact ⟨(u₀ + (p ^ k : ZMod (p ^ M)) * t₁, u₀ + (p ^ k : ZMod (p ^ M)) * (t - t₁)), by
              simp only [Finset.mem_filter, Finset.mem_product, B, addPadicBall, Finset.mem_univ, true_and]
              exact ⟨⟨⟨t₁, rfl⟩, ⟨t - t₁, rfl⟩⟩, by ring⟩, rfl⟩)
      · simp only [hs, ↓reduceIte]
        have hemp : ((B ×ˢ B).filter fun ab => ab.1 + ab.2 = s) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro ⟨a, b⟩ hab hEq
          exact hs (hsum_eq ▸ Finset.mem_image.mpr ⟨(a, b), hab, hEq⟩)
        simp [hemp]]
    rw [sum_ite_mem_const, card_addPadicBall hp.pos hkM (2 * u₀), ← hBcard]; ring
  have hEmul : mulEnergyMod (p ^ M) B = B.card ^ 3 := by
    unfold mulEnergyMod
    have hrep : ∀ s : ZMod (p ^ M), ((B ×ˢ B).filter fun ab => ab.1 * ab.2 = s).card ^ 2 =
        if s ∈ mulPadicBall p M k (u₀ ^ 2) then B.card ^ 2 else 0 := fun s => by
      by_cases hs : s ∈ mulPadicBall p M k (u₀ ^ 2)
      · simp only [hs, ↓reduceIte]; congr 1
        rcases (Finset.mem_filter.mp hs).2 with ⟨t, rfl⟩
        exact Finset.card_bij (fun ab _ => ab.1)
          (fun _ hab => (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1)
          (fun ⟨a₁, _⟩ h1 ⟨_, _⟩ h2 ha => by
            simp only [Finset.mem_filter, Finset.mem_product] at h1 h2; dsimp only at ha; subst ha
            have := (hB_unit a₁ h1.1.1).mul_left_cancel (h1.2.trans h2.2.symm); subst this; rfl)
          (fun a ha => by
            rcases (Finset.mem_filter.mp (hBmul ▸ ha)).2 with ⟨t₁, ha_eq⟩
            have hfu := isUnit_one_add_pow_mul hp hM hk1 t₁
            let b := u₀ * (1 + (p ^ k : ZMod (p ^ M)) * (↑hfu.unit⁻¹ * (t - t₁)))
            have hmul : a * b = u₀ ^ 2 * (1 + (p ^ k : ZMod (p ^ M)) * t) := by
              show a * (u₀ * (1 + _)) = _; rw [ha_eq]
              calc u₀ * (1 + (p ^ k : ZMod (p ^ M)) * t₁) *
                    (u₀ * (1 + (p ^ k : ZMod (p ^ M)) * (↑hfu.unit⁻¹ * (t - t₁))))
                  = u₀ ^ 2 * (1 + (p ^ k : ZMod (p ^ M)) * t₁ + (p ^ k : ZMod (p ^ M)) *
                      ((1 + (p ^ k : ZMod (p ^ M)) * t₁) * ↑hfu.unit⁻¹ * (t - t₁))) := by ring
                _ = u₀ ^ 2 * (1 + (p ^ k : ZMod (p ^ M)) * t) := by rw [zmod_mul_inv_eq_one hfu, one_mul]; ring
            have hbu : b ∈ B := by
              rw [hBmul]; simp only [mulPadicBall, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨↑hfu.unit⁻¹ * (t - t₁), rfl⟩
            exact ⟨(a, b), by simp [ha, hbu, hmul], rfl⟩)
      · simp only [hs, ↓reduceIte]
        have hemp : ((B ×ˢ B).filter fun ab => ab.1 * ab.2 = s) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro ⟨a, b⟩ hab hEq
          exact hs (hprod_eq ▸ Finset.mem_image.mpr ⟨(a, b), hab, hEq⟩)
        simp [hemp]
    rw [Finset.sum_congr rfl fun s _ => hrep s, sum_ite_mem_const,
      ← addPadicBall_eq_mulPadicBall (hu₀.pow 2), card_addPadicBall hp.pos hkM (u₀ ^ 2), ← hBcard]; ring
  have hBpos : 0 < B.card := by rw [hBcard]; exact pow_pos hp.pos _
  exact ⟨hBcard, hEadd, hEmul,
    by rw [hsum_eq, card_addPadicBall hp.pos hkM (2 * u₀), hBcard],
    by rw [hprod_eq, ← addPadicBall_eq_mulPadicBall (hu₀.pow 2), card_addPadicBall hp.pos hkM (u₀ ^ 2), hBcard],
    energy_ratio_eq_of_eq hp hM (hEadd.trans hEmul.symm) (by rw [hEmul]; exact pow_pos hBpos 3) hBpos⟩


end CollatzAnalytic.KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceCore

/- APAF Bioinformatics | KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceBase.lean | Approved | 2026-12-27 -/
