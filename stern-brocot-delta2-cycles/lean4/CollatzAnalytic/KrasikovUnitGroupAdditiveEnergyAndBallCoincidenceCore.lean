/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Unit-Group Additive Energy & `p`-Adic Ball Coincidence (`SB #694` Core)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; pure Mathlib, zero legacy
`#613`/`#614`/`#689` hub imports) arithmetic-combinatorial formalisation of Wave L13
(`DE-0528`):
1. Exact closed-form additive and multiplicative energy of `U_M = (ℤ/p^Mℤ)ˣ` for all odd
   primes `p ≥ 3` and all `M ≥ 1`, with normalised values `1 + 1/(p-1)^3` (`9/8`, `65/64`,
   `217/216`) and `1`.
2. Simultaneous additive/multiplicative `p`-adic ball coincidence
   `u₀ + p^k ℤ/p^Mℤ = u₀ (1 + p^k ℤ/p^Mℤ)` (`1 ≤ k ≤ M`), cardinality `p^(M-k)`,
   `E_2^+ = E_2^× = |B|^3`, `|B + B| = |B · B| = |B|`, and ratio `p/(p-1)`.
3. Linearised regime (`2k ≥ M`) subset equality and lifting scaling across `π⁻¹(S)`.
4. Sharp `k = 0` (`{1, -1}` mod odd `N ≥ 3`: `6 < 8`, `3 > 2`), `2k < M` (`{7, 70, 214}`
   mod `243`: `15 < 19`), and non-singleton `mod p^2` lift witnesses (`9/8`, `15/16`),
   bundled in `krasikov_unit_group_additive_energy_and_ball_coincidence_core`.

Scope note: Exact Side-A additive-combinatorial theorem explaining why `𝔽_p` sum-product
separation collapses on `p`-adic balls and linearised subsets inside `ℤ/p^Mℤ`. This module
does not prove `Q1` or close Collatz (`collatz_conjecture_closed = false`).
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

private lemma zmod_cast_zero_iff {N a : ℕ} : (a : ZMod N) = 0 ↔ N ∣ a :=
  CharP.cast_eq_zero_iff (ZMod N) N a

private lemma isUnit_iff_coprime_val {N : ℕ} [NeZero N] (x : ZMod N) :
    IsUnit x ↔ Nat.Coprime x.val N := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact ZMod.isUnit_iff_coprime x.val N

lemma mem_unitGroupFinset {p M : ℕ} [NeZero (p ^ M)] (u : ZMod (p ^ M)) :
    u ∈ unitGroupFinset p M ↔ IsUnit u := by simp [unitGroupFinset, isUnit_iff_coprime_val]

private lemma zmod_mul_inv_eq_one {N : ℕ} [NeZero N] {c : ZMod N} (hc : IsUnit c) :
    c * (hc.unit⁻¹ : (ZMod N)ˣ) = 1 := by
  change (hc.unit : ZMod N) * (hc.unit⁻¹ : (ZMod N)ˣ) = 1; exact hc.unit.mul_inv

private lemma coprime_prime_pow_iff {p n k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.Coprime n (p ^ k) ↔ ¬ p ∣ n :=
  ⟨fun hc hd => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_pow_self p (by omega))),
   fun hnd => (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right k⟩

private lemma pow_div_self_pred {p M : ℕ} (hp : 0 < p) (hM : 1 ≤ M) : p ^ M / p = p ^ (M - 1) := by
  rw [show p ^ M = p * p ^ (M - 1) by conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ'],
    Nat.mul_div_cancel_left _ hp]

private lemma pow_split_pred_rat {p M : ℕ} (hM : 1 ≤ M) :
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

private lemma sum_sq_filter_eq_sum_image {α β : Type*} [DecidableEq β] [Fintype β]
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

private lemma isUnit_zmod_pow_iff_modProj {p M r : ℕ} [NeZero (p ^ M)] [NeZero (p ^ r)]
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

private lemma energy_ratio_eq_of_eq {p M : ℕ} [NeZero (p ^ M)] (hp : p.Prime) (hM : 1 ≤ M)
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

/-! ## 5. Linearised Regime (`2k ≥ M`) & Lifting Scaling -/

/-- For every non-empty subset `A ⊆ u₀ + p^k ℤ/p^Mℤ` with `2k ≥ M`, additive and
multiplicative energies and doubling sizes coincide identically. -/
theorem linearised_ball_subset_energy_eq {p M k : ℕ} [NeZero (p ^ M)]
    (hp : p.Prime) (hM : 1 ≤ M) (hlin : M ≤ 2 * k)
    {u₀ : ZMod (p ^ M)} (hu₀ : IsUnit u₀)
    {A : Finset (ZMod (p ^ M))} (hA_sub : A ⊆ addPadicBall p M k u₀) (hA_ne : A.Nonempty) :
    addEnergyMod (p ^ M) A = mulEnergyMod (p ^ M) A ∧
    (addSumset (p ^ M) A).card = (mulProdset (p ^ M) A).card ∧
    normAddEnergyRand p M A / normMulEnergyRand p M A = (p : ℚ) / ((p : ℚ) - 1) := by
  have hsq0 : (p ^ k : ZMod (p ^ M)) * (p ^ k : ZMod (p ^ M)) = 0 := by
    rw [← pow_add, ← two_mul, ← Nat.cast_pow, zmod_cast_zero_iff]; exact Nat.pow_dvd_pow p hlin
  have hphi : ∀ a b : ZMod (p ^ M), a ∈ A → b ∈ A → u₀ * (a + b - u₀) = a * b := fun a b ha hb => by
    rcases (Finset.mem_filter.mp (hA_sub ha)).2 with ⟨t₁, rfl⟩
    rcases (Finset.mem_filter.mp (hA_sub hb)).2 with ⟨t₂, rfl⟩
    calc u₀ * ((u₀ + (p ^ k : ZMod (p ^ M)) * t₁) + (u₀ + (p ^ k : ZMod (p ^ M)) * t₂) - u₀)
        = u₀ ^ 2 + u₀ * (p ^ k : ZMod (p ^ M)) * (t₁ + t₂) +
            ((p ^ k : ZMod (p ^ M)) * (p ^ k : ZMod (p ^ M))) * (t₁ * t₂) := by rw [hsq0]; ring
      _ = _ := by ring
  have hphi_inj : Function.Injective (fun s : ZMod (p ^ M) => u₀ * (s - u₀)) :=
    fun _ _ h => sub_left_inj.mp (hu₀.mul_left_cancel h)
  have hE_eq : addEnergyMod (p ^ M) A = mulEnergyMod (p ^ M) A := by
    rw [addEnergyMod_eq_quad_card, mulEnergyMod_eq_quad_card]; congr 1
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨h, hEq⟩ => ⟨h, by rw [← hphi a b h.1.1 h.1.2, ← hphi c d h.2.1 h.2.2, hEq]⟩,
           fun ⟨h, hEq⟩ => ⟨h, hphi_inj (by dsimp only; rwa [hphi a b h.1.1 h.1.2, hphi c d h.2.1 h.2.2])⟩⟩
  have hS_eq : (addSumset (p ^ M) A).card = (mulProdset (p ^ M) A).card := by
    have himg : mulProdset (p ^ M) A = (addSumset (p ^ M) A).image (fun s => u₀ * (s - u₀)) := by
      ext y; simp only [mulProdset, addSumset, Finset.mem_image, Finset.mem_product]
      exact ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, hy⟩ => ⟨a + b, ⟨(a, b), ⟨ha, hb⟩, rfl⟩, hy ▸ hphi a b ha hb⟩,
             fun ⟨_, ⟨⟨a, b⟩, ⟨ha, hb⟩, hs⟩, hy⟩ => ⟨(a, b), ⟨ha, hb⟩, by rw [← hy, ← hs, hphi a b ha hb]⟩⟩
    rw [himg, Finset.card_image_of_injective _ hphi_inj]
  rcases hA_ne with ⟨a₀, ha₀⟩
  have hEpos : 0 < mulEnergyMod (p ^ M) A := by
    rw [mulEnergyMod_eq_quad_card]; exact Finset.card_pos.mpr ⟨((a₀, a₀), (a₀, a₀)), by simp [ha₀]⟩
  exact ⟨hE_eq, hS_eq, energy_ratio_eq_of_eq hp hM hE_eq hEpos (Finset.card_pos.mpr ⟨a₀, ha₀⟩)⟩

private lemma card_lift_rep_eq {p M r : ℕ} [NeZero (p ^ M)] [NeZero (p ^ r)]
    (hp : 0 < p) (hrM : r ≤ M) (A : Finset (ZMod (p ^ M))) (S : Finset (ZMod (p ^ r)))
    (hA : ∀ u, u ∈ A ↔ modProj p M r hrM u ∈ S)
    (opM : ZMod (p ^ M) → ZMod (p ^ M) → ZMod (p ^ M))
    (opr : ZMod (p ^ r) → ZMod (p ^ r) → ZMod (p ^ r)) (t : ZMod (p ^ M))
    (hmap : ∀ a b, opM a b = t → opr (modProj p M r hrM a) (modProj p M r hrM b) = modProj p M r hrM t)
    (huniq : ∀ a b₁ b₂, a ∈ A → opM a b₁ = t → opM a b₂ = t → b₁ = b₂)
    (hex : ∀ a sa sb, sa ∈ S → sb ∈ S → opr sa sb = modProj p M r hrM t →
      modProj p M r hrM a = sa → ∃ b, b ∈ A ∧ opM a b = t ∧ modProj p M r hrM b = sb) :
    ((A ×ˢ A).filter fun ab => opM ab.1 ab.2 = t).card =
      p ^ (M - r) * ((S ×ˢ S).filter fun ab => opr ab.1 ab.2 = modProj p M r hrM t).card := by
  let π := modProj p M r hrM
  let R := (S ×ˢ S).filter fun ab => opr ab.1 ab.2 = π t
  let L := (A ×ˢ A).filter fun ab => opM ab.1 ab.2 = t
  have hfib : L.card = ∑ sr ∈ R, (L.filter fun ab => (π ab.1, π ab.2) = sr).card :=
    Finset.card_eq_sum_card_fiberwise fun ⟨a, b⟩ hab => by
      simp only [Finset.mem_coe, L, R, Finset.mem_filter, Finset.mem_product] at hab ⊢
      exact ⟨⟨(hA a).mp hab.1.1, (hA b).mp hab.1.2⟩, hmap a b hab.2⟩
  calc L.card = ∑ sr ∈ R, (L.filter fun ab => (π ab.1, π ab.2) = sr).card := hfib
    _ = ∑ _sr ∈ R, p ^ (M - r) := Finset.sum_congr rfl fun ⟨sa, sb⟩ hsr => by
        simp only [R, Finset.mem_filter, Finset.mem_product] at hsr
        have hbij : (L.filter fun ab => (π ab.1, π ab.2) = (sa, sb)).card =
            (Finset.univ.filter fun a : ZMod (p ^ M) => π a = sa).card :=
          Finset.card_bij (fun ab _ => ab.1)
            (fun ab hab => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hab ⊢; exact hab.2.1)
            (fun ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 ha => by
              simp only [L, Finset.mem_filter, Finset.mem_product] at h1 h2; dsimp only at ha; subst ha
              have := huniq a₁ b₁ b₂ h1.1.1.1 h1.1.2 h2.1.2; subst this; rfl)
            (fun a ha => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
              obtain ⟨b, hbA, hab, hpb⟩ := hex a sa sb hsr.1.1 hsr.1.2 hsr.2 ha
              exact ⟨(a, b), by simp [L, (hA a).mpr (ha.symm ▸ hsr.1.1), hbA, hab, ha]; exact hpb, rfl⟩)
        rw [hbij, card_modProj_fiber hp hrM sa]
    _ = p ^ (M - r) * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_sq_lift_biUnion {p M r : ℕ} [NeZero (p ^ M)] [NeZero (p ^ r)]
    (hp : 0 < p) (hrM : r ≤ M) (g : ZMod (p ^ r) → ℕ) :
    ∑ t : ZMod (p ^ M), (p ^ (M - r) * g (modProj p M r hrM t)) ^ 2 =
      p ^ (3 * (M - r)) * ∑ tr : ZMod (p ^ r), g tr ^ 2 := by
  let π := modProj p M r hrM
  conv_lhs => rw [show (Finset.univ : Finset (ZMod (p ^ M))) =
    Finset.univ.biUnion fun tr : ZMod (p ^ r) => Finset.univ.filter fun t => π t = tr by ext t; simp]
  rw [Finset.sum_biUnion]
  · calc ∑ tr : ZMod (p ^ r), ∑ t ∈ Finset.univ.filter (fun t => π t = tr), (p ^ (M - r) * g (π t)) ^ 2
        = ∑ tr : ZMod (p ^ r), p ^ (M - r) * (p ^ (M - r) * g tr) ^ 2 :=
          Finset.sum_congr rfl fun tr _ => by
            rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2],
              Finset.sum_const, smul_eq_mul, card_modProj_fiber hp hrM tr]
      _ = p ^ (3 * (M - r)) * ∑ tr : ZMod (p ^ r), g tr ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add, show (M - r) + (M - r) * 2 = 3 * (M - r) by omega]
  · intro _ _ _ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro x h1 h2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

/-- Lifting any unit subset `S ⊆ U_r` to `A = π⁻¹(S) ⊆ U_M` scales both energies by
`p ^ (3 * (M - r))` and preserves both normalised energies identically. -/
theorem unitGroup_lift_energy_scaling {p M r : ℕ} [NeZero (p ^ M)] [NeZero (p ^ r)]
    (hp : p.Prime) (hr : 1 ≤ r) (hrM : r ≤ M)
    {S : Finset (ZMod (p ^ r))} (hS_sub : S ⊆ unitGroupFinset p r) (hS_ne : S.Nonempty) :
    let A : Finset (ZMod (p ^ M)) := Finset.univ.filter fun u => modProj p M r hrM u ∈ S
    A.card = p ^ (M - r) * S.card ∧
    addEnergyMod (p ^ M) A = p ^ (3 * (M - r)) * addEnergyMod (p ^ r) S ∧
    mulEnergyMod (p ^ M) A = p ^ (3 * (M - r)) * mulEnergyMod (p ^ r) S ∧
    normAddEnergyRand p M A = normAddEnergyRand p r S ∧
    normMulEnergyRand p M A = normMulEnergyRand p r S ∧
    normAddEnergyRand p M A / normMulEnergyRand p M A =
      ((p : ℚ) / ((p : ℚ) - 1)) * ((addEnergyMod (p ^ r) S : ℚ) / (mulEnergyMod (p ^ r) S : ℚ)) := by
  intro A; let π := modProj p M r hrM
  have hA_mem : ∀ u, u ∈ A ↔ π u ∈ S := fun u => by simp [A, π]
  have hS_unit : ∀ s ∈ S, IsUnit s := fun s hs => (mem_unitGroupFinset s).mp (hS_sub hs)
  have hA_card : A.card = p ^ (M - r) * S.card := by
    rw [show A = S.biUnion fun s => Finset.univ.filter fun u => π u = s by ext u; simp [A, π],
      Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun s _ => card_modProj_fiber hp.pos hrM s,
        Finset.sum_const, smul_eq_mul, mul_comm]
    · intro _ _ _ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro u h1 h2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  have hEadd : addEnergyMod (p ^ M) A = p ^ (3 * (M - r)) * addEnergyMod (p ^ r) S := by
    have hrep : ∀ s : ZMod (p ^ M), ((A ×ˢ A).filter fun ab => ab.1 + ab.2 = s).card =
        p ^ (M - r) * ((S ×ˢ S).filter fun ab => ab.1 + ab.2 = π s).card := fun s =>
      card_lift_rep_eq hp.pos hrM A S hA_mem (· + ·) (· + ·) s
        (fun a b h => by rw [← map_add, h])
        (fun _ _ _ _ h1 h2 => add_left_cancel (h1.trans h2.symm))
        (fun a sa sb _ hsb hss ha => by
          have hpb : π (s - a) = sb := by rw [map_sub, ha, ← hss, add_sub_cancel_left]
          exact ⟨s - a, (hA_mem _).mpr (hpb.symm ▸ hsb), by ring, hpb⟩)
    let ga : ZMod (p ^ r) → ℕ := fun sr => ((S ×ˢ S).filter fun ab => ab.1 + ab.2 = sr).card
    have hstep1 : addEnergyMod (p ^ M) A =
        ∑ s : ZMod (p ^ M), (p ^ (M - r) * ga (modProj p M r hrM s)) ^ 2 := by
      unfold addEnergyMod; exact Finset.sum_congr rfl fun s _ => by rw [hrep s]
    rw [hstep1, sum_sq_lift_biUnion hp.pos hrM ga]; rfl
  have hEmul : mulEnergyMod (p ^ M) A = p ^ (3 * (M - r)) * mulEnergyMod (p ^ r) S := by
    have hrep : ∀ t : ZMod (p ^ M), ((A ×ˢ A).filter fun ab => ab.1 * ab.2 = t).card =
        p ^ (M - r) * ((S ×ˢ S).filter fun ab => ab.1 * ab.2 = π t).card := fun t =>
      card_lift_rep_eq hp.pos hrM A S hA_mem (· * ·) (· * ·) t
        (fun a b h => by rw [← map_mul, h])
        (fun a _ _ ha h1 h2 =>
          ((isUnit_zmod_pow_iff_modProj hp hr hrM a).mpr (hS_unit _ ((hA_mem a).mp ha))).mul_left_cancel
            (h1.trans h2.symm))
        (fun a sa sb hsa hsb hss ha => by
          have hau : IsUnit a := (isUnit_zmod_pow_iff_modProj hp hr hrM a).mpr (ha.symm ▸ hS_unit sa hsa)
          have hmul : a * (↑hau.unit⁻¹ * t) = t := by rw [← mul_assoc, zmod_mul_inv_eq_one hau, one_mul]
          have hpb : π (↑hau.unit⁻¹ * t) = sb :=
            (hS_unit sa hsa).mul_left_cancel (by rw [← ha, ← map_mul, hmul, ha, hss])
          exact ⟨↑hau.unit⁻¹ * t, (hA_mem _).mpr (hpb.symm ▸ hsb), hmul, hpb⟩)
    let gm : ZMod (p ^ r) → ℕ := fun sr => ((S ×ˢ S).filter fun ab => ab.1 * ab.2 = sr).card
    have hstep1 : mulEnergyMod (p ^ M) A =
        ∑ t : ZMod (p ^ M), (p ^ (M - r) * gm (modProj p M r hrM t)) ^ 2 := by
      unfold mulEnergyMod; exact Finset.sum_congr rfl fun t _ => by rw [hrep t]
    rw [hstep1, sum_sq_lift_biUnion hp.pos hrM gm]; rfl
  have hpr_ne : (p : ℚ) ^ (M - r) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hnorm_add : normAddEnergyRand p M A = normAddEnergyRand p r S := by
    unfold normAddEnergyRand; rw [hEadd, hA_card]; push_cast
    rw [show (p : ℚ) ^ M = (p : ℚ) ^ (M - r) * (p : ℚ) ^ r by rw [← pow_add, Nat.sub_add_cancel hrM],
      show 3 * (M - r) = (M - r) * 3 by omega, pow_mul]; field_simp [hpr_ne]
  have hnorm_mul : normMulEnergyRand p M A = normMulEnergyRand p r S := by
    unfold normMulEnergyRand
    rw [hEmul, hA_card, Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega),
      show p ^ (M - 1) = p ^ (M - r) * p ^ (r - 1) by rw [← pow_add, show (M - r) + (r - 1) = M - 1 by omega]]
    push_cast; rw [show 3 * (M - r) = (M - r) * 3 by omega, pow_mul]; field_simp [hpr_ne]
  have hratio : normAddEnergyRand p M A / normMulEnergyRand p M A =
      ((p : ℚ) / ((p : ℚ) - 1)) * ((addEnergyMod (p ^ r) S : ℚ) / (mulEnergyMod (p ^ r) S : ℚ)) := by
    rw [hnorm_add, hnorm_mul]; rcases hS_ne with ⟨s₀, hs₀⟩
    have hSc_ne : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨s₀, hs₀⟩).ne'
    have hEm_ne : (mulEnergyMod (p ^ r) S : ℚ) ≠ 0 := by
      have hpos : 0 < mulEnergyMod (p ^ r) S := by
        rw [mulEnergyMod_eq_quad_card]
        exact Finset.card_pos.mpr ⟨((s₀, s₀), (s₀, s₀)), by simp [hs₀]⟩
      exact Nat.cast_ne_zero.mpr hpos.ne'
    have hpm_ne : (p : ℚ) ^ (r - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hp1_ne : (p : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
      linarith
    unfold normAddEnergyRand normMulEnergyRand
    rw [Nat.totient_prime_pow hp (by omega), pow_split_pred_rat hr,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
    field_simp [hSc_ne, hEm_ne, hp1_ne, hpm_ne]
  exact ⟨hA_card, hEadd, hEmul, hnorm_add, hnorm_mul, hratio⟩

/-! ## 6. Sharpness Counterexamples & Principal `SB #694` Bundle -/

/-- For every odd modulus `N ≥ 3`, `S = {1, -1} ⊆ ZMod N` satisfies `E_2^+ = 6 < 8 = E_2^×`
and `|S + S| = 3 > 2 = |S · S|`, showing `k ≥ 1` is sharp. -/
theorem odd_mod_one_neg_one_separation {N : ℕ} [NeZero N] (hN : 3 ≤ N) (hodd : Odd N) :
    let S : Finset (ZMod N) := {1, -1}
    S.card = 2 ∧ addEnergyMod N S = 6 ∧ mulEnergyMod N S = 8 ∧
    (addSumset N S).card = 3 ∧ (mulProdset N S).card = 2 := by
  intro S
  have hnd2 : ¬ N ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hnd4 : ¬ N ∣ 4 := fun h => by
    have := Nat.le_of_dvd (by norm_num) h
    have : N = 3 ∨ N = 4 := by omega
    rcases this with rfl | rfl; · omega
    · rcases hodd with ⟨k, hk⟩; omega
  have h2_0 : (2 : ZMod N) ≠ 0 := fun h => hnd2 (zmod_cast_zero_iff.mp h)
  have hm2_0 : (-2 : ZMod N) ≠ 0 := fun h => h2_0 (neg_eq_zero.mp h)
  have h1m1 : (1 : ZMod N) ≠ -1 := fun h => h2_0 (by
    have := congrArg (fun x => x + 1) h; simpa [one_add_one_eq_two] using this)
  have h2m2 : (2 : ZMod N) ≠ -2 := fun h => hnd4 (zmod_cast_zero_iff.mp (by
    have := congrArg (fun x => x + 2) h; simpa [show (2 : ZMod N) + 2 = 4 by norm_num] using this))
  have h11 : (1 : ZMod N) + 1 = 2 := by norm_num
  have hm11 : (-1 : ZMod N) + -1 = -2 := by ring
  have hvals : (S ×ˢ S) = {(1, 1), (1, -1), (-1, 1), (-1, -1)} := by ext ⟨a, b⟩; simp [S]; tauto
  have hsum_img : addSumset N S = {0, 2, -2} := by
    ext x; simp only [addSumset, S, Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, _⟩, ⟨ha, hb⟩, hx⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [← hx, h11, hm11]
    · rintro (rfl | rfl | rfl)
      · exact ⟨(1, -1), by simp, by ring⟩
      · exact ⟨(1, 1), by simp, h11⟩
      · exact ⟨(-1, -1), by simp, hm11⟩
  have hprod_img : mulProdset N S = {1, -1} := by
    ext x; simp only [mulProdset, S, Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, _⟩, ⟨ha, hb⟩, hx⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [← hx]
    · rintro (rfl | rfl)
      · exact ⟨(1, 1), by simp, by ring⟩
      · exact ⟨(1, -1), by simp, by ring⟩
  have hEadd : addEnergyMod N S = 6 := by
    unfold addEnergyMod; rw [sum_sq_filter_eq_sum_image,
      show (S ×ˢ S).image (fun ab => ab.1 + ab.2) = {0, 2, -2} from hsum_img,
      Finset.sum_insert (by simp [h2_0.symm, hm2_0.symm]), Finset.sum_insert (by simp [h2m2]), Finset.sum_singleton,
      show ((S ×ˢ S).filter fun ab => ab.1 + ab.2 = 0) = {(1, -1), (-1, 1)} by
        rw [hvals]; ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨h, he⟩ => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                                 · exfalso; exact h2_0 (h11.symm.trans he)
                                 · exact Or.inl ⟨rfl, rfl⟩
                                 · exact Or.inr ⟨rfl, rfl⟩
                                 · exfalso; exact hm2_0 (hm11.symm.trans he),
               fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩,
      show ((S ×ˢ S).filter fun ab => ab.1 + ab.2 = 2) = {(1, 1)} by
        rw [hvals]; ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨h, he⟩ => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                                 · exact ⟨rfl, rfl⟩
                                 · exfalso; exact h2_0 (by rw [← he]; ring)
                                 · exfalso; exact h2_0 (by rw [← he]; ring)
                                 · exfalso; exact h2m2 (he.symm.trans hm11),
               fun ⟨ha, hb⟩ => by subst ha; subst hb; simp [h11]⟩,
      show ((S ×ˢ S).filter fun ab => ab.1 + ab.2 = -2) = {(-1, -1)} by
        rw [hvals]; ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨h, he⟩ => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                                 · exfalso; exact h2m2 (h11.symm.trans he)
                                 · exfalso; exact hm2_0 (by rw [← he]; ring)
                                 · exfalso; exact hm2_0 (by rw [← he]; ring)
                                 · exact ⟨rfl, rfl⟩,
               fun ⟨ha, hb⟩ => by subst ha; subst hb; simp [hm11]⟩,
      Finset.card_pair (by simp [h1m1]), Finset.card_singleton, Finset.card_singleton]; norm_num
  have hEmul : mulEnergyMod N S = 8 := by
    unfold mulEnergyMod; rw [sum_sq_filter_eq_sum_image,
      show (S ×ˢ S).image (fun ab => ab.1 * ab.2) = {1, -1} from hprod_img,
      Finset.sum_insert (by simp [h1m1]), Finset.sum_singleton,
      show ((S ×ˢ S).filter fun ab => ab.1 * ab.2 = 1) = {(1, 1), (-1, -1)} by
        rw [hvals]; ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨h, he⟩ => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                                 · exact Or.inl ⟨rfl, rfl⟩
                                 · exfalso; exact h1m1 (by simpa using he.symm)
                                 · exfalso; exact h1m1 (by simpa using he.symm)
                                 · exact Or.inr ⟨rfl, rfl⟩,
               fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩,
      show ((S ×ˢ S).filter fun ab => ab.1 * ab.2 = -1) = {(1, -1), (-1, 1)} by
        rw [hvals]; ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨h, he⟩ => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                                 · exfalso; exact h1m1 (by simpa using he)
                                 · exact Or.inl ⟨rfl, rfl⟩
                                 · exact Or.inr ⟨rfl, rfl⟩
                                 · exfalso; exact h1m1 (by simpa using he),
               fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩,
      Finset.card_pair (by simp [h1m1]), Finset.card_pair (by simp [h1m1])]; norm_num
  exact ⟨Finset.card_pair h1m1, hEadd, hEmul,
    by rw [hsum_img]; simp [Finset.card_insert_of_notMem, h2_0.symm, hm2_0.symm, h2m2],
    by rw [hprod_img, Finset.card_pair h1m1]⟩

/-- Sharp `k = 0` sum-product separation witness at `p ∈ {5, 7}` (`E_2^+ = 6 < 8 = E_2^×`). -/
theorem k0_mod_p_sum_product_separation_witness :
    (addEnergyMod 5 ({1, -1} : Finset (ZMod 5)) = 6 ∧ mulEnergyMod 5 ({1, -1} : Finset (ZMod 5)) = 8 ∧
     (addSumset 5 ({1, -1} : Finset (ZMod 5))).card = 3 ∧ (mulProdset 5 ({1, -1} : Finset (ZMod 5))).card = 2) ∧
    (addEnergyMod 7 ({1, -1} : Finset (ZMod 7)) = 6 ∧ mulEnergyMod 7 ({1, -1} : Finset (ZMod 7)) = 8 ∧
     (addSumset 7 ({1, -1} : Finset (ZMod 7))).card = 3 ∧ (mulProdset 7 ({1, -1} : Finset (ZMod 7))).card = 2) := by
  have h5 := odd_mod_one_neg_one_separation (N := 5) (by norm_num) ⟨2, by norm_num⟩
  have h7 := odd_mod_one_neg_one_separation (N := 7) (by norm_num) ⟨3, by norm_num⟩
  exact ⟨⟨h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩, ⟨h7.2.1, h7.2.2.1, h7.2.2.2.1, h7.2.2.2.2⟩⟩

/-- Sharp `2k < M` non-linearised subset witness inside `7 + 9 ℤ/243ℤ`:
`S = {7, 70, 214}` has `E_2^+(S) = 15 < 19 = E_2^×(S)`. -/
theorem non_linearised_2k_lt_M_witness_p3_M5 :
    let S : Finset (ZMod 243) := {7, 70, 214}
    S ⊆ addPadicBall 3 5 2 7 ∧ addEnergyMod 243 S = 15 ∧ mulEnergyMod 243 S = 19 := by
  intro S
  have hsub : S ⊆ addPadicBall 3 5 2 7 := by
    intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [addPadicBall, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨23, by norm_num⟩
  have hT : (S ×ˢ S) = {(7, 7), (7, 70), (7, 214), (70, 7), (70, 70), (70, 214),
      (214, 7), (214, 70), (214, 214)} := by ext ⟨a, b⟩; simp [S]; tauto
  have hEadd : addEnergyMod 243 S = 15 := by
    unfold addEnergyMod; rw [sum_sq_filter_eq_sum_image, hT]; decide
  have hEmul : mulEnergyMod 243 S = 19 := by
    unfold mulEnergyMod; rw [sum_sq_filter_eq_sum_image, hT]; decide
  exact ⟨hsub, hEadd, hEmul⟩

/-- Non-singleton `mod p^2` lift witnesses (`{1, 8} mod 9` gives `9/8 ≠ 3/2`;
`{1, 24} mod 25` gives `15/16 ≠ 5/4`). -/
theorem non_singleton_mod_p2_lift_witness :
    let A3 : Finset (ZMod (3 ^ 3)) :=
      Finset.univ.filter fun u => modProj 3 3 2 (by norm_num) u ∈ ({1, 8} : Finset (ZMod (3 ^ 2)))
    let A5 : Finset (ZMod (5 ^ 3)) :=
      Finset.univ.filter fun u => modProj 5 3 2 (by norm_num) u ∈ ({1, 24} : Finset (ZMod (5 ^ 2)))
    normAddEnergyRand 3 3 A3 / normMulEnergyRand 3 3 A3 = 9 / 8 ∧
    normAddEnergyRand 5 3 A5 / normMulEnergyRand 5 3 A5 = 15 / 16 := by
  intro A3 A5
  have hS3 : ({1, 8} : Finset (ZMod (3 ^ 2))) ⊆ unitGroupFinset 3 2 := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  have hS5 : ({1, 24} : Finset (ZMod (5 ^ 2))) ⊆ unitGroupFinset 5 2 := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  have h3_sep := odd_mod_one_neg_one_separation (N := 3 ^ 2) (by norm_num) ⟨4, by norm_num⟩
  have h5_sep := odd_mod_one_neg_one_separation (N := 5 ^ 2) (by norm_num) ⟨12, by norm_num⟩
  have h3_lift := unitGroup_lift_energy_scaling (p := 3) (M := 3) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) hS3 ⟨1, by simp⟩
  have h5_lift := unitGroup_lift_energy_scaling (p := 5) (M := 3) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) hS5 ⟨1, by simp⟩
  exact ⟨by rw [h3_lift.2.2.2.2.2, show (8 : ZMod (3 ^ 2)) = -1 by decide, h3_sep.2.1, h3_sep.2.2.1]; norm_num,
         by rw [h5_lift.2.2.2.2.2, show (24 : ZMod (5 ^ 2)) = -1 by decide, h5_sep.2.1, h5_sep.2.2.1]; norm_num⟩

/-- Principal `SB #694` bundle (`collatz_conjecture_closed = false`). -/
theorem krasikov_unit_group_additive_energy_and_ball_coincidence_core :
    (∀ (p M : ℕ) [NeZero (p ^ M)], p.Prime → 3 ≤ p → 1 ≤ M →
      addEnergyMod (p ^ M) (unitGroupFinset p M) = p ^ (3 * M - 3) * (p - 1) * (p ^ 2 - 3 * p + 3) ∧
      mulEnergyMod (p ^ M) (unitGroupFinset p M) = p ^ (3 * M - 3) * (p - 1) ^ 3 ∧
      normAddEnergyRand p M (unitGroupFinset p M) = (p : ℚ) * ((p : ℚ) ^ 2 - 3 * p + 3) / ((p : ℚ) - 1) ^ 3 ∧
      normAddEnergyRand p M (unitGroupFinset p M) = 1 + 1 / ((p : ℚ) - 1) ^ 3 ∧
      normMulEnergyRand p M (unitGroupFinset p M) = 1) ∧
    (∀ (M : ℕ), 1 ≤ M →
      have : NeZero (3 ^ M) := ⟨pow_ne_zero M (by norm_num)⟩
      have : NeZero (5 ^ M) := ⟨pow_ne_zero M (by norm_num)⟩
      have : NeZero (7 ^ M) := ⟨pow_ne_zero M (by norm_num)⟩
      normAddEnergyRand 3 M (unitGroupFinset 3 M) = 9 / 8 ∧
      normAddEnergyRand 5 M (unitGroupFinset 5 M) = 65 / 64 ∧
      normAddEnergyRand 7 M (unitGroupFinset 7 M) = 217 / 216) ∧
    (∀ (p M k : ℕ) [NeZero (p ^ M)], p.Prime → 1 ≤ M → 1 ≤ k → k ≤ M →
      ∀ u₀ : ZMod (p ^ M), IsUnit u₀ →
        addPadicBall p M k u₀ = mulPadicBall p M k u₀ ∧
        (addPadicBall p M k u₀).card = p ^ (M - k) ∧
        addEnergyMod (p ^ M) (addPadicBall p M k u₀) = (addPadicBall p M k u₀).card ^ 3 ∧
        mulEnergyMod (p ^ M) (addPadicBall p M k u₀) = (addPadicBall p M k u₀).card ^ 3 ∧
        (addSumset (p ^ M) (addPadicBall p M k u₀)).card = (addPadicBall p M k u₀).card ∧
        (mulProdset (p ^ M) (addPadicBall p M k u₀)).card = (addPadicBall p M k u₀).card ∧
        normAddEnergyRand p M (addPadicBall p M k u₀) /
          normMulEnergyRand p M (addPadicBall p M k u₀) = (p : ℚ) / ((p : ℚ) - 1)) ∧
    (∀ (p M k : ℕ) [NeZero (p ^ M)], p.Prime → 1 ≤ M → M ≤ 2 * k →
      ∀ u₀ : ZMod (p ^ M), IsUnit u₀ →
      ∀ A : Finset (ZMod (p ^ M)), A ⊆ addPadicBall p M k u₀ → A.Nonempty →
        addEnergyMod (p ^ M) A = mulEnergyMod (p ^ M) A ∧
        (addSumset (p ^ M) A).card = (mulProdset (p ^ M) A).card ∧
        normAddEnergyRand p M A / normMulEnergyRand p M A = (p : ℚ) / ((p : ℚ) - 1)) ∧
    (∀ (p M r : ℕ) [NeZero (p ^ M)] [NeZero (p ^ r)], p.Prime → 1 ≤ r → ∀ hrM : r ≤ M,
      ∀ S : Finset (ZMod (p ^ r)), S ⊆ unitGroupFinset p r → S.Nonempty →
        let A : Finset (ZMod (p ^ M)) := Finset.univ.filter fun u => modProj p M r hrM u ∈ S
        addEnergyMod (p ^ M) A = p ^ (3 * (M - r)) * addEnergyMod (p ^ r) S ∧
        mulEnergyMod (p ^ M) A = p ^ (3 * (M - r)) * mulEnergyMod (p ^ r) S ∧
        normAddEnergyRand p M A = normAddEnergyRand p r S ∧
        normMulEnergyRand p M A = normMulEnergyRand p r S) ∧
    ((addEnergyMod 5 ({1, -1} : Finset (ZMod 5)) = 6 ∧ mulEnergyMod 5 ({1, -1} : Finset (ZMod 5)) = 8) ∧
     (addEnergyMod 7 ({1, -1} : Finset (ZMod 7)) = 6 ∧ mulEnergyMod 7 ({1, -1} : Finset (ZMod 7)) = 8) ∧
     (addEnergyMod 243 ({7, 70, 214} : Finset (ZMod 243)) = 15 ∧
      mulEnergyMod 243 ({7, 70, 214} : Finset (ZMod 243)) = 19) ∧
     (normAddEnergyRand 3 3 (Finset.univ.filter fun u => modProj 3 3 2 (by norm_num) u ∈ ({1, 8} : Finset (ZMod (3 ^ 2)))) /
      normMulEnergyRand 3 3 (Finset.univ.filter fun u => modProj 3 3 2 (by norm_num) u ∈ ({1, 8} : Finset (ZMod (3 ^ 2)))) = 9 / 8 ∧
      normAddEnergyRand 5 3 (Finset.univ.filter fun u => modProj 5 3 2 (by norm_num) u ∈ ({1, 24} : Finset (ZMod (5 ^ 2)))) /
      normMulEnergyRand 5 3 (Finset.univ.filter fun u => modProj 5 3 2 (by norm_num) u ∈ ({1, 24} : Finset (ZMod (5 ^ 2)))) = 15 / 16)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p M _ hp hp3 hM
    have hna := unitGroup_normAddEnergyRand_eq hp hp3 hM
    exact ⟨unitGroup_addEnergy_eq hp hp3 hM, unitGroup_mulEnergy_eq hp hM,
           hna.1, hna.2, unitGroup_normMulEnergyRand_eq hp hM⟩
  · intro M hM; exact unitGroup_normAddEnergyRand_p3_p5_p7 hM
  · intro p M k _ hp hM hk1 hkM u₀ hu₀
    have hball := padicBall_energy_and_doubling_eq hp hM hk1 hkM hu₀
    exact ⟨addPadicBall_eq_mulPadicBall hu₀, hball.1, hball.2.1, hball.2.2.1,
           hball.2.2.2.1, hball.2.2.2.2.1, hball.2.2.2.2.2⟩
  · intro p M k _ hp hM hlin u₀ hu₀ A hA_sub hA_ne
    exact linearised_ball_subset_energy_eq hp hM hlin hu₀ hA_sub hA_ne
  · intro p M r _ _ hp hr hrM S hS_sub hS_ne
    have hlift := unitGroup_lift_energy_scaling hp hr hrM hS_sub hS_ne
    exact ⟨hlift.2.1, hlift.2.2.1, hlift.2.2.2.1, hlift.2.2.2.2.1⟩
  · have hk0 := k0_mod_p_sum_product_separation_witness
    have hnl := non_linearised_2k_lt_M_witness_p3_M5
    exact ⟨⟨hk0.1.1, hk0.1.2.1⟩, ⟨hk0.2.1, hk0.2.2.1⟩, ⟨hnl.2.1, hnl.2.2⟩,
           non_singleton_mod_p2_lift_witness⟩

end CollatzAnalytic.KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceCore

/- APAF Bioinformatics | KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceCore.lean | Approved | 2026-12-27 -/
