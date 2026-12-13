import Mathlib.Tactic
import CollatzAnalytic.IrrationalRaneyAndTimeReversedMeanderBase
import CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound

/-!
# Negative & Positive Ballot Mass and Wiener-Hopf Convolution Base (Campaign 47, Track 47A)

Establishes `negBallotMass`, `posBallotMass`, `negBallotMass_antitone`,
`wiener_hopf_cramer_conv`, `posBallotMass_ge_inv_sqrt`, and `negBallotMass_le_inv_sqrt`
via fourth-moment Chebyshev concentration (`cramer_binomial_moments`) and the
Spitzer/Wiener-Hopf irrational ballot identity.
-/

namespace CollatzAnalytic.NegativeBallotWienerHopfBase

open scoped BigOperators Classical
open Real Filter
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound
open CollatzAnalytic.IrrationalRaneyAndTimeReversedMeanderBase

section NegativeAndPositiveBallotMass

/-- Cramér-weighted survival mass of strict negative ballot words `3^a < 2^t`. -/
noncomputable def negBallotMass (K : ℕ) : ℝ :=
  ∑ w ∈ ballotNegWords K, cramerWordWeight w

/-- Cramér-weighted survival mass of strict positive ballot words `2^t < 3^a`. -/
noncomputable def posBallotMass (K : ℕ) : ℝ :=
  ∑ w ∈ ballotPosWords K, cramerWordWeight w

lemma negBallotMass_nonneg (K : ℕ) : 0 ≤ negBallotMass K :=
  Finset.sum_nonneg fun _ _ => cramerWordWeight_nonneg _

lemma negBallotMass_le_one (K : ℕ) : negBallotMass K ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
    cramerWordWeight_nonneg _).trans_eq (cramerWordWeight_sum_eq_one K)

lemma posBallotMass_nonneg (K : ℕ) : 0 ≤ posBallotMass K :=
  Finset.sum_nonneg fun _ _ => cramerWordWeight_nonneg _

-- Uses `finOnesPrefix_self`, `cramerWordWeight_eq_pow_finOnes`, and `finOnesPrefix_le` from `IrrationalRaneyAndTimeReversedMeanderBase`

private lemma finOnesPrefix_castSucc_snoc {K t : ℕ} (ht : t ≤ K) (v : Fin K → Bool) (b : Bool) :
    finOnesPrefix t (Fin.snoc v b) = finOnesPrefix t v := by
  simp only [finOnesPrefix]
  refine Finset.card_bij
    (fun (i : Fin (K + 1)) hi => (⟨i.1, by rw [Finset.mem_filter] at hi; exact Nat.lt_of_lt_of_le hi.2.1 ht⟩ : Fin K))
    ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hcast : i = (⟨i.1, lt_of_lt_of_le hi.1 ht⟩ : Fin K).castSucc := Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc] at hi; exact hi
  · intro i j hi hj h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1, by rw [Fin.snoc_castSucc]; exact hj.2⟩,
      Fin.ext rfl⟩

private lemma finOnesPrefix_snoc_self {K : ℕ} (v : Fin K → Bool) (b : Bool) :
    finOnesPrefix (K + 1) (Fin.snoc v b) = finOnesPrefix K v + (if b then 1 else 0) := by
  rw [finOnesPrefix_self, finOnesPrefix_self]
  have hsplit : Finset.univ.filter (fun i : Fin (K + 1) => (Fin.snoc v b : Fin (K + 1) → Bool) i = true) =
      (if b then {Fin.last K} else ∅) ∪
        (Finset.univ.filter (fun i : Fin K => v i = true)).image Fin.castSucc := by
    ext i
    cases i using Fin.lastCases with
    | last => cases b <;> simp [Fin.castSucc_ne_last]
    | cast j => cases b <;> simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
  have hdisj : Disjoint (if b then ({Fin.last K} : Finset (Fin (K + 1))) else ∅)
      ((Finset.univ.filter (fun i : Fin K => v i = true)).image Fin.castSucc) := by
    cases b <;> simp [Fin.castSucc_ne_last]
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Fin.castSucc_injective K)]
  cases b <;> simp [add_comm]

private def snocSplitEquiv (K : ℕ) : (Fin K → Bool) × Bool ≃ (Fin (K + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun w := (fun i => w i.castSucc, w (Fin.last K))
  left_inv p := by
    rcases p with ⟨v, b⟩
    exact Prod.ext (funext fun i => by simp) (by simp)
  right_inv w := by
    ext i; cases i using Fin.lastCases with
    | last => exact Fin.snoc_last _ _
    | cast j => exact Fin.snoc_castSucc _ _ j

private lemma cramerWordWeight_snoc {K : ℕ} (v : Fin K → Bool) (b : Bool) :
    cramerWordWeight (Fin.snoc v b) = (if b then cramerP0 else cramerQ0) * cramerWordWeight v := by
  rw [cramerWordWeight_eq_pow_finOnes, cramerWordWeight_eq_pow_finOnes, finOnesPrefix_snoc_self]
  have hle := finOnesPrefix_le (t := K) v
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [show K + 1 - finOnesPrefix K v = (K - finOnesPrefix K v) + 1 by omega, pow_succ]; ring
  · simp only [↓reduceIte]
    rw [show K + 1 - (finOnesPrefix K v + 1) = K - finOnesPrefix K v by omega, pow_succ]; ring

lemma negBallotMass_antitone_succ (K : ℕ) : negBallotMass (K + 1) ≤ negBallotMass K := by
  have hsub : ∀ v b, Fin.snoc v b ∈ ballotNegWords (K + 1) → v ∈ ballotNegWords K := by
    intro v b hw
    rw [ballotNegWords, Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ _, fun t ht1 htK => ?_⟩
    rw [← finOnesPrefix_castSucc_snoc htK v b]
    exact hw.2 t ht1 (Nat.le_succ_of_le htK)
  have hL : negBallotMass (K + 1) = ∑ v : Fin K → Bool, ∑ b : Bool,
      if Fin.snoc v b ∈ ballotNegWords (K + 1) then cramerWordWeight (Fin.snoc v b) else 0 := by
    let f : (Fin (K + 1) → Bool) → ℝ := fun w => if w ∈ ballotNegWords (K + 1) then cramerWordWeight w else 0
    have h1 : negBallotMass (K + 1) = ∑ w : Fin (K + 1) → Bool, f w := by
      unfold negBallotMass
      rw [← Finset.sum_filter (p := fun w => w ∈ ballotNegWords (K + 1))]
      congr 1; ext w; simp
    rw [h1, ← Equiv.sum_comp (snocSplitEquiv K) f, Fintype.sum_prod_type]
    rfl
  have hR : negBallotMass K = ∑ v : Fin K → Bool, if v ∈ ballotNegWords K then cramerWordWeight v else 0 := by
    unfold negBallotMass
    rw [← Finset.sum_filter (p := fun v => v ∈ ballotNegWords K)]
    congr 1; ext v; simp
  rw [hL, hR]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hv : v ∈ ballotNegWords K
  · simp only [hv, ↓reduceIte]
    calc ∑ b : Bool, (if Fin.snoc v b ∈ ballotNegWords (K + 1) then cramerWordWeight (Fin.snoc v b) else 0)
        ≤ ∑ b : Bool, cramerWordWeight (Fin.snoc v b) :=
          Finset.sum_le_sum fun b _ => by split_ifs <;> [exact le_rfl; exact cramerWordWeight_nonneg _]
      _ = (cramerP0 + cramerQ0) * cramerWordWeight v := by
          simp_rw [cramerWordWeight_snoc, Fintype.sum_bool]; simp; ring
      _ = cramerWordWeight v := by rw [cramerP0_add_cramerQ0, one_mul]
  · simp only [hv, ↓reduceIte]
    exact le_of_eq (Finset.sum_eq_zero fun b _ => ite_eq_right_iff.mpr fun hm => absurd (hsub v b hm) hv)

lemma negBallotMass_antitone {m K : ℕ} (hmK : m ≤ K) : negBallotMass K ≤ negBallotMass m := by
  induction hmK with
  | refl => exact le_rfl
  | @step n _ ih => exact (negBallotMass_antitone_succ n).trans ih

private lemma sum_triangle_eq (K : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ a ∈ Finset.range (K + 1), ∑ a₁ ∈ Finset.range (a + 1), f a₁ (a - a₁) =
      ∑ a₁ ∈ Finset.range (K + 1), ∑ a₂ ∈ Finset.range (K + 1 - a₁), f a₁ a₂ := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun a₁ => ∑ a₂ ∈ Finset.range (K + 2 - a₁), f a₁ a₂),
        show K + 2 - (K + 1) = 1 by omega, Finset.sum_range_one]
      have h_last : ∑ a₁ ∈ Finset.range (K + 2), f a₁ (K + 1 - a₁) =
          (∑ a₁ ∈ Finset.range (K + 1), f a₁ (K + 1 - a₁)) + f (K + 1) 0 := by
        rw [Finset.sum_range_succ, Nat.sub_self]
      have h_tail : ∑ a₁ ∈ Finset.range (K + 1), ∑ a₂ ∈ Finset.range (K + 2 - a₁), f a₁ a₂ =
          (∑ a₁ ∈ Finset.range (K + 1), ∑ a₂ ∈ Finset.range (K + 1 - a₁), f a₁ a₂) +
            ∑ a₁ ∈ Finset.range (K + 1), f a₁ (K + 1 - a₁) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
        have haK : a₁ ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)
        rw [show K + 2 - a₁ = (K + 1 - a₁) + 1 by omega, Finset.sum_range_succ]
      rw [h_last, h_tail]; ring

private lemma ballotSet_sum_eq (k : ℕ) (S : Finset (Fin k → Bool)) (wt : ℕ → ℕ)
    (hwt : ∀ a, wt a = (S.filter (fun w => finOnesPrefix k w = a)).card) :
    ∑ w ∈ S, cramerWordWeight w =
      ∑ a ∈ Finset.range (k + 1), (wt a : ℝ) * (cramerP0 ^ a * cramerQ0 ^ (k - a)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => finOnesPrefix k w) (t := Finset.range (k + 1))
    fun w _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (finOnesPrefix_le w))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcongr : ∑ w ∈ S.filter (fun w => finOnesPrefix k w = a), cramerWordWeight w =
      ∑ _w ∈ S.filter (fun w => finOnesPrefix k w = a), cramerP0 ^ a * cramerQ0 ^ (k - a) :=
    Finset.sum_congr rfl fun w hw => by rw [cramerWordWeight_eq_pow_finOnes, (Finset.mem_filter.mp hw).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, hwt]

lemma wiener_hopf_cramer_conv (K : ℕ) :
    ∑ m ∈ Finset.range (K + 1), negBallotMass m * posBallotMass (K - m) = 1 := by
  have hneg_w : ∀ m, negBallotMass m =
      ∑ a₁ ∈ Finset.range (m + 1), (ballotNegWeight m a₁ : ℝ) * (cramerP0 ^ a₁ * cramerQ0 ^ (m - a₁)) :=
    fun m => ballotSet_sum_eq m (ballotNegWords m) (ballotNegWeight m) fun _ => rfl
  have hpos_w : ∀ r, posBallotMass r =
      ∑ a₂ ∈ Finset.range (r + 1), (ballotPosWeight r a₂ : ℝ) * (cramerP0 ^ a₂ * cramerQ0 ^ (r - a₂)) :=
    fun r => ballotSet_sum_eq r (ballotPosWords r) (ballotPosWeight r) fun _ => rfl
  have h_zero_neg : ∀ m a₁ : ℕ, m < a₁ → ballotNegWeight m a₁ = 0 := fun m a₁ hm => by
    unfold ballotNegWeight; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ heq; have := finOnesPrefix_le (t := m) w; omega
  have h_zero_pos : ∀ r a₂ : ℕ, r < a₂ → ballotPosWeight r a₂ = 0 := fun r a₂ hr => by
    unfold ballotPosWeight; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ heq; have := finOnesPrefix_le (t := r) w; omega
  have h_lhs : ∑ m ∈ Finset.range (K + 1), negBallotMass m * posBallotMass (K - m) =
      ∑ m ∈ Finset.range (K + 1), ∑ a₁ ∈ Finset.range (K + 1), ∑ a₂ ∈ Finset.range (K + 1 - a₁),
        ((ballotNegWeight m a₁ * ballotPosWeight (K - m) a₂ : ℝ) *
          (cramerP0 ^ (a₁ + a₂) * cramerQ0 ^ (K - (a₁ + a₂)))) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [hneg_w m, hpos_w (K - m), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have h_inner : ∀ a₁ ∈ Finset.range (m + 1),
        ∑ a₂ ∈ Finset.range (K - m + 1),
          ((ballotNegWeight m a₁ : ℝ) * (cramerP0 ^ a₁ * cramerQ0 ^ (m - a₁))) *
            ((ballotPosWeight (K - m) a₂ : ℝ) * (cramerP0 ^ a₂ * cramerQ0 ^ ((K - m) - a₂))) =
        ∑ a₂ ∈ Finset.range (K + 1 - a₁),
          ((ballotNegWeight m a₁ * ballotPosWeight (K - m) a₂ : ℝ) *
            (cramerP0 ^ (a₁ + a₂) * cramerQ0 ^ (K - (a₁ + a₂)))) := fun a₁ ha₁ => by
      have ha₁m : a₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)
      have h_rew : ∑ a₂ ∈ Finset.range (K - m + 1),
            ((ballotNegWeight m a₁ : ℝ) * (cramerP0 ^ a₁ * cramerQ0 ^ (m - a₁))) *
              ((ballotPosWeight (K - m) a₂ : ℝ) * (cramerP0 ^ a₂ * cramerQ0 ^ ((K - m) - a₂))) =
          ∑ a₂ ∈ Finset.range (K - m + 1),
            ((ballotNegWeight m a₁ * ballotPosWeight (K - m) a₂ : ℝ) *
              (cramerP0 ^ (a₁ + a₂) * cramerQ0 ^ (K - (a₁ + a₂)))) := by
        refine Finset.sum_congr rfl fun a₂ ha₂ => ?_
        have ha₂km : a₂ ≤ K - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)
        rw [pow_add, show K - (a₁ + a₂) = (m - a₁) + ((K - m) - a₂) by omega, pow_add]; ring
      rw [h_rew]
      have hsub2 : Finset.range (K - m + 1) ⊆ Finset.range (K + 1 - a₁) :=
        Finset.range_mono (by omega : K - m + 1 ≤ K + 1 - a₁)
      exact Finset.sum_subset hsub2 fun a₂ _ hnot => by
        have hkm : K - m < a₂ := by rw [Finset.mem_range] at hnot; omega
        simp [h_zero_pos (K - m) a₂ hkm]
    calc ∑ a₁ ∈ Finset.range (m + 1), ∑ a₂ ∈ Finset.range (K - m + 1),
            ((ballotNegWeight m a₁ : ℝ) * (cramerP0 ^ a₁ * cramerQ0 ^ (m - a₁))) *
              ((ballotPosWeight (K - m) a₂ : ℝ) * (cramerP0 ^ a₂ * cramerQ0 ^ ((K - m) - a₂)))
        = ∑ a₁ ∈ Finset.range (m + 1), ∑ a₂ ∈ Finset.range (K + 1 - a₁),
            ((ballotNegWeight m a₁ * ballotPosWeight (K - m) a₂ : ℝ) *
              (cramerP0 ^ (a₁ + a₂) * cramerQ0 ^ (K - (a₁ + a₂)))) :=
          Finset.sum_congr rfl h_inner
      _ = ∑ a₁ ∈ Finset.range (K + 1), ∑ a₂ ∈ Finset.range (K + 1 - a₁),
            ((ballotNegWeight m a₁ * ballotPosWeight (K - m) a₂ : ℝ) *
              (cramerP0 ^ (a₁ + a₂) * cramerQ0 ^ (K - (a₁ + a₂)))) :=
          Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ K + 1)) fun a₁ _ hnot =>
            Finset.sum_eq_zero fun _ _ => by
              have hm1 : m < a₁ := by rw [Finset.mem_range] at hnot; omega
              simp [h_zero_neg m a₁ hm1]
  rw [h_lhs, Finset.sum_comm]
  have hswap : (∑ a₁ ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1), ∑ a₂ ∈ Finset.range (K + 1 - a₁),
        ((ballotNegWeight m a₁ * ballotPosWeight (K - m) a₂ : ℝ) *
          (cramerP0 ^ (a₁ + a₂) * cramerQ0 ^ (K - (a₁ + a₂))))) =
      ∑ a₁ ∈ Finset.range (K + 1), ∑ a₂ ∈ Finset.range (K + 1 - a₁),
        (∑ m ∈ Finset.range (K + 1), (ballotNegWeight m a₁ * ballotPosWeight (K - m) a₂ : ℝ)) *
          (cramerP0 ^ (a₁ + a₂) * cramerQ0 ^ (K - (a₁ + a₂))) := by
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
  rw [hswap, ← sum_triangle_eq K fun a₁ a₂ =>
    (∑ m ∈ Finset.range (K + 1), (ballotNegWeight m a₁ * ballotPosWeight (K - m) a₂ : ℝ)) *
      (cramerP0 ^ (a₁ + a₂) * cramerQ0 ^ (K - (a₁ + a₂)))]
  calc ∑ a ∈ Finset.range (K + 1), ∑ a₁ ∈ Finset.range (a + 1),
        (∑ m ∈ Finset.range (K + 1), (ballotNegWeight m a₁ * ballotPosWeight (K - m) (a - a₁) : ℝ)) *
          (cramerP0 ^ (a₁ + (a - a₁)) * cramerQ0 ^ (K - (a₁ + (a - a₁))))
      = ∑ a ∈ Finset.range (K + 1),
          (∑ m ∈ Finset.range (K + 1), ∑ a₁ ∈ Finset.range (a + 1),
            (ballotNegWeight m a₁ * ballotPosWeight (K - m) (a - a₁) : ℝ)) *
            (cramerP0 ^ a * cramerQ0 ^ (K - a)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have h_clean : ∑ a₁ ∈ Finset.range (a + 1),
                (∑ m ∈ Finset.range (K + 1), (ballotNegWeight m a₁ * ballotPosWeight (K - m) (a - a₁) : ℝ)) *
                  (cramerP0 ^ (a₁ + (a - a₁)) * cramerQ0 ^ (K - (a₁ + (a - a₁)))) =
              ∑ a₁ ∈ Finset.range (a + 1),
                (∑ m ∈ Finset.range (K + 1), (ballotNegWeight m a₁ * ballotPosWeight (K - m) (a - a₁) : ℝ)) *
                  (cramerP0 ^ a * cramerQ0 ^ (K - a)) :=
            Finset.sum_congr rfl fun a₁ ha₁ => by
              rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁))]
          rw [h_clean, ← Finset.sum_mul, Finset.sum_comm]
    _ = ∑ a ∈ Finset.range (K + 1), (Nat.choose K a : ℝ) * (cramerP0 ^ a * cramerQ0 ^ (K - a)) :=
          Finset.sum_congr rfl fun a _ => by congr 1; exact_mod_cast spitzer_irrational_ballot_integer_convolution.1 K a
    _ = (cramerP0 + cramerQ0) ^ K := by
          rw [add_pow]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 1 := by rw [cramerP0_add_cramerQ0, one_pow]

private lemma sum_prod_mul {α β : Type*} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    (∑ a : α, ∑ b : β, f a * g b) = (∑ a : α, f a) * (∑ b : β, g b) := by
  rw [Finset.sum_mul_sum]

private lemma sum_prod_const_mul {α β : Type*} [Fintype α] [Fintype β]
    (c : ℝ) (f : α → ℝ) (g : β → ℝ) :
    (∑ a : α, ∑ b : β, c * (f a * g b)) = c * ((∑ a : α, f a) * (∑ b : β, g b)) := by
  simp only [← Finset.mul_sum, Finset.sum_mul_sum]

private lemma cramer_binomial_moments (r : ℕ) :
    (∑ w : Fin r → Bool, cramerWordWeight w * ((finOnesPrefix r w : ℝ) - cramerP0 * (r : ℝ))) = 0 ∧
    (∑ w : Fin r → Bool, cramerWordWeight w * ((finOnesPrefix r w : ℝ) - cramerP0 * (r : ℝ)) ^ 2) =
      (r : ℝ) * (cramerP0 * cramerQ0) ∧
    (∑ w : Fin r → Bool, cramerWordWeight w * ((finOnesPrefix r w : ℝ) - cramerP0 * (r : ℝ)) ^ 4) ≤
      3 * ((r : ℝ) * (cramerP0 * cramerQ0)) ^ 2 + (r : ℝ) * (cramerP0 * cramerQ0) := by
  let p := cramerP0; let q := cramerQ0
  have hpq : p + q = 1 := cramerP0_add_cramerQ0
  have hpb : 0 < p ∧ p < 1 := ⟨cramerP0_pos, cramerP0_bounds.2.trans (by norm_num)⟩
  have hqb : 0 < q ∧ q < 1 := ⟨cramerQ0_pos, by linarith⟩
  have hy1 : p * (1 - p) + q * (0 - p) = 0 := by nlinarith
  have hy2 : p * (1 - p) ^ 2 + q * (0 - p) ^ 2 = p * q := by
    have h1pq : 1 - p = q := by linarith
    rw [h1pq]; nlinarith [hpq]
  have hy4 : p * (1 - p) ^ 4 + q * (0 - p) ^ 4 ≤ p * q := by
    have h1pq : 1 - p = q := by linarith
    have hfact : p * q ^ 4 + q * (0 - p) ^ 4 = p * q * ((q + p) * ((q + p) ^ 2 - 3 * q * p)) := by ring
    rw [h1pq, hfact, show q + p = 1 by linarith]
    nlinarith [mul_pos hpb.1 hqb.1]
  induction r with
  | zero => simp [finOnesPrefix_self, cramerWordWeight]
  | succ r ih =>
      let X : (Fin r → Bool) → ℝ := fun v => (finOnesPrefix r v : ℝ) - p * (r : ℝ)
      let Y : Bool → ℝ := fun b => (if b then (1 : ℝ) else 0) - p
      have hX_split : ∀ v b, (finOnesPrefix (r + 1) (Fin.snoc v b) : ℝ) - p * ((r + 1 : ℕ) : ℝ) = X v + Y b := by
        intro v b; rw [finOnesPrefix_snoc_self]; push_cast; dsimp [X, Y]; cases b <;> simp <;> ring
      have hY1 : ∑ b : Bool, (if b then p else q) * Y b = 0 := by
        simp only [Fintype.sum_bool, Y, ↓reduceIte, Bool.false_eq_true]; linarith [hy1]
      have hY2 : ∑ b : Bool, (if b then p else q) * (Y b) ^ 2 = p * q := by
        simp only [Fintype.sum_bool, Y, ↓reduceIte, Bool.false_eq_true]; linarith [hy2]
      have hY4 : ∑ b : Bool, (if b then p else q) * (Y b) ^ 4 ≤ p * q := by
        simp only [Fintype.sum_bool, Y, ↓reduceIte, Bool.false_eq_true]; linarith [hy4]
      have hsum_b : ∑ b : Bool, (if b then p else q) = 1 := by simp [hpq]
      have hsum_w := cramerWordWeight_sum_eq_one r
      refine ⟨?_, ?_, ?_⟩
      · rw [← Equiv.sum_comp (snocSplitEquiv r), Fintype.sum_prod_type]
        calc ∑ v, ∑ b, cramerWordWeight (Fin.snoc v b) * ((finOnesPrefix (r + 1) (Fin.snoc v b) : ℝ) - p * ((r + 1 : ℕ) : ℝ))
            = ∑ v, ∑ b, ((cramerWordWeight v * X v) * (if b then p else q) +
                cramerWordWeight v * ((if b then p else q) * Y b)) := by
                refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => ?_
                rw [cramerWordWeight_snoc, hX_split]; ring
          _ = (∑ v, cramerWordWeight v * X v) * (∑ b : Bool, (if b then p else q)) +
              (∑ v, cramerWordWeight v) * (∑ b : Bool, (if b then p else q) * Y b) := by
                simp only [Finset.sum_add_distrib, sum_prod_mul]; rfl
          _ = 0 := by dsimp [X, p, q] at *; rw [ih.1, hsum_b, hsum_w, hY1]; ring
      · rw [← Equiv.sum_comp (snocSplitEquiv r), Fintype.sum_prod_type]
        calc ∑ v, ∑ b, cramerWordWeight (Fin.snoc v b) * ((finOnesPrefix (r + 1) (Fin.snoc v b) : ℝ) - p * ((r + 1 : ℕ) : ℝ)) ^ 2
            = ∑ v, ∑ b, ((cramerWordWeight v * X v ^ 2) * (if b then p else q) +
                2 * ((cramerWordWeight v * X v) * ((if b then p else q) * Y b)) +
                cramerWordWeight v * ((if b then p else q) * Y b ^ 2)) := by
                refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => ?_
                rw [cramerWordWeight_snoc, hX_split]; ring
          _ = (∑ v, cramerWordWeight v * X v ^ 2) * (∑ b : Bool, (if b then p else q)) +
              2 * ((∑ v, cramerWordWeight v * X v) * (∑ b : Bool, (if b then p else q) * Y b)) +
              (∑ v, cramerWordWeight v) * (∑ b : Bool, (if b then p else q) * Y b ^ 2) := by
                simp only [Finset.sum_add_distrib, sum_prod_mul, sum_prod_const_mul]; rfl
          _ = ((r + 1 : ℕ) : ℝ) * (p * q) := by
                dsimp [X, p, q] at *; rw [ih.2.1, ih.1, hsum_b, hsum_w, hY1, hY2]; push_cast; ring
      · rw [← Equiv.sum_comp (snocSplitEquiv r), Fintype.sum_prod_type]
        have h4 : ∑ (v : Fin r → Bool), ∑ (b : Bool), cramerWordWeight (Fin.snoc v b) * ((finOnesPrefix (r + 1) (Fin.snoc v b) : ℝ) - p * ((r + 1 : ℕ) : ℝ)) ^ 4 =
            (∑ v, cramerWordWeight v * X v ^ 4) * (∑ b : Bool, (if b then p else q)) +
            4 * ((∑ v, cramerWordWeight v * X v ^ 3) * (∑ b : Bool, (if b then p else q) * Y b)) +
            6 * ((∑ v, cramerWordWeight v * X v ^ 2) * (∑ b : Bool, (if b then p else q) * Y b ^ 2)) +
            4 * ((∑ v, cramerWordWeight v * X v) * (∑ b : Bool, (if b then p else q) * Y b ^ 3)) +
            (∑ (v : Fin r → Bool), cramerWordWeight v) * (∑ b : Bool, (if b then p else q) * Y b ^ 4) := by
          calc ∑ (v : Fin r → Bool), ∑ (b : Bool), cramerWordWeight (Fin.snoc v b) * ((finOnesPrefix (r + 1) (Fin.snoc v b) : ℝ) - p * ((r + 1 : ℕ) : ℝ)) ^ 4
              = ∑ (v : Fin r → Bool), ∑ (b : Bool), ((cramerWordWeight v * X v ^ 4) * (if b then p else q) +
                  4 * ((cramerWordWeight v * X v ^ 3) * ((if b then p else q) * Y b)) +
                  6 * ((cramerWordWeight v * X v ^ 2) * ((if b then p else q) * Y b ^ 2)) +
                  4 * ((cramerWordWeight v * X v) * ((if b then p else q) * Y b ^ 3)) +
                  cramerWordWeight v * ((if b then p else q) * Y b ^ 4)) := by
                  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => ?_
                  rw [cramerWordWeight_snoc, hX_split]; ring
            _ = _ := by
                  simp only [Finset.sum_add_distrib, sum_prod_mul, sum_prod_const_mul]
        dsimp [snocSplitEquiv, X, p, q] at h4 hy1 hy2 hy4 hpq ⊢
        rw [h4, ih.1, ih.2.1, hsum_w]
        simp only [Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false,
          not_false_eq_true, Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true, Y, p]
        rw [show cramerP0 * (1 - cramerP0) + cramerQ0 * (0 - cramerP0) = 0 from hy1,
          show cramerP0 * (1 - cramerP0) ^ 2 + cramerQ0 * (0 - cramerP0) ^ 2 = cramerP0 * cramerQ0 from hy2,
          show cramerP0 + cramerQ0 = 1 from hpq]
        simp only [mul_one, mul_zero, zero_mul, one_mul, add_zero]
        have h_pq : 0 ≤ (cramerP0 * cramerQ0) ^ 2 := sq_nonneg _
        have h_r : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have h_bound : 3 * ((r : ℝ) * (cramerP0 * cramerQ0)) ^ 2 + 6 * (r : ℝ) * (cramerP0 * cramerQ0) ^ 2 ≤
            3 * (((r + 1 : ℕ) : ℝ) * (cramerP0 * cramerQ0)) ^ 2 := by push_cast; nlinarith
        push_cast at h_bound ⊢
        linarith [ih.2.2, hy4, h_bound]

private def shiftFin {r : ℕ} (hr : 0 < r) (s : Fin r) : Fin r ≃ Fin r where
  toFun i := ⟨(s.1 + i.1) % r, Nat.mod_lt _ hr⟩
  invFun j := ⟨(r - s.1 % r + j.1) % r, Nat.mod_lt _ hr⟩
  left_inv i := Fin.ext (by
    dsimp only
    have := Nat.mod_lt s.1 hr; have := Nat.div_add_mod s.1 r
    have hmul : (s.1 / r + 1) * r = r * (s.1 / r) + r := by ring
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show r - s.1 % r + (s.1 + i.1) = i.1 + (s.1 / r + 1) * r by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2])
  right_inv j := Fin.ext (by
    dsimp only
    have := Nat.mod_lt s.1 hr; have := Nat.div_add_mod s.1 r
    have hmul : (s.1 / r + 1) * r = r * (s.1 / r) + r := by ring
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show s.1 + (r - s.1 % r + j.1) = j.1 + (s.1 / r + 1) * r by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2])

private lemma finOnesPrefix_shift_sub {r : ℕ} (hr : 0 < r) (w : Fin r → Bool) (s : Fin r)
    {t : ℕ} (ht : t ≤ r) :
    finOnesPrefix t (w ∘ shiftFin hr s) = prefOnes hr w (s.1 + t) - prefOnes hr w s.1 := by
  induction t with
  | zero => simp [finOnesPrefix]
  | succ t ih =>
      have htr : t < r := ht
      have h_step : finOnesPrefix (t + 1) (w ∘ shiftFin hr s) = finOnesPrefix t (w ∘ shiftFin hr s) +
          if w (shiftFin hr s ⟨t, htr⟩) = true then 1 else 0 := by
        simp only [finOnesPrefix]
        have h_f : Finset.univ.filter (fun i : Fin r => i.val < t + 1 ∧ (w ∘ shiftFin hr s) i = true) =
            (if w (shiftFin hr s ⟨t, htr⟩) = true then {⟨t, htr⟩} else ∅) ∪
              Finset.univ.filter (fun i : Fin r => i.val < t ∧ (w ∘ shiftFin hr s) i = true) := by
          ext i
          cases hb : w (shiftFin hr s ⟨t, htr⟩)
          · simp only [Bool.false_eq_true, ↓reduceIte, Finset.empty_union, Finset.mem_filter,
              Finset.mem_univ, true_and, Function.comp_apply]
            constructor
            · intro ⟨hlt, hw⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl <;> [exact ⟨h1, hw⟩; simp [hb] at hw]
            · intro ⟨h1, hw⟩; exact ⟨Nat.lt_succ_of_lt h1, hw⟩
          · simp only [↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
              Finset.mem_univ, true_and, Function.comp_apply]
            constructor
            · intro ⟨hlt, hw⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h_eq
              · exact Or.inr ⟨h1, hw⟩
              · exact Or.inl (Fin.ext h_eq)
            · rintro (rfl | ⟨h1, hw⟩) <;> [exact ⟨Nat.lt_succ_self t, hb⟩; exact ⟨Nat.lt_succ_of_lt h1, hw⟩]
        have hdisj : Disjoint (if w (shiftFin hr s ⟨t, htr⟩) = true then ({⟨t, htr⟩} : Finset (Fin r)) else ∅)
            (Finset.univ.filter (fun i : Fin r => i.val < t ∧ (w ∘ shiftFin hr s) i = true)) := by
          cases w (shiftFin hr s ⟨t, htr⟩) <;> simp
        rw [h_f, Finset.card_union_of_disjoint hdisj]
        cases w (shiftFin hr s ⟨t, htr⟩) <;> simp [add_comm]
      have hmono := prefOnes_mono hr w (Nat.le_add_right s.1 t)
      rw [h_step, ih (Nat.le_of_succ_le ht), show s.1 + (t + 1) = (s.1 + t) + 1 by omega, prefOnes_succ]
      dsimp [periodicBit, shiftFin]
      exact (Nat.sub_add_comm hmono).symm

lemma posBallotMass_ge_inv_sqrt {r : ℕ} (hr : 1 ≤ r) :
    1 / (16 * Real.sqrt (r : ℝ)) ≤ posBallotMass r := by
  have hm := cramer_binomial_moments r
  let X : (Fin r → Bool) → ℝ := fun w => (finOnesPrefix r w : ℝ) - cramerP0 * (r : ℝ)
  let M₂ : ℝ := (r : ℝ) * (cramerP0 * cramerQ0)
  let M₄ : ℝ := 3 * M₂ ^ 2 + M₂
  have hpq_lb : (1 / 6 : ℝ) ≤ cramerP0 * cramerQ0 := by
    have hb := cramerP0_bounds
    rw [show cramerQ0 = 1 - cramerP0 by linarith [cramerP0_add_cramerQ0]]
    nlinarith [hb.1, hb.2]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hM₂_pos : 0 < M₂ := by dsimp [M₂]; nlinarith
  have hM₂_ge : (1 / 6 : ℝ) ≤ M₂ := by
    dsimp [M₂]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    calc (1 / 6 : ℝ) = 1 * (1 / 6) := (one_mul _).symm
      _ ≤ (r : ℝ) * (cramerP0 * cramerQ0) := mul_le_mul hr1 hpq_lb (by norm_num) hr_pos.le
  have hM₄_le : M₄ ≤ 9 * M₂ ^ 2 := by dsimp [M₄]; nlinarith
  have hcs1 : M₂ ^ 2 ≤ (∑ w, cramerWordWeight w * |X w|) * (∑ w, cramerWordWeight w * |X w| ^ 3) := by
    have h_eq : M₂ = ∑ w : Fin r → Bool, Real.sqrt (cramerWordWeight w * |X w|) *
        Real.sqrt (cramerWordWeight w * |X w| ^ 3) := by
      dsimp [X, M₂]; rw [← hm.2.1]; refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Real.sqrt_mul (mul_nonneg (cramerWordWeight_nonneg w) (abs_nonneg _)),
        show cramerWordWeight w * |X w| * (cramerWordWeight w * |X w| ^ 3) =
          (cramerWordWeight w * |X w| ^ 2) ^ 2 by ring,
        sq_abs, Real.sqrt_sq (mul_nonneg (cramerWordWeight_nonneg w) (sq_nonneg _))]
    rw [h_eq]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq (congrArg₂ (· * ·)
      (Finset.sum_congr rfl fun w _ => Real.sq_sqrt (mul_nonneg (cramerWordWeight_nonneg w) (abs_nonneg _)))
      (Finset.sum_congr rfl fun w _ => Real.sq_sqrt (mul_nonneg (cramerWordWeight_nonneg w) (by positivity))))
  have hcs2 : (∑ w : Fin r → Bool, cramerWordWeight w * |X w| ^ 3) ^ 2 ≤ M₂ * M₄ := by
    have h_eq : ∑ w : Fin r → Bool, cramerWordWeight w * |X w| ^ 3 =
        ∑ w : Fin r → Bool, (Real.sqrt (cramerWordWeight w) * |X w|) *
          (Real.sqrt (cramerWordWeight w) * X w ^ 2) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      have hsq := Real.sq_sqrt (cramerWordWeight_nonneg w)
      have habs : |X w| ^ 3 = |X w| * X w ^ 2 := by rw [pow_succ, sq_abs]; ring
      calc cramerWordWeight w * |X w| ^ 3
          = (Real.sqrt (cramerWordWeight w) ^ 2) * (|X w| * X w ^ 2) := by rw [hsq, habs]
        _ = (Real.sqrt (cramerWordWeight w) * |X w|) * (Real.sqrt (cramerWordWeight w) * X w ^ 2) := by ring
    rw [h_eq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r → Bool))
      (fun w => Real.sqrt (cramerWordWeight w) * |X w|)
      (fun w => Real.sqrt (cramerWordWeight w) * X w ^ 2)
    have h2 : ∑ w : Fin r → Bool, (Real.sqrt (cramerWordWeight w) * |X w|) ^ 2 = M₂ := by
      dsimp [X, M₂]; rw [← hm.2.1]; refine Finset.sum_congr rfl fun w _ => by
        rw [mul_pow, Real.sq_sqrt (cramerWordWeight_nonneg w), sq_abs]
    have h4 : ∑ w : Fin r → Bool, (Real.sqrt (cramerWordWeight w) * X w ^ 2) ^ 2 ≤ M₄ :=
      (Finset.sum_congr rfl fun w _ => by rw [mul_pow, Real.sq_sqrt (cramerWordWeight_nonneg w)]; ring :
        _ = ∑ w, cramerWordWeight w * X w ^ 4).trans_le hm.2.2
    rw [h2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left h4 hM₂_pos.le)
  have hE_pos : Real.sqrt (r : ℝ) / 16 ≤ ∑ w : Fin r → Bool, cramerWordWeight w * max 0 (X w) := by
    let E1 := ∑ w : Fin r → Bool, cramerWordWeight w * |X w|
    let E3 := ∑ w : Fin r → Bool, cramerWordWeight w * |X w| ^ 3
    have hE1_nn : 0 ≤ E1 := Finset.sum_nonneg fun w _ => mul_nonneg (cramerWordWeight_nonneg w) (abs_nonneg _)
    have hsq1 : (M₂ ^ 2) ^ 2 ≤ (E1 * E3) ^ 2 := pow_le_pow_left₀ (by positivity) hcs1 2
    have hpow : M₂ ^ 4 ≤ E1 ^ 2 * (M₂ * M₄) := calc
      M₂ ^ 4 = (M₂ ^ 2) ^ 2 := by ring
      _ ≤ (E1 * E3) ^ 2 := hsq1
      _ = E1 ^ 2 * E3 ^ 2 := mul_pow E1 E3 2
      _ ≤ E1 ^ 2 * (M₂ * M₄) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg E1)
    have hdiv : M₂ ^ 3 ≤ E1 ^ 2 * M₄ := by nlinarith [hM₂_pos]
    have hE1_sq : M₂ / 9 ≤ E1 ^ 2 := by
      have : M₂ ^ 3 ≤ E1 ^ 2 * (9 * M₂ ^ 2) := hdiv.trans (mul_le_mul_of_nonneg_left hM₄_le (sq_nonneg _))
      nlinarith [sq_pos_of_pos hM₂_pos]
    have h64 : (r : ℝ) / 64 ≤ E1 ^ 2 := by dsimp [M₂] at hE1_sq ⊢; nlinarith [hpq_lb, hr_pos]
    have hE_abs : Real.sqrt (r : ℝ) / 8 ≤ E1 := by
      have hsq := Real.sqrt_le_sqrt h64
      rw [Real.sqrt_sq hE1_nn, show (r : ℝ) / 64 = (Real.sqrt (r : ℝ) / 8) ^ 2 by
        rw [div_pow, Real.sq_sqrt hr_pos.le]; ring, Real.sqrt_sq (by positivity)] at hsq
      exact hsq
    have h_sum_2 : 2 * ∑ w : Fin r → Bool, cramerWordWeight w * max 0 (X w) =
        (∑ w, cramerWordWeight w * X w) + E1 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have : 2 * max 0 (X w) = X w + |X w| := by
        rcases le_total (X w) 0 with hle | hle <;> simp [hle, abs_of_nonneg, abs_of_nonpos]; linarith
      rw [mul_left_comm, this, mul_add]
    rw [hm.1, zero_add] at h_sum_2; linarith
  let shiftE : Fin r → ((Fin r → Bool) ≃ (Fin r → Bool)) := fun s =>
    { toFun := fun w => w ∘ shiftFin hr s
      invFun := fun v => v ∘ (shiftFin hr s).symm
      left_inv := fun w => by ext i; simp
      right_inv := fun v => by ext i; simp }
  have hshift_wt : ∀ s w, cramerWordWeight (shiftE s w) = cramerWordWeight w := fun s w => by
    have hcard : (Finset.univ.filter (fun i : Fin r => shiftE s w i = true)).card =
        (Finset.univ.filter (fun i : Fin r => w i = true)).card :=
      Finset.card_bij (fun i _ => shiftFin hr s i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => (shiftFin hr s).injective h)
        (fun j hj => ⟨(shiftFin hr s).symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [shiftE] using (Finset.mem_filter.mp hj).2⟩, (shiftFin hr s).apply_symm_apply j⟩)
    simp [cramerWordWeight, hcard]
  have hgood_raney : ∀ w : Fin r → Bool,
      max 0 (X w) ≤ ((Finset.univ.filter (IsGoodRaneyShift hr w)).card : ℝ) := fun w => by
    by_cases hpos : 0 < X w
    · let k := Nat.floor (X w)
      have hk_le : (k : ℝ) ≤ X w := Nat.floor_le hpos.le
      have hk_lt : X w < (k : ℝ) + 1 := Nat.lt_floor_add_one (X w)
      have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hpow_rk : 2 ^ (r + k) < 3 ^ finOnesPrefix r w := by
        have h_rk_lt : ((r + k : ℕ) : ℝ) * cramerP0 < (finOnesPrefix r w : ℝ) := by
          dsimp [X] at hpos hk_le; push_cast
          by_cases hk0 : k = 0
          · have hk0' : (k : ℝ) = 0 := by exact_mod_cast hk0
            rw [hk0']; simp; linarith
          · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
            have hp_lt23 : cramerP0 < 2 / 3 := cramerP0_bounds.2
            have : (k : ℝ) * cramerP0 < (k : ℝ) := by nlinarith
            linarith
        have hmul3 := mul_lt_mul_of_pos_right h_rk_lt hlog3
        have hc_eq : cramerP0 * Real.log 3 = Real.log 2 := by unfold cramerP0; field_simp [hlog3.ne']
        have hlog : Real.log ((2 : ℝ) ^ (r + k)) < Real.log ((3 : ℝ) ^ finOnesPrefix r w) := by
          rw [Real.log_pow, Real.log_pow]
          calc ((r + k : ℕ) : ℝ) * Real.log 2 = ((r + k : ℕ) : ℝ) * (cramerP0 * Real.log 3) := by rw [hc_eq]
            _ = (((r + k : ℕ) : ℝ) * cramerP0) * Real.log 3 := by ring
            _ < (finOnesPrefix r w : ℝ) * Real.log 3 := hmul3
        exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
      rw [finOnesPrefix_self] at hpow_rk
      have hran : (k : ℝ) + 1 ≤ ((Finset.univ.filter (IsGoodRaneyShift hr w)).card : ℝ) := by
        exact_mod_cast irrational_raney_shift_card_lower_bound hr w k hpow_rk
      rw [max_eq_right hpos.le]; linarith
    · rw [max_eq_left (not_lt.mp hpos)]; exact Nat.cast_nonneg _
  have h_double : (r : ℝ) * posBallotMass r ≥ ∑ w : Fin r → Bool, cramerWordWeight w * max 0 (X w) := by
    calc ∑ w : Fin r → Bool, cramerWordWeight w * max 0 (X w)
        ≤ ∑ w : Fin r → Bool, cramerWordWeight w * ((Finset.univ.filter (IsGoodRaneyShift hr w)).card : ℝ) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hgood_raney w) (cramerWordWeight_nonneg w)
      _ = ∑ w : Fin r → Bool, ∑ s : Fin r, if IsGoodRaneyShift hr w s then cramerWordWeight w else 0 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
      _ = ∑ s : Fin r, ∑ w : Fin r → Bool, if IsGoodRaneyShift hr w s then cramerWordWeight w else 0 :=
          Finset.sum_comm
      _ ≤ ∑ _s : Fin r, posBallotMass r := by
          refine Finset.sum_le_sum fun s _ => ?_
          unfold posBallotMass
          rw [← Finset.sum_filter (p := fun w => IsGoodRaneyShift hr w s)]
          calc ∑ w ∈ Finset.univ.filter (fun w => IsGoodRaneyShift hr w s), cramerWordWeight w
              = ∑ w ∈ Finset.univ.filter (fun w => IsGoodRaneyShift hr w s), cramerWordWeight (shiftE s w) :=
                Finset.sum_congr rfl fun w _ => (hshift_wt s w).symm
            _ = ∑ v ∈ (Finset.univ.filter (fun w => IsGoodRaneyShift hr w s)).image (shiftE s), cramerWordWeight v :=
                (Finset.sum_image (fun _ _ _ _ h => (shiftE s).injective h)).symm
            _ ≤ ∑ v ∈ ballotPosWords r, cramerWordWeight v := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => cramerWordWeight_nonneg _
                intro v hv
                rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
                rw [ballotPosWords, Finset.mem_filter]
                refine ⟨Finset.mem_univ _, fun t ht1 htr => ?_⟩
                change 2 ^ t < 3 ^ finOnesPrefix t (w ∘ shiftFin hr s)
                rw [finOnesPrefix_shift_sub hr w s htr]
                exact (Finset.mem_filter.mp hw).2 t ht1 htr
      _ = (r : ℝ) * posBallotMass r := by simp [Fintype.card_fin]
  have h1 : Real.sqrt (r : ℝ) / 16 ≤ (r : ℝ) * posBallotMass r := hE_pos.trans h_double
  have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
  have hdiv : 1 / (16 * Real.sqrt (r : ℝ)) = (Real.sqrt (r : ℝ) / 16) / (r : ℝ) := by
    have : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
    field_simp [hsqrt_pos.ne', hr_pos.ne']; linarith
  rw [hdiv]
  exact div_le_of_le_mul₀ hr_pos.le (posBallotMass_nonneg r) (by linarith)

lemma negBallotMass_le_inv_sqrt {K : ℕ} (hK : 1 ≤ K) :
    negBallotMass K ≤ 16 / Real.sqrt (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
  have hsum_pos : Real.sqrt (K : ℝ) / 16 ≤ ∑ r ∈ Finset.Icc 1 K, posBallotMass r := by
    calc Real.sqrt (K : ℝ) / 16
        = ∑ _r ∈ Finset.Icc 1 K, 1 / (16 * Real.sqrt (K : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul]
          have : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hK_pos.le
          field_simp [hsqrtK_pos.ne']; linarith
      _ ≤ ∑ r ∈ Finset.Icc 1 K, 1 / (16 * Real.sqrt (r : ℝ)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hrK)) (by norm_num))
      _ ≤ ∑ r ∈ Finset.Icc 1 K, posBallotMass r :=
          Finset.sum_le_sum fun r hr => posBallotMass_ge_inv_sqrt (Finset.mem_Icc.mp hr).1
  have hconv : negBallotMass K * ∑ r ∈ Finset.Icc 1 K, posBallotMass r ≤ 1 := by
    calc negBallotMass K * ∑ r ∈ Finset.Icc 1 K, posBallotMass r
        = ∑ r ∈ Finset.Icc 1 K, negBallotMass K * posBallotMass r := Finset.mul_sum _ _ _
      _ ≤ ∑ r ∈ Finset.Icc 1 K, negBallotMass (K - r) * posBallotMass r :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_right (negBallotMass_antitone (Nat.sub_le K r)) (posBallotMass_nonneg r)
      _ = ∑ m ∈ Finset.range K, negBallotMass m * posBallotMass (K - m) := by
          refine Finset.sum_bij (fun r _ => K - r)
            (fun r hr => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hr).1; omega))
            (fun _ hx _ hy hxy => by have := (Finset.mem_Icc.mp hx).2; have := (Finset.mem_Icc.mp hy).2; omega)
            (fun m hm => ⟨K - m, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hm; omega, Nat.sub_le _ _⟩,
              by have := Finset.mem_range.mp hm; omega⟩)
            (fun r hr => by simp [Nat.sub_sub_self (Finset.mem_Icc.mp hr).2])
      _ ≤ ∑ m ∈ Finset.range (K + 1), negBallotMass m * posBallotMass (K - m) := by
          rw [Finset.sum_range_succ]; linarith [mul_nonneg (negBallotMass_nonneg K) (posBallotMass_nonneg (K - K))]
      _ = 1 := wiener_hopf_cramer_conv K
  rw [le_div_iff₀ hsqrtK_pos]
  nlinarith [negBallotMass_nonneg K]

lemma cramerWordWeight_mul_damped_max {m j₀ : ℕ} (u₁ : Fin j₀ → Bool) (u₂ : Fin (m - j₀) → Bool)
    (a₁ : ℕ) (ha₁ : a₁ = finOnesPrefix j₀ u₁) :
    (cramerWordWeight u₁ * cramerWordWeight u₂) *
        (cramerQ0 / cramerP0) ^ ((a₁ : ℝ) - cramerP0 * (j₀ : ℝ)) =
      (2 : ℝ) ^ (-(CollatzAnalytic.BidirectionalSubwordCollisionVise.binEntropy cramerP0 * (j₀ : ℝ))) * cramerWordWeight u₂ := by
  have hpq_pos : 0 < cramerP0 / cramerQ0 := div_pos cramerP0_pos cramerQ0_pos
  have hw1 : cramerWordWeight u₁ = cramerQ0 ^ (j₀ : ℝ) * (cramerP0 / cramerQ0) ^ (a₁ : ℝ) := by
    rw [cramerWordWeight_eq_pow_finOnes, ← ha₁, cramer_pow_factorisation (ha₁ ▸ finOnesPrefix_le u₁)]
  have hinv : (cramerQ0 / cramerP0) ^ ((a₁ : ℝ) - cramerP0 * (j₀ : ℝ)) =
      (cramerP0 / cramerQ0) ^ (cramerP0 * (j₀ : ℝ) - (a₁ : ℝ)) := by
    rw [← inv_div cramerP0 cramerQ0, Real.inv_rpow hpq_pos.le, ← Real.rpow_neg hpq_pos.le]; congr 1; ring
  calc (cramerWordWeight u₁ * cramerWordWeight u₂) * (cramerQ0 / cramerP0) ^ ((a₁ : ℝ) - cramerP0 * (j₀ : ℝ))
      = (cramerQ0 ^ (j₀ : ℝ) * ((cramerP0 / cramerQ0) ^ (a₁ : ℝ) *
          (cramerP0 / cramerQ0) ^ (cramerP0 * (j₀ : ℝ) - (a₁ : ℝ)))) * cramerWordWeight u₂ := by rw [hw1, hinv]; ring
    _ = (cramerQ0 ^ (j₀ : ℝ) * (cramerP0 / cramerQ0) ^ (cramerP0 * (j₀ : ℝ))) * cramerWordWeight u₂ := by
          rw [← Real.rpow_add hpq_pos, show (a₁ : ℝ) + (cramerP0 * (j₀ : ℝ) - (a₁ : ℝ)) = cramerP0 * (j₀ : ℝ) by ring]
    _ = (2 : ℝ) ^ (-(CollatzAnalytic.BidirectionalSubwordCollisionVise.binEntropy cramerP0 * (j₀ : ℝ))) * cramerWordWeight u₂ := by
          rw [← two_pow_neg_binEntropy_factorisation j₀]

lemma dbsb_geom_damped_sum_shifted (L j a : ℕ) (hjL : j ≤ L) :
    ∑ a_L ∈ (Finset.range (L + 1)).filter (fun a_L => 2 ^ (L - j) < 3 ^ (a_L - a) ∧ a ≤ a_L),
      (cramerQ0 / cramerP0) ^ ((a_L : ℝ) - cramerP0 * (L : ℝ)) ≤
        3 * (cramerQ0 / cramerP0) ^ ((a : ℝ) - cramerP0 * (j : ℝ)) := by
  let ρ : ℝ := cramerQ0 / cramerP0
  have hρ_pos : 0 < ρ := div_pos cramerQ0_pos cramerP0_pos
  have hρ_lt : ρ < 2 / 3 := by dsimp [ρ]; rw [div_lt_iff₀ cramerP0_pos]; linarith [cramerP0_bounds.1, cramerQ0_bounds.2]
  have hρ_le1 : ρ ≤ 1 := by linarith
  let a₀ : ℕ := a + Nat.floor (cramerP0 * ((L - j : ℕ) : ℝ)) + 1
  have hdiff_nn : 0 ≤ cramerP0 * ((L - j : ℕ) : ℝ) := mul_nonneg cramerP0_pos.le (Nat.cast_nonneg _)
  have ha0_ge : (a : ℝ) + cramerP0 * ((L - j : ℕ) : ℝ) < (a₀ : ℝ) := by
    dsimp [a₀]; push_cast; linarith [Nat.lt_floor_add_one (cramerP0 * ((L - j : ℕ) : ℝ))]
  have hpow_imp : ∀ a_L ∈ (Finset.range (L + 1)).filter (fun a_L => 2 ^ (L - j) < 3 ^ (a_L - a) ∧ a ≤ a_L),
      a₀ ≤ a_L := fun a_L haL => by
    have hmem := (Finset.mem_filter.mp haL).2
    have hl := Real.log_lt_log (by positivity) (by exact_mod_cast hmem.1 : (2 : ℝ) ^ (L - j) < (3 : ℝ) ^ (a_L - a))
    rw [Real.log_pow, Real.log_pow] at hl
    have hLp : cramerP0 * ((L - j : ℕ) : ℝ) < ((a_L - a : ℕ) : ℝ) := by
      unfold cramerP0; rw [div_mul_eq_mul_div, div_lt_iff₀ (Real.log_pos (by norm_num))]; linarith
    have hf := (Nat.floor_lt hdiff_nn).mpr hLp; dsimp [a₀]; omega
  let M_u : ℝ := (a : ℝ) - cramerP0 * (j : ℝ)
  have hterm_le : ∀ a_L ∈ (Finset.range (L + 1)).filter (fun a_L => 2 ^ (L - j) < 3 ^ (a_L - a) ∧ a ≤ a_L),
      ρ ^ ((a_L : ℝ) - cramerP0 * (L : ℝ)) ≤ ρ ^ M_u * ρ ^ (a_L - a₀) := fun a_L haL => by
    have ha0_le := hpow_imp a_L haL
    have hexp_ge : M_u + ((a_L - a₀ : ℕ) : ℝ) ≤ (a_L : ℝ) - cramerP0 * (L : ℝ) := by
      rw [Nat.cast_sub ha0_le]; dsimp [M_u]
      have hmul_sub : cramerP0 * ((L - j : ℕ) : ℝ) = cramerP0 * (L : ℝ) - cramerP0 * (j : ℝ) := by
        rw [Nat.cast_sub hjL]; ring
      linarith only [ha0_ge, hmul_sub]
    rw [← Real.rpow_natCast ρ (a_L - a₀), ← Real.rpow_add hρ_pos]
    exact Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le1 hexp_ge
  have hsub : (Finset.range (L + 1)).filter (fun a_L => 2 ^ (L - j) < 3 ^ (a_L - a) ∧ a ≤ a_L) ⊆
      (Finset.range (L + 1)).image (fun k => a₀ + k) := fun a_L haL => by
    have ha0_le := hpow_imp a_L haL
    have haL_le : a_L ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp haL).1)
    exact Finset.mem_image.mpr ⟨a_L - a₀, Finset.mem_range.mpr (by omega), by omega⟩
  calc ∑ a_L ∈ (Finset.range (L + 1)).filter (fun a_L => 2 ^ (L - j) < 3 ^ (a_L - a) ∧ a ≤ a_L),
        ρ ^ ((a_L : ℝ) - cramerP0 * (L : ℝ))
      ≤ ∑ a_L ∈ (Finset.range (L + 1)).filter (fun a_L => 2 ^ (L - j) < 3 ^ (a_L - a) ∧ a ≤ a_L),
          ρ ^ M_u * ρ ^ (a_L - a₀) := Finset.sum_le_sum hterm_le
    _ ≤ ∑ a_L ∈ (Finset.range (L + 1)).image (fun k => a₀ + k), ρ ^ M_u * ρ ^ (a_L - a₀) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (Real.rpow_nonneg hρ_pos.le _) (pow_nonneg hρ_pos.le _))
    _ = ρ ^ M_u * ∑ k ∈ Finset.range (L + 1), ρ ^ k := by
          rw [Finset.sum_image (fun k₁ _ k₂ _ h => by omega), Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by simp
    _ ≤ ρ ^ M_u * 3 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hρ_pos.le _)
          have hsub1 : (∑ k ∈ Finset.range (L + 1), ρ ^ k) * (1 - ρ) = 1 - ρ ^ (L + 1) := geom_sum_mul_neg ρ (L + 1)
          have hnn : 0 ≤ ∑ k ∈ Finset.range (L + 1), ρ ^ k := Finset.sum_nonneg fun _ _ => pow_nonneg hρ_pos.le _
          nlinarith [pow_nonneg hρ_pos.le (L + 1)]
    _ = 3 * ρ ^ M_u := by ring

end NegativeAndPositiveBallotMass

end CollatzAnalytic.NegativeBallotWienerHopfBase

-- APAF Bioinformatics | NegativeBallotWienerHopfBase.lean | Approved | 2026-12-13
