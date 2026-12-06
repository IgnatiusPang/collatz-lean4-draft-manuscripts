/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicLaurentMatrixArchimedean

namespace CollatzAnalytic.PadicTwoLogUnconditional

open scoped BigOperators Classical
open Polynomial Matrix
open CollatzLean
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.PadicPrimeGrowth
open CollatzAnalytic.MultiPrimeTransferExclusion
open CollatzAnalytic.SturmianDiscrepancyCycles

private lemma det_expand_over_finset {N : ℕ} (T : Finset (Fin N))
    (opt : Fin N → Finset (Option (ℕ × ℕ)))
    (c : Fin N → Option (ℕ × ℕ) → ℚ) (v : Fin N → Option (ℕ × ℕ) → Fin N → ℚ)
    (A : Matrix (Fin N) (Fin N) ℚ)
    (hA : ∀ j ∈ T, (fun idx => A idx j) = ∑ o ∈ opt j, c j o • v j o) :
    A.det = ∑ f ∈ Fintype.piFinset (fun j => if j ∈ T then opt j else {none}),
      (∏ j ∈ T, c j (f j)) *
        (Matrix.of fun idx j => if j ∈ T then v j (f j) idx else A idx j).det := by
  induction T using Finset.induction generalizing A with
  | empty =>
    have hset : Fintype.piFinset (fun j : Fin N => if j ∈ (∅ : Finset (Fin N)) then opt j else {none}) =
        {fun _ => none} := by
      ext f
      simp only [Finset.notMem_empty, ↓reduceIte, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h j => congrFun h j⟩
    rw [hset, Finset.sum_singleton]
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.prod_empty, one_mul]
    rfl
  | @insert a s ha ih =>
    have hAa : A = A.updateCol a (∑ o ∈ opt a, c a o • v a o) := by
      ext idx j
      by_cases hj : j = a
      · subst hj
        rw [Matrix.updateCol_self]
        exact congrFun (hA j (Finset.mem_insert_self j s)) idx
      · rw [Matrix.updateCol_ne hj]
    conv_lhs => rw [hAa]
    rw [det_updateCol_finset_sum]
    have hsum_ih : ∀ o ∈ opt a,
        (A.updateCol a (v a o)).det =
          ∑ f ∈ Fintype.piFinset (fun j => if j ∈ s then opt j else {none}),
            (∏ j ∈ s, c j (f j)) *
              (Matrix.of fun idx j =>
                if j ∈ insert a s then v j (Function.update f a o j) idx else A idx j).det := by
      intro o _
      have hA_upd : ∀ j ∈ s, (fun idx => (A.updateCol a (v a o)) idx j) = ∑ o' ∈ opt j, c j o' • v j o' := by
        intro j hj
        have hja : j ≠ a := fun heq => ha (heq ▸ hj)
        ext idx
        rw [Matrix.updateCol_ne hja]
        exact congrFun (hA j (Finset.mem_insert_of_mem hj)) idx
      rw [ih (A.updateCol a (v a o)) hA_upd]
      refine Finset.sum_congr rfl fun f _ => ?_
      congr 2
      ext idx j
      by_cases hj_s : j ∈ s
      · have hja : j ≠ a := fun heq => ha (heq ▸ hj_s)
        simp [hj_s, Function.update_of_ne hja]
      · by_cases hja : j = a
        · subst hja
          simp [ha, Function.update_self, Matrix.updateCol_self]
        · simp [Finset.mem_insert, hj_s, hja]
    calc ∑ o ∈ opt a, c a o * (A.updateCol a (v a o)).det
        = ∑ o ∈ opt a, c a o *
            ∑ f ∈ Fintype.piFinset (fun j => if j ∈ s then opt j else {none}),
              (∏ j ∈ s, c j (f j)) *
                (Matrix.of fun idx j =>
                  if j ∈ insert a s then v j (Function.update f a o j) idx else A idx j).det := by
          refine Finset.sum_congr rfl fun o ho => by rw [hsum_ih o ho]
      _ = ∑ o ∈ opt a, ∑ f ∈ Fintype.piFinset (fun j => if j ∈ s then opt j else {none}),
            (∏ j ∈ insert a s, c j (Function.update f a o j)) *
              (Matrix.of fun idx j =>
                if j ∈ insert a s then v j (Function.update f a o j) idx else A idx j).det := by
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.prod_insert ha, Function.update_self]
          have hprod : ∏ j ∈ s, c j (Function.update f a o j) = ∏ j ∈ s, c j (f j) :=
            Finset.prod_congr rfl fun j hj => by
              have hja : j ≠ a := fun h => ha (h ▸ hj)
              rw [Function.update_of_ne hja]
          rw [hprod, mul_assoc]
      _ = ∑ p ∈ (opt a) ×ˢ Fintype.piFinset (fun j => if j ∈ s then opt j else {none}),
            (∏ j ∈ insert a s, c j (Function.update p.2 a p.1 j)) *
              (Matrix.of fun idx j =>
                if j ∈ insert a s then v j (Function.update p.2 a p.1 j) idx else A idx j).det := by
          rw [Finset.sum_product]
      _ = ∑ g ∈ Fintype.piFinset (fun j => if j ∈ insert a s then opt j else {none}),
            (∏ j ∈ insert a s, c j (g j)) *
              (Matrix.of fun idx j => if j ∈ insert a s then v j (g j) idx else A idx j).det := by
          refine Finset.sum_bij (fun p _ => Function.update p.2 a p.1) ?_ ?_ ?_ ?_
          · intro ⟨o, f⟩ hof
            rw [Finset.mem_product, Fintype.mem_piFinset] at hof
            rw [Fintype.mem_piFinset]
            intro j
            by_cases hja : j = a
            · subst hja; simp [Function.update_self, hof.1]
            · have h2 := hof.2 j
              rw [Function.update_of_ne hja]
              simp only [Finset.mem_insert, hja, false_or] at h2 ⊢
              exact h2
          · intro ⟨o₁, f₁⟩ h1 ⟨o₂, f₂⟩ h2 heq
            rw [Finset.mem_product, Fintype.mem_piFinset] at h1 h2
            have ho : o₁ = o₂ := by
              have := congrFun heq a
              simpa [Function.update_self] using this
            have hf : f₁ = f₂ := by
              funext j
              by_cases hja : j = a
              · subst hja
                have h1a := h1.2 j
                have h2a := h2.2 j
                simp only [ha, ↓reduceIte, Finset.mem_singleton] at h1a h2a
                rw [h1a, h2a]
              · have := congrFun heq j
                rw [Function.update_of_ne hja, Function.update_of_ne hja] at this
                exact this
            exact Prod.ext ho hf
          · intro g hg
            rw [Fintype.mem_piFinset] at hg
            refine ⟨(g a, Function.update g a none), ?_, ?_⟩
            · rw [Finset.mem_product, Fintype.mem_piFinset]
              refine ⟨by simpa [Finset.mem_insert_self] using hg a, fun j => ?_⟩
              by_cases hja : j = a
              · subst hja; simp [ha, Function.update_self]
              · have hgj := hg j
                simp only [Finset.mem_insert, hja, false_or] at hgj
                simp only [Function.update_of_ne hja]
                exact hgj
            · ext j
              by_cases hja : j = a
              · subst hja; simp [Function.update_self]
              · simp [Function.update_of_ne hja]
          · intro _ _; rfl

/-- **Principal Declaration 3 (`laurent_padic_interp_matrix_valuation_lower_bound`):**
For prime `5 <= p`, coprime `S, A >= 1`, `3^A < 2^S`, `1 <= K`, `2 <= R`,
`K * (R - 1) <= E <= padicValNat p (2^((p-1)*S) - 3^((p-1)*A))`, and non-vanishing
`laurentInterpMatrix S A (p - 1) K R rows`, proves
`K * (R - 1) * (K * (R - 1) + 1) / 2 <= padicValNat p (laurentInterpMatrix S A (p - 1) K R rows).det.natAbs`. -/
theorem laurent_padic_interp_matrix_valuation_lower_bound
    (p S A K R E : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcop : Nat.Coprime S A) (_hS : 1 ≤ S) (_hA : 1 ≤ A) (hlt : 3 ^ A < 2 ^ S)
    (hK : 1 ≤ K) (hR : 2 ≤ R)
    (hE_le : E ≤ padicValNat p (2 ^ ((p - 1) * S) - 3 ^ ((p - 1) * A)))
    (hKR_le : K * (R - 1) ≤ E)
    (rows : Fin (K * R) → ℕ × ℕ)
    (hdet : (laurentInterpMatrix S A (p - 1) K R rows).det ≠ 0) :
    K * (R - 1) * (K * (R - 1) + 1) / 2 ≤
      padicValNat p (laurentInterpMatrix S A (p - 1) K R rows).det.natAbs := by
  set d := p - 1
  let N := K * R
  set M_cnt := K * (R - 1)
  have hR_pos : 0 < R := by omega
  have hp_pos : 0 < p := hp.pos
  have h2nd : ¬ (p ∣ 2) := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have h3nd : ¬ (p ∣ 3) := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hu1_nd : ¬ (p ∣ 2 ^ d) := not_prime_dvd_two_pow hp hp5
  have hu2_nd : ¬ (p ∣ 3 ^ d) := not_prime_dvd_three_pow hp hp5
  let u₁ : ℚ := ((2 ^ d : ℕ) : ℚ)
  let u₂ : ℚ := ((3 ^ d : ℕ) : ℚ)
  have hu1_ne : u₁ ≠ 0 := by positivity
  have hu2_ne : u₂ ≠ 0 := by positivity
  -- Bezout a₀ * A + b₀ * S = 1
  have hcopZ : IsCoprime (A : ℤ) (S : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop.symm
  obtain ⟨a₀, b₀, hbez⟩ := hcopZ
  -- γ = u₁^a₀ * u₂^b₀ ≡ 1 (mod p)
  let γ : ℚ := u₁ ^ a₀ * u₂ ^ b₀
  have h2pow_ne : 2 ^ d ≠ 0 := pow_ne_zero d (by decide)
  have h3pow_ne : 3 ^ d ≠ 0 := pow_ne_zero d (by decide)
  have hγ_int : IsPadicInt p γ :=
    isPadicInt_mul hp (isPadicInt_zpow_nat hp hu1_nd h2pow_ne a₀)
      (isPadicInt_zpow_nat hp hu2_nd h3pow_ne b₀)
  have hu1_congr : ∃ w, IsPadicInt p w ∧ u₁ - 1 = (p : ℚ) ^ 1 * w := by
    have h2f := zmod_pow_pred_eq_one hp h2nd
    have hdvd : p ∣ (2 ^ d - 1) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      exact sub_eq_zero.mpr h2f
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨(m : ℚ), isPadicInt_nat hp m, ?_⟩
    have h1le : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have hmZ : ((2 ^ d : ℕ) : ℤ) - 1 = (p : ℤ) * (m : ℤ) := by
      have hm' := congrArg (Nat.cast (R := ℤ)) hm
      rw [Int.ofNat_sub h1le] at hm'
      simpa using hm'
    have hm' : ((2 ^ d : ℕ) : ℚ) - 1 = (p : ℚ) * (m : ℚ) := by exact_mod_cast hmZ
    simpa [u₁, pow_one] using hm'
  have hu2_congr : ∃ w, IsPadicInt p w ∧ u₂ - 1 = (p : ℚ) ^ 1 * w := by
    have h3f := zmod_pow_pred_eq_one hp h3nd
    have hdvd : p ∣ (3 ^ d - 1) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      exact sub_eq_zero.mpr h3f
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨(m : ℚ), isPadicInt_nat hp m, ?_⟩
    have h1le : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by decide)
    have hmZ : ((3 ^ d : ℕ) : ℤ) - 1 = (p : ℤ) * (m : ℤ) := by
      have hm' := congrArg (Nat.cast (R := ℤ)) hm
      rw [Int.ofNat_sub h1le] at hm'
      simpa using hm'
    have hm' : ((3 ^ d : ℕ) : ℚ) - 1 = (p : ℚ) * (m : ℚ) := by exact_mod_cast hmZ
    simpa [u₂, pow_one] using hm'
  have hγ_congr : ∃ w₀, IsPadicInt p w₀ ∧ γ - 1 = (p : ℚ) * w₀ := by
    have ha := padic_congr_one_zpow hp (isPadicInt_nat hp (2 ^ d))
      (isPadicInt_inv_nat hp hu1_nd h2pow_ne) hu1_ne hu1_congr a₀
    have hb := padic_congr_one_zpow hp (isPadicInt_nat hp (3 ^ d))
      (isPadicInt_inv_nat hp hu2_nd h3pow_ne) hu2_ne hu2_congr b₀
    have hmul := padic_congr_one_mul hp
      (isPadicInt_zpow_nat hp hu2_nd h3pow_ne b₀) ha hb
    rcases hmul with ⟨w₀, hw₀, heq⟩
    exact ⟨w₀, hw₀, by simpa only [γ, pow_one] using heq⟩
  rcases hγ_congr with ⟨w₀, hw₀, hγ_eq⟩
  have hγ_add : γ = 1 + (p : ℚ) * w₀ := by linarith
  -- t = u₁^S / u₂^A ≡ 1 (mod p^E)
  let t : ℚ := u₁ ^ S * (u₂ ^ A)⁻¹
  have ht_int : IsPadicInt p t := by
    dsimp [t]
    rw [← inv_pow]
    exact isPadicInt_mul hp (isPadicInt_pow hp (isPadicInt_nat hp (2 ^ d)) S)
      (isPadicInt_pow hp (isPadicInt_inv_nat hp hu2_nd h3pow_ne) A)
  have ht_inv_int : IsPadicInt p t⁻¹ := by
    have : t⁻¹ = u₂ ^ A * (u₁ ^ S)⁻¹ := by
      dsimp [t]; field_simp [pow_ne_zero S hu1_ne, pow_ne_zero A hu2_ne]
    rw [this, ← inv_pow]
    exact isPadicInt_mul hp (isPadicInt_pow hp (isPadicInt_nat hp (3 ^ d)) A)
      (isPadicInt_pow hp (isPadicInt_inv_nat hp hu1_nd h2pow_ne) S)
  have ht_ne : t ≠ 0 := by positivity
  have ht_congr : ∃ w, IsPadicInt p w ∧ t - 1 = (p : ℚ) ^ E * w := by
    have hlt_pow : 3 ^ (d * A) < 2 ^ (d * S) := by
      rw [Nat.mul_comm d A, Nat.mul_comm d S, pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left hlt (by omega)
    have hdiff_dvd : p ^ E ∣ (2 ^ (d * S) - 3 ^ (d * A)) := by
      have hsub_pos : 2 ^ (d * S) - 3 ^ (d * A) ≠ 0 := by omega
      have : Fact p.Prime := ⟨hp⟩
      rw [Nat.padicValNat_def] at hE_le
      exact (multiplicity_dvd_iff_le hsub_pos).mpr hE_le
    obtain ⟨m, hm⟩ := hdiff_dvd
    have hsubQ : u₁ ^ S - u₂ ^ A = (p : ℚ) ^ E * (m : ℚ) := by
      have hmZ : ((2 ^ (d * S) : ℕ) : ℤ) - ((3 ^ (d * A) : ℕ) : ℤ) = (p : ℤ) ^ E * (m : ℤ) := by
        have hm' := congrArg (Nat.cast (R := ℤ)) hm
        rw [Int.ofNat_sub hlt_pow.le] at hm'
        simpa using hm'
      have hmQ : ((2 ^ (d * S) : ℕ) : ℚ) - ((3 ^ (d * A) : ℕ) : ℚ) = (p : ℚ) ^ E * (m : ℚ) := by
        exact_mod_cast hmZ
      simpa [u₁, u₂, ← pow_mul] using hmQ
    refine ⟨(m : ℚ) * (u₂ ^ A)⁻¹, ?_, ?_⟩
    · rw [← inv_pow]
      exact isPadicInt_mul hp (isPadicInt_nat hp m)
        (isPadicInt_pow hp (isPadicInt_inv_nat hp hu2_nd h3pow_ne) A)
    · have ht1 : t - 1 = (u₁ ^ S - u₂ ^ A) * (u₂ ^ A)⁻¹ := by
        dsimp [t]; field_simp [pow_ne_zero A hu2_ne]
      rw [ht1, hsubQ]
      ring
  -- Relation: (u₁^i * u₂^j)^r = γ^(r * (i*A + j*S)) * t^(r * (i*b₀ - j*a₀))
  have hpow_rel : ∀ i j r : ℕ,
      (u₁ ^ i * u₂ ^ j) ^ r =
        γ ^ (r * (i * A + j * S)) * t ^ ((r : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀)) := by
    intro i j r
    have hbase : u₁ ^ i * u₂ ^ j =
        γ ^ (i * A + j * S) * t ^ ((i : ℤ) * b₀ - (j : ℤ) * a₀) := by
      have hγ_zpow : γ ^ ((i * A + j * S : ℕ) : ℤ) =
          u₁ ^ (a₀ * ((i * A + j * S : ℕ) : ℤ)) * u₂ ^ (b₀ * ((i * A + j * S : ℕ) : ℤ)) := by
        dsimp [γ]
        rw [mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul]
      have ht_zpow : t ^ ((i : ℤ) * b₀ - (j : ℤ) * a₀) =
          u₁ ^ ((S : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀)) *
            u₂ ^ (-(A : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀)) := by
        have ht' : t = u₁ ^ (S : ℤ) * u₂ ^ (-(A : ℤ)) := by
          dsimp [t]; rw [zpow_natCast, _root_.zpow_neg, zpow_natCast]
        rw [ht', mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul]
      rw [← zpow_natCast γ, hγ_zpow, ht_zpow]
      have hexp1 : a₀ * ((i * A + j * S : ℕ) : ℤ) + (S : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀) = (i : ℤ) := by
        push_cast
        calc a₀ * ((i : ℤ) * A + (j : ℤ) * S) + S * ((i : ℤ) * b₀ - (j : ℤ) * a₀)
            = (i : ℤ) * (a₀ * A + b₀ * S) := by ring
          _ = (i : ℤ) * 1 := by rw [hbez]
          _ = (i : ℤ) := mul_one _
      have hexp2 : b₀ * ((i * A + j * S : ℕ) : ℤ) + (-(A : ℤ)) * ((i : ℤ) * b₀ - (j : ℤ) * a₀) = (j : ℤ) := by
        push_cast
        calc b₀ * ((i : ℤ) * A + (j : ℤ) * S) + (-A) * ((i : ℤ) * b₀ - (j : ℤ) * a₀)
            = (j : ℤ) * (a₀ * A + b₀ * S) := by ring
          _ = (j : ℤ) * 1 := by rw [hbez]
          _ = (j : ℤ) := mul_one _
      calc u₁ ^ i * u₂ ^ j
          = u₁ ^ (i : ℤ) * u₂ ^ (j : ℤ) := by rw [zpow_natCast, zpow_natCast]
        _ = (u₁ ^ (a₀ * ((i * A + j * S : ℕ) : ℤ)) * u₁ ^ ((S : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀))) *
              (u₂ ^ (b₀ * ((i * A + j * S : ℕ) : ℤ)) * u₂ ^ (-(A : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀))) := by
            rw [← zpow_add₀ hu1_ne, ← zpow_add₀ hu2_ne, hexp1, hexp2]
        _ = (u₁ ^ (a₀ * ((i * A + j * S : ℕ) : ℤ)) * u₂ ^ (b₀ * ((i * A + j * S : ℕ) : ℤ))) *
              (u₁ ^ ((S : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀)) *
                u₂ ^ (-(A : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀))) := by ring
    rw [hbase, mul_pow, ← pow_mul, ← zpow_natCast (t ^ _), ← _root_.zpow_mul, mul_comm _ (r : ℤ)]
    congr 2
    ring
  -- Basis vectors and matrix over Q
  let xRow : Fin N → ℕ := fun idx => (rows idx).1 * A + (rows idx).2 * S
  let basisVec : ℕ → Fin N → ℚ := fun m idx => ((xRow idx).choose m : ℚ)
  let M_Q : Matrix (Fin N) (Fin N) ℚ :=
    (laurentInterpMatrix S A d K R rows).map (Int.castRingHom ℚ)
  have hM_Q_det : M_Q.det = ((laurentInterpMatrix S A d K R rows).det : ℚ) := by
    simpa [M_Q] using ((Int.castRingHom ℚ).map_det (laurentInterpMatrix S A d K R rows)).symm
  let C₀ : Finset (Fin N) := Finset.univ.filter fun col => col.val % R = 0
  let C₁ : Finset (Fin N) := Finset.univ.filter fun col => col.val % R ≠ 0
  have hdisj : Disjoint C₀ C₁ := by
    rw [Finset.disjoint_left]
    intro col h0 h1
    simp only [C₀, C₁, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    exact h1 h0
  have hC1_card : C₁.card = M_cnt := by
    have hC0_card : C₀.card = K := by
      have hbij : C₀ = Finset.image (fun k : Fin K => ⟨k.val * R, by
          have hk : k.val < K := k.isLt
          have hlt_mul : k.val * R < K * R := Nat.mul_lt_mul_of_pos_right hk hR_pos
          exact hlt_mul⟩) Finset.univ := by
        ext col
        simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
        constructor
        · intro hmod
          have hdiv : col.val / R < K := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact col.isLt)
          refine ⟨⟨col.val / R, hdiv⟩, ?_⟩
          have hdm := Nat.div_add_mod col.val R
          rw [hmod, add_zero, mul_comm] at hdm
          exact hdm
        · rintro ⟨k, hk⟩
          rw [← hk, Nat.mul_mod_left]
      rw [hbij, Finset.card_image_of_injective _ fun k₁ k₂ heq => by
        have := congrArg Fin.val heq
        dsimp at this
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hR_pos this)]
      simp
    have hunion : C₀ ∪ C₁ = Finset.univ := by
      ext col
      simp only [C₀, C₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hsum_card := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hC0_card] at hsum_card
    have hN_eq : N = K + K * (R - 1) := by
      dsimp [N]
      rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ R) with ⟨R', rfl⟩
      simp [Nat.mul_add]
      ring
    omega
  -- Column expansion for C₁
  have hcol_binom : ∀ k r s : ℕ, ∃ c : ℕ → ℤ, ∀ x : ℕ,
      ((x.choose k * (r * x).choose s : ℕ) : ℚ) =
        ∑ m ∈ Finset.range (k + s + 1), (c m : ℚ) * (x.choose m : ℚ) := by
    intro k r s
    obtain ⟨c, hc⟩ := binom_product_basis_expansion k r s
    refine ⟨c, fun x => ?_⟩
    have := congrArg (Int.cast (R := ℚ)) (hc x)
    simpa using this
  let cExp : ℕ → ℕ → ℕ → ℕ → ℤ :=
    fun k r s => Classical.choose (hcol_binom k r s)
  have hcExp_spec : ∀ k r s x : ℕ,
      ((x.choose k * (r * x).choose s : ℕ) : ℚ) =
        ∑ m ∈ Finset.range (k + s + 1), (cExp k r s m : ℚ) * (x.choose m : ℚ) :=
    fun k r s x => Classical.choose_spec (hcol_binom k r s) x
  -- Construct remVec, opt, termCoeff, termVec
  let remVec : Fin N → Fin N → ℚ := fun col idx =>
    let i := (rows idx).1
    let j := (rows idx).2
    let k := col.val / R
    let r := col.val % R
    let x := xRow idx
    let ξt := Classical.choose (padic_congr_one_zpow hp ht_int ht_inv_int ht_ne ht_congr
      ((r : ℤ) * ((i : ℤ) * b₀ - (j : ℤ) * a₀)))
    let rem_binom := ∑ s ∈ Finset.Ico E (r * x + 1),
      ((r * x).choose s : ℚ) * (p : ℚ) ^ (s - E) * w₀ ^ s
    ((x.choose k : ℚ) * (rem_binom + γ ^ (r * x) * ξt))
  have hremVec_int : ∀ col idx, IsPadicInt p (remVec col idx) := by
    intro col idx
    dsimp only [remVec]
    refine isPadicInt_mul hp (isPadicInt_nat hp _) (isPadicInt_add hp ?_ ?_)
    · refine isPadicInt_sum hp _ _ fun s _ => ?_
      exact isPadicInt_mul hp (isPadicInt_mul hp (isPadicInt_nat hp _)
        (isPadicInt_pow hp (isPadicInt_nat hp p) _)) (isPadicInt_pow hp hw₀ s)
    · have hξt := (Classical.choose_spec (padic_congr_one_zpow hp ht_int ht_inv_int ht_ne ht_congr
        ((col.val % R : ℤ) * (((rows idx).1 : ℤ) * b₀ - ((rows idx).2 : ℤ) * a₀)))).1
      exact isPadicInt_mul hp (isPadicInt_pow hp hγ_int _) hξt
  let sPairs : Fin N → Finset (ℕ × ℕ) := fun col =>
    (Finset.range E).biUnion fun s =>
      (Finset.range (col.val / R + s + 1)).image fun m => (s, m)
  let opt : Fin N → Finset (Option (ℕ × ℕ)) := fun col =>
    if col ∈ C₁ then insert none ((sPairs col).image some) else {none}
  let termCoeff : Fin N → Option (ℕ × ℕ) → ℚ := fun col o =>
    match o with
    | none => (p : ℚ) ^ E
    | some sm => (p : ℚ) ^ sm.1 * w₀ ^ sm.1 * (cExp (col.val / R) (col.val % R) sm.1 sm.2 : ℚ)
  let termVec : Fin N → Option (ℕ × ℕ) → Fin N → ℚ := fun col o =>
    match o with
    | none => remVec col
    | some sm => basisVec sm.2
  have hM_Q_expand : ∀ col ∈ C₁, (fun idx => M_Q idx col) =
      ∑ o ∈ opt col, termCoeff col o • termVec col o := by
    intro col hcol
    ext idx
    simp only [opt, hcol, ↓reduceIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_insert (by simp)]
    have hinj : Function.Injective (some : ℕ × ℕ → Option (ℕ × ℕ)) := Option.some_injective _
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    have hM_entry : M_Q idx col =
        ((xRow idx).choose (col.val / R) : ℚ) * (u₁ ^ (rows idx).1 * u₂ ^ (rows idx).2) ^ (col.val % R) := by
      simp only [M_Q, Matrix.map_apply, Int.coe_castRingHom, laurentInterpMatrix, Matrix.of_apply,
        Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_mul, u₁, u₂, xRow, d]
      rw [pow_mul, pow_mul]
      push_cast
      rfl
    set x := xRow idx
    set k := col.val / R
    set r := col.val % R
    set ξt := Classical.choose (padic_congr_one_zpow hp ht_int ht_inv_int ht_ne ht_congr
      ((r : ℤ) * (((rows idx).1 : ℤ) * b₀ - ((rows idx).2 : ℤ) * a₀)))
    have hξ := (Classical.choose_spec (padic_congr_one_zpow hp ht_int ht_inv_int ht_ne ht_congr
      ((r : ℤ) * (((rows idx).1 : ℤ) * b₀ - ((rows idx).2 : ℤ) * a₀)))).2
    have ht_eq : t ^ ((r : ℤ) * (((rows idx).1 : ℤ) * b₀ - ((rows idx).2 : ℤ) * a₀)) =
        1 + (p : ℚ) ^ E * ξt := by
      linarith
    rw [hM_entry, hpow_rel (rows idx).1 (rows idx).2 r, ht_eq]
    have hγ_binom : γ ^ (r * x) =
        (∑ s ∈ Finset.range E, ((r * x).choose s : ℚ) * ((p : ℚ) * w₀) ^ s) +
          (p : ℚ) ^ E * ∑ s ∈ Finset.Ico E (r * x + 1),
            ((r * x).choose s : ℚ) * (p : ℚ) ^ (s - E) * w₀ ^ s := by
      rw [hγ_add, add_pow]
      have hbin : (∑ s ∈ Finset.range (r * x + 1),
          ((1 : ℚ) ^ s * ((p : ℚ) * w₀) ^ (r * x - s) * ((r * x).choose s : ℚ))) =
          ∑ s ∈ Finset.range (r * x + 1), ((r * x).choose s : ℚ) * ((p : ℚ) * w₀) ^ s := by
        rw [← Finset.sum_range_reflect (fun s => ((r * x).choose s : ℚ) * ((p : ℚ) * w₀) ^ s) (r * x + 1)]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs_le : s ≤ r * x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [one_pow, one_mul, Nat.add_sub_cancel, Nat.choose_symm hs_le]
        ring
      rw [hbin]
      rcases le_or_gt E (r * x + 1) with hE_le_rx | hrx_lt_E
      · have hsplit := Finset.sum_range_add_sum_Ico
          (fun s => ((r * x).choose s : ℚ) * ((p : ℚ) * w₀) ^ s) hE_le_rx
        rw [← hsplit, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s hs => ?_
        have hEs : E ≤ s := (Finset.mem_Ico.mp hs).1
        rw [mul_pow, show (p : ℚ) ^ s = (p : ℚ) ^ E * (p : ℚ) ^ (s - E) by
          rw [← pow_add, Nat.add_sub_cancel' hEs]]
        ring
      · have hIco_empty : Finset.Ico E (r * x + 1) = ∅ := Finset.Ico_eq_empty_of_le hrx_lt_E.le
        rw [hIco_empty, Finset.sum_empty, mul_zero, add_zero]
        refine Finset.sum_subset (Finset.range_mono (by omega : r * x + 1 ≤ E)) fun s hs hsn => ?_
        rw [Finset.mem_range] at hsn
        rw [Nat.choose_eq_zero_of_lt (by omega : r * x < s), Nat.cast_zero, zero_mul]
    have hfirst_sum :
        ((x.choose k : ℚ) * ∑ s ∈ Finset.range E, ((r * x).choose s : ℚ) * ((p : ℚ) * w₀) ^ s) =
          ∑ sm ∈ sPairs col, termCoeff col (some sm) * termVec col (some sm) idx := by
      rw [Finset.mul_sum]
      have hdisj_bi : ∀ s₁ ∈ Finset.range E, ∀ s₂ ∈ Finset.range E, s₁ ≠ s₂ →
          Disjoint ((Finset.range (k + s₁ + 1)).image fun m => (s₁, m))
            ((Finset.range (k + s₂ + 1)).image fun m => (s₂, m)) := by
        intro s₁ _ s₂ _ hne
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ ha hb
        simp only [Finset.mem_image, Prod.mk.injEq] at ha hb
        rcases ha with ⟨_, _, ha_eq, _⟩
        rcases hb with ⟨_, _, hb_eq, _⟩
        exact hne (ha_eq.trans hb_eq.symm)
      dsimp only [sPairs]
      rw [Finset.sum_biUnion (fun s₁ hs₁ s₂ hs₂ hne => hdisj_bi s₁ hs₁ s₂ hs₂ hne)]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hinj_m : Function.Injective (fun m : ℕ => (s, m)) := fun m₁ m₂ h => (Prod.mk.inj h).2
      rw [Finset.sum_image (fun m₁ _ m₂ _ h => hinj_m h)]
      have hce := hcExp_spec k r s x
      calc (x.choose k : ℚ) * (((r * x).choose s : ℚ) * ((p : ℚ) * w₀) ^ s)
          = ((x.choose k * (r * x).choose s : ℕ) : ℚ) * ((p : ℚ) * w₀) ^ s := by push_cast; ring
        _ = (∑ m ∈ Finset.range (k + s + 1), (cExp k r s m : ℚ) * (x.choose m : ℚ)) * ((p : ℚ) * w₀) ^ s := by
            rw [hce]
        _ = ∑ m ∈ Finset.range (k + s + 1),
              (p : ℚ) ^ s * w₀ ^ s * (cExp k r s m : ℚ) * (basisVec m idx) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [mul_pow]; dsimp [basisVec, xRow]; ring
    have hpart1 : (x.choose k : ℚ) * γ ^ (r * x) =
        ((x.choose k : ℚ) * ∑ s ∈ Finset.range E, ((r * x).choose s : ℚ) * ((p : ℚ) * w₀) ^ s) +
          (p : ℚ) ^ E * ((x.choose k : ℚ) *
            ∑ s ∈ Finset.Ico E (r * x + 1), ((r * x).choose s : ℚ) * (p : ℚ) ^ (s - E) * w₀ ^ s) := by
      conv_lhs => rw [hγ_binom]
      ring
    calc (x.choose k : ℚ) * (γ ^ (r * x) * (1 + (p : ℚ) ^ E * ξt))
        = (x.choose k : ℚ) * γ ^ (r * x) + (p : ℚ) ^ E * ((x.choose k : ℚ) * (γ ^ (r * x) * ξt)) := by ring
      _ = ((x.choose k : ℚ) * ∑ s ∈ Finset.range E, ((r * x).choose s : ℚ) * ((p : ℚ) * w₀) ^ s) +
            (p : ℚ) ^ E * remVec col idx := by
          rw [hpart1]
          dsimp [remVec, x, k, r, ξt, xRow]
          ring
      _ = termCoeff col none * termVec col none idx +
            ∑ sm ∈ sPairs col, termCoeff col (some sm) * termVec col (some sm) idx := by
          rw [hfirst_sum]
          dsimp [termCoeff, termVec]
          ring
  -- Apply det_expand_over_finset on C₁
  have hdet_exp := det_expand_over_finset C₁ opt termCoeff termVec M_Q hM_Q_expand
  -- Show each summand is (p : Q)^(M_cnt * (M_cnt + 1) / 2) * y_f with IsPadicInt p y_f
  let targetVal := M_cnt * (M_cnt + 1) / 2
  have hterm_padic : ∀ f ∈ Fintype.piFinset (fun j => if j ∈ C₁ then opt j else {none}),
      ∃ yf : ℚ, IsPadicInt p yf ∧
        (∏ j ∈ C₁, termCoeff j (f j)) *
          (Matrix.of fun idx j => if j ∈ C₁ then termVec j (f j) idx else M_Q idx j).det =
          (p : ℚ) ^ targetVal * yf := by
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    let Mf : Matrix (Fin N) (Fin N) ℚ :=
      Matrix.of fun idx j => if j ∈ C₁ then termVec j (f j) idx else M_Q idx j
    have hMf_int : IsPadicInt p Mf.det := by
      refine isPadicInt_det hp Mf fun idx col => ?_
      dsimp only [Mf, Matrix.of_apply]
      by_cases hcol : col ∈ C₁
      · simp only [hcol, ↓reduceIte]
        cases hfcol : f col with
        | none => exact hremVec_int col idx
        | some sm => exact isPadicInt_nat hp _
      · simp only [hcol, ↓reduceIte]
        have hM_entry : M_Q idx col =
            (((xRow idx).choose (col.val / R) *
              ((2 ^ (d * (rows idx).1) * 3 ^ (d * (rows idx).2)) ^ (col.val % R)) : ℕ) : ℚ) := by
          simp [M_Q, laurentInterpMatrix, xRow]
        rw [hM_entry]
        exact isPadicInt_nat hp _
    by_cases hMf_zero : Mf.det = 0
    · refine ⟨0, isPadicInt_zero hp, ?_⟩
      dsimp only [Mf] at hMf_zero
      rw [hMf_zero, mul_zero, mul_zero]
    · -- Non-zero determinant forces all basis choices m in C₁ to be >= K and pairwise distinct!
      let J := C₁.filter fun col => (f col).isSome
      have hJ_sub : J ⊆ C₁ := Finset.filter_subset _ _
      have hf_some : ∀ col ∈ J, ∃ s m, f col = some (s, m) ∧ (s, m) ∈ sPairs col := by
        intro col hcol
        have hcol1 := hJ_sub hcol
        have hmem := hf col
        simp only [hcol1, ↓reduceIte, opt, Finset.mem_insert, Finset.mem_image] at hmem
        have his : (f col).isSome = true := (Finset.mem_filter.mp hcol).2
        rcases hmem with hnone | ⟨sm, hsm, heq⟩
        · simp [hnone] at his
        · exact ⟨sm.1, sm.2, heq.symm, hsm⟩
      let mOf : Fin N → ℕ := fun col => match f col with | none => 0 | some sm => sm.2
      let sOf : Fin N → ℕ := fun col => match f col with | none => 0 | some sm => sm.1
      have hm_ge_K : ∀ col ∈ J, K ≤ mOf col := by
        intro col hcol
        obtain ⟨s, m, hfeq, _⟩ := hf_some col hcol
        have hm_eq : mOf col = m := by simp [mOf, hfeq]
        rw [hm_eq]
        by_contra hltK
        push Not at hltK
        have hmK : m < K := by omega
        let col₀ : Fin N := ⟨m * R, Nat.mul_lt_mul_of_pos_right hmK hR_pos⟩
        have hcol₀_C0 : col₀ ∈ C₀ := by
          simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and, col₀, Nat.mul_mod_left]
        have hcol₀_not_C1 : col₀ ∉ C₁ := fun h => (Finset.disjoint_left.mp hdisj hcol₀_C0) h
        have hne_cols : col₀ ≠ col := fun heq => hcol₀_not_C1 (heq ▸ hJ_sub hcol)
        have hsame : ∀ idx, Mf idx col₀ = Mf idx col := by
          intro idx
          dsimp only [Mf, Matrix.of_apply]
          simp only [hcol₀_not_C1, ↓reduceIte, hJ_sub hcol]
          have hk0 : col₀.val / R = m := Nat.mul_div_left m hR_pos
          have hr0 : col₀.val % R = 0 := Nat.mul_mod_left m R
          have hM0 : M_Q idx col₀ = basisVec m idx := by
            simp [M_Q, laurentInterpMatrix, hk0, hr0, basisVec, xRow]
          rw [hM0]
          simp [termVec, hfeq]
        exact hMf_zero (Matrix.det_zero_of_column_eq hne_cols hsame)
      have hm_inj : ∀ col₁ ∈ J, ∀ col₂ ∈ J, mOf col₁ = mOf col₂ → col₁ = col₂ := by
        intro col₁ h1 col₂ h2 heq_m
        by_contra hne
        obtain ⟨s₁, m₁, hfeq1, _⟩ := hf_some col₁ h1
        obtain ⟨s₂, m₂, hfeq2, _⟩ := hf_some col₂ h2
        have hm1 : mOf col₁ = m₁ := by simp [mOf, hfeq1]
        have hm2 : mOf col₂ = m₂ := by simp [mOf, hfeq2]
        have hm12 : m₁ = m₂ := by omega
        have hsame : ∀ idx, Mf idx col₁ = Mf idx col₂ := by
          intro idx
          dsimp only [Mf, Matrix.of_apply]
          simp only [hJ_sub h1, hJ_sub h2, ↓reduceIte]
          simp [termVec, hfeq1, hfeq2, hm12]
        exact hMf_zero (Matrix.det_zero_of_column_eq hne hsame)
      have hs_ge_m : ∀ col ∈ J, mOf col - (K - 1) ≤ sOf col := by
        intro col hcol
        obtain ⟨s, m, hfeq, hsm⟩ := hf_some col hcol
        have hm_eq : mOf col = m := by simp [mOf, hfeq]
        have hs_eq : sOf col = s := by simp [sOf, hfeq]
        simp only [sPairs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq] at hsm
        rcases hsm with ⟨s', _, m', hm', heq_s, heq_m⟩
        have hcol_k : col.val / R ≤ K - 1 := by
          have := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col.isLt (Nat.mul_comm K R))
          omega
        omega
      -- Factor out p^s_j from J and p^E from C₁ \ J
      have hterm_J : ∀ col ∈ J, ∃ w : ℚ, IsPadicInt p w ∧
          termCoeff col (f col) = (p : ℚ) ^ (mOf col - (K - 1)) * w := by
        intro col hcol
        obtain ⟨s, m, hfeq, _⟩ := hf_some col hcol
        have hs_ge : mOf col - (K - 1) ≤ s := by simpa [sOf, hfeq] using hs_ge_m col hcol
        have hw : IsPadicInt p ((p : ℚ) ^ (s - (mOf col - (K - 1))) * w₀ ^ s *
            (cExp (col.val / R) (col.val % R) s m : ℚ)) :=
          isPadicInt_mul hp (isPadicInt_mul hp (isPadicInt_pow hp (isPadicInt_nat hp p) _)
            (isPadicInt_pow hp hw₀ s)) (isPadicInt_int hp _)
        refine ⟨_, hw, ?_⟩
        rw [hfeq]
        dsimp only [termCoeff]
        have hp_split : (p : ℚ) ^ s = (p : ℚ) ^ (mOf col - (K - 1)) * (p : ℚ) ^ (s - (mOf col - (K - 1))) := by
          rw [← pow_add, Nat.add_sub_cancel' hs_ge]
        rw [hp_split]
        ring
      have hterm_rem : ∀ col ∈ C₁ \ J, ∃ w : ℚ, IsPadicInt p w ∧
          termCoeff col (f col) = (p : ℚ) ^ E * w := by
        intro col hcol
        rw [Finset.mem_sdiff] at hcol
        have hf_none : f col = none := by
          by_cases his : (f col).isSome
          · exfalso; exact hcol.2 (Finset.mem_filter.mpr ⟨hcol.1, his⟩)
          · exact Option.not_isSome_iff_eq_none.mp his
        refine ⟨1, isPadicInt_one hp, ?_⟩
        simp [termCoeff, hf_none]
      -- Combine product over C₁ = J ∪ (C₁ \ J)
      let wJ : Fin N → ℚ := fun col =>
        if h : col ∈ J then Classical.choose (hterm_J col h)
        else if h2 : col ∈ C₁ \ J then Classical.choose (hterm_rem col h2)
        else 1
      have hwJ_int : ∀ col ∈ C₁, IsPadicInt p (wJ col) := by
        intro col hcol
        by_cases h1 : col ∈ J
        · simp only [wJ, h1, ↓reduceDIte]
          exact (Classical.choose_spec (hterm_J col h1)).1
        · have h2 : col ∈ C₁ \ J := Finset.mem_sdiff.mpr ⟨hcol, h1⟩
          simp only [wJ, h1, ↓reduceDIte, h2]
          exact (Classical.choose_spec (hterm_rem col h2)).1
      let expCol : Fin N → ℕ := fun col =>
        if col ∈ J then mOf col - (K - 1) else E
      have hprod_eq : ∏ col ∈ C₁, termCoeff col (f col) =
          (p : ℚ) ^ (∑ col ∈ C₁, expCol col) * ∏ col ∈ C₁, wJ col := by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun col hcol => ?_
        by_cases h1 : col ∈ J
        · simp only [expCol, wJ, h1, ↓reduceIte, ↓reduceDIte]
          exact (Classical.choose_spec (hterm_J col h1)).2
        · have h2 : col ∈ C₁ \ J := Finset.mem_sdiff.mpr ⟨hcol, h1⟩
          simp only [expCol, wJ, h1, ↓reduceIte, ↓reduceDIte, h2]
          exact (Classical.choose_spec (hterm_rem col h2)).2
      -- Lower bound ∑ col ∈ C₁, expCol col ≥ targetVal
      have hexp_ge : targetVal ≤ ∑ col ∈ C₁, expCol col := by
        have hsplit_sum : ∑ col ∈ C₁, expCol col =
            (∑ col ∈ J, (mOf col - (K - 1))) + (C₁.card - J.card) * E := by
          have hpart : C₁ = J ∪ (C₁ \ J) := (Finset.union_sdiff_of_subset hJ_sub).symm
          have hdisjJ : Disjoint J (C₁ \ J) := disjoint_sdiff_self_right
          conv_lhs => rw [hpart, Finset.sum_union hdisjJ]
          have hsum1 : ∑ col ∈ J, expCol col = ∑ col ∈ J, (mOf col - (K - 1)) :=
            Finset.sum_congr rfl fun col hcol => by simp only [expCol, hcol, ↓reduceIte]
          have hsum2 : ∑ col ∈ C₁ \ J, expCol col = (C₁.card - J.card) * E := by
            have heq : ∑ col ∈ C₁ \ J, expCol col = ∑ _col ∈ C₁ \ J, E :=
              Finset.sum_congr rfl fun col hcol => by
                simp only [expCol, (Finset.mem_sdiff.mp hcol).2, ↓reduceIte]
            rw [heq, Finset.sum_const, Finset.card_sdiff_of_subset hJ_sub, smul_eq_mul]
          rw [hsum1, hsum2]
        let S_m := J.image (fun col => mOf col - (K - 1))
        have hSm_card : S_m.card = J.card := by
          refine Finset.card_image_of_injOn fun col₁ h1 col₂ h2 heq => ?_
          have hm1 := hm_ge_K col₁ h1
          have hm2 := hm_ge_K col₂ h2
          exact hm_inj col₁ h1 col₂ h2 (by omega)
        have hSm_pos : ∀ x ∈ S_m, 1 ≤ x := by
          intro x hx
          rw [Finset.mem_image] at hx
          rcases hx with ⟨col, hcol, rfl⟩
          have := hm_ge_K col hcol
          omega
        have htri := card_sum_ge_tri S_m hSm_pos
        rw [hSm_card] at htri
        have hsum_Sm : ∑ x ∈ S_m, x = ∑ col ∈ J, (mOf col - (K - 1)) := by
          refine Finset.sum_image fun col₁ h1 col₂ h2 heq => ?_
          have hm1 := hm_ge_K col₁ h1
          have hm2 := hm_ge_K col₂ h2
          exact hm_inj col₁ h1 col₂ h2 (by omega)
        rw [hsum_Sm] at htri
        have hJ_le : J.card ≤ C₁.card := Finset.card_le_card hJ_sub
        have hrem_tri := tri_plus_rem_ge_tri (t := J.card) (M := M_cnt) (E := E)
          (by rw [← hC1_card]; exact hJ_le) hKR_le
        dsimp only [targetVal]
        rw [hsplit_sum, hC1_card]
        omega
      let diffExp := (∑ col ∈ C₁, expCol col) - targetVal
      refine ⟨(p : ℚ) ^ diffExp * (∏ col ∈ C₁, wJ col) * Mf.det,
        isPadicInt_mul hp (isPadicInt_mul hp (isPadicInt_pow hp (isPadicInt_nat hp p) diffExp)
          (isPadicInt_prod hp C₁ wJ hwJ_int)) hMf_int, ?_⟩
      rw [hprod_eq]
      have hp_split : (p : ℚ) ^ (∑ col ∈ C₁, expCol col) = (p : ℚ) ^ targetVal * (p : ℚ) ^ diffExp := by
        rw [← pow_add, Nat.add_sub_cancel' hexp_ge]
      rw [hp_split]
      ring
  -- Sum over all f in Fintype.piFinset
  let Fset := Fintype.piFinset (fun j => if j ∈ C₁ then opt j else {none})
  let wTotal : ℚ := ∑ f ∈ Fset.attach, Classical.choose (hterm_padic f.1 f.2)
  have hwTotal_int : IsPadicInt p wTotal :=
    isPadicInt_sum hp _ _ fun f _ => (Classical.choose_spec (hterm_padic f.1 f.2)).1
  have hM_Q_eq : M_Q.det = (p : ℚ) ^ targetVal * wTotal := by
    rw [hdet_exp, ← Finset.sum_attach Fset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    exact (Classical.choose_spec (hterm_padic f.1 f.2)).2
  rw [hM_Q_det] at hM_Q_eq
  rcases hwTotal_int with ⟨a, b, hb_nd, hb_ne, hw_eq⟩
  rw [hw_eq] at hM_Q_eq
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_ne
  have hclearQ : ((laurentInterpMatrix S A d K R rows).det : ℚ) * (b : ℚ) = (p : ℚ) ^ targetVal * (a : ℚ) := by
    rw [hM_Q_eq]
    field_simp [hbQ]
  have hclearZ : (laurentInterpMatrix S A d K R rows).det * (b : ℤ) = (p : ℤ) ^ targetVal * a := by
    exact_mod_cast hclearQ
  have hclearNat : (laurentInterpMatrix S A d K R rows).det.natAbs * b = p ^ targetVal * a.natAbs := by
    have := congrArg Int.natAbs hclearZ
    simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
  have hdvd_mul : p ^ targetVal ∣ (laurentInterpMatrix S A d K R rows).det.natAbs * b :=
    ⟨a.natAbs, hclearNat⟩
  have hcop_pb : Nat.Coprime (p ^ targetVal) b :=
    ((hp.coprime_iff_not_dvd).mpr hb_nd).pow_left targetVal
  have hdvd_det : p ^ targetVal ∣ (laurentInterpMatrix S A d K R rows).det.natAbs :=
    hcop_pb.dvd_of_dvd_mul_right hdvd_mul
  have hdet_ne : (laurentInterpMatrix S A d K R rows).det.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr hdet
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def, ← multiplicity_dvd_iff_le hdet_ne]
  exact hdvd_det


end CollatzAnalytic.PadicTwoLogUnconditional
