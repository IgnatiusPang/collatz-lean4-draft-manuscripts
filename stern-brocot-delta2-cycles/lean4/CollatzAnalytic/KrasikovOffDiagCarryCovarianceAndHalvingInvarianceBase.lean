/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovWindowedParsevalCarryShellCore
import Mathlib.Tactic

/-!
# Off-Diagonal Carry Covariance & Non-Wieferich Anti-Collision Foundations (`SB #715` Base)

Unconditional, non-closing Side-A Stage 2 foundations unifying Wave 4's off-diagonal carry
anti-collision discovery with `SB #712`--`#714` (`collatz_conjecture_closed = false`; pure
`Finset`/`Real`/`Complex`/`ZMod`, zero `MeasureTheory`, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#686`/`#689` hub
imports, zero private helper clones):

1. **Exact two-scale off-diagonal carry covariance identity** (`diagEnergy`, `offDiagCarryCov`,
   `carry_excess_diag_offdiag_split`, reusing `SB #714` `word_pushforward_l2_diag_offdiag`) and
   **Cauchy-Schwarz coarse-energy floor** (`coarse_energy_ge_sq_div_card`).
2. **Exact per-shell multiplicative Dirichlet-character Ramanujan valuation law**
   (`exactShellChars`, `mulChar_shell_ramanujan_valuation`, `mulChar_shell_ramanujan_trichotomy`,
   and `mul_shell_word_diag_offdiag_eq` reusing `SB #714` `mul_carry_shell_parseval_pythagoras`).
3. **Universal non-Wieferich last-step anti-collision theorem** on Syracuse prefix residues
   (`prefixPartialSum`, `syrPrefixRes`, `nonwieferich_last_step_anti_collision`) with
   unconditional instantiations at `(p, r) = (3, 2)` and `(p, r) = (5, 4)`.
-/

namespace CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceBase

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore
open CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase

/-! ## 1. Exact Two-Scale Off-Diagonal Carry Covariance Identity -/

/-- Diagonal word-energy `∑_{u ∈ W_I} w(u)^2`. -/
def diagEnergy {W : Type*} (W_I : Finset W) (w : W → ℝ) : ℝ :=
  ∑ u ∈ W_I, (w u) ^ 2

/-- Off-diagonal two-scale carry covariance for a pushforward `τ : W → G` with coarse projection
`π : G → H` and fibre scale `p ^ d`. -/
noncomputable def offDiagCarryCov {W G H : Type*} (p d : ℕ) (W_I : Finset W) (w : W → ℝ)
    (τ : W → G) (π : G → H) : ℝ :=
  ∑ u ∈ W_I, ∑ v ∈ W_I.erase u,
    w u * w v *
      ((if τ u = τ v then (1 : ℝ) else 0) -
        (1 / (p : ℝ) ^ d) * (if π (τ u) = π (τ v) then (1 : ℝ) else 0))

/-- **Exact two-scale off-diagonal carry covariance identity:**
reusing `SB #714` `word_pushforward_l2_diag_offdiag` on both fine (`τ`) and coarse (`π ∘ τ`)
pushforwards splits the carry-shell excess cleanly into `(1 - p^{-d}) * diagEnergy + offDiagCarryCov`. -/
theorem carry_excess_diag_offdiag_split {W G H : Type*} [Fintype G] [Fintype H]
    (p d : ℕ) (W_I : Finset W) (w : W → ℝ) (τ : W → G) (π : G → H) :
    let P : G → ℝ := fun y => ∑ u ∈ W_I.filter (fun u => τ u = y), w u
    let Q : H → ℝ := fun x₀ => ∑ u ∈ W_I.filter (fun u => π (τ u) = x₀), w u
    ∑ y : G, (P y) ^ 2 - (1 / (p : ℝ) ^ d) * ∑ x₀ : H, (Q x₀) ^ 2 =
      (1 - 1 / (p : ℝ) ^ d) * diagEnergy W_I w + offDiagCarryCov p d W_I w τ π := by
  intro P Q
  have hfine := word_pushforward_l2_diag_offdiag W_I w τ
  have hcoarse := word_pushforward_l2_diag_offdiag W_I w (fun u => π (τ u))
  have hoff :
      (∑ u ∈ W_I, ∑ v ∈ W_I.erase u, if τ u = τ v then w u * w v else 0) -
        (1 / (p : ℝ) ^ d) *
          (∑ u ∈ W_I, ∑ v ∈ W_I.erase u, if π (τ u) = π (τ v) then w u * w v else 0) =
      offDiagCarryCov p d W_I w τ π := by
    unfold offDiagCarryCov
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : τ u = τ v <;> by_cases h2 : π (τ u) = π (τ v) <;> simp [h1, h2] <;> ring
  dsimp only [P, Q, diagEnergy]
  rw [hfine, hcoarse]
  linarith [hoff]

/-- **Cauchy-Schwarz coarse-energy floor:**
`(∑_{u ∈ W_I} w u)^2 / |H| ≤ ∑_{x₀ : H} Q(x₀)^2`. -/
theorem coarse_energy_ge_sq_div_card {W G H : Type*} [Fintype H] [Nonempty H]
    (W_I : Finset W) (w : W → ℝ) (τ : W → G) (π : G → H) :
    let Q : H → ℝ := fun x₀ => ∑ u ∈ W_I.filter (fun u => π (τ u) = x₀), w u
    (∑ u ∈ W_I, w u) ^ 2 / (Fintype.card H : ℝ) ≤ ∑ x₀ : H, (Q x₀) ^ 2 := by
  intro Q
  have hcard_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_eq : ∑ x₀ : H, Q x₀ = ∑ u ∈ W_I, w u :=
    Finset.sum_fiberwise_of_maps_to (s := W_I) (t := Finset.univ) (g := fun u => π (τ u))
      (fun _ _ => Finset.mem_univ _) w
  have hcs : (∑ x₀ : H, Q x₀) ^ 2 ≤ (Finset.univ : Finset H).card * ∑ x₀ : H, (Q x₀) ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset H) (fun _ => (1 : ℝ)) Q
  rw [Finset.card_univ, hsum_eq] at hcs
  exact (div_le_iff₀ hcard_pos).mpr (by linarith)

/-! ## 2. Exact Per-Shell Multiplicative Dirichlet-Character Ramanujan Valuation Law -/

/-- Exact conductor-`p^(m + 1)` Dirichlet-character shell (characters not factoring through `p^m`). -/
noncomputable def exactShellChars (p m : ℕ) : Finset (DirichletCharacter ℂ (p ^ (m + 1))) :=
  Finset.univ.filter fun χ => ¬ isCoarseChar p m 1 χ

/-- Conjugate of a Dirichlet character value at a unit equals its value at the inverse. -/
lemma star_dirichletChar_eq_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (u : (ZMod N)ˣ) :
    starRingEnd ℂ (χ (u : ZMod N)) = χ (u : ZMod N)⁻¹ := by
  have hpow : χ (u : ZMod N) ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hnorm : ‖χ (u : ZMod N)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp
      (by rw [← norm_pow, hpow, norm_one])
  have hmul_conj : χ (u : ZMod N) * starRingEnd ℂ (χ (u : ZMod N)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hinv_eq : (u : ZMod N)⁻¹ = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    rw [← mul_one ((u : ZMod N)⁻¹),
      show (1 : ZMod N) = (u : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N) by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one],
      ← mul_assoc, ZMod.inv_mul_of_unit _ u.isUnit, one_mul]
  have hmul_inv : χ (u : ZMod N) * χ (u : ZMod N)⁻¹ = 1 := by
    rw [hinv_eq, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hne : χ (u : ZMod N) ≠ 0 := by intro hz; simp [hz] at hnorm
  exact mul_left_cancel₀ hne (hmul_conj.trans hmul_inv.symm)

/-- Full Dirichlet-character orthogonality sum on `(ZMod N)ˣ`. -/
theorem sum_all_mulChar_orthogonality {N : ℕ} [NeZero N] (y₁ y₂ : (ZMod N)ˣ) :
    ∑ χ : DirichletCharacter ℂ N,
      χ (y₁ : ZMod N) * starRingEnd ℂ (χ (y₂ : ZMod N)) =
    if y₁ = y₂ then (N.totient : ℂ) else 0 := by
  have hrew : ∀ χ : DirichletCharacter ℂ N,
      χ (y₁ : ZMod N) * starRingEnd ℂ (χ (y₂ : ZMod N)) =
      χ (y₂ : ZMod N)⁻¹ * χ (y₁ : ZMod N) := fun χ => by
    rw [star_dirichletChar_eq_inv χ y₂, mul_comm]
  simp_rw [hrew, DirichletCharacter.sum_char_inv_mul_char_eq ℂ y₂.isUnit (y₁ : ZMod N)]
  by_cases h : y₁ = y₂
  · subst h; simp
  · have hne : (y₂ : ZMod N) ≠ (y₁ : ZMod N) := fun heq => h (Units.ext heq.symm)
    simp [h, hne]

/-- Coarse-character orthogonality sum over characters factoring through `ZMod (p ^ m)`. -/
theorem sum_coarse_mulChar_orthogonality {p m : ℕ} (hm : 1 ≤ m)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (y₁ y₂ : (ZMod (p ^ (m + 1)))ˣ) :
    ∑ χ ∈ Finset.univ.filter (isCoarseChar p m 1),
      χ (y₁ : ZMod (p ^ (m + 1))) * starRingEnd ℂ (χ (y₂ : ZMod (p ^ (m + 1)))) =
    if unitProj p m 1 y₁ = unitProj p m 1 y₂ then ((p ^ m).totient : ℂ) else 0 := by
  have hdvd : p ^ m ∣ p ^ (m + 1) := pow_dvd_pow p (Nat.le_add_right m 1)
  have hbij :
      ∑ χ ∈ Finset.univ.filter (isCoarseChar p m 1),
        χ (y₁ : ZMod (p ^ (m + 1))) * starRingEnd ℂ (χ (y₂ : ZMod (p ^ (m + 1)))) =
      ∑ χ₀ : DirichletCharacter ℂ (p ^ m),
        χ₀ ((unitProj p m 1 y₁ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) *
          starRingEnd ℂ (χ₀ ((unitProj p m 1 y₂ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) := by
    symm
    refine Finset.sum_nbij (DirichletCharacter.changeLevel hdvd)
      (fun χ₀ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => by
        rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hdvd k]
        change χ₀ ((unitProj p m 1 k : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = 1
        rw [hk, Units.val_one, map_one]⟩)
      (fun χ₁ _ χ₂ _ heq => by
        ext z
        by_cases hz : IsUnit (z : ZMod (p ^ m))
        · obtain ⟨y, hy⟩ := unitProj_surjective (p := p) (b := m) (d := 1) hm hz.unit
          have h := DFunLike.congr_fun heq (y : ZMod (p ^ (m + 1)))
          rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ hdvd y,
            DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ hdvd y] at h
          have hcast : (ZMod.cast (y : ZMod (p ^ (m + 1))) : ZMod (p ^ m)) = z := by
            change ((unitProj p m 1 y : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = z
            rw [hy, IsUnit.unit_spec]
          rwa [hcast] at h
        · rw [MulChar.map_nonunit χ₁ hz, MulChar.map_nonunit χ₂ hz])
      (fun χ hχ => by
        have hker : ∀ k : (ZMod (p ^ (m + 1)))ˣ, unitProj p m 1 k = 1 →
            χ (k : ZMod (p ^ (m + 1))) = 1 := (Finset.mem_filter.mp hχ).2
        let lift : (ZMod (p ^ m))ˣ → (ZMod (p ^ (m + 1)))ˣ :=
          Function.surjInv (unitProj_surjective (p := p) (b := m) (d := 1) hm)
        have hlift_spec : ∀ x : (ZMod (p ^ m))ˣ, unitProj p m 1 (lift x) = x :=
          Function.surjInv_eq (unitProj_surjective (p := p) (b := m) (d := 1) hm)
        let f : (ZMod (p ^ m))ˣ →* ℂˣ :=
          { toFun := fun x => Units.mkOfMulEqOne (χ (lift x : ZMod (p ^ (m + 1))))
              (χ ((lift x)⁻¹ : (ZMod (p ^ (m + 1)))ˣ))
              (by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])
            map_one' := by
              ext; dsimp only [Units.val_mkOfMulEqOne]
              exact hker (lift 1) (hlift_spec 1)
            map_mul' := fun x y => by
              ext; dsimp only [Units.val_mkOfMulEqOne, Units.val_mul]
              have hrel : unitProj p m 1 (lift (x * y) * (lift x * lift y)⁻¹) = 1 := by
                rw [map_mul, map_inv, map_mul, hlift_spec, hlift_spec, hlift_spec, mul_inv_cancel]
              have h2 : lift (x * y) = (lift (x * y) * (lift x * lift y)⁻¹) * (lift x * lift y) := by
                group
              conv_lhs => rw [h2, Units.val_mul, map_mul, hker _ hrel, one_mul,
                Units.val_mul, map_mul] }
        refine ⟨MulChar.ofUnitHom f, Finset.mem_univ _, ?_⟩
        ext z
        by_cases hz : IsUnit (z : ZMod (p ^ (m + 1)))
        · let y := hz.unit
          rw [← IsUnit.unit_spec hz, DirichletCharacter.changeLevel_eq_cast_of_dvd _ hdvd y]
          change (MulChar.ofUnitHom f) ((unitProj p m 1 y : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = _
          have hval_eq : (MulChar.ofUnitHom f) ((unitProj p m 1 y : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
              (f (unitProj p m 1 y) : ℂ) := by simp
          rw [hval_eq]
          dsimp only [f, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mkOfMulEqOne]
          have hrel : unitProj p m 1 (lift (unitProj p m 1 y) * y⁻¹) = 1 := by
            rw [map_mul, map_inv, hlift_spec, mul_inv_cancel]
          have h2 : lift (unitProj p m 1 y) = (lift (unitProj p m 1 y) * y⁻¹) * y := by group
          rw [h2, Units.val_mul, map_mul, hker _ hrel, one_mul]
        · rw [MulChar.map_nonunit χ hz, MulChar.map_nonunit _ hz])
      (fun χ₀ _ => by
        rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hdvd y₁,
          DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hdvd y₂]; rfl)
  rw [hbij]
  exact sum_all_mulChar_orthogonality (unitProj p m 1 y₁) (unitProj p m 1 y₂)

/-- **Exact per-shell multiplicative Dirichlet-character Ramanujan valuation law:**
for `m ≥ 1` and units `y₁, y₂ : (ZMod (p ^ (m + 1)))ˣ`, the conductor-`p^(m + 1)` character sum
equals `φ(p^(m+1)) * 1_{y₁ = y₂} - φ(p^m) * 1_{π(y₁) = π(y₂)}`. -/
theorem mulChar_shell_ramanujan_valuation {p m : ℕ} (hm : 1 ≤ m)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (y₁ y₂ : (ZMod (p ^ (m + 1)))ˣ) :
    ∑ χ ∈ exactShellChars p m,
      χ (y₁ : ZMod (p ^ (m + 1))) * starRingEnd ℂ (χ (y₂ : ZMod (p ^ (m + 1)))) =
    (if y₁ = y₂ then ((p ^ (m + 1)).totient : ℂ) else 0) -
      (if unitProj p m 1 y₁ = unitProj p m 1 y₂ then ((p ^ m).totient : ℂ) else 0) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (isCoarseChar p m 1)
    (fun χ : DirichletCharacter ℂ (p ^ (m + 1)) =>
      χ (y₁ : ZMod (p ^ (m + 1))) * starRingEnd ℂ (χ (y₂ : ZMod (p ^ (m + 1)))))
  rw [sum_coarse_mulChar_orthogonality hm y₁ y₂, sum_all_mulChar_orthogonality y₁ y₂] at hsplit
  unfold exactShellChars
  exact eq_sub_of_add_eq' hsplit

/-- **Three-case Ramanujan valuation trichotomy** on the exact conductor-`p^(m + 1)` shell:
- `+(p - 1) * φ(p^m)` when `y₁ = y₂` (`v_p ≥ m + 1`),
- `-φ(p^m)` when `π(y₁) = π(y₂)` and `y₁ ≠ y₂` (`v_p = m`, strictly negative),
- `0` when `π(y₁) ≠ π(y₂)` (`v_p < m`). -/
theorem mulChar_shell_ramanujan_trichotomy {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (y₁ y₂ : (ZMod (p ^ (m + 1)))ˣ) :
    ∑ χ ∈ exactShellChars p m,
      χ (y₁ : ZMod (p ^ (m + 1))) * starRingEnd ℂ (χ (y₂ : ZMod (p ^ (m + 1)))) =
    if y₁ = y₂ then ((p - 1 : ℕ) : ℂ) * ((p ^ m).totient : ℂ)
    else if unitProj p m 1 y₁ = unitProj p m 1 y₂ then -((p ^ m).totient : ℂ)
    else 0 := by
  rw [mulChar_shell_ramanujan_valuation hm y₁ y₂]
  have htot : (p ^ (m + 1)).totient = p * (p ^ m).totient := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < m + 1),
      Nat.totient_prime_pow hp (by omega : 0 < m)]
    have hpow : p ^ (m + 1 - 1) = p * p ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow]; ring
  by_cases h1 : y₁ = y₂
  · subst h1
    simp only [↓reduceIte, htot, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    ring
  · by_cases h2 : unitProj p m 1 y₁ = unitProj p m 1 y₂
    · simp [h1, h2]
    · simp [h1, h2]

/-- **Exact per-shell diagonal + off-diagonal word-pair decomposition** reusing `SB #714`
`mul_carry_shell_parseval_pythagoras` and `carry_excess_diag_offdiag_split`. -/
theorem mul_shell_word_diag_offdiag_eq {W : Type*} {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (W_I : Finset W) (w : W → ℝ) (τ : W → (ZMod (p ^ (m + 1)))ˣ) :
    let P : (ZMod (p ^ (m + 1)))ˣ → ℝ := fun y => ∑ u ∈ W_I.filter (fun u => τ u = y), w u
    ∑ χ ∈ exactShellChars p m, ‖mulCharFT P χ‖ ^ 2 =
      ((p - 1 : ℕ) : ℝ) * ((p ^ m).totient : ℝ) * diagEnergy W_I w +
      ∑ u ∈ W_I, ∑ v ∈ W_I.erase u, w u * w v *
        (if τ u = τ v then ((p - 1 : ℕ) : ℝ) * ((p ^ m).totient : ℝ)
         else if unitProj p m 1 (τ u) = unitProj p m 1 (τ v) then -((p ^ m).totient : ℝ)
         else 0) := by
  intro P
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have htot : ((p ^ (m + 1)).totient : ℝ) = (p : ℝ) * ((p ^ m).totient : ℝ) := by
    have hnat : (p ^ (m + 1)).totient = p * (p ^ m).totient := by
      rw [Nat.totient_prime_pow hp (by omega : 0 < m + 1),
        Nat.totient_prime_pow hp (by omega : 0 < m)]
      have hpow : p ^ (m + 1 - 1) = p * p ^ (m - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow]; ring
    rw [hnat]; push_cast; rfl
  have hcard : (Fintype.card (ZMod (p ^ (m + 1)))ˣ : ℝ) = ((p ^ (m + 1)).totient : ℝ) := by
    exact_mod_cast ZMod.card_units_eq_totient (p ^ (m + 1))
  have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod (p ^ (m + 1)))ˣ : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hpyth := mul_carry_shell_parseval_pythagoras hp hm P
  have hsum_eq : ∑ χ ∈ exactShellChars p m, ‖mulCharFT P χ‖ ^ 2 =
      ((p ^ (m + 1)).totient : ℝ) *
        (∑ y : (ZMod (p ^ (m + 1)))ˣ, (P y) ^ 2 -
          (1 / (p : ℝ) ^ 1) * ∑ x₀ : (ZMod (p ^ m))ˣ, (unitCoarseMarginal p m 1 P x₀) ^ 2) := by
    unfold exactShellChars
    rw [← hcard]
    have h := congrArg (fun x => (Fintype.card (ZMod (p ^ (m + 1)))ˣ : ℝ) * x) hpyth
    rw [← mul_assoc, mul_one_div_cancel hcard_pos.ne', one_mul] at h
    exact h.symm
  have hmarg : ∀ x₀ : (ZMod (p ^ m))ˣ,
      unitCoarseMarginal p m 1 P x₀ = ∑ u ∈ W_I.filter (fun u => unitProj p m 1 (τ u) = x₀), w u :=
    fun x₀ => by
      unfold unitCoarseMarginal
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext u; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hy, hu, hτ⟩ => ⟨hu, hτ.symm ▸ hy⟩,
          fun ⟨hu, hπ⟩ => ⟨τ u, hπ, hu, rfl⟩⟩
      · intro y₁ _ y₂ _ hne
        exact Finset.disjoint_left.mpr fun u h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  simp_rw [hmarg] at hsum_eq
  rw [hsum_eq]
  have hsplit := carry_excess_diag_offdiag_split p 1 W_I w τ (unitProj p m 1)
  have hsplit_eq : ∑ y : (ZMod (p ^ (m + 1)))ˣ, (P y) ^ 2 -
        1 / (p : ℝ) ^ 1 * ∑ x, (∑ u ∈ W_I.filter (fun u => unitProj p m 1 (τ u) = x), w u) ^ 2 =
      (1 - 1 / (p : ℝ) ^ 1) * diagEnergy W_I w + offDiagCarryCov p 1 W_I w τ (unitProj p m 1) := by
    have h1 : ∀ y : (ZMod (p ^ (m + 1)))ˣ,
        P y = ∑ u ∈ W_I.filter (fun u => τ u = y), w u := fun y =>
      Finset.sum_congr (by ext u; simp) (fun _ _ => rfl)
    dsimp only at hsplit
    convert hsplit using 1
    congr 1
    · exact Finset.sum_congr rfl fun y _ => by
        rw [h1 y]; congr 1; exact Finset.sum_congr (by ext u; simp) (fun _ _ => rfl)
    · congr 1
      exact Finset.sum_congr rfl fun x _ => by
        congr 1; exact Finset.sum_congr (by ext u; simp) (fun _ _ => rfl)
  rw [hsplit_eq, htot, mul_add]
  have hcoef : (p : ℝ) * ((p ^ m).totient : ℝ) * (1 - 1 / (p : ℝ) ^ 1) =
      ((p - 1 : ℕ) : ℝ) * ((p ^ m).totient : ℝ) := by
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one, pow_one]
    field_simp [hp_pos.ne']
  rw [← mul_assoc, hcoef]
  congr 1
  unfold offDiagCarryCov
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h1 : τ u = τ v
  · simp only [h1, ↓reduceIte]
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one, pow_one]
    field_simp [hp_pos.ne']
  · by_cases h2 : unitProj p m 1 (τ u) = unitProj p m 1 (τ v)
    · simp only [h1, h2, ↓reduceIte, pow_one]
      field_simp [hp_pos.ne']; ring
    · simp [h1, h2]

/-! ## 3. Universal Non-Wieferich Last-Step Anti-Collision Theorem -/

/-- Prefix partial sum `∑_{i ≤ j} w i`. -/
def prefixPartialSum {b : ℕ} (w : Fin b → ℕ) (j : Fin b) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin b => i ≤ j), w i

/-- Exact Syracuse prefix residue `∑_{j < b} p^j * 2^{-S_j} ∈ ZMod (p^M)`. -/
def syrPrefixRes (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (b M : ℕ) (w : Fin b → ℕ) : ZMod (p ^ M) :=
  ∑ j : Fin b, (p : ZMod (p ^ M)) ^ j.val *
    (((twoUnit p M hp2)⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) ^ prefixPartialSum w j

/-- Projection compatibility: `addProj p b d (syrPrefixRes p hp2 b (b + d) w) = syrPrefixRes p hp2 b b w`. -/
lemma addProj_syrPrefixRes (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (b d : ℕ) (w : Fin b → ℕ) :
    addProj p b d (syrPrefixRes p hp2 b (b + d) w) = syrPrefixRes p hp2 b b w := by
  unfold syrPrefixRes
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_pow, map_natCast]
  congr 2
  have hunit : addProj p b d (((twoUnit p (b + d) hp2)⁻¹ : (ZMod (p ^ (b + d)))ˣ) : ZMod (p ^ (b + d))) =
      (((twoUnit p b hp2)⁻¹ : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) := by
    have hmul : (twoUnit p b hp2 : ZMod (p ^ b)) *
        addProj p b d (((twoUnit p (b + d) hp2)⁻¹ : (ZMod (p ^ (b + d)))ˣ) : ZMod (p ^ (b + d))) = 1 := by
      have h2 : (twoUnit p b hp2 : ZMod (p ^ b)) =
          addProj p b d ((twoUnit p (b + d) hp2 : (ZMod (p ^ (b + d)))ˣ) : ZMod (p ^ (b + d))) := by
        rw [twoUnit_val, twoUnit_val, map_ofNat]
      rw [h2, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    exact (twoUnit p b hp2).isUnit.mul_left_cancel (hmul.trans (by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]))
  exact hunit

/-- Exact binomial expansion modulo `p ^ 2`: `(1 + p * t) ^ m ≡ 1 + m * p * t (mod p ^ 2)`. -/
lemma one_add_mul_pow_mod_sq (p t m : ℕ) :
    (1 + p * t) ^ m % p ^ 2 = (1 + m * p * t) % p ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
      have hstep : (1 + m * p * t) * (1 + p * t) = (1 + (m + 1) * p * t) + p ^ 2 * (m * t ^ 2) := by
        ring
      rw [hstep, Nat.add_mul_mod_self_left]

/-- Non-Wieferich propagation to any coprime multiplier `m`:
if `p.Prime`, `p ∣ (2^r - 1)`, `¬ (p^2 ∣ (2^r - 1))`, and `¬ (p ∣ m)`,
then `p ∣ (2^(m*r) - 1)` and `¬ (p^2 ∣ (2^(m*r) - 1))`. -/
lemma nonwieferich_mul_exponent {p r m : ℕ} (hp : p.Prime)
    (hd1 : p ∣ 2 ^ r - 1) (hd2 : ¬ (p ^ 2 ∣ 2 ^ r - 1)) (hm : ¬ (p ∣ m)) :
    p ∣ 2 ^ (m * r) - 1 ∧ ¬ (p ^ 2 ∣ 2 ^ (m * r) - 1) := by
  obtain ⟨t, ht⟩ := hd1
  have ht_ndvd : ¬ (p ∣ t) := fun h => hd2 (by
    obtain ⟨s, hs⟩ := h; exact ⟨s, by rw [ht, hs]; ring⟩)
  have h2r : 2 ^ r = 1 + p * t := by
    have hge : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega
  have hmod : (2 ^ (m * r)) % p ^ 2 = (1 + m * p * t) % p ^ 2 := by
    rw [mul_comm m r, pow_mul, h2r]
    exact one_add_mul_pow_mod_sq p t m
  have hsub_dvd : ∀ k : ℕ, (2 ^ (m * r) - 1) % p ^ 2 = (m * p * t) % p ^ 2 := fun _ => by
    have h1 : 1 ≤ 2 ^ (m * r) := Nat.one_le_two_pow
    have hmod_add : ((2 ^ (m * r) - 1) + 1) % p ^ 2 = (m * p * t + 1) % p ^ 2 := by
      rw [Nat.sub_add_cancel h1, hmod, add_comm]
    have hpos : 0 < p ^ 2 := pow_pos hp.pos 2
    set a := (2 ^ (m * r) - 1) % p ^ 2
    set c := (m * p * t) % p ^ 2
    set M := p ^ 2
    have hlt1 : a < M := Nat.mod_lt _ hpos
    have hlt2 : c < M := Nat.mod_lt _ hpos
    have hmod_eq : (a + 1) % M = (c + 1) % M := by
      have ha : (a + 1) % M = ((2 ^ (m * r) - 1) + 1) % M := by simp [a, M, Nat.add_mod]
      have hc : (c + 1) % M = (m * p * t + 1) % M := by simp [c, M, Nat.add_mod]
      rw [ha, hc]; exact hmod_add
    by_cases hc1 : a + 1 < M <;> by_cases hc2 : c + 1 < M
    · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hmod_eq; omega
    · rw [Nat.mod_eq_of_lt hc1] at hmod_eq
      have hce : c + 1 = M := le_antisymm (Nat.succ_le_of_lt hlt2) (Nat.not_lt.mp hc2)
      rw [hce, Nat.mod_self] at hmod_eq; exact (Nat.succ_ne_zero a hmod_eq).elim
    · rw [Nat.mod_eq_of_lt hc2] at hmod_eq
      have hae : a + 1 = M := le_antisymm (Nat.succ_le_of_lt hlt1) (Nat.not_lt.mp hc1)
      rw [hae, Nat.mod_self] at hmod_eq; exact (Nat.succ_ne_zero c hmod_eq.symm).elim
    · have hae : a + 1 = M := le_antisymm (Nat.succ_le_of_lt hlt1) (Nat.not_lt.mp hc1)
      have hce : c + 1 = M := le_antisymm (Nat.succ_le_of_lt hlt2) (Nat.not_lt.mp hc2)
      omega
  have hres := hsub_dvd 0
  refine ⟨?_, ?_⟩
  · have hmodp : (2 ^ (m * r) - 1) % p = 0 := by
      have hdvd : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
      rw [← Nat.mod_mod_of_dvd _ hdvd, hres, Nat.mod_mod_of_dvd _ hdvd]
      exact Nat.mod_eq_zero_of_dvd ⟨m * t, by ring⟩
    exact Nat.dvd_of_mod_eq_zero hmodp
  · intro hsq
    have h0 : (m * p * t) % p ^ 2 = 0 := by
      rw [← hres]; exact Nat.mod_eq_zero_of_dvd hsq
    have hsq2 : p ^ 2 ∣ m * p * t := Nat.dvd_of_mod_eq_zero h0
    have hpt : p ∣ m * t := by
      have hmul : p * p ∣ p * (m * t) := by
        convert hsq2 using 1 <;> ring
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos hmul
    exact (hp.dvd_mul.mp hpt).elim hm ht_ndvd

/-- **Universal Non-Wieferich Last-Step Anti-Collision Theorem:**
For any odd prime `p`, `b ≥ 1`, `d ≥ 1`, `r ≥ 1`, `m : ℕ` with `p ∣ (2^r - 1)`,
`¬ (p^2 ∣ (2^r - 1))`, and `¬ (p ∣ m)`, and any two length-`b` words `u, v : Fin b → ℕ`
agreeing on all indices `j < b - 1` with `v (b - 1) = u (b - 1) + m * r`:
1. Coarse collision: `syrPrefixRes p hp2 b b u = syrPrefixRes p hp2 b b v` in `ZMod (p ^ b)`,
2. Fine anti-collision: `syrPrefixRes p hp2 b (b + d) u ≠ syrPrefixRes p hp2 b (b + d) v`
   in `ZMod (p ^ (b + d))`,
3. Strictly negative carry-covariance pair contribution for positive weights `w u, w v > 0`. -/
theorem nonwieferich_last_step_anti_collision {p : ℕ} [hp_fact : Fact p.Prime]
    (hp2 : p ≠ 2) {b d r m : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hd1 : p ∣ 2 ^ r - 1) (hd2 : ¬ (p ^ 2 ∣ 2 ^ r - 1)) (hm : ¬ (p ∣ m))
    (u v : Fin b → ℕ)
    (hagree : ∀ j : Fin b, j.val < b - 1 → u j = v j)
    (hlast : v ⟨b - 1, by omega⟩ = u ⟨b - 1, by omega⟩ + m * r) :
    syrPrefixRes p hp2 b b u = syrPrefixRes p hp2 b b v ∧
    syrPrefixRes p hp2 b (b + d) u ≠ syrPrefixRes p hp2 b (b + d) v ∧
    (∀ (wu wv : ℝ), 0 < wu → 0 < wv →
      wu * wv *
        ((if syrPrefixRes p hp2 b (b + d) u = syrPrefixRes p hp2 b (b + d) v then (1 : ℝ) else 0) -
          (1 / (p : ℝ) ^ d) *
            (if addProj p b d (syrPrefixRes p hp2 b (b + d) u) =
                addProj p b d (syrPrefixRes p hp2 b (b + d) v) then (1 : ℝ) else 0)) =
      -(1 / (p : ℝ) ^ d) * (wu * wv) ∧
      -(1 / (p : ℝ) ^ d) * (wu * wv) < 0) := by
  have hp : p.Prime := hp_fact.out
  obtain ⟨hdvd1, hndvd2⟩ := nonwieferich_mul_exponent hp hd1 hd2 hm
  let jLast : Fin b := ⟨b - 1, by omega⟩
  have hps_eq : ∀ j : Fin b, j ≠ jLast → prefixPartialSum u j = prefixPartialSum v j := fun j hj => by
    unfold prefixPartialSum
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i.val ≤ j.val := (Finset.mem_filter.mp hi).2
    have hj_lt : j.val < b - 1 := by
      have hne : j.val ≠ b - 1 := fun h => hj (Fin.ext h)
      omega
    exact hagree i (lt_of_le_of_lt hij hj_lt)
  have hps_last : prefixPartialSum v jLast = prefixPartialSum u jLast + m * r := by
    unfold prefixPartialSum
    have hmem : jLast ∈ Finset.univ.filter (fun i : Fin b => i ≤ jLast) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    rw [← Finset.add_sum_erase _ v hmem, ← Finset.add_sum_erase _ u hmem]
    have hrest : ∑ i ∈ (Finset.univ.filter (fun i : Fin b => i ≤ jLast)).erase jLast, v i =
        ∑ i ∈ (Finset.univ.filter (fun i : Fin b => i ≤ jLast)).erase jLast, u i :=
      Finset.sum_congr rfl fun i hi => by
        have hne : i.val ≠ b - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        exact (hagree i (by omega)).symm
    have hlast' : v jLast = u jLast + m * r := hlast
    rw [hrest, hlast']; omega
  have hdiff : ∀ M : ℕ,
      syrPrefixRes p hp2 b M u - syrPrefixRes p hp2 b M v =
        (p : ZMod (p ^ M)) ^ (b - 1) *
          (((twoUnit p M hp2)⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) ^ prefixPartialSum v jLast *
          (((2 ^ (m * r) - 1 : ℕ) : ZMod (p ^ M))) := fun M => by
    unfold syrPrefixRes
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single jLast]
    · set inv2 : ZMod (p ^ M) := (((twoUnit p M hp2)⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M))
      have hinv2_mul : inv2 * (2 : ZMod (p ^ M)) = 1 := by
        dsimp only [inv2]
        rw [← twoUnit_val p M hp2, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hpow_cancel : inv2 ^ (m * r) * (2 : ZMod (p ^ M)) ^ (m * r) = 1 := by
        rw [← mul_pow, hinv2_mul, one_pow]
      have hcast_sub : ((2 ^ (m * r) - 1 : ℕ) : ZMod (p ^ M)) = (2 : ZMod (p ^ M)) ^ (m * r) - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [hcast_sub, hps_last]
      calc (p : ZMod (p ^ M)) ^ jLast.val * inv2 ^ prefixPartialSum u jLast -
              (p : ZMod (p ^ M)) ^ jLast.val * inv2 ^ (prefixPartialSum u jLast + m * r)
          = (p : ZMod (p ^ M)) ^ (b - 1) * inv2 ^ prefixPartialSum u jLast *
              (1 - inv2 ^ (m * r)) := by dsimp only [jLast]; rw [pow_add]; ring
        _ = (p : ZMod (p ^ M)) ^ (b - 1) * inv2 ^ prefixPartialSum u jLast *
              (inv2 ^ (m * r) * (2 : ZMod (p ^ M)) ^ (m * r) - inv2 ^ (m * r)) := by
              rw [hpow_cancel]
        _ = (p : ZMod (p ^ M)) ^ (b - 1) * inv2 ^ (prefixPartialSum u jLast + m * r) *
              ((2 : ZMod (p ^ M)) ^ (m * r) - 1) := by rw [pow_add]; ring
    · intro j _ hj; rw [hps_eq j hj, sub_self]
    · intro h; exact absurd (Finset.mem_univ jLast) h
  have hcoarse : syrPrefixRes p hp2 b b u = syrPrefixRes p hp2 b b v := by
    apply sub_eq_zero.mp
    rw [hdiff b]
    obtain ⟨k, hk⟩ := hdvd1
    rw [hk, Nat.cast_mul]
    calc (p : ZMod (p ^ b)) ^ (b - 1) *
            (((twoUnit p b hp2)⁻¹ : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) ^ prefixPartialSum v jLast *
            ((p : ZMod (p ^ b)) * (k : ZMod (p ^ b)))
        = ((p : ZMod (p ^ b)) ^ (b - 1) * (p : ZMod (p ^ b))) *
            ((((twoUnit p b hp2)⁻¹ : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) ^ prefixPartialSum v jLast *
              (k : ZMod (p ^ b))) := by ring
      _ = 0 := by
            rw [← pow_succ, show b - 1 + 1 = b by omega, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have hfine : syrPrefixRes p hp2 b (b + d) u ≠ syrPrefixRes p hp2 b (b + d) v := by
    intro heq
    have h0 := sub_eq_zero.mpr heq
    rw [hdiff (b + d)] at h0
    have hunit : IsUnit ((((twoUnit p (b + d) hp2)⁻¹ : (ZMod (p ^ (b + d)))ˣ) : ZMod (p ^ (b + d))) ^
        prefixPartialSum v jLast) :=
      ((twoUnit p (b + d) hp2)⁻¹ ^ prefixPartialSum v jLast).isUnit
    have hmul0 : (p : ZMod (p ^ (b + d))) ^ (b - 1) *
        ((2 ^ (m * r) - 1 : ℕ) : ZMod (p ^ (b + d))) = 0 := by
      have hrew : (p : ZMod (p ^ (b + d))) ^ (b - 1) *
          ((2 ^ (m * r) - 1 : ℕ) : ZMod (p ^ (b + d))) *
          ((((twoUnit p (b + d) hp2)⁻¹ : (ZMod (p ^ (b + d)))ˣ) : ZMod (p ^ (b + d))) ^
            prefixPartialSum v jLast) = 0 := by
        rw [← h0]; ring
      exact hunit.mul_right_cancel (hrew.trans (zero_mul _).symm)
    have hdvd_all : p ^ (b + d) ∣ p ^ (b - 1) * (2 ^ (m * r) - 1) := by
      have hcast : ((p ^ (b - 1) * (2 ^ (m * r) - 1) : ℕ) : ZMod (p ^ (b + d))) = 0 := by
        simpa [Nat.cast_mul, Nat.cast_pow] using hmul0
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hdvd_bp1 : p ^ (b - 1) * p ^ 2 ∣ p ^ (b - 1) * (2 ^ (m * r) - 1) := by
      rw [← pow_add, show b - 1 + 2 = b + 1 by omega]
      exact (pow_dvd_pow p (by omega : b + 1 ≤ b + d)).trans hdvd_all
    exact hndvd2 (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hdvd_bp1)
  refine ⟨hcoarse, hfine, fun wu wv hwu hwv => ?_⟩
  rw [addProj_syrPrefixRes p hp2 b d u, addProj_syrPrefixRes p hp2 b d v]
  simp only [hfine, hcoarse, ↓reduceIte, zero_sub, mul_one]
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hp.pos) d
  exact ⟨by ring, by nlinarith [div_pos one_pos hp_pos, mul_pos hwu hwv]⟩

/-- Unconditional instantiation of non-Wieferich last-step anti-collision at `p = 3, r = 2`
(`3 ∣ 2^2 - 1`, `¬ 9 ∣ 2^2 - 1`). -/
theorem nonwieferich_last_step_anti_collision_p3 {b d m : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hm : ¬ (3 ∣ m)) (u v : Fin b → ℕ)
    (hagree : ∀ j : Fin b, j.val < b - 1 → u j = v j)
    (hlast : v ⟨b - 1, by omega⟩ = u ⟨b - 1, by omega⟩ + m * 2) :
    syrPrefixRes 3 (by norm_num) b b u = syrPrefixRes 3 (by norm_num) b b v ∧
    syrPrefixRes 3 (by norm_num) b (b + d) u ≠ syrPrefixRes 3 (by norm_num) b (b + d) v := by
  have h := nonwieferich_last_step_anti_collision (p := 3) (by norm_num) hb hd
    (r := 2) (m := m) (by norm_num) (by norm_num) hm u v hagree hlast
  exact ⟨h.1, h.2.1⟩

/-- Unconditional instantiation of non-Wieferich last-step anti-collision at `p = 5, r = 4`
(`5 ∣ 2^4 - 1`, `¬ 25 ∣ 2^4 - 1`). -/
theorem nonwieferich_last_step_anti_collision_p5 {b d m : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hm : ¬ (5 ∣ m)) (u v : Fin b → ℕ)
    (hagree : ∀ j : Fin b, j.val < b - 1 → u j = v j)
    (hlast : v ⟨b - 1, by omega⟩ = u ⟨b - 1, by omega⟩ + m * 4) :
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    syrPrefixRes 5 (by norm_num) b b u = syrPrefixRes 5 (by norm_num) b b v ∧
    syrPrefixRes 5 (by norm_num) b (b + d) u ≠ syrPrefixRes 5 (by norm_num) b (b + d) v := by
  have h := @nonwieferich_last_step_anti_collision 5 ⟨by norm_num⟩ (by norm_num) b d 4 m hb hd
    (by norm_num) (by norm_num) hm u v hagree hlast
  exact ⟨h.1, h.2.1⟩

end CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceBase

/- APAF Bioinformatics | KrasikovOffDiagCarryCovarianceAndHalvingInvarianceBase.lean | Approved | 2026-12-28 -/
