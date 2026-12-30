/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicMellinFactorisationBase
import Mathlib.NumberTheory.GaussSum
import Mathlib.Tactic

/-!
# Odd-Prime `p`-Adic Mellin Flat Isometry Aux Base (`SB-733` File 2 of 4)

Unconditional, non-closing finite-ring auxiliary lemmas and Cases 1-2 of the Mellin flat isometry
for all odd primes `p ≥ 3`, all `p ∤ c`, and all `M = m + 1 ≥ 2`:
- Transfer matrix definitions (`transferSum`, `transferEntry`, `domainChars`) and `V_m` membership.
- Additive character extraction, unit decomposition, and 5-line elementary `|G_p(κ)|² = p`.
- Case 1 (`m = 1`, `M = 2`): classical multiplicative Gauss sum (`norm_transferSum_M2`).
- Shared linear elimination (`transferSum_linear_elim`) and Case 2 (odd `M = 2k + 1 ≥ 3`,
  `norm_transferSum_odd_M`).

Zero `MeasureTheory`, zero `Padic`, zero legacy `#613`/`#614`/`#689` hub imports, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats`. `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`.
-/

namespace CollatzAnalytic.PadicMellinFlatIsometryAuxBase

noncomputable section

open scoped BigOperators Classical
open Real Complex
open CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase
open CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase
open CollatzAnalytic.PadicMellinFactorisationBase

/-! ## 1. Transfer Matrix Definitions, Domain Characters, and `V_m` Membership -/

/-- Unnormalised Mellin transfer character sum `S(χ, ψ) = ∑_{y ∈ U_m} ψ(y) conj(χ(c + p y))`. -/
def transferSum (p : ℕ) (c : ℤ) (m : ℕ) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c))
    (χ : DirichletCharacter ℂ (p ^ (m + 1))) (ψ : DirichletCharacter ℂ (p ^ m)) : ℂ :=
  ∑ y : (ZMod (p ^ m))ˣ, ψ (y : ZMod (p ^ m)) * star (χ (ecEmbed p c m hp hc y : ZMod (p ^ (m + 1))))

/-- Normalised primitive-to-primitive Mellin transfer matrix entry `U_{χ, ψ} = ⟨E_c ψ, χ⟩`. -/
def transferEntry (p : ℕ) (c : ℤ) (m : ℕ) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c))
    (χ : DirichletCharacter ℂ (p ^ (m + 1))) (ψ : DirichletCharacter ℂ (p ^ m)) : ℂ :=
  mellinFT (ecOp p c m hp hc (fun y => ψ (y : ZMod (p ^ m)))) χ

lemma transferEntry_eq_transferSum {p m : ℕ} {c : ℤ} [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) (hm : 1 ≤ m)
    (χ : DirichletCharacter ℂ (p ^ (m + 1))) (ψ : DirichletCharacter ℂ (p ^ m)) :
    transferEntry p c m hp hc χ ψ =
      (((Real.sqrt p : ℂ) * ((p ^ m).totient : ℂ))⁻¹) * transferSum p c m hp hc χ ψ := by
  unfold transferEntry transferSum; rw [mellinFT_ecOp hp hc]
  have htot : ((p ^ (m + 1)).totient : ℂ) = (p : ℂ) * ((p ^ m).totient : ℂ) := by
    exact_mod_cast totient_prime_pow_succ_eq hp hm
  have hsq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p)]; norm_cast
  have hs_ne : (Real.sqrt p : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne'
  have hφ_ne : ((p ^ m).totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.pos m)).ne'
  rw [htot, ← hsq]; congr 1; field_simp [hs_ne, hφ_ne]

/-- Domain characters: primitive mod `p ^ m` for `m ≥ 2`, nontrivial mod `p` for `m = 1`. -/
def domainChars (p m : ℕ) [NeZero (p ^ m)] : Finset (DirichletCharacter ℂ (p ^ m)) :=
  if 2 ≤ m then primChars p m else Finset.univ.filter (fun ψ => ψ ≠ 1)

lemma castHom_val_natCast {M N : ℕ} [NeZero M] (h : N ∣ M) (x : ZMod M) :
    ZMod.castHom h (ZMod N) x = (x.val : ZMod N) := by rw [ZMod.castHom_apply, ZMod.cast_eq_val]

lemma isUnit_val_mod_pow {p a b : ℕ} (_hp : p.Prime) (ha : 1 ≤ a) (_hb : 1 ≤ b)
    [NeZero (p ^ a)] [NeZero (p ^ b)] (u : (ZMod (p ^ a))ˣ) : IsUnit (u.val.val : ZMod (p ^ b)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr <| Nat.Coprime.pow_right b <|
    (Nat.coprime_pow_right_iff (by omega) _ _).mp <|
      (ZMod.isUnit_iff_coprime u.val.val (p ^ a)).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)

lemma ecEmbed_val_cast_eq {p m b : ℕ} {c : ℤ} (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c))
    (hb : b ≤ m + 1) [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (y : (ZMod (p ^ m))ˣ) :
    ((ecEmbed p c m hp hc y).val.val : ZMod (p ^ b)) = ((c + (p : ℤ) * y.val.val : ℤ) : ZMod (p ^ b)) := by
  have h1 := congrArg (ZMod.castHom (pow_dvd_pow p hb) (ZMod (p ^ b))) (ecEmbed_val p c m hp hc y)
  rw [castHom_val_natCast, map_intCast] at h1; exact h1

lemma unit_mul_inv_val_eq_one {N : ℕ} [NeZero N] {x : ZMod N} (hx : IsUnit x) :
    x * ((hx.unit⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 :=
  calc x * ((hx.unit⁻¹ : (ZMod N)ˣ) : ZMod N)
      = (hx.unit : ZMod N) * ((hx.unit⁻¹ : (ZMod N)ˣ) : ZMod N) := by rw [hx.unit_spec]
    _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

lemma zmod_cast_eq_of_sub_eq_mul_pow {N : ℕ} {x y q : ℤ} (h : x - y = ((N : ℕ) : ℤ) * q) :
    (x : ZMod N) = (y : ZMod N) := by
  rw [← sub_eq_zero, ← Int.cast_sub, h, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

lemma stdAddChar_mul_scale_eq {d N M : ℕ} [NeZero N] [NeZero M] (hd : 0 < d) (hM : d * N = M) (x : ℤ) :
    ZMod.stdAddChar (((d : ℤ) * x : ℤ) : ZMod M) = ZMod.stdAddChar (x : ZMod N) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]; congr 1; push_cast
  have hMc : (M : ℂ) = (d : ℂ) * (N : ℂ) := by exact_mod_cast hM.symm
  rw [hMc]; field_simp [(by exact_mod_cast hd.ne' : (d : ℂ) ≠ 0), (by exact_mod_cast NeZero.ne N : (N : ℂ) ≠ 0)]

theorem domainChar_mem_inVM {p m : ℕ} (hp : p.Prime) [NeZero (p ^ m)]
    {ψ : DirichletCharacter ℂ (p ^ m)} (hψ : ψ ∈ domainChars p m) :
    inVM p m (fun y => ψ (y : ZMod (p ^ m))) := by
  by_cases hm2 : 2 ≤ m
  · have hprim : ψ.IsPrimitive := (Finset.mem_filter.mp (by simpa [domainChars, hm2] using hψ : ψ ∈ primChars p m)).2
    simp only [inVM, hm2, ↓reduceDIte]
    have : NeZero (p ^ (m - 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
    have hnf : ¬ ψ.FactorsThrough (p ^ (m - 1)) := fun hf =>
      absurd ((DirichletCharacter.isPrimitive_def ψ).mp hprim ▸ Nat.sInf_le hf)
        (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (by omega : m - 1 < m)))
    obtain ⟨k, hk_ker, hk_ne⟩ : ∃ k : (ZMod (p ^ m))ˣ,
        (ZMod.cast (k : ZMod (p ^ m)) : ZMod (p ^ (m - 1))) = 1 ∧ ψ (k : ZMod (p ^ m)) ≠ 1 := by
      by_contra hall; push Not at hall
      exact hnf ((DirichletCharacter.factorsThrough_iff_ker_unitsMap (pow_dvd_pow p (Nat.sub_le m 1))).mpr fun k hk => by
        simpa [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom] using hall k (congrArg Units.val hk))
    have hcm : ∀ u v : (ZMod (p ^ m))ˣ,
        (ZMod.cast ((u * v : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) : ZMod (p ^ (m - 1))) =
        (ZMod.cast (u : ZMod (p ^ m)) : ZMod (p ^ (m - 1))) * (ZMod.cast (v : ZMod (p ^ m)) : ZMod (p ^ (m - 1))) :=
      fun u v => by simpa [ZMod.castHom_apply] using map_mul (ZMod.castHom (pow_dvd_pow p (Nat.sub_le m 1)) (ZMod (p ^ (m - 1)))) u.val v.val
    have hck : (ZMod.cast ((k⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) : ZMod (p ^ (m - 1))) = 1 := by
      have h1 := hcm k k⁻¹; rw [mul_inv_cancel, Units.val_one, hk_ker, one_mul] at h1
      exact h1.symm.trans (by change ZMod.castHom (pow_dvd_pow p (Nat.sub_le m 1)) (ZMod (p ^ (m - 1))) 1 = 1; exact map_one _)
    intro y₀; refine eq_zero_of_mul_eq_self_left hk_ne ?_; rw [Finset.mul_sum]
    exact Finset.sum_nbij (fun y => k * y)
      (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcm, hk_ker, one_mul, (Finset.mem_filter.mp hy).2]⟩)
      (fun _ _ _ _ h => mul_left_cancel h)
      (fun y hy => ⟨k⁻¹ * y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcm, hck, one_mul, (Finset.mem_filter.mp hy).2]⟩, by group⟩)
      (fun y _ => by rw [Units.val_mul, map_mul])
  · have hne : ψ ≠ 1 := by simpa [domainChars, hm2] using hψ
    simp only [inVM, hm2, ↓reduceDIte]
    have hfilt : ∑ y : (ZMod (p ^ m))ˣ, ψ (y : ZMod (p ^ m)) = ∑ x ∈ Finset.univ.filter (fun x : ZMod (p ^ m) => IsUnit x), ψ x :=
      Finset.sum_bij (fun (y : (ZMod (p ^ m))ˣ) _ => (y : ZMod (p ^ m)))
        (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isUnit⟩) (fun _ _ _ _ h => Units.ext h)
        (fun x hx => ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _, IsUnit.unit_spec _⟩) (fun _ _ => rfl)
    rw [hfilt, Finset.sum_subset (Finset.subset_univ _) fun x _ hx => MulChar.map_nonunit _ (by simpa using hx),
      MulChar.sum_eq_zero_of_ne_one hne]

/-! ## 2. Additive Characters, Unit Decomposition, and 5-Line Quadratic Gauss Sum -/

lemma stdAddChar_sum_eq_ite {N : ℕ} [NeZero N] (a : ZMod N) :
    ∑ t : ZMod N, ZMod.stdAddChar (a * t) = if a = 0 then (N : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [ZMod.card]
  · simp only [ha, ↓reduceIte]
    refine eq_zero_of_mul_eq_self_left (fun h => ha (ZMod.injective_stdAddChar (by simpa using h))) ?_
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod N))
      (fun t => ZMod.stdAddChar a * ZMod.stdAddChar (a * t)) (fun t => ZMod.stdAddChar (a * t))
      fun t => by dsimp only [Equiv.coe_addRight]; rw [← AddChar.map_add_eq_mul, mul_add, mul_one, add_comm]

lemma star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hn : ‖ZMod.stdAddChar x‖ = 1 := by rw [ZMod.stdAddChar_apply]; exact norm_eq_of_mem_sphere (ZMod.toCircle x)
  refine mul_left_cancel₀ (show ZMod.stdAddChar x ≠ 0 by intro hz; rw [hz, norm_zero] at hn; norm_num at hn) ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one,
    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

lemma stdAddChar_mul_scale {d N : ℕ} [NeZero N] [NeZero (d * N)] (hd : 0 < d) (x : ℤ) :
    ZMod.stdAddChar (((d : ℤ) * x : ℤ) : ZMod (d * N)) = ZMod.stdAddChar (x : ZMod N) :=
  stdAddChar_mul_scale_eq hd rfl x

/-- Every additive character `ZMod N → ℂ` equals `z ↦ e_N(a * z)` for some `a : ZMod N`. -/
theorem exists_stdAddChar_mul {N : ℕ} [NeZero N] (g : ZMod N → ℂ)
    (hg0 : g 0 = 1) (hgm : ∀ x y : ZMod N, g (x + y) = g x * g y) :
    ∃ a : ZMod N, ∀ z : ZMod N, g z = ZMod.stdAddChar (a * z) := by
  have hpow : ∀ (n : ℕ) (x : ZMod N), g (n • x) = g x ^ n := fun n x => by
    induction n with | zero => simpa using hg0 | succ n ih => rw [add_nsmul, one_nsmul, hgm, ih, pow_succ]
  have hN : g 1 ^ N = 1 := by rw [← hpow, show N • (1 : ZMod N) = 0 by simp [nsmul_eq_mul], hg0]
  have hnorm : ‖g 1‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne N)).mp (by rw [← norm_pow, hN, norm_one])
  have hexp_eq : g 1 = Complex.exp (↑(g 1).arg * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (g 1); rw [hnorm, Complex.ofReal_one, one_mul] at this; exact this.symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp <| by
    have : Complex.exp (↑(g 1).arg * Complex.I) ^ N = 1 := hexp_eq ▸ hN
    rw [← Complex.exp_nat_mul] at this; simpa [mul_assoc, mul_left_comm] using this
  have harg : (g 1).arg = 2 * Real.pi * (k : ℝ) / (N : ℝ) := by
    have h1 : (N : ℝ) * (g 1).arg = 2 * Real.pi * (k : ℝ) := Complex.ofReal_injective <|
      mul_right_cancel₀ Complex.I_ne_zero (by push_cast at hk ⊢; linear_combination hk)
    field_simp [(by exact_mod_cast NeZero.ne N : (N : ℝ) ≠ 0)]; linarith
  refine ⟨(k : ZMod N), fun z => ?_⟩
  have hgz : g z = g 1 ^ z.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    simpa [nsmul_eq_mul] using hpow z.val 1
  rw [hgz, hexp_eq, harg, ← Complex.exp_nat_mul,
    show (k : ZMod N) * z = ((k * (z.val : ℤ) : ℤ) : ZMod N) by rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val],
    ZMod.stdAddChar_coe]; congr 1; push_cast; ring

theorem extract_prim_addChar_unit {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) [NeZero (p ^ r)]
    (g : ZMod (p ^ r) → ℂ) (hg0 : g 0 = 1) (hgm : ∀ x y, g (x + y) = g x * g y)
    (hnt : g ((p ^ (r - 1) : ℕ) : ZMod (p ^ r)) ≠ 1) :
    ∃ a : (ZMod (p ^ r))ˣ, ∀ z : ZMod (p ^ r), g z = ZMod.stdAddChar ((a : ZMod (p ^ r)) * z) := by
  obtain ⟨a, ha⟩ := exists_stdAddChar_mul g hg0 hgm
  have hndvd : ¬ (p ∣ a.val) := fun ⟨q, hq⟩ => hnt <| by
    rw [ha, show a * ((p ^ (r - 1) : ℕ) : ZMod (p ^ r)) = 0 by
      conv_lhs => rw [← ZMod.natCast_zmod_val a, hq, ← Nat.cast_mul]
      rw [show p * q * p ^ (r - 1) = p ^ r * q by rw [pow_split_succ hr]; ring, Nat.cast_mul, ZMod.natCast_self, zero_mul],
      AddChar.map_zero_eq_one]
  have hu : IsUnit a := by
    rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right r (hp.coprime_iff_not_dvd.mpr hndvd).symm
  exact ⟨hu.unit, fun z => by rw [IsUnit.unit_spec, ha z]⟩

theorem dirichlet_prim_ne_one_top_gen {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) [NeZero (p ^ n)]
    {χ : DirichletCharacter ℂ (p ^ n)} (hχ : χ.IsPrimitive) :
    χ ((1 + p ^ (n - 1) : ℕ) : ZMod (p ^ n)) ≠ 1 := by
  intro heq
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.pos.ne'⟩
  have : Fact (1 < p ^ (n - 1)) := ⟨one_lt_pow₀ hp.one_lt (by omega : n - 1 ≠ 0)⟩
  have hnf : ¬ χ.FactorsThrough (p ^ (n - 1)) := fun hf =>
    absurd ((DirichletCharacter.isPrimitive_def χ).mp hχ ▸ Nat.sInf_le hf)
      (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (by omega : n - 1 < n)))
  have hker_pow : ∀ t : ℕ, ((1 + p ^ (n - 1) : ℕ) : ZMod (p ^ n)) ^ t = ((1 + p ^ (n - 1) * t : ℕ) : ZMod (p ^ n)) := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, ih, ← Nat.cast_mul]
      have hsq : p ^ (n - 1) * p ^ (n - 1) = p ^ n * p ^ (n - 2) := by rw [← pow_add, ← pow_add]; congr 1; omega
      rw [show (1 + p ^ (n - 1) * t) * (1 + p ^ (n - 1)) = 1 + p ^ (n - 1) * (t + 1) + p ^ n * (p ^ (n - 2) * t) by
        calc _ = 1 + p ^ (n - 1) * (t + 1) + (p ^ (n - 1) * p ^ (n - 1)) * t := by ring
          _ = _ := by rw [hsq]; ring, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  refine hnf ((DirichletCharacter.factorsThrough_iff_ker_unitsMap (pow_dvd_pow p (Nat.sub_le n 1))).mpr fun k hk => ?_)
  have h1 : (k.val.val : ZMod (p ^ (n - 1))) = 1 := by
    have := congrArg Units.val hk; change ZMod.castHom (pow_dvd_pow p (Nat.sub_le n 1)) (ZMod (p ^ (n - 1))) k.val = 1 at this
    rwa [castHom_val_natCast] at this
  have hge : 1 ≤ k.val.val := Nat.pos_of_ne_zero fun h0 => by
    have := congrArg ZMod.val (by rwa [h0, Nat.cast_zero] at h1 : (0 : ZMod (p ^ (n - 1))) = 1)
    rw [ZMod.val_zero, ZMod.val_one] at this; omega
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff (k.val.val - 1) (p ^ (n - 1))).mp (by rw [Nat.cast_sub hge, h1, Nat.cast_one, sub_self])
  have hχk : χ (k : ZMod (p ^ n)) = 1 := by
    rw [show (k : ZMod (p ^ n)) = ((1 + p ^ (n - 1) : ℕ) : ZMod (p ^ n)) ^ t by
      rw [hker_pow, show 1 + p ^ (n - 1) * t = k.val.val by omega, ZMod.natCast_zmod_val], map_pow, heq, one_pow]
  simpa [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom] using hχk

lemma extract_lin_addChar {p a b n : ℕ} (hp : p.Prime) (hb : 1 ≤ b) (hn_eq : a + b = n) (h2a : n ≤ 2 * a)
    [NeZero (p ^ b)] [NeZero (p ^ n)] {χ : DirichletCharacter ℂ (p ^ n)} (hχ : χ.IsPrimitive) :
    ∃ u : (ZMod (p ^ b))ˣ, ∀ z : ZMod (p ^ b),
      χ ((1 + p ^ a * z.val : ℕ) : ZMod (p ^ n)) = ZMod.stdAddChar ((u : ZMod (p ^ b)) * z) := by
  let g : ZMod (p ^ b) → ℂ := fun z => χ ((1 + p ^ a * z.val : ℕ) : ZMod (p ^ n))
  have hcast : ∀ z₁ z₂ : ℕ, ((1 + p ^ a * (z₁ + z₂) : ℕ) : ZMod (p ^ n)) =
      ((1 + p ^ a * z₁ : ℕ) : ZMod (p ^ n)) * ((1 + p ^ a * z₂ : ℕ) : ZMod (p ^ n)) := fun z₁ z₂ => by
    obtain ⟨d, hd⟩ : p ^ n ∣ p ^ a * p ^ a := by rw [← pow_add]; exact pow_dvd_pow p (by omega)
    have hmul : (1 + p ^ a * z₁) * (1 + p ^ a * z₂) = 1 + p ^ a * (z₁ + z₂) + p ^ n * (d * z₁ * z₂) := by
      calc _ = 1 + p ^ a * (z₁ + z₂) + (p ^ a * p ^ a) * (z₁ * z₂) := by ring
        _ = _ := by rw [hd]; ring
    have h := zmod_cast_eq_of_sub_eq_mul_pow (N := p ^ n) (x := (1 + p ^ a * (z₁ + z₂) : ℕ))
      (y := ((1 + p ^ a * z₁) * (1 + p ^ a * z₂) : ℕ)) (q := -((d * z₁ * z₂ : ℕ) : ℤ))
      (by have : (((1 + p ^ a * z₁) * (1 + p ^ a * z₂) : ℕ) : ℤ) =
            ((1 + p ^ a * (z₁ + z₂) : ℕ) : ℤ) + ((p ^ n : ℕ) : ℤ) * ((d * z₁ * z₂ : ℕ) : ℤ) := by exact_mod_cast hmul
          linarith)
    simpa [Int.cast_natCast, Nat.cast_mul] using h
  have hmod_eq : ∀ x y : ℕ, x ≡ y [MOD p ^ b] →
      ((1 + p ^ a * x : ℕ) : ZMod (p ^ n)) = ((1 + p ^ a * y : ℕ) : ZMod (p ^ n)) := fun x y hxy => by
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((x : ℤ) - y) (p ^ b)).mp
      (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero]; exact (ZMod.natCast_eq_natCast_iff x y (p ^ b)).mpr hxy)
    have hsp : ((p ^ n : ℕ) : ℤ) = (p : ℤ) ^ a * ((p ^ b : ℕ) : ℤ) := by rw [← hn_eq, pow_add]; push_cast; rfl
    simpa [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
      zmod_cast_eq_of_sub_eq_mul_pow (N := p ^ n) (x := 1 + (p : ℤ) ^ a * x) (y := 1 + (p : ℤ) ^ a * y) (q := q)
        (by rw [hsp]; linear_combination (p : ℤ) ^ a * hq)
  refine extract_prim_addChar_unit hp hb g (by simp [g]) (fun x y => by
    dsimp [g]; rw [hmod_eq (x + y).val (x.val + y.val) (by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]), hcast, map_mul]) ?_
  dsimp [g]; rw [ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right hp.one_lt (by omega : b - 1 < b)),
    show p ^ a * p ^ (b - 1) = p ^ (n - 1) by rw [← pow_add]; congr 1; omega]
  exact dirichlet_prim_ne_one_top_gen hp (by omega : 2 ≤ n) hχ

lemma isUnit_add_p_pow_mul {p a n : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hn : 1 ≤ n)
    [NeZero (p ^ a)] [NeZero (p ^ n)] (y₀ : (ZMod (p ^ a))ˣ) (t : ℕ) :
    IsUnit ((y₀.val.val + p ^ a * t : ℕ) : ZMod (p ^ n)) := by
  have hcop := (Nat.coprime_pow_right_iff (by omega) _ _).mp
    ((ZMod.isUnit_iff_coprime y₀.val.val (p ^ a)).mp (by rw [ZMod.natCast_zmod_val]; exact y₀.isUnit))
  refine (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_pow_right_iff (by omega) _ _).mpr ?_)
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]; intro hd
  exact (hp.coprime_iff_not_dvd.mp hcop.symm) ((Nat.dvd_add_left ((dvd_pow_self p (by omega)).trans (dvd_mul_right _ _))).mp hd)

lemma sum_units_decomp {p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    [NeZero (p ^ a)] [NeZero (p ^ b)] [NeZero (p ^ (a + b))] (F : (ZMod (p ^ (a + b)))ˣ → ℂ) :
    ∑ y : (ZMod (p ^ (a + b)))ˣ, F y = ∑ y₀ : (ZMod (p ^ a))ˣ, ∑ t : ZMod (p ^ b),
      F (isUnit_add_p_pow_mul hp ha (by omega : 1 ≤ a + b) y₀ t.val).unit := by
  have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
  rw [← Fintype.sum_prod_type']; symm
  refine Fintype.sum_bijective (fun q : (ZMod (p ^ a))ˣ × ZMod (p ^ b) =>
      (isUnit_add_p_pow_mul hp ha (by omega : 1 ≤ a + b) q.1 q.2.val).unit) ⟨?_, ?_⟩ _ _ (fun _ => rfl)
  · intro ⟨y₁, t₁⟩ ⟨y₂, t₂⟩ heq
    have hlt1 : y₁.val.val + p ^ a * t₁.val < p ^ (a + b) := by rw [pow_add]; nlinarith [ZMod.val_lt y₁.val, ZMod.val_lt t₁]
    have hlt2 : y₂.val.val + p ^ a * t₂.val < p ^ (a + b) := by rw [pow_add]; nlinarith [ZMod.val_lt y₂.val, ZMod.val_lt t₂]
    have hv := congrArg (fun u : (ZMod (p ^ (a + b)))ˣ => u.val.val) heq
    dsimp only at hv; rw [IsUnit.unit_spec, IsUnit.unit_spec, ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    have hy : y₁.val.val = y₂.val.val := by
      have h1 := congrArg (· % p ^ a) hv
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (ZMod.val_lt y₁.val), Nat.mod_eq_of_lt (ZMod.val_lt y₂.val)] at h1
    exact Prod.ext (Units.ext (ZMod.val_injective _ hy))
      (ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hpa_pos (by linarith [hv, hy])))
  · intro y
    have hy_lt : y.val.val < p ^ a * p ^ b := by rw [← pow_add]; exact ZMod.val_lt y.val
    have hmod_u : IsUnit ((y.val.val % p ^ a : ℕ) : ZMod (p ^ a)) := by
      have hcop := (Nat.coprime_pow_right_iff (by omega) _ _).mp
        ((ZMod.isUnit_iff_coprime y.val.val (p ^ (a + b))).mp (by rw [ZMod.natCast_zmod_val]; exact y.isUnit))
      refine (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_pow_right_iff (by omega) _ _).mpr ?_)
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]; intro hd
      exact (hp.coprime_iff_not_dvd.mp hcop.symm)
        (by rw [← Nat.div_add_mod y.val.val (p ^ a)]; exact dvd_add ((dvd_pow_self p (by omega)).trans (dvd_mul_right _ _)) hd)
    refine ⟨⟨hmod_u.unit, ((y.val.val / p ^ a : ℕ) : ZMod (p ^ b))⟩, Units.ext ?_⟩
    rw [IsUnit.unit_spec, IsUnit.unit_spec, ZMod.val_natCast_of_lt (Nat.mod_lt _ hpa_pos),
      ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul hy_lt),
      show y.val.val % p ^ a + p ^ a * (y.val.val / p ^ a) = y.val.val by rw [add_comm]; exact Nat.div_add_mod _ _,
      ZMod.natCast_zmod_val]

/-- **5-line elementary proof of `|G_p(κ)|² = p` for odd prime `p` and `κ ≠ 0` (zero QR).** -/
theorem quad_gauss_sum_norm_sq {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p % 2 = 1)
    {κ : ZMod p} (hκ : κ ≠ 0) : ‖∑ s : ZMod p, ZMod.stdAddChar (κ * s ^ 2)‖ ^ 2 = (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  refine Complex.ofReal_injective ?_
  rw [show ((‖∑ s : ZMod p, ZMod.stdAddChar (κ * s ^ 2)‖ ^ 2 : ℝ) : ℂ) =
      (∑ s : ZMod p, ZMod.stdAddChar (κ * s ^ 2)) * star (∑ u : ZMod p, ZMod.stdAddChar (κ * u ^ 2)) by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq], star_sum, Finset.sum_mul]
  have hexp : ∑ s : ZMod p, ZMod.stdAddChar (κ * s ^ 2) * ∑ u : ZMod p, star (ZMod.stdAddChar (κ * u ^ 2)) =
      ∑ d : ZMod p, ZMod.stdAddChar (κ * d ^ 2) * ∑ u : ZMod p, ZMod.stdAddChar ((2 * κ * d) * u) := by
    calc _ = ∑ u : ZMod p, ∑ s : ZMod p, ZMod.stdAddChar (κ * (s ^ 2 - u ^ 2)) := by
            simp_rw [Finset.mul_sum, star_stdAddChar, ← AddChar.map_add_eq_mul,
              show ∀ s u : ZMod p, κ * s ^ 2 + -(κ * u ^ 2) = κ * (s ^ 2 - u ^ 2) from fun _ _ => by ring]
            exact Finset.sum_comm
      _ = ∑ u : ZMod p, ∑ d : ZMod p, ZMod.stdAddChar (κ * d ^ 2) * ZMod.stdAddChar ((2 * κ * d) * u) :=
            Finset.sum_congr rfl fun u _ => Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun s => by
              dsimp only [Equiv.coe_addRight]; rw [← AddChar.map_add_eq_mul]; congr 1; ring
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  have h2_ne : (2 : ZMod p) ≠ 0 := fun h => by
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h); have := hp.two_le; omega
  rw [hexp, Finset.sum_eq_single (0 : ZMod p) (fun d _ hd => by
    rw [stdAddChar_sum_eq_ite, ite_eq_right (mul_ne_zero (mul_ne_zero h2_ne hκ) hd), mul_zero])
    (fun h => absurd (Finset.mem_univ 0) h)]; simp

lemma char_add_p_pow_mul {p a b n : ℕ} (hn_eq : a + b = n) [NeZero (p ^ b)] [NeZero (p ^ n)]
    {η : DirichletCharacter ℂ (p ^ n)} {u : ℕ}
    (hu : ∀ z : ZMod (p ^ b), η ((1 + p ^ a * z.val : ℕ) : ZMod (p ^ n)) =
      ZMod.stdAddChar (((u : ℤ) * z.val : ℤ) : ZMod (p ^ b)))
    (v : (ZMod (p ^ n))ˣ) (v₀ : ZMod (p ^ b)) (hvv₀ : (v.val.val : ZMod (p ^ b)) * v₀ = 1) (t : ZMod (p ^ b)) :
    η ((v.val.val + p ^ a * t.val : ℕ) : ZMod (p ^ n)) =
      η (v : ZMod (p ^ n)) * ZMod.stdAddChar ((u : ZMod (p ^ b)) * v₀ * t) := by
  set z : ZMod (p ^ b) := v₀ * t
  have hv_inv : ((v⁻¹ : (ZMod (p ^ n))ˣ).val.val : ZMod (p ^ b)) = v₀ := by
    have h1 := congrArg (ZMod.castHom (pow_dvd_pow p (by omega : b ≤ n)) (ZMod (p ^ b)))
      (show (v : ZMod (p ^ n)) * ((v⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) = 1 by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    rw [map_mul, map_one, castHom_val_natCast, castHom_val_natCast] at h1
    exact (isUnit_iff_exists_inv.mpr ⟨v₀, hvv₀⟩).mul_left_cancel (h1.trans hvv₀.symm)
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((z.val : ℤ) - (v⁻¹ : (ZMod (p ^ n))ˣ).val.val * t.val) (p ^ b)).mp
    (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, hv_inv]; simp [z])
  have hz_eq : ((p ^ a * z.val : ℕ) : ZMod (p ^ n)) = (p : ZMod (p ^ n)) ^ a * (((v⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * (t.val : ZMod (p ^ n))) := by
    have hsp : ((p ^ n : ℕ) : ℤ) = (p : ℤ) ^ a * ((p ^ b : ℕ) : ℤ) := by rw [← hn_eq, pow_add]; push_cast; rfl
    have h := zmod_cast_eq_of_sub_eq_mul_pow (N := p ^ n)
      (x := (p : ℤ) ^ a * (z.val : ℤ)) (y := (p : ℤ) ^ a * ((v⁻¹ : (ZMod (p ^ n))ˣ).val.val * t.val)) (q := q)
      (by rw [hsp]; linear_combination (p : ℤ) ^ a * hq)
    simpa [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val, Nat.cast_mul, Nat.cast_pow, mul_assoc] using h
  have hfac : ((v.val.val + p ^ a * t.val : ℕ) : ZMod (p ^ n)) = (v : ZMod (p ^ n)) * ((1 + p ^ a * z.val : ℕ) : ZMod (p ^ n)) := by
    push_cast; rw [ZMod.natCast_zmod_val, show (p : ZMod (p ^ n)) ^ a * (z.val : ZMod (p ^ n)) =
      (p : ZMod (p ^ n)) ^ a * (((v⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * (t.val : ZMod (p ^ n))) by
        simpa [Nat.cast_mul, Nat.cast_pow] using hz_eq, mul_add, mul_one, ← mul_assoc (v : ZMod (p ^ n)),
      mul_comm (v : ZMod (p ^ n)) _, mul_assoc, ← mul_assoc (v : ZMod (p ^ n)) _, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rw [hfac, map_mul, hu z]; congr 2; rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]; dsimp [z]; ring

lemma isUnit_sub_p_mul {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) [NeZero (p ^ k)]
    (aχ : (ZMod (p ^ k))ˣ) (aψ : ℕ) : IsUnit (((aχ.val.val : ℤ) - (p : ℤ) * aψ : ℤ) : ZMod (p ^ k)) :=
  isUnit_intCast_prime_pow hp fun hd => by
    have hpa : (p : ℤ) ∣ (aχ.val.val : ℤ) := by simpa using dvd_add hd (dvd_mul_right (p : ℤ) aψ)
    have hcop := (Nat.coprime_pow_right_iff (by omega) _ _).mp
      ((ZMod.isUnit_iff_coprime aχ.val.val (p ^ k)).mp (by rw [ZMod.natCast_zmod_val]; exact aχ.isUnit))
    exact (hp.coprime_iff_not_dvd.mp hcop.symm) (by exact_mod_cast hpa)

/-! ## 3. Exact 3-Case Flat Isometry: `M = 2`, Odd `M = 2k + 1 ≥ 3`, Even `M = 2k ≥ 4` -/

/-- **Case 1 (`m = 1`, `M = 2`):** `‖S(χ, ψ)‖² = p` via Mathlib `gaussSum_mul_gaussSum_eq_card`. -/
theorem norm_transferSum_M2 {p : ℕ} [NeZero p] {c : ℤ} (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c))
    {χ : DirichletCharacter ℂ (p ^ 2)} (hχ : χ.IsPrimitive) {ψ : DirichletCharacter ℂ (p ^ 1)} (hψ : ψ ≠ 1) :
    ‖transferSum p c 1 hp hc χ ψ‖ ^ 2 = (p : ℝ) := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.pos.ne'⟩; have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.pos.ne'⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨aχ, haχ⟩ := extract_lin_addChar (p := p) (a := 1) (b := 1) (n := 2) hp le_rfl (by decide) (by decide) hχ
  let cu : (ZMod (p ^ 2))ˣ := (isUnit_intCast_prime_pow (p := p) (m := 2) (c := c) hp hc).unit
  let cp1 : (ZMod (p ^ 1))ˣ := (isUnit_intCast_prime_pow (p := p) (m := 1) (c := c) hp hc).unit
  let toP : (ZMod (p ^ 1))ˣ →* (ZMod p)ˣ := Units.map (ZMod.castHom (by simp : p ∣ p ^ 1) (ZMod p)).toMonoidHom
  let shiftU : (ZMod p)ˣ := -(toP aχ * (toP cp1)⁻¹)
  let ψ1 : DirichletCharacter ℂ p := DirichletCharacter.changeLevel (by simp : p ^ 1 ∣ p) ψ
  have hcast_u : ∀ u : (ZMod (p ^ 1))ˣ, (u.val.val : ZMod p) = (toP u : ZMod p) := fun u =>
    (castHom_val_natCast (by simp : p ∣ p ^ 1) u.val).symm
  have hψ1_val : ∀ y : (ZMod (p ^ 1))ˣ, ψ1 (y.val.val : ZMod p) = ψ (y : ZMod (p ^ 1)) := fun y => by
    have hyu : IsUnit (y.val.val : ZMod p) := (hcast_u y) ▸ (toP y).isUnit
    have h' := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ (by simp : p ^ 1 ∣ p) hyu.unit
    change ψ1 (hyu.unit : ZMod p) = ψ (ZMod.cast (hyu.unit : ZMod p) : ZMod (p ^ 1)) at h'
    rw [hyu.unit_spec, ZMod.cast_natCast (by simp : p ^ 1 ∣ p), ZMod.natCast_zmod_val] at h'; exact h'
  have hψ1_ne : ψ1 ≠ 1 := fun h1 => hψ <| by
    ext z; by_cases hz : IsUnit (z : ZMod (p ^ 1))
    · rw [← hz.unit_spec, ← hψ1_val hz.unit, h1, MulChar.one_apply ((hcast_u hz.unit) ▸ (toP hz.unit).isUnit), MulChar.one_apply hz.unit.isUnit]
    · rw [MulChar.map_nonunit ψ hz, MulChar.map_nonunit 1 hz]
  have hcongr : ∀ y : (ZMod (p ^ 1))ˣ, χ (ecEmbed p c 1 hp hc y : ZMod (p ^ 2)) =
      χ (cu : ZMod (p ^ 2)) * ZMod.stdAddChar ((toP aχ : ZMod p) * (((toP cp1)⁻¹ : (ZMod p)ˣ) : ZMod p) * (y.val.val : ZMod p)) := fun y => by
    let t : ZMod (p ^ 1) := (cp1⁻¹ : (ZMod (p ^ 1))ˣ) * y.val
    have htv : (t.val : ZMod p) = (((toP cp1)⁻¹ : (ZMod p)ˣ) : ZMod p) * (y.val.val : ZMod p) := by
      have h1 : (t.val : ZMod p) = (toP (cp1⁻¹ * y) : ZMod p) := (castHom_val_natCast (by simp : p ∣ p ^ 1) t).symm
      rw [h1, map_mul, map_inv, Units.val_mul, ← hcast_u y]
    have hct : (c : ZMod p) * (t.val : ZMod p) = (y.val.val : ZMod p) := by
      rw [htv, show (c : ZMod p) = (toP cp1 : ZMod p) by change _ = ZMod.castHom (by simp : p ∣ p ^ 1) (ZMod p) (c : ZMod (p ^ 1)); simp,
        ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (c * (t.val : ℤ) - y.val.val) p).mp
      (by rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hct, sub_self])
    have hfac : ((ecEmbed p c 1 hp hc y : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) = (cu : ZMod (p ^ 2)) * ((1 + p ^ 1 * t.val : ℕ) : ZMod (p ^ 2)) := by
      rw [ecEmbed_val, IsUnit.unit_spec]; simpa [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast, pow_one] using
        zmod_cast_eq_of_sub_eq_mul_pow (N := p ^ 2) (x := c + (p : ℤ) * y.val.val) (y := c * (1 + (p : ℤ) * t.val)) (q := -q)
          (by push_cast; linear_combination -(p : ℤ) * hq)
    rw [hfac, map_mul, haχ t]
    have h1' : ZMod.stdAddChar ((aχ : ZMod (p ^ 1)) * t) = ZMod.stdAddChar (((aχ.val.val : ℤ) * t.val : ℤ) : ZMod p) := by
      rw [show (aχ : ZMod (p ^ 1)) * t = (((aχ.val.val : ℤ) * t.val : ℤ) : ZMod (p ^ 1)) by
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val],
        ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]; push_cast; simp [pow_one]
    rw [h1', Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hcast_u aχ, htv]; congr 1; ring
  have hbij : ∑ y : (ZMod (p ^ 1))ˣ, ψ (y : ZMod (p ^ 1)) * ZMod.stdAddChar ((shiftU : ZMod p) * (y.val.val : ZMod p)) =
      ∑ x : ZMod p, ψ1 x * (ZMod.stdAddChar.mulShift (shiftU : ZMod p)) x := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x : ZMod p => IsUnit x))
      (fun x _ hx => by rw [MulChar.map_nonunit ψ1 (fun hu => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)), zero_mul])]
    exact Finset.sum_nbij (fun (y : (ZMod (p ^ 1))ˣ) => (y.val.val : ZMod p))
      (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcast_u y) ▸ (toP y).isUnit⟩)
      (fun y₁ _ y₂ _ heq => Units.ext (ZMod.val_injective (p ^ 1) (by
        have h := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt (by simpa [pow_one] using ZMod.val_lt y₁.val),
          ZMod.val_natCast_of_lt (by simpa [pow_one] using ZMod.val_lt y₂.val)] at h)))
      (fun x hx => by
        have hu1 : IsUnit (x.val : ZMod (p ^ 1)) := (ZMod.isUnit_iff_coprime _ _).mpr
          (by rw [pow_one]; exact (ZMod.isUnit_iff_coprime x.val p).mp (by rw [ZMod.natCast_zmod_val]; exact (Finset.mem_filter.mp hx).2))
        exact ⟨hu1.unit, Finset.mem_univ _, by dsimp only; rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt (by rw [pow_one]; exact ZMod.val_lt x), ZMod.natCast_zmod_val]⟩)
      (fun y _ => by rw [AddChar.mulShift_apply, hψ1_val y])
  have hsum_eq : transferSum p c 1 hp hc χ ψ =
      star (χ (cu : ZMod (p ^ 2))) * gaussSum (ψ1 : MulChar (ZMod p) ℂ) (ZMod.stdAddChar.mulShift (shiftU : ZMod p)) := by
    unfold transferSum gaussSum; rw [← hbij, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [hcongr y, star_mul', star_stdAddChar]
    have hneg : -((toP aχ : ZMod p) * (((toP cp1)⁻¹ : (ZMod p)ˣ) : ZMod p) * (y.val.val : ZMod p)) = (shiftU : ZMod p) * (y.val.val : ZMod p) := by
      change _ = ((-(toP aχ * (toP cp1)⁻¹) : (ZMod p)ˣ) : ZMod p) * _; rw [Units.val_neg, Units.val_mul]; ring
    rw [hneg]; ring
  have hgs_sq : ‖gaussSum (ψ1 : MulChar (ZMod p) ℂ) (ZMod.stdAddChar (N := p))‖ ^ 2 = (p : ℝ) := by
    refine Complex.ofReal_injective ?_
    rw [show ((‖gaussSum (ψ1 : MulChar (ZMod p) ℂ) (ZMod.stdAddChar (N := p))‖ ^ 2 : ℝ) : ℂ) =
        gaussSum (ψ1 : MulChar (ZMod p) ℂ) ZMod.stdAddChar * star (gaussSum (ψ1 : MulChar (ZMod p) ℂ) ZMod.stdAddChar) by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
    have hstar : star (gaussSum (ψ1 : MulChar (ZMod p) ℂ) (ZMod.stdAddChar (N := p))) =
        gaussSum (ψ1⁻¹ : MulChar (ZMod p) ℂ) (ZMod.stdAddChar (N := p))⁻¹ := by
      unfold gaussSum; rw [star_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [star_mul', star_stdAddChar, ← AddChar.inv_apply]
      by_cases hx : IsUnit x
      · rw [← hx.unit_spec, star_char_eq_inv_char, mul_comm]
      · rw [MulChar.map_nonunit ψ1 hx, MulChar.map_nonunit ψ1⁻¹ hx, star_zero, zero_mul]
    rw [hstar, gaussSum_mul_gaussSum_eq_card hψ1_ne (ZMod.isPrimitive_stdAddChar p), ZMod.card]; norm_cast
  rw [hsum_eq, norm_mul, norm_star, norm_char_unit_eq_one, one_mul,
    gaussSum_mulShift_eq (ψ1 : MulChar (ZMod p) ℂ) ZMod.stdAddChar shiftU, norm_mul,
    show ‖(ψ1⁻¹) (shiftU : ZMod p)‖ = 1 by rw [← star_char_eq_inv_char, norm_star, norm_char_unit_eq_one], one_mul, hgs_sq]

/-- **Shared linear elimination theorem** for Case 2 (`b = k`) and Case 3 (`b = k - 1`). -/
theorem transferSum_linear_elim {p k b : ℕ} {c : ℤ} (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c))
    (hk : 1 ≤ k) (hb : 1 ≤ b) (hbk : b ≤ k)
    [NeZero (p ^ b)] [NeZero (p ^ k)] [NeZero (p ^ (k + b))] [NeZero (p ^ (k + b + 1))]
    (χ : DirichletCharacter ℂ (p ^ (k + b + 1))) (ψ : DirichletCharacter ℂ (p ^ (k + b))) (aχ aψ : ℕ)
    (hψ_lin : ∀ z : ZMod (p ^ b), ψ ((1 + p ^ k * z.val : ℕ) : ZMod (p ^ (k + b))) =
      ZMod.stdAddChar (((aψ : ℤ) * z.val : ℤ) : ZMod (p ^ b)))
    (hχ_lin : ∀ z : ZMod (p ^ b), χ ((1 + p ^ (k + 1) * z.val : ℕ) : ZMod (p ^ (k + b + 1))) =
      ZMod.stdAddChar (((aχ : ℤ) * z.val : ℤ) : ZMod (p ^ b))) :
    transferSum p c (k + b) hp hc χ ψ =
      ((p ^ b : ℕ) : ℂ) * ∑ y₀ ∈ Finset.univ.filter (fun y₀ : (ZMod (p ^ k))ˣ =>
        (((aχ : ℤ) - (p : ℤ) * aψ) * y₀.val.val - c * aψ : ZMod (p ^ b)) = 0),
        let y := (isUnit_add_p_pow_mul hp hk (by omega : 1 ≤ k + b) y₀ 0).unit
        ψ (y : ZMod (p ^ (k + b))) * star (χ (ecEmbed p c (k + b) hp hc y : ZMod (p ^ (k + b + 1)))) := by
  have hfiber : ∀ y₀ : (ZMod (p ^ k))ˣ,
      let y := (isUnit_add_p_pow_mul hp hk (by omega : 1 ≤ k + b) y₀ 0).unit
      ∑ t : ZMod (p ^ b), ψ ((isUnit_add_p_pow_mul hp hk (by omega : 1 ≤ k + b) y₀ t.val).unit : ZMod (p ^ (k + b))) *
        star (χ (ecEmbed p c (k + b) hp hc (isUnit_add_p_pow_mul hp hk (by omega : 1 ≤ k + b) y₀ t.val).unit : ZMod (p ^ (k + b + 1)))) =
      if (((aχ : ℤ) - (p : ℤ) * aψ) * y₀.val.val - c * aψ : ZMod (p ^ b)) = 0 then
        ((p ^ b : ℕ) : ℂ) * (ψ (y : ZMod (p ^ (k + b))) * star (χ (ecEmbed p c (k + b) hp hc y : ZMod (p ^ (k + b + 1)))))
      else 0 := fun y₀ => by
    set y := (isUnit_add_p_pow_mul hp hk (by omega : 1 ≤ k + b) y₀ 0).unit
    set cy := ecEmbed p c (k + b) hp hc y
    have hy_val : y.val.val = y₀.val.val := by
      have hlt : y₀.val.val < p ^ (k + b) := lt_of_lt_of_le (ZMod.val_lt y₀.val) (Nat.pow_le_pow_right hp.pos (by omega))
      rw [show y.val = ((y₀.val.val + p ^ k * 0 : ℕ) : ZMod (p ^ (k + b))) from IsUnit.unit_spec _, mul_zero, add_zero, ZMod.val_natCast_of_lt hlt]
    have hcy_u : IsUnit ((c + (p : ℤ) * y₀.val.val : ℤ) : ZMod (p ^ b)) :=
      isUnit_intCast_prime_pow hp fun hd => hc (by simpa using dvd_sub hd (dvd_mul_right (p : ℤ) y₀.val.val))
    have hy₀_u : IsUnit (y₀.val.val : ZMod (p ^ b)) := isUnit_val_mod_pow hp hk hb y₀
    set v₀ := ((hy₀_u.unit⁻¹ : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)); set w₀ := ((hcy_u.unit⁻¹ : (ZMod (p ^ b))ˣ) : ZMod (p ^ b))
    have hv_spec : (y.val.val : ZMod (p ^ b)) * v₀ = 1 := hy_val ▸ unit_mul_inv_val_eq_one hy₀_u
    have hw_spec : (cy.val.val : ZMod (p ^ b)) * w₀ = 1 := by
      rw [ecEmbed_val_cast_eq hp hc (by omega : b ≤ k + b + 1) y, hy_val]; exact unit_mul_inv_val_eq_one hcy_u
    have hcoeff_iff : ((aψ : ZMod (p ^ b)) * v₀ - (aχ : ZMod (p ^ b)) * w₀ = 0) ↔
        (((aχ : ℤ) - (p : ℤ) * aψ) * y₀.val.val - c * aψ : ZMod (p ^ b)) = 0 := by
      have h1 := unit_mul_inv_val_eq_one hy₀_u; have h2 := unit_mul_inv_val_eq_one hcy_u
      change (y₀.val.val : ZMod (p ^ b)) * v₀ = 1 at h1
      change ((c + (p : ℤ) * y₀.val.val : ℤ) : ZMod (p ^ b)) * w₀ = 1 at h2
      have hprod : (y₀.val.val : ZMod (p ^ b)) * ((c + (p : ℤ) * y₀.val.val : ℤ) : ZMod (p ^ b)) *
          ((aψ : ZMod (p ^ b)) * v₀ - (aχ : ZMod (p ^ b)) * w₀) =
          -(((aχ : ℤ) - (p : ℤ) * aψ) * y₀.val.val - c * aψ : ZMod (p ^ b)) := by
        push_cast at h2 ⊢; linear_combination (aψ : ZMod (p ^ b)) * ((c : ZMod (p ^ b)) + (p : ZMod (p ^ b)) * y₀.val.val) * h1 -
          (aχ : ZMod (p ^ b)) * (y₀.val.val : ZMod (p ^ b)) * h2
      exact ⟨fun h => by rw [h, mul_zero] at hprod; exact neg_eq_zero.mp hprod.symm,
        fun h => by rw [h, neg_zero] at hprod; exact (hy₀_u.mul hcy_u).mul_left_cancel (hprod.trans (mul_zero _).symm)⟩
    have hsum_t : ∑ t : ZMod (p ^ b),
        ψ ((isUnit_add_p_pow_mul hp hk (by omega : 1 ≤ k + b) y₀ t.val).unit : ZMod (p ^ (k + b))) *
        star (χ (ecEmbed p c (k + b) hp hc (isUnit_add_p_pow_mul hp hk (by omega : 1 ≤ k + b) y₀ t.val).unit : ZMod (p ^ (k + b + 1)))) =
        (ψ (y : ZMod (p ^ (k + b))) * star (χ (cy : ZMod (p ^ (k + b + 1))))) *
          ∑ t : ZMod (p ^ b), ZMod.stdAddChar (((aψ : ZMod (p ^ b)) * v₀ - (aχ : ZMod (p ^ b)) * w₀) * t) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      have hcy_eq : ((ecEmbed p c (k + b) hp hc (isUnit_add_p_pow_mul hp hk (by omega : 1 ≤ k + b) y₀ t.val).unit : (ZMod (p ^ (k + b + 1)))ˣ) : ZMod (p ^ (k + b + 1))) =
          ((cy.val.val + p ^ (k + 1) * t.val : ℕ) : ZMod (p ^ (k + b + 1))) := by
        have hlt : y₀.val.val + p ^ k * t.val < p ^ (k + b) := by rw [pow_add]; nlinarith [ZMod.val_lt y₀.val, ZMod.val_lt t]
        have h0 : (cy.val.val : ZMod (p ^ (k + b + 1))) = ((c + (p : ℤ) * y₀.val.val : ℤ) : ZMod (p ^ (k + b + 1))) := by
          rw [ZMod.natCast_zmod_val, ecEmbed_val, hy_val]
        rw [ecEmbed_val, show (isUnit_add_p_pow_mul hp hk (by omega : 1 ≤ k + b) y₀ t.val).unit.val.val = y₀.val.val + p ^ k * t.val by
          rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt hlt]]; push_cast; rw [h0]; push_cast; rw [pow_succ]; ring
      rw [show ((isUnit_add_p_pow_mul hp hk (by omega : 1 ≤ k + b) y₀ t.val).unit : ZMod (p ^ (k + b))) =
          ((y.val.val + p ^ k * t.val : ℕ) : ZMod (p ^ (k + b))) by rw [IsUnit.unit_spec, hy_val],
        hcy_eq, char_add_p_pow_mul rfl hψ_lin y v₀ hv_spec t,
        char_add_p_pow_mul (by omega : k + 1 + b = k + b + 1) hχ_lin cy w₀ hw_spec t, star_mul', star_stdAddChar]
      calc _ = (ψ (y : ZMod (p ^ (k + b))) * star (χ (cy : ZMod (p ^ (k + b + 1))))) *
            (ZMod.stdAddChar ((aψ : ZMod (p ^ b)) * v₀ * t) * ZMod.stdAddChar (-((aχ : ZMod (p ^ b)) * w₀ * t))) := by ring
        _ = _ := by rw [← AddChar.map_add_eq_mul]; congr 2; ring
    rw [hsum_t, stdAddChar_sum_eq_ite]; simp only [hcoeff_iff]; split_ifs <;> ring
  unfold transferSum; rw [sum_units_decomp hp hk]; simp_rw [hfiber, ← Finset.sum_filter, ← Finset.mul_sum]

/-- **Case 2 (`m = k + k`, `k ≥ 1`, odd `M = 2k + 1 ≥ 3`):** single unit root, zero Gauss sum. -/
theorem norm_transferSum_odd_M {p k : ℕ} {c : ℤ} (hp : p.Prime) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k)
    [NeZero (p ^ (k + k))] [NeZero (p ^ (k + k + 1))]
    {χ : DirichletCharacter ℂ (p ^ (k + k + 1))} (hχ : χ.IsPrimitive)
    {ψ : DirichletCharacter ℂ (p ^ (k + k))} (hψ : ψ.IsPrimitive) :
    ‖transferSum p c (k + k) hp hc χ ψ‖ ^ 2 = (p : ℝ) ^ (k + k) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.pos.ne'⟩
  obtain ⟨aψ, haψ⟩ := extract_lin_addChar (p := p) (a := k) (b := k) (n := k + k) hp hk rfl (by omega) hψ
  obtain ⟨aχ, haχ⟩ := extract_lin_addChar (p := p) (a := k + 1) (b := k) (n := k + k + 1) hp hk (by omega) (by omega) hχ
  have hred := transferSum_linear_elim hp hc hk hk le_rfl χ ψ aχ.val.val aψ.val.val
    (fun z => by rw [haψ]; congr 1; rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])
    (fun z => by rw [haχ]; congr 1; rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])
  have hcu := isUnit_intCast_prime_pow (p := p) (m := k) (c := c) hp hc
  have hcoeff := isUnit_sub_p_mul hp hk aχ aψ.val.val
  set cu := hcu.unit; set co := hcoeff.unit
  have hcu_s : (cu : ZMod (p ^ k)) = (c : ZMod (p ^ k)) := hcu.unit_spec
  have hco_s : (co : ZMod (p ^ k)) = (((aχ.val.val : ℤ) - (p : ℤ) * aψ.val.val : ℤ) : ZMod (p ^ k)) := hcoeff.unit_spec
  let ystar : (ZMod (p ^ k))ˣ := cu * aψ * co⁻¹
  have hfilt : Finset.univ.filter (fun y₀ : (ZMod (p ^ k))ˣ =>
      (((aχ.val.val : ℤ) - (p : ℤ) * aψ.val.val) * y₀.val.val - c * aψ.val.val : ZMod (p ^ k)) = 0) = {ystar} := by
    ext y₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hmul : (co : ZMod (p ^ k)) * (y₀ : ZMod (p ^ k)) = (cu : ZMod (p ^ k)) * (aψ : ZMod (p ^ k)) ↔ y₀ = ystar :=
      ⟨fun h => Units.ext <| by
        calc (y₀ : ZMod (p ^ k)) = ((co⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * ((co : ZMod (p ^ k)) * (y₀ : ZMod (p ^ k))) := by
              rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          _ = ((co⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * ((cu : ZMod (p ^ k)) * (aψ : ZMod (p ^ k))) := by rw [h]
          _ = (ystar : ZMod (p ^ k)) := by change _ = (cu : ZMod (p ^ k)) * (aψ : ZMod (p ^ k)) * ((co⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)); ring,
       fun h => by subst h; change (co : ZMod (p ^ k)) * ((cu : ZMod (p ^ k)) * (aψ : ZMod (p ^ k)) * ((co⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) = _
                   rw [show (co : ZMod (p ^ k)) * ((cu : ZMod (p ^ k)) * (aψ : ZMod (p ^ k)) * ((co⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) =
                     ((co : ZMod (p ^ k)) * ((co⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) * ((cu : ZMod (p ^ k)) * (aψ : ZMod (p ^ k))) by ring,
                     ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩
    rw [← hmul, hco_s, hcu_s]; push_cast; simp only [ZMod.natCast_zmod_val, sub_eq_zero]
  rw [hred, hfilt, Finset.sum_singleton, norm_mul, norm_mul, Complex.norm_natCast,
    norm_char_unit_eq_one, norm_star, norm_char_unit_eq_one, mul_one, mul_one]
  rw [show ((p ^ k : ℕ) : ℝ) ^ 2 = ((p : ℝ) ^ (k + k)) by push_cast; rw [← pow_mul, show k * 2 = k + k by omega]]

end

end CollatzAnalytic.PadicMellinFlatIsometryAuxBase

/- APAF Bioinformatics | PadicMellinFlatIsometryAuxBase.lean | Approved | 2026-12-29 -/
