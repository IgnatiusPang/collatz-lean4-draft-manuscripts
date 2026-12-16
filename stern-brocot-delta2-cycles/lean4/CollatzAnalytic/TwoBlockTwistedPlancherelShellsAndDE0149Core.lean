/-
Exact ZMod N addGroupConv Plancherel Factorisation, Unit-Twist Dilation,
2-Adic Valuation Frequency Shells, and DE-0149 Fourier Complementarity (#448)
-/

import CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
import CollatzAnalytic.Section6ZModFourier

namespace CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore

/-- Pushforward of `g : ZMod N → ℝ` along multiplication by a unit `γ : (ZMod N)ˣ`:
`(unitTwistPush γ g) (γ * y) = g y`. -/
def unitTwistPush {N : ℕ} (γ : (ZMod N)ˣ) (g : ZMod N → ℝ) (z : ZMod N) : ℝ :=
  g ((γ⁻¹ : (ZMod N)ˣ) * z)

/-- `2`-adic valuation shell `{ξ ∈ ZMod (2 ^ M) | ξ ≠ 0 ∧ v₂(ξ.val) = v}`. -/
def twoAdicFreqShell (M v : ℕ) : Finset (ZMod (2 ^ M)) :=
  Finset.univ.filter (fun ξ => ξ ≠ 0 ∧ padicValNat 2 ξ.val = v)

private lemma zmodFT_zero_freq {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    zmodFT N f 0 = (∑ w : ZMod N, (f w : ℂ)) := by
  unfold zmodFT
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [zero_mul, stdChar_zero, mul_one]

/-- **Convolution-to-Product Identity (`0` Premises):**
On `ZMod N` (`1 ≤ N`), `zmodFT N (addGroupConv f g) ξ = zmodFT N f ξ * zmodFT N g ξ`. -/
theorem zmodFT_addGroupConv {N : ℕ} [NeZero N] (_hN : 1 ≤ N) (f g : ZMod N → ℝ) (ξ : ZMod N) :
    zmodFT N (addGroupConv f g) ξ = zmodFT N f ξ * zmodFT N g ξ := by
  unfold zmodFT addGroupConv
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner :
      ∑ y : ZMod N, ∑ x : ZMod N, (f y : ℂ) * (g (x - y) : ℂ) * stdChar N (ξ * x) =
        ∑ y : ZMod N, ((f y : ℂ) * stdChar N (ξ * y)) *
          ∑ z : ZMod N, (g z : ℂ) * stdChar N (ξ * z) := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hshift :
        ∑ x : ZMod N, (f y : ℂ) * (g (x - y) : ℂ) * stdChar N (ξ * x) =
          ∑ z : ZMod N, (f y : ℂ) * (g z : ℂ) * stdChar N (ξ * (z + y)) := by
      refine Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => ?_)
      simp only [Equiv.subRight_apply, sub_add_cancel]
    rw [hshift, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hmul_char : stdChar N (ξ * (z + y)) = stdChar N (ξ * z) * stdChar N (ξ * y) := by
      rw [mul_add, stdChar_add]
    rw [hmul_char]
    ring
  rw [hinner, ← Finset.sum_mul]

/-- **Exact `addGroupConv` Plancherel DC + AC Factorisation (`0` Premises, Bypassing `DE-0147`):**
Recovers the exact quasi-uniform DC term `(∑ f)^2 (∑ g)^2 / N` plus the orthogonal AC
Fourier energy `(1 / N) ∑_{ξ ≠ 0} ‖zmodFT N f ξ‖^2 ‖zmodFT N g ξ‖^2`. -/
theorem zmod_addGroupConv_plancherel_dc_ac_identity {N : ℕ} [NeZero N] (hN : 1 ≤ N)
    (f g : ZMod N → ℝ) :
    ∑ x : ZMod N, addGroupConv f g x ^ 2 =
      (1 / (N : ℝ)) * (∑ x : ZMod N, f x) ^ 2 * (∑ x : ZMod N, g x) ^ 2 +
        (1 / (N : ℝ)) * ∑ ξ ∈ Finset.univ.erase (0 : ZMod N),
          ‖zmodFT N f ξ‖ ^ 2 * ‖zmodFT N g ξ‖ ^ 2 := by
  have hpars := parseval_zmodFT N hN (addGroupConv f g)
  have hconv_sum :
      ∑ ξ : ZMod N, ‖zmodFT N (addGroupConv f g) ξ‖ ^ 2 =
        (∑ x : ZMod N, f x) ^ 2 * (∑ x : ZMod N, g x) ^ 2 +
          ∑ ξ ∈ Finset.univ.erase (0 : ZMod N), ‖zmodFT N f ξ‖ ^ 2 * ‖zmodFT N g ξ‖ ^ 2 := by
    have hrw :
        ∑ ξ : ZMod N, ‖zmodFT N (addGroupConv f g) ξ‖ ^ 2 =
          ∑ ξ : ZMod N, ‖zmodFT N f ξ‖ ^ 2 * ‖zmodFT N g ξ‖ ^ 2 := by
      refine Finset.sum_congr rfl (fun ξ _ => ?_)
      rw [zmodFT_addGroupConv hN, norm_mul, mul_pow]
    rw [hrw, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod N))]
    congr 1
    rw [zmodFT_zero_freq, zmodFT_zero_freq]
    have hnorm_sum : ∀ h : ZMod N → ℝ, ‖(∑ w : ZMod N, (h w : ℂ))‖ ^ 2 = (∑ w : ZMod N, h w) ^ 2 := by
      intro h
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm_sum f, hnorm_sum g]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  calc ∑ x : ZMod N, addGroupConv f g x ^ 2
      = ((N : ℝ) * ∑ x : ZMod N, addGroupConv f g x ^ 2) / (N : ℝ) := by field_simp
    _ = (∑ ξ : ZMod N, ‖zmodFT N (addGroupConv f g) ξ‖ ^ 2) / (N : ℝ) := by rw [hpars]
    _ = ((∑ x : ZMod N, f x) ^ 2 * (∑ x : ZMod N, g x) ^ 2 +
          ∑ ξ ∈ Finset.univ.erase (0 : ZMod N), ‖zmodFT N f ξ‖ ^ 2 * ‖zmodFT N g ξ‖ ^ 2) /
          (N : ℝ) := by rw [hconv_sum]
    _ = (1 / (N : ℝ)) * (∑ x : ZMod N, f x) ^ 2 * (∑ x : ZMod N, g x) ^ 2 +
          (1 / (N : ℝ)) * ∑ ξ ∈ Finset.univ.erase (0 : ZMod N),
            ‖zmodFT N f ξ‖ ^ 2 * ‖zmodFT N g ξ‖ ^ 2 := by ring

/-- **Unit-Twist Fourier Dilation (`0` Premises):**
Pushing `g` forward by a unit `γ : (ZMod N)ˣ` dilates the Fourier transform by `γ`:
`zmodFT N (unitTwistPush γ g) ξ = zmodFT N g (γ * ξ)` and preserves mass. -/
theorem zmodFT_unitTwistPush {N : ℕ} [NeZero N] (γ : (ZMod N)ˣ) (g : ZMod N → ℝ) (ξ : ZMod N) :
    (∑ z : ZMod N, unitTwistPush γ g z = ∑ y : ZMod N, g y) ∧
    zmodFT N (unitTwistPush γ g) ξ = zmodFT N g ((γ : ZMod N) * ξ) := by
  let e : ZMod N ≃ ZMod N :=
    { toFun := fun y => (γ : ZMod N) * y
      invFun := fun z => ((γ⁻¹ : (ZMod N)ˣ) : ZMod N) * z
      left_inv := fun y => by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun z => by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul] }
  refine ⟨?_, ?_⟩
  · refine Fintype.sum_equiv e.symm _ _ (fun z => ?_)
    rfl
  · unfold zmodFT unitTwistPush
    refine Fintype.sum_equiv e.symm _ _ (fun z => ?_)
    have hmul : ((γ : ZMod N) * ξ) * (((γ⁻¹ : (ZMod N)ˣ) : ZMod N) * z) = ξ * z := by
      calc ((γ : ZMod N) * ξ) * (((γ⁻¹ : (ZMod N)ˣ) : ZMod N) * z)
          = ((γ : ZMod N) * ((γ⁻¹ : (ZMod N)ˣ) : ZMod N)) * (ξ * z) := by ring
        _ = 1 * (ξ * z) := by simp
        _ = ξ * z := one_mul _
    change (g (((γ⁻¹ : (ZMod N)ˣ) : ZMod N) * z) : ℂ) * stdChar N (ξ * z) =
      (g (e.symm z) : ℂ) * stdChar N (((γ : ZMod N) * ξ) * e.symm z)
    have hsym : e.symm z = ((γ⁻¹ : (ZMod N)ˣ) : ZMod N) * z := rfl
    rw [hsym, hmul]

/-- **`2`-Adic Valuation Shell Partition (`0` Premises):**
`ZMod (2 ^ M) \ {0}` decomposes disjointly into `M` valuation shells `twoAdicFreqShell M v`
(`0 ≤ v < M`), splitting the AC Fourier energy additively across `v ∈ Finset.range M`. -/
theorem zmod_two_pow_nonzero_freq_shell_partition (M : ℕ) (_hM : 1 ≤ M)
    (F : ZMod (2 ^ M) → ℝ) :
    Set.PairwiseDisjoint (Finset.range M : Set ℕ) (twoAdicFreqShell M) ∧
    Finset.univ.erase (0 : ZMod (2 ^ M)) = (Finset.range M).biUnion (twoAdicFreqShell M) ∧
    ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ M)), F ξ =
      ∑ v ∈ Finset.range M, ∑ ξ ∈ twoAdicFreqShell M v, F ξ := by
  have : NeZero (2 ^ M) := ⟨by positivity⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) (twoAdicFreqShell M) := by
    intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ξ h1 h2
    simp only [twoAdicFreqShell, Finset.mem_filter] at h1 h2
    exact hne (h1.2.2.symm.trans h2.2.2)
  have hbi : Finset.univ.erase (0 : ZMod (2 ^ M)) = (Finset.range M).biUnion (twoAdicFreqShell M) := by
    ext ξ
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, Finset.mem_range,
      twoAdicFreqShell, Finset.mem_filter, true_and]
    constructor
    · intro hne
      refine ⟨padicValNat 2 ξ.val, ?_, hne, rfl⟩
      have hval_pos : 0 < ξ.val := by
        by_contra h0
        have hz : ξ.val = 0 := by omega
        exact hne (ZMod.val_injective (2 ^ M) (by simpa using hz))
      have hdvd : 2 ^ padicValNat 2 ξ.val ∣ ξ.val := by
        rw [Nat.padicValNat_def]
        exact pow_multiplicity_dvd 2 ξ.val
      have hle : 2 ^ padicValNat 2 ξ.val ≤ ξ.val := Nat.le_of_dvd hval_pos hdvd
      have hlt : 2 ^ padicValNat 2 ξ.val < 2 ^ M := lt_of_le_of_lt hle (ZMod.val_lt ξ)
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    · rintro ⟨v, _, hne, _⟩
      exact hne
  have hsum :
      ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ M)), F ξ =
        ∑ v ∈ Finset.range M, ∑ ξ ∈ twoAdicFreqShell M v, F ξ := by
    rw [hbi]
    exact Finset.sum_biUnion hdisj
  exact ⟨hdisj, hbi, hsum⟩

/-- **`DE-0149` Top-Shell Odd-Support Parity-Pinning (`0` Premises):**
For `1 ≤ M` and any `g : ZMod (2 ^ M) → ℝ` supported strictly on odd residues
(`z.val % 2 = 0 → g z = 0`), the top-shell frequency `ξTop = (2 ^ (M - 1) : ZMod (2 ^ M))`
satisfies `ξTop ∈ twoAdicFreqShell M (M - 1)` and `‖zmodFT (2 ^ M) g ξTop‖ ^ 2 = (∑ z, g z) ^ 2`
(destroying single-factor `ℓ^∞` decay bounds). -/
theorem de0149_top_shell_odd_support_no_decay {M : ℕ} (hM : 1 ≤ M)
    (g : ZMod (2 ^ M) → ℝ) (hodd : ∀ z : ZMod (2 ^ M), z.val % 2 = 0 → g z = 0) :
    let ξTop : ZMod (2 ^ M) := (2 ^ (M - 1) : ℕ)
    ξTop ∈ twoAdicFreqShell M (M - 1) ∧
    zmodFT (2 ^ M) g ξTop = -(∑ z : ZMod (2 ^ M), (g z : ℂ)) ∧
    ‖zmodFT (2 ^ M) g ξTop‖ ^ 2 = (∑ z : ZMod (2 ^ M), g z) ^ 2 := by
  have : NeZero (2 ^ M) := ⟨by positivity⟩
  intro ξTop
  have h2M1_lt : 2 ^ (M - 1) < 2 ^ M :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hval_top : ξTop.val = 2 ^ (M - 1) := by
    dsimp [ξTop]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2M1_lt]
  have hne : ξTop ≠ 0 := by
    intro hz
    have hv := congr_arg ZMod.val hz
    rw [hval_top, ZMod.val_zero] at hv
    have : 1 ≤ 2 ^ (M - 1) := Nat.one_le_pow _ 2 (by decide)
    omega
  have hv2 : padicValNat 2 ξTop.val = M - 1 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [hval_top]
    have hpos : 0 < 2 ^ (M - 1) := by positivity
    have hne0 : 2 ^ (M - 1) ≠ 0 := Nat.ne_of_gt hpos
    have hle : M - 1 ≤ padicValNat 2 (2 ^ (M - 1)) := by
      rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff_le hne0).mp dvd_rfl
    have hlt_pow : ¬ M ≤ padicValNat 2 (2 ^ (M - 1)) := by
      intro hm
      rw [Nat.padicValNat_def] at hm
      have hdvdM : 2 ^ M ∣ 2 ^ (M - 1) := (multiplicity_dvd_iff_le hne0).mpr hm
      have hleM : 2 ^ M ≤ 2 ^ (M - 1) := Nat.le_of_dvd hpos hdvdM
      omega
    omega
  have hmem : ξTop ∈ twoAdicFreqShell M (M - 1) := by
    simp only [twoAdicFreqShell, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hne, hv2⟩
  have hft : zmodFT (2 ^ M) g ξTop = -(∑ z : ZMod (2 ^ M), (g z : ℂ)) := by
    unfold zmodFT
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases hz : z.val % 2 = 0
    · simp [hodd z hz]
    · have hz1 : z.val % 2 = 1 := by omega
      have hpowM : 2 ^ M = 2 ^ (M - 1) * 2 := by
        calc 2 ^ M = 2 ^ ((M - 1) + 1) := by congr 1; omega
          _ = 2 ^ (M - 1) * 2 := pow_succ 2 (M - 1)
      have hval_prod : (ξTop * z).val = 2 ^ (M - 1) := by
        dsimp [ξTop]
        conv_lhs => rw [← ZMod.natCast_zmod_val z]
        rw [← Nat.cast_mul, ZMod.val_natCast]
        have hdecomp : 2 ^ (M - 1) * z.val = 2 ^ M * (z.val / 2) + 2 ^ (M - 1) := by
          have hz_eq : z.val = 2 * (z.val / 2) + 1 := by omega
          calc 2 ^ (M - 1) * z.val = 2 ^ (M - 1) * (2 * (z.val / 2) + 1) := by
                conv_lhs => rw [hz_eq]
            _ = (2 ^ (M - 1) * 2) * (z.val / 2) + 2 ^ (M - 1) := by ring
            _ = 2 ^ M * (z.val / 2) + 2 ^ (M - 1) := by rw [← hpowM]
        rw [hdecomp, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt h2M1_lt]
      have hchar : stdChar (2 ^ M) (ξTop * z) = -1 := by
        unfold stdChar
        rw [hval_prod]
        have hpowR : ((2 ^ M : ℕ) : ℂ) = ((2 ^ (M - 1) : ℕ) : ℂ) * 2 := by exact_mod_cast hpowM
        have hne_c : ((2 ^ (M - 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ((2 ^ (M - 1) : ℕ) : ℂ) / ((2 ^ M : ℕ) : ℂ) =
            ↑Real.pi * Complex.I := by
          rw [hpowR]
          field_simp [hne_c]
        rw [harg, Complex.exp_pi_mul_I]
      rw [hchar, mul_neg_one]
  have hnorm2 : ‖zmodFT (2 ^ M) g ξTop‖ ^ 2 = (∑ z : ZMod (2 ^ M), g z) ^ 2 := by
    rw [hft, norm_neg, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact ⟨hmem, hft, hnorm2⟩

/-- **`DE-0149` Twisted Plancherel vs Single-Factor Separation Certificate:**
Every twisted convolution `addGroupConv f (unitTwistPush γ g)` on `ZMod (2 ^ M)` satisfies:
1. Shell-by-shell product identity summing AC energy over `v ∈ Finset.range M` (retaining
   exact cancellation `‖f̂(ξ)‖^2 * ‖ĝ(γ ξ)‖^2` on every shell), and
2. For `g` supported on odd residues with `‖f̂(ξTop)‖^2 ≤ ‖f̂(ξ₀)‖^2` at `ξTop = 2^(M-1)`
   (or non-trivial AC mass `∑_{ξ ≠ 0} ‖f̂(ξ)‖^2`), single-factor `ℓ^∞` replacement
   `max_{ξ ≠ 0} ‖ĝ(γ ξ)‖^2` saturates at `(∑ g)^2` on shell `v = M - 1`. -/
theorem de0149_plancherel_vs_single_factor_certificate {M : ℕ} (hM : 1 ≤ M)
    (γ : (ZMod (2 ^ M))ˣ) (f g : ZMod (2 ^ M) → ℝ)
    (hodd : ∀ z : ZMod (2 ^ M), z.val % 2 = 0 → g z = 0) :
    (∑ x : ZMod (2 ^ M), addGroupConv f (unitTwistPush γ g) x ^ 2 =
      (1 / ((2 ^ M : ℕ) : ℝ)) * (∑ x, f x) ^ 2 * (∑ x, g x) ^ 2 +
        (1 / ((2 ^ M : ℕ) : ℝ)) * ∑ v ∈ Finset.range M, ∑ ξ ∈ twoAdicFreqShell M v,
          ‖zmodFT (2 ^ M) f ξ‖ ^ 2 * ‖zmodFT (2 ^ M) g ((γ : ZMod (2 ^ M)) * ξ)‖ ^ 2) ∧
    (∃ ξ_pin ∈ Finset.univ.erase (0 : ZMod (2 ^ M)),
      ‖zmodFT (2 ^ M) (unitTwistPush γ g) ξ_pin‖ ^ 2 = (∑ z : ZMod (2 ^ M), g z) ^ 2) := by
  have : NeZero (2 ^ M) := ⟨by positivity⟩
  have hN1 : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by decide)
  have hpl := zmod_addGroupConv_plancherel_dc_ac_identity hN1 f (unitTwistPush γ g)
  have hpart := (zmod_two_pow_nonzero_freq_shell_partition M hM
    (fun ξ => ‖zmodFT (2 ^ M) f ξ‖ ^ 2 * ‖zmodFT (2 ^ M) g ((γ : ZMod (2 ^ M)) * ξ)‖ ^ 2)).2.2
  have hmass : ∑ x : ZMod (2 ^ M), unitTwistPush γ g x = ∑ x : ZMod (2 ^ M), g x :=
    (zmodFT_unitTwistPush γ g 0).1
  have hac_eq :
      ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ M)),
          ‖zmodFT (2 ^ M) f ξ‖ ^ 2 * ‖zmodFT (2 ^ M) (unitTwistPush γ g) ξ‖ ^ 2 =
        ∑ v ∈ Finset.range M, ∑ ξ ∈ twoAdicFreqShell M v,
          ‖zmodFT (2 ^ M) f ξ‖ ^ 2 * ‖zmodFT (2 ^ M) g ((γ : ZMod (2 ^ M)) * ξ)‖ ^ 2 := by
    rw [← hpart]
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    rw [(zmodFT_unitTwistPush γ g ξ).2]
  have hid :
      ∑ x : ZMod (2 ^ M), addGroupConv f (unitTwistPush γ g) x ^ 2 =
        (1 / ((2 ^ M : ℕ) : ℝ)) * (∑ x, f x) ^ 2 * (∑ x, g x) ^ 2 +
          (1 / ((2 ^ M : ℕ) : ℝ)) * ∑ v ∈ Finset.range M, ∑ ξ ∈ twoAdicFreqShell M v,
            ‖zmodFT (2 ^ M) f ξ‖ ^ 2 * ‖zmodFT (2 ^ M) g ((γ : ZMod (2 ^ M)) * ξ)‖ ^ 2 := by
    rw [hpl, hmass, hac_eq]
  obtain ⟨hmem, _, hnorm⟩ := de0149_top_shell_odd_support_no_decay hM g hodd
  let ξ_pin : ZMod (2 ^ M) := ((γ⁻¹ : (ZMod (2 ^ M))ˣ) : ZMod (2 ^ M)) * (2 ^ (M - 1) : ℕ)
  have hmem_erase : ξ_pin ∈ Finset.univ.erase (0 : ZMod (2 ^ M)) := by
    have htop_ne : ((2 ^ (M - 1) : ℕ) : ZMod (2 ^ M)) ≠ 0 := by
      simp only [twoAdicFreqShell, Finset.mem_filter] at hmem
      exact hmem.2.1
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h0
    have h0' := congr_arg (fun z : ZMod (2 ^ M) => (γ : ZMod (2 ^ M)) * z) h0
    dsimp [ξ_pin] at h0'
    simp only [mul_zero] at h0'
    rw [← mul_assoc, Units.mul_inv, one_mul] at h0'
    exact htop_ne h0'
  have hpin_val : (γ : ZMod (2 ^ M)) * ξ_pin = (2 ^ (M - 1) : ℕ) := by
    dsimp [ξ_pin]
    calc (γ : ZMod (2 ^ M)) * (((γ⁻¹ : (ZMod (2 ^ M))ˣ) : ZMod (2 ^ M)) * (2 ^ (M - 1) : ℕ))
        = ((γ : ZMod (2 ^ M)) * ((γ⁻¹ : (ZMod (2 ^ M))ˣ) : ZMod (2 ^ M))) * (2 ^ (M - 1) : ℕ) := by ring
      _ = 1 * (2 ^ (M - 1) : ℕ) := by simp
      _ = (2 ^ (M - 1) : ℕ) := one_mul _
  refine ⟨hid, ξ_pin, hmem_erase, ?_⟩
  rw [(zmodFT_unitTwistPush γ g ξ_pin).2, hpin_val, hnorm]

/-- **Principal Declaration `#448`:**
Exact `ZMod N` `addGroupConv` Plancherel DC/AC factorisation, unit-twist Fourier dilation,
`2`-adic valuation shell partition, and `DE-0149` parity-pinning complementarity certificate. -/
theorem two_block_twisted_plancherel_valuation_shells_and_de0149_duality :
    (∀ {N : ℕ} [NeZero N], 1 ≤ N → ∀ (f g : ZMod N → ℝ),
      ∑ x : ZMod N, addGroupConv f g x ^ 2 =
        (1 / (N : ℝ)) * (∑ x : ZMod N, f x) ^ 2 * (∑ x : ZMod N, g x) ^ 2 +
          (1 / (N : ℝ)) * ∑ ξ ∈ Finset.univ.erase (0 : ZMod N),
            ‖zmodFT N f ξ‖ ^ 2 * ‖zmodFT N g ξ‖ ^ 2) ∧
    (∀ {M : ℕ}, 1 ≤ M → ∀ (γ : (ZMod (2 ^ M))ˣ) (f g : ZMod (2 ^ M) → ℝ),
      (∀ z : ZMod (2 ^ M), z.val % 2 = 0 → g z = 0) →
      (∑ x : ZMod (2 ^ M), addGroupConv f (unitTwistPush γ g) x ^ 2 =
        (1 / ((2 ^ M : ℕ) : ℝ)) * (∑ x, f x) ^ 2 * (∑ x, g x) ^ 2 +
          (1 / ((2 ^ M : ℕ) : ℝ)) * ∑ v ∈ Finset.range M, ∑ ξ ∈ twoAdicFreqShell M v,
            ‖zmodFT (2 ^ M) f ξ‖ ^ 2 * ‖zmodFT (2 ^ M) g ((γ : ZMod (2 ^ M)) * ξ)‖ ^ 2) ∧
      (∃ ξ_pin ∈ Finset.univ.erase (0 : ZMod (2 ^ M)),
        ‖zmodFT (2 ^ M) (unitTwistPush γ g) ξ_pin‖ ^ 2 = (∑ z : ZMod (2 ^ M), g z) ^ 2)) :=
  ⟨fun {_} _ hN f g => zmod_addGroupConv_plancherel_dc_ac_identity hN f g,
   fun {_} hM γ f g hodd => de0149_plancherel_vs_single_factor_certificate hM γ f g hodd⟩

end CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core

-- APAF Bioinformatics | TwoBlockTwistedPlancherelShellsAndDE0149Core.lean | Approved | 2026-12-16
