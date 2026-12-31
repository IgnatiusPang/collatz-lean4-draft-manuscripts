import Mathlib.Tactic
import PostTaoBridge.OddCTwoWindowFixedSliceFourierBase

/-!
# OddCArchimedeanLiftAndZeroDispersionBase

Pure-Mathlib analytic and combinatorial foundation for Wave 128 (Option B,
Milestone B3 Part 2, PT #339, Pillar 2). Covers:
1. `DE-0675(a)` and `DE-0676(a)` shifted Archimedean lift (`lam < sqrt 3`)
   and closed-form small-`k`-slice Cauchy-Schwarz lower bounds.
2. `DE-0676(a)` finite 2-adic partial-`t` Dirichlet kernel `D_{2^ell}`,
   annihilation, Parseval energy, and partial-`t` DFT factorisation.
3. `DE-0676(a)` zero-`y_0`-dispersion lower bound
   `1 + R_{no-y0} >= 2^{m_2 - ell} / (q + 1)`, mandatory `> 1/2` barrier,
   and odd-coset four-term cancellation mod 8.
4. `DE-0676(b)` prefix-suffix bijection, Euclidean carry-quotient floor,
   mod-`2^{q_2 + m_2}` character factorisation, and bilinear CS.

Reuses `eChar`, `dft`, `wCount`, `sliceWords`, `card_wCount_eq`, `pWeight`,
`sliceSum`, and orthogonality directly from
`PostTaoBridge.OddCTwoWindowFixedSliceFourierBase`. Zero `OddCTier3*`
imports, zero `MeasureTheory`, zero `Mathlib.NumberTheory.Padics`, zero
`sorry`, zero `native_decide`, and zero `maxHeartbeats` overrides.

External attributions: rStation `collatz_55`, `collatz_67`, `collatz_93`,
`collatz_102`, `collatz_448`, `collatz_484`, `collatz_498`, `post/235`;
Terence Tao (`arXiv:1909.03562`); Idris Ali Shaik (`LossTransport.lean`);
Hiroyuki Nashida; Lech Mazur; Naoufal El Jaouhari; Akram Younso.
-/

namespace PostTaoBridge.OddCArchimedeanLiftAndZeroDispersionBase

open scoped BigOperators
open PostTaoBridge.OddCTwoWindowFixedSliceFourierBase

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) : ∑ i ∈ s, (g i) ^ 2 ≤ (∑ i ∈ s, g i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_nn : 0 ≤ g a := hg a (Finset.mem_insert_self a t)
    have ht_nn : 0 ≤ ∑ i ∈ t, g i :=
      Finset.sum_nonneg fun i hi => hg i (Finset.mem_insert_of_mem hi)
    nlinarith [ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)), mul_nonneg ha_nn ht_nn]

private lemma ico_pow2_eq_of_zmod_eq {m2 ell t1 t2 : ℕ} (hℓ : ell ≤ m2)
    (ht1 : t1 ∈ Finset.Ico (2 ^ ell) (2 ^ (ell + 1)))
    (ht2 : t2 ∈ Finset.Ico (2 ^ ell) (2 ^ (ell + 1)))
    (heq : ((t1 : ℕ) : ZMod (2 ^ m2)) = ((t2 : ℕ) : ZMod (2 ^ m2))) : t1 = t2 := by
  have h1 := Finset.mem_Ico.mp ht1; have h2 := Finset.mem_Ico.mp ht2
  have hlt : 2 ^ ell ≤ 2 ^ m2 := Nat.pow_le_pow_right (by norm_num) hℓ
  have hdvd : ((2 ^ m2 : ℕ) : ℤ) ∣ (t1 : ℤ) - (t2 : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact sub_eq_zero.mpr heq)
  have hpow : 2 ^ (ell + 1) = 2 ^ ell + 2 ^ ell := by rw [pow_succ]; ring
  have hsub_lt : ((t1 : ℤ) - (t2 : ℤ)).natAbs < 2 ^ m2 := by omega
  have h0 : (t1 : ℤ) - (t2 : ℤ) = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa using hsub_lt)
  omega

private lemma card_ico_pow2 (ell : ℕ) :
    (Finset.Ico (2 ^ ell) (2 ^ (ell + 1))).card = 2 ^ ell := by
  rw [Nat.card_Ico, pow_succ]; omega

/-! ## Section 1: Shifted Archimedean lift (`DE-0675(a)` & `DE-0676(a)`) -/

/-- Exact Archimedean crossing: `1 + lam^2 < (1 + lam / sqrt 3)^2 ↔ lam < sqrt 3`. -/
theorem de0675a_archimedean_iff {lam : ℝ} (hlam : 0 < lam) :
    1 + lam ^ 2 < (1 + lam / Real.sqrt 3) ^ 2 ↔ lam < Real.sqrt 3 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiff : (1 + lam / Real.sqrt 3) ^ 2 - (1 + lam ^ 2) =
      (2 * lam / 3) * (Real.sqrt 3 - lam) := by
    field_simp [ne_of_gt hs3_pos]; nlinarith [hs3_sq]
  have hfac : 0 < 2 * lam / 3 := by positivity
  constructor
  · intro h; nlinarith [pos_of_mul_pos_right (by linarith : 0 < (2 * lam / 3) * (Real.sqrt 3 - lam)) (le_of_lt hfac)]
  · intro h; linarith [mul_pos hfac (by linarith : 0 < Real.sqrt 3 - lam)]

/-- Shifted Archimedean `beta`-gap equivalence for `lam > 0`. -/
theorem de0676a_shifted_arch_gap_iff {lam : ℝ} (hlam : 0 < lam) :
    (1 + lam) ^ 2 / (1 + lam / Real.sqrt 3) ^ 2 < (1 + lam) ^ 2 / (1 + lam ^ 2) ↔
      lam < Real.sqrt 3 := by
  have hnum : 0 < (1 + lam) ^ 2 := by positivity
  have hd1 : 0 < (1 + lam / Real.sqrt 3) ^ 2 := by positivity
  have hd2 : 0 < 1 + lam ^ 2 := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  constructor
  · intro h; exact (de0675a_archimedean_iff hlam).mp (by nlinarith)
  · intro h; have hlt := (de0675a_archimedean_iff hlam).mpr h; nlinarith

/-- Positivity criterion for the shifted Archimedean excess. -/
theorem de0676a_shifted_arch_excess_pos_iff {α β_arch β : ℝ} (hβ : 0 < β) :
    0 < max 0 (1 - (α + β_arch) / β) ↔ β_arch < β - α := by
  rw [lt_max_iff]; simp only [lt_self_iff_false, false_or]
  constructor
  · intro h; linarith [(div_lt_one hβ).mp (by linarith : (α + β_arch) / β < 1)]
  · intro h; linarith [(div_lt_one hβ).mpr (by linarith : α + β_arch < β)]

/-- Finite-slice Cauchy-Schwarz lower bound over a non-empty image `Im`. -/
theorem finite_slice_cs_lower_bound {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (Im : Finset α) (f : ι → α) (wt : ι → ℝ)
    (hmap : ∀ x ∈ S, f x ∈ Im) (hIm : Im.Nonempty) :
    (∑ x ∈ S, wt x) ^ 2 / (Im.card : ℝ) ≤
      ∑ r ∈ Im, (∑ x ∈ S, if f x = r then wt x else 0) ^ 2 := by
  have hcard_pos : (0 : ℝ) < (Im.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hIm)
  have hsum_eq : ∑ r ∈ Im, (∑ x ∈ S, if f x = r then wt x else 0) = ∑ x ∈ S, wt x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x hx => by simp [hmap x hx]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Im
    (fun _ => (1 : ℝ)) (fun r => ∑ x ∈ S, if f x = r then wt x else 0)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_eq] at hcs
  exact (div_le_iff₀ hcard_pos).mpr (by linarith)

/-- Exact closed-form small-`k`-slice Cauchy-Schwarz lower bound for tilted `L^2`
collision energy over any subset `S ⊆ range (q + 1)`. -/
theorem archimedean_small_k_slice_cs_lower_bound {q M : ℕ} [NeZero M]
    {lam : ℝ} (hlam : 0 ≤ lam) (f : (Fin q → Bool) → ZMod M)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (q + 1)) (Im : ℕ → Finset (ZMod M))
    (hmap : ∀ k ∈ S, ∀ w ∈ sliceWords q k, f w ∈ Im k)
    (hcard : ∀ k ∈ S, (Im k).card ≤ 2 * 3 ^ k) :
    (1 / (2 * ((q : ℝ) + 1))) *
        (∑ k ∈ S, (Nat.choose q k : ℝ) * (lam / Real.sqrt 3) ^ k) ^ 2 ≤
      ∑ r : ZMod M, (∑ w : Fin q → Bool, if f w = r then lam ^ wCount w else 0) ^ 2 := by
  set E2 : ℝ := ∑ r : ZMod M,
    (∑ w : Fin q → Bool, if f w = r then lam ^ wCount w else 0) ^ 2
  set E2k : ℕ → ℝ := fun k => ∑ r : ZMod M,
    (∑ w ∈ sliceWords q k, if f w = r then lam ^ k else 0) ^ 2
  have hpart_le : ∑ k ∈ S, E2k k ≤ E2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).trans ?_
    dsimp only [E2k, E2]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun r _ => ?_
    have hfib : ∑ k ∈ Finset.range (q + 1),
        (∑ w ∈ sliceWords q k, if f w = r then lam ^ k else 0) =
        ∑ w : Fin q → Bool, if f w = r then lam ^ wCount w else 0 := by
      have hmaps : ∀ w ∈ (Finset.univ : Finset (Fin q → Bool)),
          wCount w ∈ Finset.range (q + 1) := fun w _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin q)))
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ∑ w ∈ sliceWords q k, _ = ∑ w ∈ sliceWords q k, _
      exact Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
    rw [← hfib]
    exact sum_sq_le_sq_sum _ _ fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hslice_lb : ∀ k ∈ S,
      ((Nat.choose q k : ℝ) * (lam / Real.sqrt 3) ^ k) ^ 2 ≤ 2 * E2k k := by
    intro k hk
    have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hS hk))
    rcases Finset.card_pos.mp (by rw [card_wCount_eq]; exact Nat.choose_pos hkq) with ⟨w0, hw0⟩
    have hIm_ne : (Im k).Nonempty := ⟨f w0, hmap k hk w0 hw0⟩
    have hIm_pos : (0 : ℝ) < ((Im k).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hIm_ne)
    have hIm_le : ((Im k).card : ℝ) ≤ 2 * (3 : ℝ) ^ k := by exact_mod_cast hcard k hk
    have hcs := finite_slice_cs_lower_bound (sliceWords q k) (Im k) f (fun _ => lam ^ k)
      (hmap k hk) hIm_ne
    have hsum_wt : ∑ _w ∈ sliceWords q k, lam ^ k = (Nat.choose q k : ℝ) * lam ^ k := by
      simp [card_wCount_eq]
    rw [hsum_wt] at hcs
    have hE2k_ge : ∑ r ∈ Im k, (∑ w ∈ sliceWords q k, if f w = r then lam ^ k else 0) ^ 2 ≤
        E2k k := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hsqrt_pow : ((lam / Real.sqrt 3) ^ k) ^ 2 = lam ^ (2 * k) / (3 : ℝ) ^ k := by
      rw [div_pow, div_pow, ← pow_mul, ← pow_mul,
        show Real.sqrt 3 ^ (k * 2) = (Real.sqrt 3 ^ 2) ^ k by rw [← pow_mul, mul_comm],
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_comm k 2]
    have hnum_eq : ((Nat.choose q k : ℝ) * lam ^ k) ^ 2 / (2 * (3 : ℝ) ^ k) =
        ((Nat.choose q k : ℝ) * (lam / Real.sqrt 3) ^ k) ^ 2 / 2 := by
      rw [mul_pow, mul_pow, hsqrt_pow, ← pow_mul, mul_comm k 2]; ring
    have hdiv_le := div_le_div_of_nonneg_left
      (sq_nonneg ((Nat.choose q k : ℝ) * lam ^ k)) hIm_pos hIm_le
    linarith [hnum_eq, hdiv_le, hcs, hE2k_ge]
  have hsum_sq : ∑ k ∈ S, ((Nat.choose q k : ℝ) * (lam / Real.sqrt 3) ^ k) ^ 2 ≤ 2 * E2 :=
    (Finset.sum_le_sum hslice_lb).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hpart_le (by norm_num)))
  have hS_card_le : (S.card : ℝ) ≤ (q : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hS).trans_eq (Finset.card_range _)
  have hcs_outer := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun _ => (1 : ℝ)) (fun k => (Nat.choose q k : ℝ) * (lam / Real.sqrt 3) ^ k)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs_outer
  have hsq_le : (∑ k ∈ S, (Nat.choose q k : ℝ) * (lam / Real.sqrt 3) ^ k) ^ 2 ≤
      2 * ((q : ℝ) + 1) * E2 :=
    hcs_outer.trans ((mul_le_mul hS_card_le hsum_sq
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring))
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((q : ℝ) + 1))]; linarith

/-- Full-range specialisation `S = range (q + 1)` of `archimedean_small_k_slice_cs_lower_bound`. -/
theorem archimedean_full_slice_cs_lower_bound {q M : ℕ} [NeZero M]
    {lam : ℝ} (hlam : 0 ≤ lam) (f : (Fin q → Bool) → ZMod M) (Im : ℕ → Finset (ZMod M))
    (hmap : ∀ k ∈ Finset.range (q + 1), ∀ w ∈ sliceWords q k, f w ∈ Im k)
    (hcard : ∀ k ∈ Finset.range (q + 1), (Im k).card ≤ 2 * 3 ^ k) :
    (1 / (2 * ((q : ℝ) + 1))) * (1 + lam / Real.sqrt 3) ^ (2 * q) ≤
      ∑ r : ZMod M, (∑ w : Fin q → Bool, if f w = r then lam ^ wCount w else 0) ^ 2 := by
  have hbase := archimedean_small_k_slice_cs_lower_bound hlam f (Finset.range (q + 1))
    (Finset.Subset.refl _) Im hmap hcard
  have hbin : ∑ k ∈ Finset.range (q + 1), (Nat.choose q k : ℝ) * (lam / Real.sqrt 3) ^ k =
      (1 + lam / Real.sqrt 3) ^ q := by
    rw [show (1 + lam / Real.sqrt 3) ^ q = (lam / Real.sqrt 3 + 1) ^ q by ring, add_pow]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rwa [hbin, ← pow_mul, mul_comm q 2] at hbase

/-! ## Section 2: Partial-`t` Dirichlet kernel `D_{2^ell}` & DFT (`DE-0676(a)`) -/

/-- Finite 2-adic Dirichlet kernel on `ZMod (2 ^ m2)` over `t ∈ [2^ell, 2^(ell+1))`. -/
noncomputable def dirichletKernel (m2 ell : ℕ) (u : ZMod (2 ^ m2)) : ℂ :=
  (1 / ((2 ^ ell : ℕ) : ℂ)) *
    ∑ t ∈ Finset.Ico (2 ^ ell) (2 ^ (ell + 1)), eChar (2 ^ m2) (((t : ℕ) : ZMod (2 ^ m2)) * u)

private lemma eChar_pow_eq_nat_mul (M : ℕ) [NeZero M] (n : ℕ) (u : ZMod M) :
    (eChar M u) ^ n = eChar M (((n : ℕ) : ZMod M) * u) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, eChar_add]

private lemma eChar_ne_one_of_ne_zero (M : ℕ) [NeZero M] {u : ZMod M} (hu : u ≠ 0) :
    eChar M u ≠ 1 := by
  intro h1
  have hall : ∀ x : ZMod M, eChar M (u * x) = 1 := fun x => by
    rw [← ZMod.natCast_zmod_val x, mul_comm, ← eChar_pow_eq_nat_mul, h1, one_pow]
  have hsum : ∑ x : ZMod M, eChar M (u * x) = (M : ℂ) := by simp [hall, ZMod.card]
  rw [sum_eChar_eq M u] at hsum; simp only [hu, ↓reduceIte] at hsum
  exact Nat.cast_ne_zero.mpr (NeZero.ne M) hsum.symm

@[simp]
lemma dirichletKernel_zero (m2 ell : ℕ) : dirichletKernel m2 ell 0 = 1 := by
  unfold dirichletKernel
  have hne : ((2 ^ ell : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  simp only [mul_zero, eChar_zero, Finset.sum_const, card_ico_pow2, nsmul_eq_mul, mul_one,
    one_div, inv_mul_cancel₀ hne]

/-- Exact annihilation of `dirichletKernel` on non-zero multiples of `2^(m2 - ell)`. -/
theorem dirichletKernel_annihilation {m2 ell a k : ℕ} (hℓ : ell ≤ m2) (ha : Odd a)
    (v : ZMod (2 ^ m2)) (hv : v ≠ 0) (hdvd : 2 ^ (m2 - ell) ∣ v.val) :
    dirichletKernel m2 ell (v * ((a ^ k : ℕ) : ZMod (2 ^ m2))) = 0 := by
  have : NeZero (2 ^ m2) := ⟨by positivity⟩
  set u : ZMod (2 ^ m2) := v * ((a ^ k : ℕ) : ZMod (2 ^ m2))
  have hunit : IsUnit ((a ^ k : ℕ) : ZMod (2 ^ m2)) :=
    (ZMod.isUnit_iff_coprime (a ^ k) (2 ^ m2)).mpr
      (((Nat.coprime_two_right.mpr ha).pow_left k).pow_right m2)
  have hζ_ne : eChar (2 ^ m2) u ≠ 1 :=
    eChar_ne_one_of_ne_zero (2 ^ m2) fun h0 => hv (hunit.mul_left_eq_zero.mp h0)
  rcases hdvd with ⟨q, hq⟩
  have hval0 : ((2 ^ ell : ℕ) : ZMod (2 ^ m2)) * v = 0 := by
    rw [← ZMod.natCast_zmod_val v, ← Nat.cast_mul, hq,
      show 2 ^ ell * (2 ^ (m2 - ell) * q) = 2 ^ m2 * q by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hℓ],
      Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hζ_pow : (eChar (2 ^ m2) u) ^ (2 ^ ell) = 1 := by
    rw [eChar_pow_eq_nat_mul,
      show ((2 ^ ell : ℕ) : ZMod (2 ^ m2)) * u =
        (((2 ^ ell : ℕ) : ZMod (2 ^ m2)) * v) * ((a ^ k : ℕ) : ZMod (2 ^ m2)) by
        dsimp only [u]; ring, hval0, zero_mul, eChar_zero]
  have hgeom : ∑ j ∈ Finset.range (2 ^ ell), (eChar (2 ^ m2) u) ^ j = 0 := by
    have hm := geom_sum_mul (eChar (2 ^ m2) u) (2 ^ ell)
    rw [hζ_pow, sub_self] at hm
    exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hζ_ne)
  have hshift : ∑ t ∈ Finset.Ico (2 ^ ell) (2 ^ (ell + 1)),
        eChar (2 ^ m2) (((t : ℕ) : ZMod (2 ^ m2)) * u) =
      eChar (2 ^ m2) (((2 ^ ell : ℕ) : ZMod (2 ^ m2)) * u) *
        ∑ j ∈ Finset.range (2 ^ ell), (eChar (2 ^ m2) u) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun (t : ℕ) _ => t - 2 ^ ell) ?_ ?_ ?_ ?_
    · intro t ht; have ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
      rw [Finset.mem_range]; rw [pow_succ] at h2; omega
    · intro t1 ht1 t2 ht2 heq
      have h1 := (Finset.mem_Ico.mp ht1).1; have h2 := (Finset.mem_Ico.mp ht2).1; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨2 ^ ell + j, Finset.mem_Ico.mpr ⟨by omega, by rw [pow_succ]; omega⟩, by omega⟩
    · intro t ht; have h1 := (Finset.mem_Ico.mp ht).1
      rw [eChar_pow_eq_nat_mul, ← eChar_add]; congr 1
      rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le h1]
  unfold dirichletKernel; rw [hshift, hgeom, mul_zero, mul_zero]

/-- Exact Parseval energy `∑_v ‖D_{2^ell}(v)‖^2 = 2^(m2 - ell)` for all `ell ≤ m2`. -/
theorem dirichletKernel_parseval_energy {m2 ell : ℕ} (hℓ : ell ≤ m2) :
    ∑ v : ZMod (2 ^ m2), ‖dirichletKernel m2 ell v‖ ^ 2 = (2 : ℝ) ^ (m2 - ell) := by
  have : NeZero (2 ^ m2) := ⟨by positivity⟩
  set T : Finset ℕ := Finset.Ico (2 ^ ell) (2 ^ (ell + 1))
  have hsum_C : ((∑ v : ZMod (2 ^ m2),
      ‖∑ t ∈ T, eChar (2 ^ m2) (((t : ℕ) : ZMod (2 ^ m2)) * v)‖ ^ 2 : ℝ) : ℂ) =
      ((2 ^ ell * 2 ^ m2 : ℕ) : ℂ) := by
    calc
      ((∑ v : ZMod (2 ^ m2),
          ‖∑ t ∈ T, eChar (2 ^ m2) (((t : ℕ) : ZMod (2 ^ m2)) * v)‖ ^ 2 : ℝ) : ℂ)
          = ∑ v : ZMod (2 ^ m2),
              (∑ t1 ∈ T, eChar (2 ^ m2) (((t1 : ℕ) : ZMod (2 ^ m2)) * v)) *
              star (∑ t2 ∈ T, eChar (2 ^ m2) (((t2 : ℕ) : ZMod (2 ^ m2)) * v)) := by
            rw [Complex.ofReal_sum]
            exact Finset.sum_congr rfl fun _ _ => by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ∑ t1 ∈ T, ∑ t2 ∈ T, ∑ v : ZMod (2 ^ m2),
            eChar (2 ^ m2) ((((t1 : ℕ) : ZMod (2 ^ m2)) - ((t2 : ℕ) : ZMod (2 ^ m2))) * v) := by
            have hexp : ∀ v : ZMod (2 ^ m2),
                (∑ t1 ∈ T, eChar (2 ^ m2) (((t1 : ℕ) : ZMod (2 ^ m2)) * v)) *
                star (∑ t2 ∈ T, eChar (2 ^ m2) (((t2 : ℕ) : ZMod (2 ^ m2)) * v)) =
                ∑ t1 ∈ T, ∑ t2 ∈ T, eChar (2 ^ m2)
                  ((((t1 : ℕ) : ZMod (2 ^ m2)) - ((t2 : ℕ) : ZMod (2 ^ m2))) * v) := fun v => by
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun t1 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t2 _ => ?_
              rw [star_eChar, ← eChar_add]; congr 1; ring
            simp_rw [hexp]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t1 ∈ T, ∑ t2 ∈ T, if t1 = t2 then ((2 ^ m2 : ℕ) : ℂ) else 0 :=
            Finset.sum_congr rfl fun t1 ht1 => Finset.sum_congr rfl fun t2 ht2 => by
              rw [sum_eChar_eq]; simp only [sub_eq_zero]
              by_cases he : t1 = t2
              · subst he; simp
              · simp [he, show ((t1 : ℕ) : ZMod (2 ^ m2)) ≠ ((t2 : ℕ) : ZMod (2 ^ m2)) from
                  fun h => he (ico_pow2_eq_of_zmod_eq hℓ ht1 ht2 h)]
      _ = ((2 ^ ell * 2 ^ m2 : ℕ) : ℂ) := by
            have hinner : ∀ t1 ∈ T,
                ∑ t2 ∈ T, (if t1 = t2 then ((2 ^ m2 : ℕ) : ℂ) else 0) =
                  ((2 ^ m2 : ℕ) : ℂ) := fun t1 ht1 => by simp [ht1]
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_ico_pow2, nsmul_eq_mul]
            push_cast; ring
  have hsum_R : ∑ v : ZMod (2 ^ m2),
      ‖∑ t ∈ T, eChar (2 ^ m2) (((t : ℕ) : ZMod (2 ^ m2)) * v)‖ ^ 2 =
      (2 : ℝ) ^ ell * (2 : ℝ) ^ m2 := by
    have hnat : ∑ v : ZMod (2 ^ m2),
        ‖∑ t ∈ T, eChar (2 ^ m2) (((t : ℕ) : ZMod (2 ^ m2)) * v)‖ ^ 2 =
        ((2 ^ ell * 2 ^ m2 : ℕ) : ℝ) := by exact_mod_cast hsum_C
    rw [hnat]; push_cast; ring
  have hnorm_eq : ∀ v : ZMod (2 ^ m2), ‖dirichletKernel m2 ell v‖ ^ 2 =
      (1 / ((2 : ℝ) ^ ell) ^ 2) *
        ‖∑ t ∈ T, eChar (2 ^ m2) (((t : ℕ) : ZMod (2 ^ m2)) * v)‖ ^ 2 := fun v => by
    unfold dirichletKernel
    rw [norm_mul, mul_pow, one_div, norm_inv, Complex.norm_natCast, inv_pow, one_div]; push_cast; rfl
  simp_rw [hnorm_eq]; rw [← Finset.mul_sum, hsum_R,
    show (2 : ℝ) ^ m2 = (2 : ℝ) ^ ell * (2 : ℝ) ^ (m2 - ell) by
      rw [← pow_add, Nat.add_sub_of_le hℓ]]
  field_simp [show (2 : ℝ) ^ ell ≠ 0 by positivity]

/-- Exact binomial normalisation `∑_w lam^(wCount w) = (1 + lam)^q`. -/
theorem sum_lam_pow_wCount (q : ℕ) (lam : ℝ) :
    ∑ w : Fin q → Bool, lam ^ wCount w = (1 + lam) ^ q := by
  have hmaps : ∀ w ∈ (Finset.univ : Finset (Fin q → Bool)),
      wCount w ∈ Finset.range (q + 1) := fun w _ => Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin q)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun w => lam ^ wCount w)]
  have hbin : ∑ k ∈ Finset.range (q + 1),
      ∑ w ∈ sliceWords q k, lam ^ wCount w =
      ∑ k ∈ Finset.range (q + 1), (Nat.choose q k : ℝ) * lam ^ k :=
    Finset.sum_congr rfl fun k _ => by
      rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2],
        Finset.sum_const, card_wCount_eq, nsmul_eq_mul]
  change ∑ k ∈ Finset.range (q + 1), ∑ w ∈ sliceWords q k, lam ^ wCount w = _
  rw [hbin, show (1 + lam) ^ q = (lam + 1) ^ q by ring, add_pow]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Weighted partial-`t` pushforward count on `ZMod (2 ^ m2)`. -/
noncomputable def partialTCount (a q m2 ell : ℕ) (lam : ℝ)
    (y0 : (Fin q → Bool) → ZMod (2 ^ m2)) (r : ZMod (2 ^ m2)) : ℂ :=
  ∑ t ∈ Finset.Ico (2 ^ ell) (2 ^ (ell + 1)), ∑ w : Fin q → Bool,
    if y0 w + ((t : ℕ) : ZMod (2 ^ m2)) * ((a ^ wCount w : ℕ) : ZMod (2 ^ m2)) = r
    then ((lam ^ wCount w : ℝ) : ℂ) else 0

/-- Exact DFT factorisation of `partialTCount` into `D_{2^ell}` and `sliceSum`. -/
theorem partial_t_dft_factorisation (a q m2 ell : ℕ) (lam : ℝ)
    (y0 : (Fin q → Bool) → ZMod (2 ^ m2)) (v : ZMod (2 ^ m2)) :
    dft (2 ^ m2) (partialTCount a q m2 ell lam y0) v =
      ((2 ^ ell : ℕ) : ℂ) * ∑ k ∈ Finset.range (q + 1),
        ((lam ^ k : ℝ) : ℂ) *
          dirichletKernel m2 ell (v * ((a ^ k : ℕ) : ZMod (2 ^ m2))) *
          sliceSum (2 ^ m2) q k y0 v := by
  have : NeZero (2 ^ m2) := ⟨by positivity⟩
  set T : Finset ℕ := Finset.Ico (2 ^ ell) (2 ^ (ell + 1))
  have h2ell_ne : ((2 ^ ell : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hstep1 : dft (2 ^ m2) (partialTCount a q m2 ell lam y0) v =
      ∑ t ∈ T, ∑ w : Fin q → Bool, ((lam ^ wCount w : ℝ) : ℂ) *
        eChar (2 ^ m2) (v * (y0 w + ((t : ℕ) : ZMod (2 ^ m2)) *
          ((a ^ wCount w : ℕ) : ZMod (2 ^ m2)))) := by
    unfold dft partialTCount
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp_rw [show ∀ r : ZMod (2 ^ m2),
      (if y0 w + ((t : ℕ) : ZMod (2 ^ m2)) * ((a ^ wCount w : ℕ) : ZMod (2 ^ m2)) = r
       then ((lam ^ wCount w : ℝ) : ℂ) else 0) * eChar (2 ^ m2) (v * r) =
      if y0 w + ((t : ℕ) : ZMod (2 ^ m2)) * ((a ^ wCount w : ℕ) : ZMod (2 ^ m2)) = r
      then ((lam ^ wCount w : ℝ) : ℂ) * eChar (2 ^ m2) (v * r) else 0 by
      intro r; split_ifs <;> ring]
    simp
  rw [hstep1, Finset.sum_comm]
  have hstep2 : ∑ w : Fin q → Bool, ∑ t ∈ T, ((lam ^ wCount w : ℝ) : ℂ) *
        eChar (2 ^ m2) (v * (y0 w + ((t : ℕ) : ZMod (2 ^ m2)) *
          ((a ^ wCount w : ℕ) : ZMod (2 ^ m2)))) =
      ((2 ^ ell : ℕ) : ℂ) * ∑ w : Fin q → Bool, ((lam ^ wCount w : ℝ) : ℂ) *
        dirichletKernel m2 ell (v * ((a ^ wCount w : ℕ) : ZMod (2 ^ m2))) *
        eChar (2 ^ m2) (v * y0 w) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
    have hfac : ∀ t ∈ T,
        ((lam ^ wCount w : ℝ) : ℂ) * eChar (2 ^ m2) (v * (y0 w + ((t : ℕ) : ZMod (2 ^ m2)) *
          ((a ^ wCount w : ℕ) : ZMod (2 ^ m2)))) =
        (((lam ^ wCount w : ℝ) : ℂ) * eChar (2 ^ m2) (v * y0 w)) *
          eChar (2 ^ m2) (((t : ℕ) : ZMod (2 ^ m2)) *
            (v * ((a ^ wCount w : ℕ) : ZMod (2 ^ m2)))) := fun t _ => by
      rw [mul_add, eChar_add, mul_assoc]; congr 2; congr 1; ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]; unfold dirichletKernel
    change _ = ((2 ^ ell : ℕ) : ℂ) *
      (((lam ^ wCount w : ℝ) : ℂ) * ((1 / ((2 ^ ell : ℕ) : ℂ)) *
        ∑ t ∈ T, eChar (2 ^ m2) (((t : ℕ) : ZMod (2 ^ m2)) *
          (v * ((a ^ wCount w : ℕ) : ZMod (2 ^ m2))))) *
      eChar (2 ^ m2) (v * y0 w))
    field_simp [h2ell_ne]
  rw [hstep2]; congr 1
  have hmaps : ∀ w ∈ (Finset.univ : Finset (Fin q → Bool)),
      wCount w ∈ Finset.range (q + 1) := fun w _ => Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin q)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun w => ((lam ^ wCount w : ℝ) : ℂ) *
      dirichletKernel m2 ell (v * ((a ^ wCount w : ℕ) : ZMod (2 ^ m2))) *
      eChar (2 ^ m2) (v * y0 w))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ∑ w ∈ sliceWords q k, _ = _; unfold sliceSum; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]

/-! ## Section 3: Zero-`y_0`-dispersion lower bound & odd-coset cancellation -/

/-- Exact non-zero-mode Parseval energy of a single `k`-slice with constant `y_0`. -/
theorem zero_y0_dispersion_kslice_energy {a q k m2 ell : ℕ}
    (hℓ : ell ≤ m2) (ha : Odd a) {lam : ℝ} (hlam : 0 ≤ lam)
    (y0 : (Fin q → Bool) → ZMod (2 ^ m2)) (ck : ZMod (2 ^ m2))
    (hconst : ∀ w ∈ sliceWords q k, y0 w = ck) :
    ∑ v ∈ Finset.univ.erase (0 : ZMod (2 ^ m2)),
      ‖((2 ^ ell : ℕ) : ℂ) * ((lam ^ k : ℝ) : ℂ) *
          dirichletKernel m2 ell (v * ((a ^ k : ℕ) : ZMod (2 ^ m2))) *
          sliceSum (2 ^ m2) q k y0 v‖ ^ 2 =
      (2 : ℝ) ^ (2 * ell) * lam ^ (2 * k) * (Nat.choose q k : ℝ) ^ 2 *
        ((2 : ℝ) ^ (m2 - ell) - 1) := by
  have : NeZero (2 ^ m2) := ⟨by positivity⟩
  have hcop : Nat.Coprime (a ^ k) (2 ^ m2) :=
    ((Nat.coprime_two_right.mpr ha).pow_left k).pow_right m2
  have hmul : ((a ^ k : ℕ) : ZMod (2 ^ m2)) * (((a ^ k : ℕ) : ZMod (2 ^ m2))⁻¹) = 1 :=
    ZMod.coe_mul_inv_eq_one (a ^ k) hcop
  have hmul' : (((a ^ k : ℕ) : ZMod (2 ^ m2))⁻¹) * ((a ^ k : ℕ) : ZMod (2 ^ m2)) = 1 := by
    rw [mul_comm, hmul]
  have hslice_norm : ∀ v : ZMod (2 ^ m2),
      ‖sliceSum (2 ^ m2) q k y0 v‖ = (Nat.choose q k : ℝ) := fun v => by
    unfold sliceSum
    rw [Finset.sum_congr rfl fun w hw => by rw [hconst w hw], Finset.sum_const,
      card_wCount_eq, nsmul_eq_mul, norm_mul, Complex.norm_natCast, norm_eChar, mul_one]
  have hterm : ∀ v : ZMod (2 ^ m2),
      ‖((2 ^ ell : ℕ) : ℂ) * ((lam ^ k : ℝ) : ℂ) *
          dirichletKernel m2 ell (v * ((a ^ k : ℕ) : ZMod (2 ^ m2))) *
          sliceSum (2 ^ m2) q k y0 v‖ ^ 2 =
      (2 : ℝ) ^ (2 * ell) * lam ^ (2 * k) * (Nat.choose q k : ℝ) ^ 2 *
        ‖dirichletKernel m2 ell (v * ((a ^ k : ℕ) : ZMod (2 ^ m2)))‖ ^ 2 := fun v => by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hlam k), hslice_norm v]
    push_cast
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm ell 2, mul_comm k 2]; ring
  simp_rw [hterm]; rw [← Finset.mul_sum]; congr 1
  let e : ZMod (2 ^ m2) ≃ ZMod (2 ^ m2) :=
    { toFun := fun v => v * ((a ^ k : ℕ) : ZMod (2 ^ m2))
      invFun := fun v => v * (((a ^ k : ℕ) : ZMod (2 ^ m2))⁻¹)
      left_inv := fun v => by dsimp only; rw [mul_assoc, hmul, mul_one]
      right_inv := fun v => by dsimp only; rw [mul_assoc, hmul', mul_one] }
  have hbij : ∑ v ∈ Finset.univ.erase (0 : ZMod (2 ^ m2)),
        ‖dirichletKernel m2 ell (v * ((a ^ k : ℕ) : ZMod (2 ^ m2)))‖ ^ 2 =
      ∑ v ∈ Finset.univ.erase (0 : ZMod (2 ^ m2)), ‖dirichletKernel m2 ell v‖ ^ 2 :=
    Finset.sum_bij (fun v _ => e v)
      (fun v hv => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hv).1
        (e.injective (by simpa [e] using h)), Finset.mem_univ _⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun v hv => ⟨e.symm v, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hv).1
        (by rw [← e.apply_symm_apply v, h]; simp [e]), Finset.mem_univ _⟩,
        e.apply_symm_apply v⟩)
      (fun _ _ => rfl)
  rw [hbij]
  have htot := dirichletKernel_parseval_energy hℓ
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod (2 ^ m2))),
    dirichletKernel_zero, norm_one, one_pow] at htot
  linarith

/-- Normalised zero-`y_0`-dispersion collision energy summed over `k`-slice diagonals. -/
noncomputable def oneAddRNoY0 (q m2 ell : ℕ) (lam : ℝ) : ℝ :=
  (2 : ℝ) ^ (m2 - ell) * ∑ k ∈ Finset.range (q + 1), (pWeight q lam k) ^ 2

/-- Exact total zero-`y_0`-dispersion lower bound:
`1 + R_{no-y0} >= 2^(m2 - ell) * ∑_k pWeight(k)^2 >= 2^(m2 - ell) / (q + 1)`. -/
theorem zero_y0_dispersion_total_lower_bound {q m2 ell : ℕ} (hℓ : ell ≤ m2)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (2 : ℝ) ^ (m2 - ell) / ((q : ℝ) + 1) ≤
      (2 : ℝ) ^ (m2 - ell) * ∑ k ∈ Finset.range (q + 1), (pWeight q lam k) ^ 2 ∧
    (2 : ℝ) ^ (m2 - ell) * ∑ k ∈ Finset.range (q + 1), (pWeight q lam k) ^ 2 ≤
      oneAddRNoY0 q m2 ell lam := by
  have _hℓ := hℓ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (q + 1))
    (fun _ => (1 : ℝ)) (fun k => pWeight q lam k)
  simp only [one_mul, one_pow, sum_pWeight_eq_one hlam, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at hcs
  have hsum_lb : 1 / ((q : ℝ) + 1) ≤ ∑ k ∈ Finset.range (q + 1), (pWeight q lam k) ^ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) + 1)]; linarith
  exact ⟨by simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hsum_lb (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m2 - ell)), le_refl _⟩

/-- Genuine normalised collision lower bound directly on `partialTCount` whenever
`y_0` is constant on each Hamming-weight `k`-slice. -/
theorem zero_y0_dispersion_partialTCount_lower_bound {a q m2 ell : ℕ}
    (hℓ : ell ≤ m2) (ha : Odd a) {lam : ℝ} (hlam : 0 ≤ lam)
    (y0 : (Fin q → Bool) → ZMod (2 ^ m2)) (c : ℕ → ZMod (2 ^ m2))
    (hconst : ∀ w : Fin q → Bool, y0 w = c (wCount w)) :
    oneAddRNoY0 q m2 ell lam ≤
      (2 : ℝ) ^ m2 * (∑ r : ZMod (2 ^ m2), (partialTCount a q m2 ell lam y0 r).re ^ 2) /
        ((2 : ℝ) ^ ell * (1 + lam) ^ q) ^ 2 := by
  have : NeZero (2 ^ m2) := ⟨by positivity⟩
  set T : Finset ℕ := Finset.Ico (2 ^ ell) (2 ^ (ell + 1))
  set Nk : ℕ → ZMod (2 ^ m2) → ℝ := fun k r => ∑ t ∈ T, ∑ w ∈ sliceWords q k,
    if c k + ((t : ℕ) : ZMod (2 ^ m2)) * ((a ^ k : ℕ) : ZMod (2 ^ m2)) = r
    then lam ^ k else 0
  have hre_eq : ∀ r : ZMod (2 ^ m2),
      (partialTCount a q m2 ell lam y0 r).re = ∑ k ∈ Finset.range (q + 1), Nk k r := fun r => by
    unfold partialTCount; simp only [Complex.re_sum]
    have hswap : ∑ t ∈ T, ∑ w : Fin q → Bool,
          (if y0 w + ((t : ℕ) : ZMod (2 ^ m2)) * ((a ^ wCount w : ℕ) : ZMod (2 ^ m2)) = r
           then ((lam ^ wCount w : ℝ) : ℂ) else 0).re =
        ∑ t ∈ T, ∑ k ∈ Finset.range (q + 1), ∑ w ∈ sliceWords q k,
          if c k + ((t : ℕ) : ZMod (2 ^ m2)) * ((a ^ k : ℕ) : ZMod (2 ^ m2)) = r
          then lam ^ k else 0 := Finset.sum_congr rfl fun t _ => by
      have hmaps : ∀ w ∈ (Finset.univ : Finset (Fin q → Bool)),
          wCount w ∈ Finset.range (q + 1) := fun w _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin q)))
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ∑ w ∈ sliceWords q k, _ = _
      exact Finset.sum_congr rfl fun w hw => by
        rw [hconst w, (Finset.mem_filter.mp hw).2]
        split_ifs
        · exact Complex.ofReal_re (lam ^ k)
        · exact Complex.zero_re
    rw [hswap, Finset.sum_comm]
  have hsum_le : ∑ k ∈ Finset.range (q + 1), ∑ r : ZMod (2 ^ m2), (Nk k r) ^ 2 ≤
      ∑ r : ZMod (2 ^ m2), (partialTCount a q m2 ell lam y0 r).re ^ 2 := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun r _ => ?_; rw [hre_eq r]
    exact sum_sq_le_sq_sum _ _ fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hslice_eq : ∀ k : ℕ, (2 : ℝ) ^ ell * (lam ^ k * (Nat.choose q k : ℝ)) ^ 2 ≤
      ∑ r : ZMod (2 ^ m2), (Nk k r) ^ 2 := fun k => by
    have hunit : IsUnit ((a ^ k : ℕ) : ZMod (2 ^ m2)) :=
      (ZMod.isUnit_iff_coprime (a ^ k) (2 ^ m2)).mpr
        (((Nat.coprime_two_right.mpr ha).pow_left k).pow_right m2)
    let φ : ℕ → ZMod (2 ^ m2) := fun t =>
      c k + ((t : ℕ) : ZMod (2 ^ m2)) * ((a ^ k : ℕ) : ZMod (2 ^ m2))
    have hinj : Set.InjOn φ (T : Set ℕ) := fun t1 ht1 t2 ht2 heq =>
      ico_pow2_eq_of_zmod_eq hℓ ht1 ht2 (hunit.mul_right_cancel (add_left_cancel heq))
    have hge_term : ∀ t ∈ T, lam ^ k * (Nat.choose q k : ℝ) ≤ Nk k (φ t) := fun t ht => by
      have hsingle := Finset.single_le_sum
        (f := fun t' : ℕ => ∑ w ∈ sliceWords q k, if φ t' = φ t then lam ^ k else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) ht
      have hval : ∑ _w ∈ sliceWords q k, lam ^ k = lam ^ k * (Nat.choose q k : ℝ) := by
        rw [Finset.sum_const, card_wCount_eq, nsmul_eq_mul, mul_comm]
      simpa [Nk, φ, card_wCount_eq, mul_comm] using hsingle
    calc
      (2 : ℝ) ^ ell * (lam ^ k * (Nat.choose q k : ℝ)) ^ 2
          = ∑ _t ∈ T, (lam ^ k * (Nat.choose q k : ℝ)) ^ 2 := by
              rw [Finset.sum_const, card_ico_pow2, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ t ∈ T, (Nk k (φ t)) ^ 2 :=
            Finset.sum_le_sum fun t ht => pow_le_pow_left₀ (by positivity) (hge_term t ht) 2
      _ = ∑ r ∈ T.image φ, (Nk k r) ^ 2 := (Finset.sum_image (f := fun r => (Nk k r) ^ 2) hinj).symm
      _ ≤ ∑ r : ZMod (2 ^ m2), (Nk k r) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ ell * (1 + lam) ^ q) ^ 2)]
  have hlhs_eq : oneAddRNoY0 q m2 ell lam * ((2 : ℝ) ^ ell * (1 + lam) ^ q) ^ 2 =
      (2 : ℝ) ^ m2 * ∑ k ∈ Finset.range (q + 1),
        (2 : ℝ) ^ ell * (lam ^ k * (Nat.choose q k : ℝ)) ^ 2 := by
    unfold oneAddRNoY0 pWeight
    rw [← Finset.mul_sum, show (2 : ℝ) ^ m2 = (2 : ℝ) ^ ell * (2 : ℝ) ^ (m2 - ell) by
      rw [← pow_add, Nat.add_sub_of_le hℓ],
      show ∑ k ∈ Finset.range (q + 1), ((Nat.choose q k : ℝ) * lam ^ k / (1 + lam) ^ q) ^ 2 =
        (∑ k ∈ Finset.range (q + 1), (lam ^ k * (Nat.choose q k : ℝ)) ^ 2) /
          ((1 + lam) ^ q) ^ 2 by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by rw [div_pow]; ring]
    field_simp [show (1 + lam) ^ q ≠ 0 by positivity]
  rw [hlhs_eq]
  exact mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun k _ => hslice_eq k).trans hsum_le) (by positivity)

/-- Mandatory `> 1/2` bits-per-`m_2` `y_0`-cancellation barrier under zero dispersion. -/
theorem eps_no_y0_barrier {c0 α β : ℝ} (hc0_pos : 0 < c0) (hc0_lt : c0 < 1 / 2)
    (hα : 0 ≤ α) (hβα : 2 * α < β) :
    1 / 2 < 1 - α / β ∧ c0 < 1 - α / β ∧
    c0 * (1 - 2 * α / β) + 1 / 2 < 1 - α / β := by
  have hβ : 0 < β := by linarith
  have hhalf : α / β < 1 / 2 := (div_lt_iff₀ hβ).mpr (by linarith)
  have h2ab : 2 * α / β = 2 * (α / β) := by ring
  have hpos_fac : 0 < 1 - 2 * α / β := by linarith
  have _hc0_pos := hc0_pos
  exact ⟨by linarith, by linarith, by nlinarith⟩

/-- Exact odd-coset four-term cancellation mod 8 for all odd `v : ℤ` and `d ∈ {1, 2, 3}`. -/
theorem odd_coset_four_term_cancellation (v : ℤ) (hv : Odd v) (d : ℤ)
    (hd : d = 1 ∨ d = 2 ∨ d = 3) :
    eChar 8 ((v * d : ℤ) : ZMod 8) + eChar 8 ((3 * v * d : ℤ) : ZMod 8) +
    eChar 8 ((-(v * d) : ℤ) : ZMod 8) + eChar 8 ((-(3 * v * d) : ℤ) : ZMod 8) = 0 := by
  have h4 : eChar 8 (4 : ZMod 8) = -1 := by
    unfold eChar
    have hv4 : ((4 : ZMod 8).val : ℂ) = 4 := by rw [ZMod.val_ofNat]; norm_num
    rw [hv4, Nat.cast_ofNat,
      show 2 * (Real.pi : ℂ) * Complex.I * 4 / (8 : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hshift : ∀ x : ZMod 8, eChar 8 (x + 4) = -eChar 8 x := fun x => by
    rw [eChar_add, h4, mul_neg_one]
  have h5 : eChar 8 (5 : ZMod 8) = -eChar 8 1 := by
    simpa [show (1 : ZMod 8) + 4 = 5 by decide] using hshift 1
  have h6 : eChar 8 (6 : ZMod 8) = -eChar 8 2 := by
    simpa [show (2 : ZMod 8) + 4 = 6 by decide] using hshift 2
  have h7 : eChar 8 (7 : ZMod 8) = -eChar 8 3 := by
    simpa [show (3 : ZMod 8) + 4 = 7 by decide] using hshift 3
  set x : ZMod 8 := ((v * d : ℤ) : ZMod 8)
  have hgoal : eChar 8 x + eChar 8 (3 * x) + eChar 8 (-x) + eChar 8 (-(3 * x)) = 0 := by
    rcases hv with ⟨m, rfl⟩
    have hz : ∀ r : ℤ, ((2 * m + 1) * d) % 8 = r → x = (r : ZMod 8) := fun r hr => by
      dsimp only [x]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).mpr
        (Int.dvd_of_emod_eq_zero (by omega))
    have hm : ((2 * m + 1) * d) % 8 = 1 ∨ ((2 * m + 1) * d) % 8 = 2 ∨
        ((2 * m + 1) * d) % 8 = 3 ∨ ((2 * m + 1) * d) % 8 = 5 ∨
        ((2 * m + 1) * d) % 8 = 6 ∨ ((2 * m + 1) * d) % 8 = 7 := by
      rcases hd with rfl | rfl | rfl <;> omega
    rcases hm with h | h | h | h | h | h
    · rw [hz 1 h]; norm_num
      rw [show (-(1 : ZMod 8)) = 7 by decide, show (-(3 : ZMod 8)) = 5 by decide, h5, h7]; ring
    · rw [hz 2 h]; norm_num
      rw [show (-(2 : ZMod 8)) = 6 by decide, show (-(6 : ZMod 8)) = 2 by decide, h6]; ring
    · rw [hz 3 h]; norm_num
      rw [show (9 : ZMod 8) = 1 by decide, show (-(3 : ZMod 8)) = 5 by decide,
          show (-(1 : ZMod 8)) = 7 by decide, h5, h7]; ring
    · rw [hz 5 h]; norm_num
      rw [show (15 : ZMod 8) = 7 by decide, show (-(5 : ZMod 8)) = 3 by decide,
          show (-(7 : ZMod 8)) = 1 by decide, h5, h7]; ring
    · rw [hz 6 h]; norm_num
      rw [show (18 : ZMod 8) = 2 by decide, show (-(6 : ZMod 8)) = 2 by decide,
          show (-(2 : ZMod 8)) = 6 by decide, h6]; ring
    · rw [hz 7 h]; norm_num
      rw [show (21 : ZMod 8) = 5 by decide, show (-(7 : ZMod 8)) = 1 by decide,
          show (-(5 : ZMod 8)) = 3 by decide, h5, h7]; ring
  rw [show ((3 * v * d : ℤ) : ZMod 8) = 3 * x by dsimp only [x]; push_cast; ring,
    show ((-(v * d) : ℤ) : ZMod 8) = -x by dsimp only [x]; push_cast; ring,
    show ((-(3 * v * d) : ℤ) : ZMod 8) = -(3 * x) by dsimp only [x]; push_cast; ring]
  exact hgoal

/-! ## Section 4: Prefix-suffix bijection, carry quotient, & bilinear CS (`DE-0676(b)`) -/

/-- Exact prefix-suffix bijection `x0v ↦ a^{-ku} (x0v - y0u)` on `ZMod (2 ^ q2)` for odd `a`. -/
theorem de0676b_prefix_suffix_bijection (a q2 ku : ℕ) (ha : Odd a) (y0u : ZMod (2 ^ q2)) :
    Function.Bijective
      (fun x0v : ZMod (2 ^ q2) => (((a ^ ku : ℕ) : ZMod (2 ^ q2))⁻¹) * (x0v - y0u)) := by
  have : NeZero (2 ^ q2) := ⟨by positivity⟩
  have hmul : ((a ^ ku : ℕ) : ZMod (2 ^ q2)) * (((a ^ ku : ℕ) : ZMod (2 ^ q2))⁻¹) = 1 :=
    ZMod.coe_mul_inv_eq_one (a ^ ku) (((Nat.coprime_two_right.mpr ha).pow_left ku).pow_right q2)
  have hmul' : (((a ^ ku : ℕ) : ZMod (2 ^ q2))⁻¹) * ((a ^ ku : ℕ) : ZMod (2 ^ q2)) = 1 := by
    rw [mul_comm, hmul]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fun x0p => y0u + ((a ^ ku : ℕ) : ZMod (2 ^ q2)) * x0p,
      fun x0v => by dsimp only; rw [← mul_assoc, hmul, one_mul, add_sub_cancel],
      fun x0p => by dsimp only; rw [add_sub_cancel_left, ← mul_assoc, hmul', one_mul]⟩

/-- Exact Euclidean floor identity for the prefix-suffix carry quotient `s`. -/
theorem de0676b_carry_quotient_floor_eq (a q2 ku y0u x0p x0v s : ℕ)
    (hx0v : x0v < 2 ^ q2) (heq : y0u + a ^ ku * x0p = x0v + 2 ^ q2 * s) :
    s = (y0u + a ^ ku * x0p) / 2 ^ q2 := by
  rw [heq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx0v, zero_add]

/-- Exact additive character factorisation lifted from `2^m2` to `2^(q2 + m2)`. -/
theorem de0676b_char_factorisation_mod_q2_plus_m2 (a q2 m2 ku y0u x0p x0v s v : ℕ)
    (heq : y0u + a ^ ku * x0p = x0v + 2 ^ q2 * s) :
    eChar (2 ^ m2) ((v * s : ℕ) : ZMod (2 ^ m2)) *
        eChar (2 ^ (q2 + m2)) ((v * x0v : ℕ) : ZMod (2 ^ (q2 + m2))) =
      eChar (2 ^ (q2 + m2)) ((v * y0u : ℕ) : ZMod (2 ^ (q2 + m2))) *
        eChar (2 ^ (q2 + m2)) ((v * (a ^ ku * x0p) : ℕ) : ZMod (2 ^ (q2 + m2))) := by
  have : NeZero (2 ^ m2) := ⟨by positivity⟩
  have : NeZero (2 ^ (q2 + m2)) := ⟨by positivity⟩
  have hlift : eChar (2 ^ m2) ((v * s : ℕ) : ZMod (2 ^ m2)) =
      eChar (2 ^ (q2 + m2)) ((v * (2 ^ q2 * s) : ℕ) : ZMod (2 ^ (q2 + m2))) := by
    rw [eChar_natCast_eq_pow, eChar_natCast_eq_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    have h1 : ((2 ^ m2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have h2 : ((2 ^ q2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    rw [pow_add]; push_cast at h1 h2 ⊢; field_simp [h1, h2]
  rw [hlift, ← eChar_add, ← eChar_add, ← Nat.cast_add, ← Nat.cast_add]; congr 1; congr 1
  calc
    v * (2 ^ q2 * s) + v * x0v = v * (x0v + 2 ^ q2 * s) := by ring
    _ = v * (y0u + a ^ ku * x0p) := by rw [← heq]
    _ = v * y0u + v * (a ^ ku * x0p) := by ring

/-- Prefix-suffix bilinear Cauchy-Schwarz eliminating any unit-modulus `v`-phase. -/
theorem prefix_suffix_bilinear_cs (q2 : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (phase U : (Fin q2 → Bool) → ℂ) (hphase : ∀ v : Fin q2 → Bool, ‖phase v‖ = 1) :
    ‖∑ v : Fin q2 → Bool, ((lam ^ wCount v : ℝ) : ℂ) * phase v * U v‖ ^ 2 ≤
      (1 + lam) ^ q2 * ∑ v : Fin q2 → Bool, lam ^ wCount v * ‖U v‖ ^ 2 := by
  have htri : ‖∑ v : Fin q2 → Bool, ((lam ^ wCount v : ℝ) : ℂ) * phase v * U v‖ ≤
      ∑ v : Fin q2 → Bool,
        Real.sqrt (lam ^ wCount v) * (Real.sqrt (lam ^ wCount v) * ‖U v‖) :=
    (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun v _ => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hlam _),
        hphase v, mul_one, ← mul_assoc, Real.mul_self_sqrt (pow_nonneg hlam _)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun v : Fin q2 → Bool => Real.sqrt (lam ^ wCount v))
    (fun v : Fin q2 → Bool => Real.sqrt (lam ^ wCount v) * ‖U v‖)
  have hsq1 : ∑ v : Fin q2 → Bool, (Real.sqrt (lam ^ wCount v)) ^ 2 = (1 + lam) ^ q2 := by
    rw [Finset.sum_congr rfl fun v _ => Real.sq_sqrt (pow_nonneg hlam _)]
    exact sum_lam_pow_wCount q2 lam
  have hsq2 : ∑ v : Fin q2 → Bool, (Real.sqrt (lam ^ wCount v) * ‖U v‖) ^ 2 =
      ∑ v : Fin q2 → Bool, lam ^ wCount v * ‖U v‖ ^ 2 :=
    Finset.sum_congr rfl fun v _ => by rw [mul_pow, Real.sq_sqrt (pow_nonneg hlam _)]
  rw [hsq1, hsq2] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

/-- Explicit non-vacuity witness exercising all four Pillar 2 barriers. -/
theorem pillar2_nonvacuity_witness :
    ((1 : ℝ) + 1 ^ 2 < (1 + 1 / Real.sqrt 3) ^ 2 ∧
      (1 + (1 : ℝ)) ^ 2 / (1 + 1 / Real.sqrt 3) ^ 2 < (1 + (1 : ℝ)) ^ 2 / (1 + 1 ^ 2)) ∧
    dirichletKernel 3 1 ((4 : ZMod 8) * ((3 ^ 1 : ℕ) : ZMod 8)) = 0 ∧
    ∑ v : ZMod 8, ‖dirichletKernel 3 1 v‖ ^ 2 = 4 ∧
    (4 : ℝ) / 5 ≤ oneAddRNoY0 4 3 1 1 ∧
    ((1 / 2 : ℝ) < 1 - 0 / (1 / 10) ∧ (1 / 20 : ℝ) < 1 - 0 / (1 / 10) ∧
      (1 / 20 : ℝ) * (1 - 2 * 0 / (1 / 10)) + 1 / 2 < 1 - 0 / (1 / 10)) ∧
    (eChar 8 ((1 * 1 : ℤ) : ZMod 8) + eChar 8 ((3 * 1 * 1 : ℤ) : ZMod 8) +
      eChar 8 ((-(1 * 1) : ℤ) : ZMod 8) + eChar 8 ((-(3 * 1 * 1) : ℤ) : ZMod 8) = 0) ∧
    (1 : ℕ) = (1 + 3 ^ 1 * 2) / 2 ^ 2 := by
  have h1_lt : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨⟨(de0675a_archimedean_iff (by norm_num)).mpr h1_lt,
      (de0676a_shifted_arch_gap_iff (by norm_num)).mpr h1_lt⟩,
    dirichletKernel_annihilation (m2 := 3) (ell := 1) (a := 3) (k := 1)
      (by decide) (by decide) (4 : ZMod 8) (by decide) (by decide),
    (dirichletKernel_parseval_energy (m2 := 3) (ell := 1) (by decide)).trans (by norm_num),
    ?_, eps_no_y0_barrier (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    odd_coset_four_term_cancellation 1 (by decide) 1 (Or.inl rfl),
    de0676b_carry_quotient_floor_eq 3 2 1 1 2 3 1 (by decide) (by decide)⟩
  have hlb := zero_y0_dispersion_total_lower_bound (q := 4) (m2 := 3) (ell := 1)
    (by decide) (lam := 1) (by norm_num)
  exact (by norm_num : (4 : ℝ) / 5 = (2 : ℝ) ^ (3 - 1) / (((4 : ℕ) : ℝ) + 1)).trans_le
    (hlb.1.trans hlb.2)

end PostTaoBridge.OddCArchimedeanLiftAndZeroDispersionBase

/- APAF Bioinformatics | OddCArchimedeanLiftAndZeroDispersionBase.lean | Approved | 2026-12-31 -/
