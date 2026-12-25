/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.KrasikovProfiniteContinuityBase

/-!
# Profinite Variational Continuity, Realising `p`-Adic Thread, & `#645` Bundle

Builds unconditionally (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; `collatz_conjecture_closed = false`) on top of
`KrasikovProfiniteContinuityBase` and `KrasikovProfiniteFarkasBase`:

1. **Realising `p`-Adic Unit Thread Theorem (`exists_realising_padic_thread`):**
   Via Markov's inequality on `ν_*` (`∑ 1/(2m(m+1)) < 1/2`) and a self-contained König tree lemma,
   there exists a projective `p`-adic unit thread `x_* : ℕ → ℕ` (`x_* k ∈ R_k`,
   `x_* (k+1) % p^k = x_* k`) with `h_m(x_* (1+m)) ≤ 2 m (m + 1) ρ_*(p, α)^m` and
   `lim_{m → ∞} h_m(x_* (1+m))^(1/m) = ρ_*(p, α)`.
2. **Stage-1 Collatz equivalence (`reachesSeed_of_no_realising_thread`):**
   For `p = 3` and `α > 0`, ruling out any `3`-adic unit thread with
   `h_m(x_* (1+m)) ≤ 2 m (m + 1) / λ_3(α)^m` forces `|ReachesSeed(w) ∩ [1, X]| ≥ (c_k / w^α) X^α`.
3. **Principal `#645` bundle (`krasikov_profinite_variational_continuity_and_thread_core`).**
-/

namespace CollatzAnalytic.KrasikovProfiniteVariationalAndThreadCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovRealDualReachBridgeBase
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovFeketeSpectralCollapseCore
open CollatzAnalytic.KrasikovPowerMeanCappedEscapeAndP3MartingaleCore
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovBellmanStageOneReachesSeedCore
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovProfiniteContinuityBase

/-! ## 3. Realising `p`-Adic Unit Thread Theorem (Markov + König Tree) -/

private lemma telescoping_markov_sum (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (2 * (m : ℝ) * ((m : ℝ) + 1)) =
      (1 : ℝ) / 2 - (1 : ℝ) / (2 * ((N : ℝ) + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hins : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by simp [Finset.mem_Icc]
      rw [hins, Finset.sum_insert hnot, ih]
      push_cast
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [h1, h2]; ring

private lemma tendsto_poly_rpow_inv_one :
    Tendsto (fun m : ℕ => (2 * (m : ℝ) * ((m : ℝ) + 1)) ^ ((1 : ℝ) / (m : ℝ))) atTop (nhds 1) := by
  have hlog_eq : ∀ᶠ m : ℕ in atTop,
      (2 * (m : ℝ) * ((m : ℝ) + 1)) ^ ((1 : ℝ) / (m : ℝ)) =
        Real.exp (Real.log (2 * (m : ℝ) * ((m : ℝ) + 1)) / (m : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * (m : ℝ) * ((m : ℝ) + 1))]
    congr 1; ring
  have hlog_tend : Tendsto (fun m : ℕ => Real.log (2 * (m : ℝ) * ((m : ℝ) + 1)) / (m : ℝ))
      atTop (nhds 0) := by
    refine squeeze_zero'
      (Filter.eventually_atTop.mpr ⟨1, fun m hm => div_nonneg
        (Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]))
        (Nat.cast_nonneg m)⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
      (show Tendsto (fun m : ℕ => 4 / Real.sqrt (m : ℝ)) atTop (nhds 0) from by
        have hsqrt : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.div_atTop hsqrt)
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hlog_le : Real.log (2 * (m : ℝ) * ((m : ℝ) + 1)) ≤ 4 * Real.sqrt (m : ℝ) := by
      have h1 : 2 * (m : ℝ) * ((m : ℝ) + 1) ≤ (4 * (m : ℝ)) ^ (2 : ℕ) := by nlinarith
      have h2 : Real.log (2 * (m : ℝ) * ((m : ℝ) + 1)) ≤ 2 * Real.log (4 * (m : ℝ)) := by
        have hl := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at hl; push_cast at hl; exact hl
      have hs : Real.log (4 * (m : ℝ)) = Real.log 4 + 2 * Real.log (Real.sqrt (m : ℝ)) := by
        rw [Real.log_mul (by norm_num) (by linarith)]
        congr 1
        conv_lhs => rw [(Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (m : ℝ))).symm]
        rw [Real.log_pow]; push_cast; rfl
      have hl4 : Real.log 4 ≤ 2 := by
        have h2e := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
      linarith [Real.log_le_sub_one_of_pos hsm, hs, hl4, h2]
    calc Real.log (2 * (m : ℝ) * ((m : ℝ) + 1)) / (m : ℝ)
        ≤ (4 * Real.sqrt (m : ℝ)) / (m : ℝ) := div_le_div_of_nonneg_right hlog_le (by linarith)
      _ = 4 / Real.sqrt (m : ℝ) := by
          field_simp [hsm.ne', (by linarith : (m : ℝ) ≠ 0)]
          rw [Real.sq_sqrt (by linarith)]
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_tend
  rw [Real.exp_zero] at hexp
  exact hexp.congr' (hlog_eq.mono fun _ h => h.symm)

private lemma project_sum_eq {p k N : ℕ} {ν : ℕ → ℕ → ℝ} (hp : p.Prime)
    (hproj : IsProjectiveProbSystem p ν)
    (hk : 1 ≤ k) (hkN : k ≤ N) {u : ℕ} (hu : u ∈ coprimeModP p k) :
    ∑ r ∈ (coprimeModP p N).filter (fun r => r % p ^ k = u), ν N r = ν k u := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, N = k + d := ⟨N - k, by omega⟩
  induction d with
  | zero =>
      rw [Nat.add_zero]
      exact Finset.sum_eq_single u
        (fun r hr hne => by
          simp only [Finset.mem_filter] at hr
          exact absurd ((Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr.1).1).symm.trans hr.2) hne)
        (fun hnot =>
          have hmem : u ∈ (coprimeModP p k).filter (fun r => r % p ^ k = u) :=
            Finset.mem_filter.mpr ⟨hu, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1⟩
          absurd hmem hnot)
  | succ d ih =>
      have hdisj : ((coprimeModP p (k + d)).filter (fun s => s % p ^ k = u) : Set ℕ).PairwiseDisjoint
          (fun s => (coprimeModP p (k + d + 1)).filter (fun r => r % p ^ (k + d) = s)) := by
        intro s₁ _ s₂ _ hne; refine Finset.disjoint_left.mpr fun r hr₁ hr₂ => ?_
        exact hne ((Finset.mem_filter.mp hr₁).2.symm.trans (Finset.mem_filter.mp hr₂).2)
      have hunion : (coprimeModP p (k + d + 1)).filter (fun r => r % p ^ k = u) =
          ((coprimeModP p (k + d)).filter (fun s => s % p ^ k = u)).biUnion
            (fun s => (coprimeModP p (k + d + 1)).filter (fun r => r % p ^ (k + d) = s)) := by
        ext r; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨hr, hrm⟩
          have hs_mem : r % p ^ (k + d) ∈ coprimeModP p (k + d) := by
            rw [coprimeModP_mem_iff] at hr ⊢
            refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
            rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]; exact hr.2
          refine ⟨r % p ^ (k + d), ⟨hs_mem, ?_⟩, hr, rfl⟩
          rw [Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega))]; exact hrm
        · rintro ⟨s, ⟨_, hsm⟩, hr, hrs⟩
          exact ⟨hr, by rw [← hsm, ← hrs, Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega))]⟩
      rw [show k + (d + 1) = k + d + 1 by omega, hunion, Finset.sum_biUnion hdisj]
      refine (Finset.sum_congr rfl fun s hs =>
        hproj.proj (k + d) (by omega) s (Finset.mem_filter.mp hs).1).trans (ih (by omega))

private lemma sum_biUnion_le_of_mem_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, ∀ a ∈ t i, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      have h1 : ∑ a ∈ t i ∪ s.biUnion t, f a ≤ ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := by
        have hsd := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
        have hinter_nn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a :=
          Finset.sum_nonneg fun a ha => hf i (Finset.mem_insert_self i s) a (Finset.mem_inter.mp ha).1
        linarith
      exact h1.trans (add_le_add le_rfl (ih fun j hj a ha => hf j (Finset.mem_insert_of_mem hj) a ha))

/-- Self-contained König tree extraction on a projective system of finite nonempty sets. -/
private lemma konig_proj_tree_extract {p : ℕ} (hp : p.Prime)
    (G : ℕ → Finset ℕ)
    (hG_sub : ∀ N : ℕ, ∀ r ∈ G N, r < p ^ (1 + N))
    (hG_ne : ∀ N : ℕ, (G N).Nonempty)
    (hG_proj : ∀ N : ℕ, ∀ r ∈ G (N + 1), r % p ^ (1 + N) ∈ G N) :
    ∃ t : ℕ → ℕ, (∀ N : ℕ, t N ∈ G N) ∧ (∀ N : ℕ, t (N + 1) % p ^ (1 + N) = t N) := by
  have _ := hp
  have hproj_to : ∀ (a d : ℕ), ∀ s ∈ G (a + d), s % p ^ (1 + a) ∈ G a := fun a d => by
    induction d with
    | zero =>
        intro s hs
        rw [Nat.add_zero] at hs
        rwa [Nat.mod_eq_of_lt (hG_sub a s hs)]
    | succ d ih =>
        intro s hs
        have h1 := ih (s % p ^ (1 + (a + d))) (hG_proj (a + d) s hs)
        rwa [Nat.mod_mod_of_dvd s (Nat.pow_dvd_pow p (by omega : 1 + a ≤ 1 + (a + d)))] at h1
  let hasInfExt : ℕ → ℕ → Prop := fun N u => ∀ M : ℕ, N ≤ M → ∃ r ∈ G M, r % p ^ (1 + N) = u
  have hroot : ∃ u ∈ G 0, hasInfExt 0 u := by
    by_contra hno
    push Not at hno
    have hfail : ∀ u ∈ G 0, ∃ M : ℕ, ∀ r ∈ G M, r % p ^ 1 ≠ u := fun u hu => by
      have hnu := hno u hu
      dsimp only [hasInfExt] at hnu
      push Not at hnu
      obtain ⟨M, _, hM⟩ := hnu
      exact ⟨M, hM⟩
    choose fM hfM using fun u : {u // u ∈ G 0} => hfail u.1 u.2
    set Mmax : ℕ := (G 0).attach.sup fM
    obtain ⟨r, hr⟩ := hG_ne Mmax
    have hu0 : r % p ^ 1 ∈ G 0 := hproj_to 0 Mmax r (by simpa using hr)
    set M0 : ℕ := fM ⟨r % p ^ 1, hu0⟩
    have hleM : M0 ≤ Mmax := Finset.le_sup (f := fM) (Finset.mem_attach _ ⟨r % p ^ 1, hu0⟩)
    have hmem : r ∈ G (M0 + (Mmax - M0)) := by rw [Nat.add_sub_cancel' hleM]; exact hr
    have hrM0 : r % p ^ (1 + M0) ∈ G M0 := hproj_to M0 (Mmax - M0) r hmem
    have heq := hfM ⟨r % p ^ 1, hu0⟩ (r % p ^ (1 + M0)) hrM0
    rw [Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : 1 ≤ 1 + M0))] at heq
    exact heq rfl
  have hstep : ∀ (N u : ℕ), hasInfExt N u →
      ∃ v ∈ G (N + 1), v % p ^ (1 + N) = u ∧ hasInfExt (N + 1) v := by
    intro N u hinf
    let fib := (G (N + 1)).filter (fun v => v % p ^ (1 + N) = u)
    by_contra hno
    push Not at hno
    have hfail : ∀ v ∈ fib, ∃ M : ℕ, N + 1 ≤ M ∧ ∀ r ∈ G M, r % p ^ (1 + (N + 1)) ≠ v := by
      intro v hv
      have hnv := hno v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
      dsimp only [hasInfExt] at hnv
      push Not at hnv
      exact hnv
    choose fM hfM1 hfM2 using fun v : {v // v ∈ fib} => hfail v.1 v.2
    set Mmax : ℕ := max (N + 1) (fib.attach.sup fM)
    obtain ⟨r, hr, hrm⟩ := hinf Mmax (by omega)
    have hmem1 : r ∈ G ((N + 1) + (Mmax - (N + 1))) := by
      rw [Nat.add_sub_cancel' (le_max_left _ _)]; exact hr
    set v : ℕ := r % p ^ (1 + (N + 1))
    have hv_G : v ∈ G (N + 1) := hproj_to (N + 1) (Mmax - (N + 1)) r hmem1
    have hv_mod : v % p ^ (1 + N) = u := by
      dsimp [v]; rw [Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : 1 + N ≤ 1 + (N + 1)))]; exact hrm
    have hv_fib : v ∈ fib := Finset.mem_filter.mpr ⟨hv_G, hv_mod⟩
    set M0 : ℕ := fM ⟨v, hv_fib⟩
    have hM0_le : M0 ≤ Mmax :=
      (Finset.le_sup (f := fM) (Finset.mem_attach _ ⟨v, hv_fib⟩)).trans (le_max_right _ _)
    have hM0_ge : N + 1 ≤ M0 := hfM1 ⟨v, hv_fib⟩
    have hmem0 : r ∈ G (M0 + (Mmax - M0)) := by rw [Nat.add_sub_cancel' hM0_le]; exact hr
    have hrM0 : r % p ^ (1 + M0) ∈ G M0 := hproj_to M0 (Mmax - M0) r hmem0
    have heq := hfM2 ⟨v, hv_fib⟩ (r % p ^ (1 + M0)) hrM0
    rw [Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : 1 + (N + 1) ≤ 1 + M0))] at heq
    exact heq rfl
  let seq : ∀ N : ℕ, {u : ℕ // u ∈ G N ∧ hasInfExt N u} :=
    Nat.rec ⟨hroot.choose, hroot.choose_spec.1, hroot.choose_spec.2⟩
      (fun N cur =>
        ⟨(hstep N cur.1 cur.2.2).choose,
         (hstep N cur.1 cur.2.2).choose_spec.1,
         (hstep N cur.1 cur.2.2).choose_spec.2.2⟩)
  exact ⟨fun N => (seq N).1, fun N => (seq N).2.1,
    fun N => (hstep N (seq N).1 (seq N).2.2).choose_spec.2.1⟩

/-- **Realising `p`-Adic Unit Thread Theorem (`0` Axioms):**
For every odd prime `p ≥ 3`, `p ∤ c`, and `α > 0`, there exists a projective `p`-adic unit thread
`x_* : ℕ → ℕ` attaining `lim_{m → ∞} h_m(x_* (1 + m))^(1/m) = feketeKrasikovFloor p α`. -/
theorem exists_realising_padic_thread {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    ∃ xstar : ℕ → ℕ,
      (∀ k : ℕ, 1 ≤ k → xstar k ∈ coprimeModP p k) ∧
      (∀ k : ℕ, 1 ≤ k → xstar (k + 1) % p ^ k = xstar k) ∧
      (∀ m : ℕ, 1 ≤ m →
        minSyracuseDensity p c α m ≤ normalizedSyracuseDensity p c α m (xstar (1 + m)) ∧
        normalizedSyracuseDensity p c α m (xstar (1 + m)) ≤
          2 * (m : ℝ) * ((m : ℝ) + 1) * (feketeKrasikovFloor p α) ^ m) ∧
      Tendsto (fun m : ℕ =>
        (normalizedSyracuseDensity p c α m (xstar (1 + m))) ^ ((1 : ℝ) / (m : ℝ)))
        atTop (nhds (feketeKrasikovFloor p α)) := by
  obtain ⟨ν, hproj, hsub⟩ := exists_optimal_projective_subeigen_system hp hp_odd hc hα
  have hlam_pos := kirchhoffLamP_pos hp hα
  set ρ := feketeKrasikovFloor p α
  have hρ_nn : 0 ≤ ρ := by
    have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
        (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
      refine ⟨1, ?_⟩; rintro _ ⟨M, rfl⟩
      exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
        (minSyracuseDensity_le_one hp hp_odd
          (by intro h; have := hp.two_le; have := Int.le_of_dvd one_pos h; omega) hα) (by positivity)
    exact le_trans (Real.rpow_nonneg (minSyracuseDensity_nonneg hp hα) _) (le_ciSup hbdd ⟨1, le_rfl⟩)
  have hmom : ∀ m : ℕ, ∑ u ∈ coprimeModP p (1 + m), ν (1 + m) u * normalizedSyracuseDensity p c α m u ≤ ρ ^ m := by
    intro m
    have hm := subeigen_system_klLiftIter_moment_le hp hα hproj hsub m
    have hdiv := div_le_div_of_nonneg_right hm (pow_pos hlam_pos m).le
    rw [Finset.sum_div] at hdiv
    have hrhs : (ρ * kirchhoffLamP p α) ^ m / (kirchhoffLamP p α) ^ m = ρ ^ m := by
      rw [mul_pow]; field_simp [(pow_pos hlam_pos m).ne']
    rw [hrhs] at hdiv
    refine (Finset.sum_congr rfl fun u _ => ?_).symm.trans_le hdiv
    unfold normalizedSyracuseDensity; ring
  let Bad : ℕ → Finset ℕ := fun m =>
    (coprimeModP p (1 + m)).filter (fun u =>
      2 * (m : ℝ) * ((m : ℝ) + 1) * ρ ^ m < normalizedSyracuseDensity p c α m u)
  let G : ℕ → Finset ℕ := fun N =>
    (coprimeModP p (1 + N)).filter (fun r => ∀ m ∈ Finset.Icc 1 N, r % p ^ (1 + m) ∉ Bad m)
  have hbad_le : ∀ m : ℕ, 1 ≤ m →
      ∑ u ∈ Bad m, ν (1 + m) u ≤ (1 : ℝ) / (2 * (m : ℝ) * ((m : ℝ) + 1)) := fun m hm => by
    have hden_pos : 0 < 2 * (m : ℝ) * ((m : ℝ) + 1) := by positivity
    by_cases hρ0 : ρ = 0
    · have h0 : ∑ u ∈ Bad m, ν (1 + m) u = 0 := Finset.sum_eq_zero fun u hu => by
        have hlt := (Finset.mem_filter.mp hu).2
        rw [hρ0, zero_pow (by omega), mul_zero] at hlt
        have hnu_nn := hproj.nonneg (1 + m) (by omega) u (Finset.mem_filter.mp hu).1
        have hterm0 : ν (1 + m) u * normalizedSyracuseDensity p c α m u = 0 := by
          have hle := hmom m; rw [hρ0, zero_pow (by omega)] at hle
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun v hv =>
            mul_nonneg (hproj.nonneg (1 + m) (by omega) v hv)
              (div_nonneg (klLiftIter_nonneg_on hp hα (fun _ _ => zero_le_one) m v hv)
                (pow_nonneg hlam_pos.le m)))).mp
            (le_antisymm hle (Finset.sum_nonneg fun v hv =>
              mul_nonneg (hproj.nonneg (1 + m) (by omega) v hv)
                (div_nonneg (klLiftIter_nonneg_on hp hα (fun _ _ => zero_le_one) m v hv)
                  (pow_nonneg hlam_pos.le m)))) u (Finset.mem_filter.mp hu).1
        exact (mul_eq_zero.mp hterm0).resolve_right hlt.ne'
      rw [h0]; positivity
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
      have hthr_pos : 0 < 2 * (m : ℝ) * ((m : ℝ) + 1) * ρ ^ m := by positivity
      have hmk : (2 * (m : ℝ) * ((m : ℝ) + 1) * ρ ^ m) * ∑ u ∈ Bad m, ν (1 + m) u ≤ ρ ^ m := by
        rw [Finset.mul_sum]
        calc _ ≤ ∑ u ∈ Bad m, ν (1 + m) u * normalizedSyracuseDensity p c α m u :=
                Finset.sum_le_sum fun u hu => by
                  have hlt := (Finset.mem_filter.mp hu).2
                  nlinarith [hproj.nonneg (1 + m) (by omega) u (Finset.mem_filter.mp hu).1]
          _ ≤ ∑ u ∈ coprimeModP p (1 + m), ν (1 + m) u * normalizedSyracuseDensity p c α m u :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v hv _ =>
                  mul_nonneg (hproj.nonneg (1 + m) (by omega) v hv)
                    (div_nonneg (klLiftIter_nonneg_on hp hα (fun _ _ => zero_le_one) m v hv)
                      (pow_nonneg hlam_pos.le m))
          _ ≤ ρ ^ m := hmom m
      rw [le_div_iff₀ hden_pos]
      have hρm_pos : 0 < ρ ^ m := pow_pos hρ_pos m
      nlinarith
  have hG_ne : ∀ N : ℕ, (G N).Nonempty := fun N => by
    have hcomp_le : ∑ r ∈ (coprimeModP p (1 + N)).filter (fun r => ¬ ∀ m ∈ Finset.Icc 1 N, r % p ^ (1 + m) ∉ Bad m),
        ν (1 + N) r ≤ ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (2 * (m : ℝ) * ((m : ℝ) + 1)) := by
      have hsub : (coprimeModP p (1 + N)).filter (fun r => ¬ ∀ m ∈ Finset.Icc 1 N, r % p ^ (1 + m) ∉ Bad m) ⊆
          (Finset.Icc 1 N).biUnion (fun m => (coprimeModP p (1 + N)).filter (fun r => r % p ^ (1 + m) ∈ Bad m)) := by
        intro r hr
        simp only [Finset.mem_filter, not_forall, not_not] at hr
        rcases hr.2 with ⟨m, hm, hbm⟩
        exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨hr.1, hbm⟩⟩
      calc _ ≤ ∑ r ∈ (Finset.Icc 1 N).biUnion
                (fun m => (coprimeModP p (1 + N)).filter (fun r => r % p ^ (1 + m) ∈ Bad m)),
                ν (1 + N) r :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun r hr _ =>
                hproj.nonneg (1 + N) (by omega) r (by
                  rcases Finset.mem_biUnion.mp hr with ⟨m, _, hrm⟩
                  exact (Finset.mem_filter.mp hrm).1)
        _ ≤ ∑ m ∈ Finset.Icc 1 N,
              ∑ r ∈ (coprimeModP p (1 + N)).filter (fun r => r % p ^ (1 + m) ∈ Bad m), ν (1 + N) r :=
              sum_biUnion_le_of_mem_nonneg _ _ _ fun _ _ r hr =>
                hproj.nonneg (1 + N) (by omega) r (Finset.mem_filter.mp hr).1
        _ = ∑ m ∈ Finset.Icc 1 N, ∑ u ∈ Bad m, ν (1 + m) u := Finset.sum_congr rfl fun m hm => by
              have hm1 := (Finset.mem_Icc.mp hm).1
              have hmN := (Finset.mem_Icc.mp hm).2
              have hdisj : (Bad m : Set ℕ).PairwiseDisjoint
                  (fun u => (coprimeModP p (1 + N)).filter (fun r => r % p ^ (1 + m) = u)) := by
                intro u₁ _ u₂ _ hne; refine Finset.disjoint_left.mpr fun r hr₁ hr₂ => ?_
                exact hne ((Finset.mem_filter.mp hr₁).2.symm.trans (Finset.mem_filter.mp hr₂).2)
              have hu_eq : (coprimeModP p (1 + N)).filter (fun r => r % p ^ (1 + m) ∈ Bad m) =
                  (Bad m).biUnion (fun u => (coprimeModP p (1 + N)).filter (fun r => r % p ^ (1 + m) = u)) := by
                ext r; simp [Finset.mem_biUnion, Finset.mem_filter, and_comm]
              rw [hu_eq, Finset.sum_biUnion hdisj]
              refine Finset.sum_congr rfl fun u hu => ?_
              have hu_mem := (Finset.mem_filter.mp hu).1
              exact project_sum_eq hp hproj (by omega) (by omega) hu_mem
        _ ≤ _ := Finset.sum_le_sum fun m hm => hbad_le m (Finset.mem_Icc.mp hm).1
    have hsum_split := Finset.sum_filter_add_sum_filter_not (coprimeModP p (1 + N))
      (fun r => ∀ m ∈ Finset.Icc 1 N, r % p ^ (1 + m) ∉ Bad m) (ν (1 + N))
    rw [hproj.sum_one (1 + N) (by omega)] at hsum_split
    have hlt_half : ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (2 * (m : ℝ) * ((m : ℝ) + 1)) < 1 / 2 := by
      rw [telescoping_markov_sum N]; linarith [show (0 : ℝ) < 1 / (2 * ((N : ℝ) + 1)) by positivity]
    have hG_pos : (1 : ℝ) / 2 < ∑ r ∈ G N, ν (1 + N) r := by linarith
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hG_pos
    linarith
  -- Self-contained König tree extraction on the finite nonempty sets `G N`.
  have hG_sub : ∀ N : ℕ, ∀ r ∈ G N, r < p ^ (1 + N) := fun N r hr =>
    (coprimeModP_mem_iff.mp (Finset.mem_filter.mp hr).1).1
  have hG_proj : ∀ N : ℕ, ∀ r ∈ G (N + 1), r % p ^ (1 + N) ∈ G N := fun N r hr => by
    rw [Finset.mem_filter] at hr ⊢
    have hr1 := coprimeModP_mem_iff.mp hr.1
    refine ⟨coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩, fun m hm => ?_⟩
    · rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]; exact hr1.2
    · rw [Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by have := (Finset.mem_Icc.mp hm).2; omega))]
      exact hr.2 m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by have := (Finset.mem_Icc.mp hm).2; omega⟩)
  obtain ⟨t, ht_G, ht_proj⟩ := konig_proj_tree_extract hp G hG_sub hG_ne hG_proj
  let xstar : ℕ → ℕ := fun k => if k = 0 then 0 else t (k - 1)
  have hx_mem : ∀ k : ℕ, 1 ≤ k → xstar k ∈ coprimeModP p k := fun k hk => by
    simp only [xstar, show k ≠ 0 by omega, ↓reduceIte]
    have h := (Finset.mem_filter.mp (ht_G (k - 1))).1
    rwa [show 1 + (k - 1) = k by omega] at h
  have hx_proj : ∀ k : ℕ, 1 ≤ k → xstar (k + 1) % p ^ k = xstar k := fun k hk => by
    simp only [xstar, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      show k ≠ 0 by omega, Nat.add_sub_cancel]
    have h := ht_proj (k - 1)
    rwa [show 1 + (k - 1) = k by omega, show k - 1 + 1 = k by omega] at h
  have hx_bds : ∀ m : ℕ, 1 ≤ m →
      minSyracuseDensity p c α m ≤ normalizedSyracuseDensity p c α m (xstar (1 + m)) ∧
      normalizedSyracuseDensity p c α m (xstar (1 + m)) ≤ 2 * (m : ℝ) * ((m : ℝ) + 1) * ρ ^ m := by
    intro m hm
    refine ⟨minSyracuseDensity_le hp (hx_mem (1 + m) (by omega)), ?_⟩
    simp only [xstar, show 1 + m ≠ 0 by omega, ↓reduceIte, show 1 + m - 1 = m by omega]
    have hG := Finset.mem_filter.mp (ht_G m)
    have hnb := hG.2 m (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)
    have hlt := (coprimeModP_mem_iff.mp hG.1).1
    rw [Nat.mod_eq_of_lt hlt] at hnb
    simp only [Bad, Finset.mem_filter, hG.1, true_and, not_lt] at hnb
    exact hnb
  have hmin_dich : (∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity p 1 α M) ∨
      (∀ M : ℕ, 1 ≤ M → minSyracuseDensity p 1 α M = 0) := by
    have h2m : ∀ (k : ℕ), (2 : ℤ) * (((p ^ k + 1) / 2 : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) + 1 := fun k => by
      exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k)
    have hcop_pow : ∀ k : ℕ, IsCoprime (2 : ℤ) ((p ^ k : ℕ) : ℤ) := fun k =>
      Int.isCoprime_iff_nat_coprime.mpr
        ((Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
          have := Nat.dvd_of_mod_eq_zero (by omega : p % 2 = 0)
          have := hp.two_le; omega).pow_right k)
    have hchild_lt : ∀ (k r₀ : ℕ), oddChildModP p 1 k r₀ < p ^ k := fun k r₀ => by
      unfold oddChildModP
      have hposZ : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
      have hnn := Int.emod_nonneg (((p : ℤ) * (r₀ : ℤ) + 1) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) hposZ.ne'
      have hlt := Int.emod_lt_of_pos (((p : ℤ) * (r₀ : ℤ) + 1) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) hposZ
      exact_mod_cast (by rw [Int.toNat_of_nonneg hnn]; exact hlt :
        ((((((p : ℤ) * (r₀ : ℤ) + 1) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) % ((p ^ k : ℕ) : ℤ)).toNat : ℕ) : ℤ) <
          ((p ^ k : ℕ) : ℤ))
    have h2_mul_child : ∀ {k r₀ : ℕ},
        (2 : ℤ) * (oddChildModP p 1 k r₀ : ℤ) ≡ (p : ℤ) * (r₀ : ℤ) + 1 [ZMOD ((p ^ k : ℕ) : ℤ)] :=
      fun {k r₀} => by
        have h1 : (oddChildModP p 1 k r₀ : ℤ) ≡
            ((p : ℤ) * (r₀ : ℤ) + 1) * (((p ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
          rw [oddChildModP_cast_eq 1 hp r₀]; exact Int.mod_modEq _ _
        have h2 := h1.mul_left 2
        have hrew : (2 : ℤ) * (((p : ℤ) * (r₀ : ℤ) + 1) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) =
            ((p : ℤ) * (r₀ : ℤ) + 1) * ((p ^ k : ℕ) : ℤ) + ((p : ℤ) * (r₀ : ℤ) + 1) := by
          linear_combination ((p : ℤ) * (r₀ : ℤ) + 1) * h2m k
        rw [hrew] at h2
        exact h2.trans (Int.modEq_iff_dvd.mpr ⟨-((p : ℤ) * (r₀ : ℤ) + 1), by ring⟩)
    have hchild_mod_p2 : ∀ {k s : ℕ}, 2 ≤ k →
        oddChildModP p 1 k s % p ^ 2 = oddChildModP p 1 2 (s % p) := fun {k s} hk => by
      have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by exact_mod_cast Nat.pow_dvd_pow p hk
      have h1 := (h2_mul_child (k := k) (r₀ := s)).of_dvd hdvd
      have h2 := h2_mul_child (k := 2) (r₀ := s % p)
      have hsr : (p : ℤ) * (s : ℤ) + 1 ≡ (p : ℤ) * ((s % p : ℕ) : ℤ) + 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
        have hm : (s : ℤ) ≡ ((s % p : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
          exact_mod_cast (Nat.mod_modEq s p).symm
        rcases Int.modEq_iff_dvd.mp hm with ⟨q, hq⟩
        exact Int.modEq_iff_dvd.mpr ⟨q, by rw [Nat.cast_pow]; linear_combination (p : ℤ) * hq⟩
      have hdvd_diff : ((p ^ 2 : ℕ) : ℤ) ∣
          (2 : ℤ) * ((oddChildModP p 1 2 (s % p) : ℤ) - (oddChildModP p 1 k s : ℤ)) := by
        simpa [mul_sub] using Int.modEq_iff_dvd.mp (h1.trans (hsr.trans h2.symm))
      have hmod_nat : oddChildModP p 1 k s % p ^ 2 = oddChildModP p 1 2 (s % p) % p ^ 2 := by
        exact_mod_cast Int.modEq_iff_dvd.mpr ((hcop_pow 2).symm.dvd_of_dvd_mul_left hdvd_diff)
      rw [hmod_nat, Nat.mod_eq_of_lt (hchild_lt 2 (s % p))]
    have hmul2_mod_p2 : ∀ {k j r : ℕ}, 2 ≤ k →
        mul2PowP p k j r % p ^ 2 = mul2PowP p 2 (j % Nat.totient (p ^ 2)) (r % p ^ 2) :=
      fun {k j r} hk => by
        unfold mul2PowP
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p hk)]
        have hcop_nat : Nat.Coprime 2 (p ^ 2) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
            have := Nat.dvd_of_mod_eq_zero (by omega : p % 2 = 0)
            have := hp.two_le; omega).pow_right 2
        have h1p : 2 ^ Nat.totient (p ^ 2) ≡ 1 [MOD p ^ 2] := Nat.ModEq.pow_totient hcop_nat
        have hpow : 2 ^ (j % Nat.totient (p ^ 2)) ≡ 2 ^ j [MOD p ^ 2] := by
          have hpq := h1p.pow (j / Nat.totient (p ^ 2))
          rw [one_pow, ← pow_mul] at hpq
          have h := (hpq.mul_right (2 ^ (j % Nat.totient (p ^ 2)))).symm
          rw [one_mul, ← pow_add] at h
          exact h.trans (by rw [Nat.div_add_mod])
        exact (hpow.symm).mul (Nat.mod_modEq r (p ^ 2)).symm
    by_cases h1 : 0 < minSyracuseDensity p 1 α 1
    · left
      have hpos_iter : ∀ M : ℕ, ∀ r ∈ coprimeModP p (1 + M),
          0 < klLiftIter p 1 α 1 (fun _ => 1) M r := fun M => by
        induction M with
        | zero => intro r _; simp [klLiftIter]
        | succ M ih =>
            intro r hr
            have h1_pos : 0 < klLiftIter p 1 α 1 (fun _ => 1) 1 (r % p ^ 2) := by
              have hrm : r % p ^ 2 ∈ coprimeModP p 2 := by
                have hr' := coprimeModP_mem_iff.mp hr
                refine coprimeModP_mem_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos 2), ?_⟩
                rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by decide : 2 ≠ 0))]; exact hr'.2
              have hle := minSyracuseDensity_le hp (c := 1) (α := α) (M := 1) hrm
              unfold normalizedSyracuseDensity at hle
              rw [pow_one] at hle
              linarith [(lt_div_iff₀ hlam_pos).mp (lt_of_lt_of_le h1 hle)]
            have hex_j : ∃ j ∈ Finset.range (Nat.totient (p ^ 2)),
                0 < dualCP p 1 2 (fun _ => 1) (mul2PowP p 2 j (r % p ^ 2)) := by
              by_contra hno; push Not at hno
              have hz : klLiftIter p 1 α 1 (fun _ => 1) 1 (r % p ^ 2) = 0 := by
                change klCycleSum p 1 2 α (fun _ => 1) (r % p ^ 2) = 0
                unfold klCycleSum; dsimp only
                have hs : ∑ j ∈ Finset.range (Nat.totient (p ^ 2)),
                    (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
                      dualCP p 1 2 (fun _ => 1) (mul2PowP p 2 j (r % p ^ 2)) = 0 :=
                  Finset.sum_eq_zero fun j hj => by
                    have hnn : 0 ≤ dualCP p 1 2 (fun _ => 1) (mul2PowP p 2 j (r % p ^ 2)) :=
                      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
                    rw [le_antisymm (hno j hj) hnn, mul_zero]
                rw [hs, mul_zero]
              linarith
            rcases hex_j with ⟨j, hj_mem, hjpos⟩
            have hex_r0 : ∃ r₀ ∈ coprimeModP p 1,
                oddChildModP p 1 2 r₀ = mul2PowP p 2 j (r % p ^ 2) := by
              by_contra hno; push Not at hno
              have hz : dualCP p 1 2 (fun _ => 1) (mul2PowP p 2 j (r % p ^ 2)) = 0 :=
                Finset.sum_eq_zero fun r₀ hr₀ => by simp [hno r₀ hr₀]
              linarith
            rcases hex_r0 with ⟨r₀, hr₀, heq0⟩
            have h2j_p2 : (2 : ℤ) * ((2 ^ j * r : ℕ) : ℤ) ≡ (p : ℤ) * (r₀ : ℤ) + 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
              have hm : (mul2PowP p 2 j (r % p ^ 2) : ℤ) ≡ ((2 ^ j * r : ℕ) : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
                unfold mul2PowP
                refine (show ((2 ^ j * (r % p ^ 2)) % p ^ 2 : ℤ) ≡ ((2 ^ j * (r % p ^ 2) : ℕ) : ℤ)
                  [ZMOD ((p ^ 2 : ℕ) : ℤ)] by exact_mod_cast Nat.mod_modEq _ (p ^ 2)).trans ?_
                rw [Nat.cast_mul, Nat.cast_mul]
                exact (Int.ModEq.refl _).mul (by exact_mod_cast Nat.mod_modEq r (p ^ 2))
              exact (hm.mul_left 2).symm.trans (heq0 ▸ h2_mul_child (k := 2) (r₀ := r₀))
            have hdivp2 := Int.modEq_iff_dvd.mp h2j_p2
            have hdivp : (p : ℤ) ∣ ((2 : ℤ) * ((2 ^ j * r : ℕ) : ℤ) - 1) :=
              let ⟨t, ht⟩ := hdivp2; ⟨(r₀ : ℤ) - (p : ℤ) * t, by rw [Nat.cast_pow] at ht; linarith⟩
            rcases hdivp with ⟨qZ, hqZ⟩
            have hqZ_mod : qZ ≡ (r₀ : ℤ) [ZMOD (p : ℤ)] := by
              rcases hdivp2 with ⟨t, ht⟩
              exact Int.modEq_iff_dvd.mpr ⟨t, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)
                (by rw [Nat.cast_pow] at ht; linarith)⟩
            set q : ℕ := (qZ % ((p ^ (1 + M) : ℕ) : ℤ)).toNat
            have hq_eq : (q : ℤ) = qZ % ((p ^ (1 + M) : ℕ) : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (pow_pos hp.pos (1 + M)).ne'))
            have hqq : (q : ℤ) ≡ qZ [ZMOD ((p ^ (1 + M) : ℕ) : ℤ)] := by rw [hq_eq]; exact Int.mod_modEq _ _
            have hq_mem : q ∈ coprimeModP p (1 + M) := by
              have hltZ := Int.emod_lt_of_pos qZ (by exact_mod_cast pow_pos hp.pos (1 + M) : (0 : ℤ) < ((p ^ (1 + M) : ℕ) : ℤ))
              have hlt : q < p ^ (1 + M) := by exact_mod_cast (by rw [hq_eq]; exact hltZ : (q : ℤ) < ((p ^ (1 + M) : ℕ) : ℤ))
              refine coprimeModP_mem_iff.mpr ⟨hlt, ?_⟩
              have hmod_nat : q % p = r₀ % p := by
                exact_mod_cast (hqq.of_dvd (by exact_mod_cast dvd_pow_self p (by omega : 1 + M ≠ 0))).trans hqZ_mod
              rw [hmod_nat]; exact (coprimeModP_mem_iff.mp hr₀).2
            have hlift_eq : oddChildModP p 1 (1 + M + 1) q = mul2PowP p (1 + M + 1) j r := by
              have hpq_mod : (p : ℤ) * (q : ℤ) + 1 ≡ (p : ℤ) * qZ + 1 [ZMOD ((p ^ (1 + M + 1) : ℕ) : ℤ)] := by
                rcases Int.modEq_iff_dvd.mp hqq with ⟨u, hu⟩
                exact Int.modEq_iff_dvd.mpr ⟨u, by
                  rw [show ((p ^ (1 + M + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ (1 + M) : ℕ) : ℤ) by
                    exact_mod_cast pow_succ' p (1 + M)]; linear_combination (p : ℤ) * hu⟩
              have h2r_mod : (2 : ℤ) * ((2 ^ j * r : ℕ) : ℤ) ≡
                  (2 : ℤ) * (mul2PowP p (1 + M + 1) j r : ℤ) [ZMOD ((p ^ (1 + M + 1) : ℕ) : ℤ)] := by
                unfold mul2PowP
                exact (Int.ModEq.symm (by exact_mod_cast Nat.mod_modEq (2 ^ j * r) (p ^ (1 + M + 1)))).mul_left 2
              have hchain := (h2_mul_child (k := 1 + M + 1) (r₀ := q)).trans
                (hpq_mod.trans ((by linarith : (p : ℤ) * qZ + 1 = (2 : ℤ) * ((2 ^ j * r : ℕ) : ℤ)) ▸ h2r_mod))
              have hmod_nat : oddChildModP p 1 (1 + M + 1) q % p ^ (1 + M + 1) =
                  mul2PowP p (1 + M + 1) j r % p ^ (1 + M + 1) :=
                Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr
                  ((hcop_pow (1 + M + 1)).symm.dvd_of_dvd_mul_left (by simpa [mul_sub] using Int.modEq_iff_dvd.mp hchain)))
              have hmul_lt : mul2PowP p (1 + M + 1) j r < p ^ (1 + M + 1) :=
                Nat.mod_lt _ (pow_pos hp.pos (1 + M + 1))
              rwa [Nat.mod_eq_of_lt (hchild_lt (1 + M + 1) q), Nat.mod_eq_of_lt hmul_lt] at hmod_nat
            have hD_le : Nat.totient (p ^ 2) ≤ Nat.totient (p ^ (1 + M + 1)) :=
              Nat.le_of_dvd (Nat.totient_pos.mpr (pow_pos hp.pos (1 + M + 1)))
                (Nat.totient_dvd_of_dvd (Nat.pow_dvd_pow p (by omega)))
            have hj_mem' : j ∈ Finset.range (Nat.totient (p ^ (1 + M + 1))) :=
              Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj_mem) hD_le)
            have hdual_pos : 0 < dualCP p 1 (1 + M + 1) (klLiftIter p 1 α 1 (fun _ => 1) M)
                (mul2PowP p (1 + M + 1) j r) := by
              have hterm : klLiftIter p 1 α 1 (fun _ => 1) M q ≤
                  dualCP p 1 (1 + M + 1) (klLiftIter p 1 α 1 (fun _ => 1) M)
                    (mul2PowP p (1 + M + 1) j r) := by
                unfold dualCP
                have hq_mem' : q ∈ coprimeModP p (1 + M + 1 - 1) := by
                  simpa [show 1 + M + 1 - 1 = 1 + M by omega] using hq_mem
                calc klLiftIter p 1 α 1 (fun _ => 1) M q
                    = (if oddChildModP p 1 (1 + M + 1) q = mul2PowP p (1 + M + 1) j r
                        then klLiftIter p 1 α 1 (fun _ => 1) M q else 0) := by simp [hlift_eq]
                  _ ≤ _ := Finset.single_le_sum
                        (f := fun u => if oddChildModP p 1 (1 + M + 1) u = mul2PowP p (1 + M + 1) j r
                          then klLiftIter p 1 α 1 (fun _ => 1) M u else 0)
                        (fun u hu => by
                          split_ifs
                          · exact klLiftIter_nonneg_on hp hα (fun _ _ => zero_le_one) M u
                              (by simpa [show 1 + M + 1 - 1 = 1 + M by omega] using hu)
                          · exact le_rfl) hq_mem'
              exact lt_of_lt_of_le (ih q hq_mem) hterm
            change 0 < klCycleSum p 1 (1 + M + 1) α (klLiftIter p 1 α 1 (fun _ => 1) M) r
            unfold klCycleSum; dsimp only
            have hDpos : (0 : ℝ) < (Nat.totient (p ^ (1 + M + 1)) : ℝ) :=
              by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos (1 + M + 1))
            have hfac_pos : 0 < (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ (1 + M + 1)) : ℕ) : ℝ) * α))⁻¹ :=
              inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)))
            have hp2_pos : (0 : ℝ) < (p : ℝ) / 2 := div_pos (by exact_mod_cast hp.pos) (by norm_num)
            refine mul_pos hfac_pos (lt_of_lt_of_le ?_ (Finset.single_le_sum
              (f := fun t => (2 : ℝ) ^ (-((t : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
                dualCP p 1 (1 + M + 1) (klLiftIter p 1 α 1 (fun _ => 1) M) (mul2PowP p (1 + M + 1) t r))
              (fun t _ =>
                mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hp2_pos.le _))
                  (dualCP_nonneg (fun u hu => klLiftIter_nonneg_on hp hα (fun _ _ => zero_le_one) M u
                    (by simpa [show 1 + M + 1 - 1 = 1 + M by omega] using hu)) _)) hj_mem'))
            exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hp2_pos _))
              hdual_pos
      intro M hM
      rw [minSyracuseDensity_eq_inf' hp]
      have hne := coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)
      exact (Finset.lt_inf'_iff hne).mpr fun r hr =>
        div_pos (hpos_iter M r hr) (pow_pos hlam_pos M)
    · right
      have h0_1 : minSyracuseDensity p 1 α 1 = 0 :=
        le_antisymm (not_lt.mp h1) (minSyracuseDensity_nonneg hp hα)
      have hne2 := coprimeModP_nonempty hp (by decide : 1 ≤ 2)
      rw [minSyracuseDensity_eq_inf' hp] at h0_1
      obtain ⟨r₀, hr₀, hr₀_eq⟩ := Finset.exists_mem_eq_inf' hne2 (normalizedSyracuseDensity p 1 α 1)
      rw [hr₀_eq] at h0_1
      have hkl0 : klLiftIter p 1 α 1 (fun _ => 1) 1 r₀ = 0 :=
        (div_eq_zero_iff.mp h0_1).resolve_right (pow_pos hlam_pos 1).ne'
      have hsum_zero : ∑ t ∈ Finset.range (Nat.totient (p ^ 2)),
          (2 : ℝ) ^ (-((t : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
            dualCP p 1 2 (fun _ => 1) (mul2PowP p 2 t r₀) = 0 := by
        change klCycleSum p 1 2 α (fun _ => 1) r₀ = 0 at hkl0
        unfold klCycleSum at hkl0
        have hpos_j : (0 : ℝ) < (Nat.totient (p ^ 2) : ℝ) :=
          by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos 2)
        have hfac : (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ 2) : ℕ) : ℝ) * α))⁻¹ ≠ 0 :=
          inv_ne_zero (sub_ne_zero.mpr (ne_of_gt (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith))))
        exact (mul_eq_zero.mp hkl0).resolve_left hfac
      have hdual_zero_all : ∀ t ∈ Finset.range (Nat.totient (p ^ 2)),
          dualCP p 1 2 (fun _ => 1) (mul2PowP p 2 t r₀) = 0 := fun t ht => by
        have hp2_pos : (0 : ℝ) < (p : ℝ) / 2 := div_pos (by exact_mod_cast hp.pos) (by norm_num)
        have ht0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ =>
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hp2_pos.le _))
            (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))).mp hsum_zero t ht
        exact (mul_eq_zero.mp ht0).resolve_left
          (mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.rpow_pos_of_pos hp2_pos _).ne')
      intro M hM
      have hrM : r₀ ∈ coprimeModP p (1 + M) := coprimeModP_mem_iff.mpr
        ⟨lt_of_lt_of_le (coprimeModP_mem_iff.mp hr₀).1 (Nat.pow_le_pow_right hp.pos (by omega)),
         (coprimeModP_mem_iff.mp hr₀).2⟩
      have hklM : klLiftIter p 1 α 1 (fun _ => 1) M r₀ = 0 := by
        cases M with
        | zero => omega
        | succ M' =>
            change klCycleSum p 1 (1 + M' + 1) α (klLiftIter p 1 α 1 (fun _ => 1) M') r₀ = 0
            unfold klCycleSum; dsimp only
            have hs : ∑ j ∈ Finset.range (Nat.totient (p ^ (1 + M' + 1))),
                (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α *
                  dualCP p 1 (1 + M' + 1) (klLiftIter p 1 α 1 (fun _ => 1) M')
                    (mul2PowP p (1 + M' + 1) j r₀) = 0 :=
              Finset.sum_eq_zero fun j _ => by
                have hd0 : dualCP p 1 (1 + M' + 1) (klLiftIter p 1 α 1 (fun _ => 1) M')
                    (mul2PowP p (1 + M' + 1) j r₀) = 0 :=
                  Finset.sum_eq_zero fun s hs_mem => by
                    split_ifs with he
                    · exfalso
                      have hred : oddChildModP p 1 2 (s % p) =
                          mul2PowP p 2 (j % Nat.totient (p ^ 2)) r₀ := by
                        have h := congrArg (fun n => n % p ^ 2) he
                        rw [hchild_mod_p2 (by omega), hmul2_mod_p2 (by omega),
                            Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr₀).1] at h
                        exact h
                      have hsp : s % p ∈ coprimeModP p 1 := by
                        have hs' := coprimeModP_mem_iff.mp hs_mem
                        refine coprimeModP_mem_iff.mpr ⟨by simpa [pow_one] using Nat.mod_lt s hp.pos, ?_⟩
                        rw [Nat.mod_mod]; exact hs'.2
                      have ht_mem : j % Nat.totient (p ^ 2) ∈ Finset.range (Nat.totient (p ^ 2)) :=
                        Finset.mem_range.mpr (Nat.mod_lt j (Nat.totient_pos.mpr (pow_pos hp.pos 2)))
                      have hge1 : (1 : ℝ) ≤ dualCP p 1 2 (fun _ => 1)
                          (mul2PowP p 2 (j % Nat.totient (p ^ 2)) r₀) := by
                        unfold dualCP
                        calc (1 : ℝ) = (if oddChildModP p 1 2 (s % p) =
                                mul2PowP p 2 (j % Nat.totient (p ^ 2)) r₀ then 1 else 0) := by
                              simp [hred]
                          _ ≤ _ := Finset.single_le_sum
                                (f := fun u => if oddChildModP p 1 2 u =
                                    mul2PowP p 2 (j % Nat.totient (p ^ 2)) r₀ then (1 : ℝ) else 0)
                                (fun _ _ => by split_ifs <;> norm_num) hsp
                      linarith [hdual_zero_all _ ht_mem]
                    · rfl
                rw [hd0, mul_zero]
            rw [hs, mul_zero]
      have hle := minSyracuseDensity_le hp (c := 1) (α := α) (M := M) hrM
      unfold normalizedSyracuseDensity at hle
      rw [hklM, zero_div] at hle
      exact le_antisymm hle (minSyracuseDensity_nonneg hp hα)
  have htend : Tendsto (fun m : ℕ =>
      (normalizedSyracuseDensity p c α m (xstar (1 + m))) ^ ((1 : ℝ) / (m : ℝ))) atTop (nhds ρ) := by
    rcases hmin_dich with hpos_all | hzero_all
    · have hlo : Tendsto (fun m : ℕ => (minSyracuseDensity p c α m) ^ ((1 : ℝ) / (m : ℝ))) atTop (nhds ρ) := by
        have ht := (fekete_supermult_tendsto_iSup hp hp_odd hα hpos_all).2.2
        refine ht.congr fun m => ?_
        rw [minSyracuseDensity_eq_one hp hp_odd hc hα]
      have hhi : Tendsto (fun m : ℕ =>
          (2 * (m : ℝ) * ((m : ℝ) + 1)) ^ ((1 : ℝ) / (m : ℝ)) * ρ) atTop (nhds ρ) := by
        simpa [one_mul] using tendsto_poly_rpow_inv_one.mul_const ρ
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · exact Filter.eventually_atTop.mpr ⟨1, fun m hm =>
          Real.rpow_le_rpow (minSyracuseDensity_nonneg hp hα) (hx_bds m hm).1 (by positivity)⟩
      · refine Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩
        have h1 := Real.rpow_le_rpow
          (div_nonneg (klLiftIter_nonneg_on hp hα (fun _ _ => zero_le_one) m _ (hx_mem (1 + m) (by omega)))
            (pow_nonneg hlam_pos.le m))
          (hx_bds m hm).2 (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
        have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        rw [Real.mul_rpow (by positivity) (pow_nonneg hρ_nn m),
            ← Real.rpow_natCast ρ m, ← Real.rpow_mul hρ_nn,
            mul_one_div_cancel hmne, Real.rpow_one] at h1
        exact h1
    · have hρ0 : ρ = 0 := by
        refine le_antisymm ?_ hρ_nn
        refine ciSup_le fun M => ?_
        rw [hzero_all M.1 M.2, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by have := M.2; omega)))]
      rw [hρ0]
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
      have h0 := (hx_bds m hm).2
      rw [hρ0, zero_pow (by omega), mul_zero] at h0
      have hnn : 0 ≤ normalizedSyracuseDensity p c α m (xstar (1 + m)) :=
        div_nonneg (klLiftIter_nonneg_on (c := c) hp hα (fun _ _ => zero_le_one) m _ (hx_mem (1 + m) (by omega)))
          (pow_nonneg hlam_pos.le m)
      have heq0 : normalizedSyracuseDensity p c α m (xstar (1 + m)) = 0 := le_antisymm h0 hnn
      dsimp only; rw [heq0, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
  exact ⟨xstar, hx_mem, hx_proj, hx_bds, htend⟩

/-! ## 4. Stage-1 Collatz Equivalence & Principal `#645` Bundle -/

/-- **Stage-1 Thread Equivalence (`p = 3, c = 1`, `0` Axioms):**
If no projective `3`-adic unit thread satisfies `h_m(x_* (1+m)) ≤ 2 m (m + 1) / λ_3(α)^m` for
all `m ≥ 1`, then `|ReachesSeed(w) ∩ [1, X]| ≥ (c_k / w^α) * X^α` for every live odd seed `w`. -/
theorem reachesSeed_of_no_realising_thread {α : ℝ} (hα : 0 < α)
    (hno : ¬ ∃ xstar : ℕ → ℕ,
      (∀ k : ℕ, 1 ≤ k → xstar k ∈ coprimeModP 3 k) ∧
      (∀ k : ℕ, 1 ≤ k → xstar (k + 1) % 3 ^ k = xstar k) ∧
      ∀ m : ℕ, 1 ≤ m →
        normalizedSyracuseDensity 3 1 α m (xstar (1 + m)) ≤
          2 * (m : ℝ) * ((m : ℝ) + 1) / (kirchhoffLamP 3 α) ^ m) :
    ∃ (k : ℕ) (c_k : ℝ), 2 ≤ k ∧ 0 < c_k ∧
      ∀ {S : ℕ → Prop} {x₀ X : ℕ}, IsBackwardCollatzClosed S →
        1 ≤ x₀ → x₀ % 3 ≠ 0 → S x₀ → x₀ ≤ X →
        (c_k / (x₀ : ℝ) ^ α) * (X : ℝ) ^ α ≤ (seedReachCount S X : ℝ) := by
  have h1_lt : 1 < feketeKrasikovFloor 3 α * kirchhoffLamP 3 α := by
    by_contra hle; push Not at hle
    have hlam_pos := kirchhoffLamP_pos (by decide : Nat.Prime 3) hα
    have hρ_le : feketeKrasikovFloor 3 α ≤ (kirchhoffLamP 3 α)⁻¹ := by
      rw [← one_div, le_div_iff₀ hlam_pos]; exact hle
    obtain ⟨xstar, hx_mem, hx_proj, hx_bds, _⟩ :=
      exists_realising_padic_thread (by decide : Nat.Prime 3) (by decide) (c := 1) (by decide) hα
    have hρ_nn : 0 ≤ feketeKrasikovFloor 3 α := by
      have h1 := (minSyracuseDensity_nonneg (by decide : Nat.Prime 3) (c := 1) hα).trans (hx_bds 1 le_rfl).1
      have h2 := (hx_bds 1 le_rfl).2
      rw [pow_one] at h2
      norm_num at h2
      linarith
    refine hno ⟨xstar, hx_mem, hx_proj, fun m hm => (hx_bds m hm).2.trans ?_⟩
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_nn hρ_le m) (by positivity)
  obtain ⟨B, hB, hgt⟩ := (fekete_gt_one_iff_exists_bellman_gt_one hα).mp h1_lt
  exact bellman_gt_one_implies_reachesSeed hα hB hgt

/-- **Principal `#645` Bundle (`0` Axioms, Honest Scope).** -/
theorem krasikov_profinite_variational_continuity_and_thread_core :
    (∀ (p : ℕ) (c : ℤ) (α : ℝ), p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      ∃ ν : ℕ → ℕ → ℝ,
        IsProjectiveProbSystem p ν ∧
        IsSubEigenSystem p c α (feketeKrasikovFloor p α * kirchhoffLamP p α) ν) ∧
    (∀ (p : ℕ) (c : ℤ) (α μ : ℝ) (ν : ℕ → ℕ → ℝ),
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      IsProjectiveProbSystem p ν → IsSubEigenSystem p c α μ ν →
      feketeKrasikovFloor p α * kirchhoffLamP p α ≤ μ) ∧
    (∀ (p : ℕ), p.Prime → p % 2 = 1 →
      ContinuousOn (fun s : ℝ => feketeKrasikovFloor p s * kirchhoffLamP p s) (Set.Ioi 0) ∧
      ContinuousOn (feketeKrasikovFloor p) (Set.Ioi 0)) ∧
    (∀ (p : ℕ), p.Prime → p % 2 = 1 →
      ((∃ s₁ : ℝ, 0 < s₁ ∧ 0 < feketeKrasikovFloor p s₁) ↔
        ∀ s : ℝ, 0 < s → 0 < feketeKrasikovFloor p s)) ∧
    (∀ (p : ℕ) (c : ℤ) (α : ℝ), p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      ∃ xstar : ℕ → ℕ,
        (∀ k : ℕ, 1 ≤ k → xstar k ∈ coprimeModP p k) ∧
        (∀ k : ℕ, 1 ≤ k → xstar (k + 1) % p ^ k = xstar k) ∧
        (∀ m : ℕ, 1 ≤ m →
          minSyracuseDensity p c α m ≤ normalizedSyracuseDensity p c α m (xstar (1 + m)) ∧
          normalizedSyracuseDensity p c α m (xstar (1 + m)) ≤
            2 * (m : ℝ) * ((m : ℝ) + 1) * (feketeKrasikovFloor p α) ^ m) ∧
        Tendsto (fun m : ℕ =>
          (normalizedSyracuseDensity p c α m (xstar (1 + m))) ^ ((1 : ℝ) / (m : ℝ)))
          atTop (nhds (feketeKrasikovFloor p α))) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ _ _ hp hpo hc hα => exists_optimal_projective_subeigen_system hp hpo hc hα,
   fun _ _ _ _ _ hp hpo hc hα hproj hsub => fekete_mul_lam_le_of_subeigen_system hp hpo hc hα hproj hsub,
   fun _ hp hpo => ⟨fekete_mul_lam_continuousOn hp hpo, feketeKrasikovFloor_continuousOn hp hpo⟩,
   fun _ hp hpo => fekete_positivity_dichotomy hp hpo,
   fun _ _ _ hp hpo hc hα => exists_realising_padic_thread hp hpo hc hα,
   ⟨false, rfl⟩⟩

end

end CollatzAnalytic.KrasikovProfiniteVariationalAndThreadCore

/- APAF Bioinformatics | KrasikovProfiniteVariationalAndThreadCore.lean | Approved | 2026-12-24 -/
