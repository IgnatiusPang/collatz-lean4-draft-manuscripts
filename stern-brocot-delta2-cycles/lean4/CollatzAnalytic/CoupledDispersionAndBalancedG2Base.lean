/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.PrimePowZsigmondyLteAndSB745Core
import CollatzAnalytic.QuotientCarryLtePreClimbAndBreachDichotomy

/-!
# Coupled Dispersion, `Ω(g)` Prime-Power Divisors & Balanced `g = 2` Exclusion (`SB #746` File 2)

Standalone pure-Mathlib, zero-axiom formalisation of `W93-C2a` (zero legacy
`#613`/`#614`/`#689` hub imports, zero `MeasureTheory`, zero `Mathlib.NumberTheory.Padics`,
zero `maxHeartbeats` or `maxRecDepth` overrides, zero `sorryAx`, zero `Lean.ofReduceBool`;
strictly excludes `W93-C2b` per Pattern #9; general composite-`g` Zsigmondy 1892 is NOT
claimed formally; `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`):

1. Strict 2-adic injectivity of `blockCarry w % 2^{|w|}` on fixed-weight words (Caveat 4),
   pair injectivity `B ↦ (blockOnes B, blockCarry B)` on `{0, 1}^{s_0}`, minimal carry-only
   collision witness `C(10001) = 19 = C(11100)` at `s_0 = 5`, and primitive block-pair
   aperiodicity.
2. Exact cross-rotation dispersion identity
   `2^{s_0} * C(R ++ B_0) - 3^{m_0'} * C(B_0 ++ R) = D_0 * Q_g * c_0`, boundary congruence
   mod `D_0`, mod-`D_0` foil separation (`3x + 13@131`, `3x + 5@19, 23`), and elementary
   `0`-axiom `Ω(g)` pairwise-distinct prime-power order divisors `p_{q,e} ∣ Q_g` reusing
   `SB #745`.
3. Balanced `g = 2`, `c = 1` primitive positive cycle decomposition and unconditional
   exclusion on `(2, 1)`, `(5, 3)`, `(7, 4)`, `(8, 5)`, and `(11, 6)` (Caveat 3:
   `4 * 11 = 44 > 42 = 7 * 6`).
-/

namespace CollatzAnalytic.CoupledDispersionAndBalancedG2Base

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase
open CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase
open CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742
open CollatzAnalytic.PrimePowZsigmondyLteAndSB745Core

/-! ## 1. Fixed-Weight 2-Adic Injectivity, Pair Injectivity & Block Aperiodicity -/

private lemma cdg_three_pow_odd (k : ℕ) : (3 : ℤ) ^ k % 2 = 1 := by
  induction k with | zero => norm_num | succ _ ih => rw [pow_succ']; omega

private lemma cdg_flatten_length {s0 : ℕ} :
    ∀ bs : List (List Bool), (∀ B ∈ bs, B.length = s0) → bs.flatten.length = bs.length * s0
  | [], _ => by simp
  | B :: bs, h => by
      simp only [List.flatten_cons, List.length_append, List.length_cons,
        h B (List.mem_cons_self ..),
        cdg_flatten_length bs (fun B' h' => h B' (List.mem_cons_of_mem _ h'))]
      ring

private lemma cdg_flatten_getD {s0 : ℕ} (hs0 : 1 ≤ s0) :
    ∀ (bs : List (List Bool)), (∀ B ∈ bs, B.length = s0) → ∀ (i : ℕ) (hi : i < bs.length * s0),
      bs.flatten.getD i false =
        (bs.get ⟨i / s0, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)⟩).getD (i % s0) false
  | [], _, i, hi => by simp at hi
  | B :: bs, h, i, hi => by
      have hB := h B (List.mem_cons_self ..)
      have hbs : ∀ B' ∈ bs, B'.length = s0 := fun B' h' => h B' (List.mem_cons_of_mem _ h')
      have hlen_bs := cdg_flatten_length bs hbs
      by_cases hlt : i < s0
      · have hBi : i < B.length := by omega
        have happ : i < (B ++ bs.flatten).length := by rw [List.length_append]; omega
        have h1 : (B ++ bs.flatten).getD i false = B.getD i false := by
          unfold List.getD
          rw [List.getElem?_eq_getElem happ, List.getElem?_eq_getElem hBi]
          simp only [Option.getD_some, List.getElem_append_left hBi]
        simp only [List.flatten_cons, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
        exact h1
      · have hsub : i - s0 < bs.length * s0 := by
          rw [List.length_cons, Nat.succ_mul] at hi; omega
        have hsub' : i - s0 < bs.flatten.length := by rw [hlen_bs]; exact hsub
        have happ : i < (B ++ bs.flatten).length := by rw [List.length_append, hB, hlen_bs]; omega
        have h1 : (B ++ bs.flatten).getD i false = bs.flatten.getD (i - s0) false := by
          unfold List.getD
          rw [List.getElem?_eq_getElem happ, List.getElem?_eq_getElem hsub']
          simp only [Option.getD_some, List.getElem_append_right (by omega : B.length ≤ i), hB]
        have hmod_eq : (i - s0) % s0 = i % s0 := by
          conv_rhs => rw [show i = (i - s0) + s0 by omega]
          exact (Nat.add_mod_right (i - s0) s0).symm
        have hdiv_eq : i / s0 = (i - s0) / s0 + 1 := by
          conv_lhs => rw [show i = (i - s0) + s0 by omega]
          exact Nat.add_div_right (i - s0) hs0
        simp only [List.flatten_cons]
        rw [h1, cdg_flatten_getD hs0 bs hbs (i - s0) hsub, hmod_eq]
        congr 1
        simp only [List.get_eq_getElem, hdiv_eq, List.getElem_cons_succ]

/-- Strict 2-adic injectivity of `blockCarry w % 2^{|w|}` on fixed-weight words (Caveat 4):
any two words of equal length and equal odd count whose carries agree mod `2^{|w|}` are equal. -/
theorem blockCarry_mod_two_pow_injective_fixed_weight :
    ∀ {B₁ B₂ : List Bool}, B₁.length = B₂.length → blockOnes B₁ = blockOnes B₂ →
      blockCarry B₁ ≡ blockCarry B₂ [ZMOD (2 : ℤ) ^ B₁.length] → B₁ = B₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hones, hmod => by
      have h2d := dvd_trans (dvd_pow_self 2 (by simp : (a :: as).length ≠ 0))
        (Int.modEq_iff_dvd.mp hmod)
      have ha_m : blockCarry (a :: as) % 2 = if a then 1 else 0 := by
        unfold blockCarry; have := cdg_three_pow_odd (blockOnes as)
        cases a <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      have hb_m : blockCarry (b :: bs) % 2 = if b then 1 else 0 := by
        unfold blockCarry; have := cdg_three_pow_odd (blockOnes bs)
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      have hab : a = b := by
        cases a <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at ha_m hb_m <;>
          first | rfl | omega
      subst hab
      have hones' : blockOnes as = blockOnes bs := by
        change (if a then 1 else 0) + blockOnes as = (if a then 1 else 0) + blockOnes bs at hones
        omega
      have hmod' : blockCarry as ≡ blockCarry bs [ZMOD (2 : ℤ) ^ as.length] := by
        rw [Int.modEq_iff_dvd] at hmod ⊢
        have hstep : blockCarry (a :: bs) - blockCarry (a :: as) =
            2 * (blockCarry bs - blockCarry as) := by
          change (2 * blockCarry bs + (if a then (3 : ℤ) ^ blockOnes bs else 0)) -
              (2 * blockCarry as + (if a then (3 : ℤ) ^ blockOnes as else 0)) =
            2 * (blockCarry bs - blockCarry as)
          rw [hones']; ring
        rw [hstep, show (2 : ℤ) ^ (a :: as).length = 2 * (2 : ℤ) ^ as.length by simp [pow_succ']] at hmod
        exact (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hmod
      exact congrArg (a :: ·)
        (blockCarry_mod_two_pow_injective_fixed_weight (by simpa using hlen) hones' hmod')

/-- **`W93-C2a`(i): Pair injectivity `B ↦ (blockOnes B, blockCarry B)`, minimal `s_0 = 5`
carry-only collision (`C(10001) = 19 = C(11100)`), and primitive block-pair aperiodicity. -/
theorem blockOnes_blockCarry_pair_injective_and_prim_block_aperiodic :
    (∀ {B₁ B₂ : List Bool}, B₁.length = B₂.length →
      blockOnes B₁ = blockOnes B₂ → blockCarry B₁ = blockCarry B₂ → B₁ = B₂) ∧
    (let wa : List Bool := [true, false, false, false, true]
     let wb : List Bool := [true, true, true, false, false]
     wa.length = 5 ∧ wb.length = 5 ∧ wa ≠ wb ∧
       blockOnes wa = 2 ∧ blockOnes wb = 3 ∧ blockCarry wa = 19 ∧ blockCarry wb = 19) ∧
    (∀ {s0 : ℕ} (blocks : List (List Bool)),
      1 ≤ s0 → ∀ (hg : 2 ≤ blocks.length), (∀ B ∈ blocks, B.length = s0) →
      IsPrimitiveWord blocks.flatten →
      ∀ d : ℕ, 1 ≤ d → d < blocks.length → d ∣ blocks.length →
        ∃ j : Fin blocks.length,
          let j' : Fin blocks.length :=
            ⟨(j.1 + d) % blocks.length, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hg)⟩
          (blockOnes (blocks.get j), blockCarry (blocks.get j)) ≠
            (blockOnes (blocks.get j'), blockCarry (blocks.get j'))) := by
  have hinj : ∀ {B₁ B₂ : List Bool}, B₁.length = B₂.length →
      blockOnes B₁ = blockOnes B₂ → blockCarry B₁ = blockCarry B₂ → B₁ = B₂ :=
    fun hl ho hc => blockCarry_mod_two_pow_injective_fixed_weight hl ho (by rw [hc])
  refine ⟨hinj, by decide, fun {s0} blocks hs0 hg hlen hprim d hd1 hdlt hdd => ?_⟩
  by_contra hall; push Not at hall
  have hfl := cdg_flatten_length blocks hlen
  have hbeq : ∀ j : Fin blocks.length,
      blocks.get j = blocks.get ⟨(j.1 + d) % blocks.length, Nat.mod_lt _ (by omega)⟩ := fun j =>
    have hp := not_not.mp (hall j)
    hinj ((hlen _ (List.get_mem _ _)).trans (hlen _ (List.get_mem _ _)).symm)
      (congrArg Prod.fst hp) (congrArg Prod.snd hp)
  obtain ⟨i, hi⟩ := hprim.2 (d * s0) (Nat.mul_pos hd1 hs0)
    (by rw [hfl]; exact Nat.mul_lt_mul_of_pos_right hdlt hs0)
    (by rw [hfl]; exact Nat.mul_dvd_mul_right hdd s0)
  apply hi; unfold bitAt; rw [hfl]
  set m := i % (blocks.length * s0)
  set m' := (i + d * s0) % (blocks.length * s0)
  set j : Fin blocks.length := ⟨m / s0,
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.mod_lt i (Nat.mul_pos (by omega) hs0))⟩
  have h1 := cdg_flatten_getD hs0 blocks hlen m (Nat.mod_lt i (Nat.mul_pos (by omega) hs0))
  have h2 := cdg_flatten_getD hs0 blocks hlen m' (Nat.mod_lt _ (Nat.mul_pos (by omega) hs0))
  have hm'_eq : m' = ((j.1 + d) % blocks.length) * s0 + m % s0 := by
    have hlt' : ((j.1 + d) % blocks.length) * s0 + m % s0 < blocks.length * s0 := by
      have := Nat.mod_lt m hs0
      have := Nat.succ_le_of_lt (Nat.mod_lt (j.1 + d) (by omega : 0 < blocks.length))
      nlinarith
    have hdm := Nat.div_add_mod (j.1 + d) blocks.length
    have hms := Nat.div_add_mod m s0
    have hstep1 : m' = (m + d * s0) % (blocks.length * s0) := by
      dsimp [m', m]; rw [Nat.mod_add_mod]
    have hstep2 : m + d * s0 = (j.1 + d) % blocks.length * s0 + m % s0 +
        (j.1 + d) / blocks.length * (blocks.length * s0) := by
      have hdm' : blocks.length * ((m / s0 + d) / blocks.length) +
          (m / s0 + d) % blocks.length = m / s0 + d := hdm
      change m + d * s0 = (m / s0 + d) % blocks.length * s0 + m % s0 +
        (m / s0 + d) / blocks.length * (blocks.length * s0)
      nlinarith [hms, hdm']
    rw [hstep1, hstep2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt']
  have hq' : m' / s0 = (j.1 + d) % blocks.length := by
    rw [hm'_eq, add_comm, Nat.add_mul_div_right _ _ hs0,
      Nat.div_eq_of_lt (Nat.mod_lt m hs0), zero_add]
  have hr' : m' % s0 = m % s0 := by
    rw [hm'_eq, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt m hs0)]
  rw [h1, h2, hr',
    show (⟨m' / s0, _⟩ : Fin blocks.length) =
      ⟨(j.1 + d) % blocks.length, Nat.mod_lt _ (by omega)⟩ from Fin.ext hq',
    ← hbeq j]

/-! ## 2. Cross-Rotation Dispersion, Mod-`D_0` Separation & `Ω(g)` Prime-Power Divisors -/

private lemma cdg_prime_pow_div_pair_card {g : ℕ} (hg : 2 ≤ g) :
    let ppList : List (ℕ × ℕ) :=
      g.primeFactors.toList.flatMap fun q =>
        (List.range (g.factorization q)).map fun i => (q, i + 1)
    ppList.Nodup ∧ ppList.length = g.primeFactorsList.length ∧
      (∀ pair ∈ ppList, pair.1.Prime ∧ 1 ≤ pair.2 ∧ pair.1 ^ pair.2 ∣ g) := by
  intro ppList
  have hnd : ppList.Nodup := List.nodup_flatMap.mpr
    ⟨fun q _ => (List.nodup_range (n := g.factorization q)).map fun _ _ h => by
        have := congrArg Prod.snd h; omega,
     List.Pairwise.imp (fun {q₁ q₂} hne _ h1 h2 => by
        simp only [List.mem_map] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
        exact hne (congrArg Prod.fst h).symm) (Finset.nodup_toList g.primeFactors)⟩
  have hlen : ppList.length = g.primeFactorsList.length := by
    have hg0 : g ≠ 0 := by omega
    dsimp [ppList]; rw [List.length_flatMap]; simp only [List.length_map, List.length_range]
    rw [Finset.sum_map_toList]
    have hms : (g.primeFactorsList : Multiset ℕ).toFinset.sum
        (fun q => (g.primeFactorsList : Multiset ℕ).count q) = (g.primeFactorsList : Multiset ℕ).card :=
      Multiset.toFinset_sum_count_eq _
    have hpf : (g.primeFactorsList : Multiset ℕ).toFinset = g.primeFactors := by
      ext q; simp [Nat.mem_primeFactors, hg0]
    rw [← show (g.primeFactorsList : Multiset ℕ).card = g.primeFactorsList.length from rfl, ← hms, hpf]
    exact Finset.sum_congr rfl fun q hq => by
      have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
      have hprod : ∀ l : List ℕ, (∀ r ∈ l, r.Prime) →
          l.prod.factorization q = l.count q := fun l => by
        induction l with
        | nil => intro _; simp
        | cons r rs ih =>
            intro hr
            have hrp : r.Prime := hr r (List.mem_cons_self ..)
            have hrsp : ∀ x ∈ rs, x.Prime := fun x hx => hr x (List.mem_cons_of_mem _ hx)
            have hne_prod : rs.prod ≠ 0 :=
              List.prod_ne_zero fun h0 => absurd (hrsp 0 h0) Nat.not_prime_zero
            rw [List.prod_cons, Nat.factorization_mul hrp.ne_zero hne_prod, Finsupp.add_apply,
              ih hrsp, List.count_cons]
            by_cases heq : r = q
            · subst heq; simp [hrp.factorization_self, add_comm]
            · simp [Nat.factorization_eq_zero_of_not_dvd
                (fun hd => heq ((Nat.prime_dvd_prime_iff_eq hqp hrp).mp hd).symm), heq]
      rw [Multiset.coe_count, ← hprod g.primeFactorsList (fun r hr => Nat.prime_of_mem_primeFactorsList hr),
        Nat.prod_primeFactorsList hg0]
  refine ⟨hnd, hlen, fun pair hp => ?_⟩
  simp only [ppList, List.mem_flatMap, List.mem_map, List.mem_range, Finset.mem_toList] at hp
  obtain ⟨q, hqm, i, hi, rfl⟩ := hp
  exact ⟨(Nat.mem_primeFactors.mp hqm).1, by omega,
    dvd_trans (pow_dvd_pow q (by omega : i + 1 ≤ g.factorization q)) (Nat.ordProj_dvd g q)⟩

/-- **`W93-C2a`(ii) & (iii): Cross-rotation dispersion identity, boundary congruence mod `D_0`,
mod-`D_0` foil separation (`3x + 13@131`, `3x + 5@19, 23`), and elementary `0`-axiom `Ω(g)`
pairwise-distinct prime-power order divisors of `Q_g` (zero general Zsigmondy 1892 claim). -/
theorem cross_rotation_dispersion_diff_and_composite_omega_prime_divisors_elem :
    (∀ (B0 R : List Bool),
      (2 : ℤ) ^ B0.length * blockCarry (R ++ B0) - (3 : ℤ) ^ blockOnes B0 * blockCarry (B0 ++ R) =
        blockDenom (B0 ++ R) * blockCarry B0) ∧
    (∀ (s0 m0 mJ : ℕ) (c cJ xJ xNext : ℤ),
      (2 : ℤ) ^ s0 * xNext = (3 : ℤ) ^ mJ * xJ + c * cJ →
      (3 : ℤ) ^ m0 * xNext - (3 : ℤ) ^ mJ * xJ ≡ c * cJ [ZMOD ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0)]) ∧
    (∀ (s0 m0 g : ℕ), 2 ≤ s0 → 1 ≤ m0 → 2 ≤ g →
      let D0 : ℤ := (2 : ℤ) ^ s0 - (3 : ℤ) ^ m0
      let Qg : ℤ := cyclotomicQuot g ((2 : ℤ) ^ s0) ((3 : ℤ) ^ m0)
      ∃ primes : List (ℕ × ℕ × ℕ),
        primes.length = g.primeFactorsList.length ∧ (primes.map (fun t => t.2.2)).Nodup ∧
        (∀ t ∈ primes, let q := t.1; let e := t.2.1; let p := t.2.2
          q.Prime ∧ 1 ≤ e ∧ q ^ e ∣ g ∧ p.Prime ∧ (p : ℤ) ∣ Qg ∧
          p ≡ 1 [MOD q ^ e] ∧ Nat.Coprime p (6 * D0.natAbs) ∧
          (∀ d : ℕ, 1 ≤ d → d < q ^ e →
            ¬ ((p : ℤ) ∣ ((2 : ℤ) ^ (d * s0) - (3 : ℤ) ^ (d * m0))))) ∧
        (primes.map (fun t => (t.1, t.2.1))).Nodup) ∧
    ((([131, 419, 1231] : List ℤ).map (· % 13) = [1, 3, 9]) ∧
      ((2 : ℤ) ^ 8 - (3 : ℤ) ^ 5 = 13) ∧ ((2 : ℤ) ^ 5 - (3 : ℤ) ^ 3 = 5) ∧
      ((13 : ℤ) % 13 = 0) ∧ ((5 : ℤ) % 5 = 0)) := by
  refine ⟨fun B0 R => by
      rw [blockCarry_append R B0, blockCarry_append B0 R]
      unfold blockDenom; rw [List.length_append, blockOnes_append, pow_add, pow_add]; ring,
    fun _ _ _ _ _ _ xNext hst => by rw [Int.modEq_iff_dvd]; exact ⟨xNext, by linarith⟩,
    fun s0 m0 g hs0 hm0 hg => ?_, by decide⟩
  intro D0 Qg
  set ppList : List (ℕ × ℕ) :=
    g.primeFactors.toList.flatMap fun q =>
      (List.range (g.factorization q)).map fun i => (q, i + 1)
  have hpp := cdg_prime_pow_div_pair_card hg
  have hpick : ∀ pair : ℕ × ℕ, ∃ p : ℕ, pair ∈ ppList →
      pair.1.Prime ∧ 1 ≤ pair.2 ∧ pair.1 ^ pair.2 ∣ g ∧ p.Prime ∧ (p : ℤ) ∣ Qg ∧
      (p : ℤ) ∣ ((2 : ℤ) ^ (pair.1 ^ pair.2 * s0) - (3 : ℤ) ^ (pair.1 ^ pair.2 * m0)) ∧
      p ≡ 1 [MOD pair.1 ^ pair.2] ∧ Nat.Coprime p (6 * D0.natAbs) ∧
      (∀ d : ℕ, 1 ≤ d → d < pair.1 ^ pair.2 →
        ¬ ((p : ℤ) ∣ ((2 : ℤ) ^ (d * s0) - (3 : ℤ) ^ (d * m0)))) := fun pair => by
    by_cases hm : pair ∈ ppList
    · obtain ⟨hq, he, hqeg⟩ := hpp.2.2 pair hm
      obtain ⟨p, hp, hp_div, hp_min, hp_mod⟩ :=
        prime_power_cyclotomic_primitive_prime_divisor_mod_eq_one_elem hs0 hm0 hq he
      have hqe_ge2 : 2 ≤ pair.1 ^ pair.2 :=
        (by simpa using hq.two_le : 2 ≤ pair.1 ^ 1).trans (Nat.pow_le_pow_right hq.pos he)
      have hnp_D0 : ¬ ((p : ℤ) ∣ D0) := by simpa [D0] using hp_min 1 le_rfl (by omega)
      have hdvd_full : (p : ℤ) ∣ (D0 * Qg) := by
        rw [← cyclotomic_base_quotient_factor_eq g s0 m0]; obtain ⟨t, ht⟩ := hqeg
        refine dvd_trans hp_div ?_
        have hlhs : (2 : ℤ) ^ (g * s0) - (3 : ℤ) ^ (g * m0) =
            ((2 : ℤ) ^ (pair.1 ^ pair.2 * s0)) ^ t - ((3 : ℤ) ^ (pair.1 ^ pair.2 * m0)) ^ t := by
          rw [ht, ← pow_mul, ← pow_mul]; congr 2 <;> ring
        rw [hlhs, pow_sub_pow_eq_mul_cyclotomicQuot]
        exact dvd_mul_right _ _
      have hp_Qg := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd_full).resolve_left hnp_D0
      have hcop : Nat.Coprime p (6 * D0.natAbs) := hp.coprime_iff_not_dvd.mpr fun h => by
        rcases hp.dvd_mul.mp h with h6 | hD
        · rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from h6) with h2 | h3
          · have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
            rw [hp2] at hp_div
            have hmul_pos : 0 < pair.1 ^ pair.2 * s0 :=
              Nat.mul_pos (Nat.pow_pos hq.pos) (by omega)
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hmul_pos.ne'
            have : ((2 : ℤ) ^ (pair.1 ^ pair.2 * s0)) % 2 = 0 := by rw [hk, pow_succ']; omega
            have := cdg_three_pow_odd (pair.1 ^ pair.2 * m0); omega
          · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3
            rw [hp3] at hp_div
            have hmul_pos : 0 < pair.1 ^ pair.2 * m0 :=
              Nat.mul_pos (Nat.pow_pos hq.pos) (by omega)
            have h3d2 : (3 : ℤ) ∣ (2 : ℤ) ^ (pair.1 ^ pair.2 * s0) := by
              simpa using dvd_add hp_div (dvd_pow_self 3 hmul_pos.ne')
            have hle2 := Nat.le_of_dvd (by decide : 0 < 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow
              (by simpa [Int.natAbs_pow] using Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h3d2)))
            omega
        · exact hnp_D0 (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hD))
      exact ⟨p, fun _ => ⟨hq, he, hqeg, hp, hp_Qg, hp_div, hp_mod, hcop, hp_min⟩⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose f hf using hpick
  let primes : List (ℕ × ℕ × ℕ) := ppList.map fun pair => (pair.1, pair.2, f pair)
  have hnd_ps : (primes.map (fun t => t.2.2)).Nodup := by
    have hpw : ppList.Pairwise fun a b => f a ≠ f b :=
      List.Pairwise.imp_of_mem (fun {a b} ha hb hne heq => by
        obtain ⟨hqa, hea, _, _, _, hdiva, _, _, hmina⟩ := hf a ha
        obtain ⟨hqb, heb, _, _, _, hdivb, _, _, hminb⟩ := hf b hb
        have hpow_ne : a.1 ^ a.2 ≠ b.1 ^ b.2 := fun hpeq => by
          have hq_eq : a.1 = b.1 :=
            (Nat.prime_dvd_prime_iff_eq hqa hqb).mp
              (hqa.dvd_of_dvd_pow (hpeq ▸ dvd_pow_self a.1 (by omega)))
          exact hne (Prod.ext hq_eq (Nat.pow_right_injective hqb.two_le (hq_eq ▸ hpeq)))
        rcases lt_or_gt_of_ne hpow_ne with hlt | hgt
        · exact hminb (a.1 ^ a.2) (Nat.pow_pos hqa.pos) hlt (heq ▸ hdiva)
        · exact hmina (b.1 ^ b.2) (Nat.pow_pos hqb.pos) hgt (heq.symm ▸ hdivb)) hpp.1
    change (primes.map (fun t => t.2.2)).Pairwise Ne
    rw [show primes.map (fun t => t.2.2) = ppList.map f by dsimp [primes]; rw [List.map_map]; rfl]
    exact List.Pairwise.map f (fun _ _ h => h) hpw
  refine ⟨primes, by rw [show primes.length = ppList.length by simp [primes]]; exact hpp.2.1,
    hnd_ps, fun t ht => by
      simp only [primes, List.mem_map] at ht; obtain ⟨pair, hm, rfl⟩ := ht
      obtain ⟨h1, h2, h3, h4, h5, _, h7, h8, h9⟩ := hf pair hm
      exact ⟨h1, h2, h3, h4, h5, h7, h8, h9⟩,
    by rw [show primes.map (fun t => (t.1, t.2.1)) = ppList by
          dsimp [primes]; rw [List.map_map]; exact List.map_id ppList]
       exact hpp.1⟩

/-! ## 3. Balanced `g = 2`, `c = 1` Primitive Positive Cycle Exclusion -/

private lemma cdg_blockCarry_min (B : List Bool) :
    (3 : ℤ) ^ blockOnes B - (2 : ℤ) ^ blockOnes B ≤ blockCarry B := by
  induction B with
  | nil => simp [blockOnes, blockCarry]
  | cons b bs ih => cases b with
    | false =>
        simp only [blockOnes, blockCarry, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
        linarith [blockCarry_nonneg bs]
    | true =>
        simp only [blockOnes, blockCarry, ↓reduceIte,
          show 1 + blockOnes bs = blockOnes bs + 1 by omega, pow_succ']
        linarith

/-- **`W93-C2a`(iv): Balanced `g = 2`, `c = 1` decomposition & unconditional exclusion on
`(2, 1)`, `(5, 3)`, `(7, 4)`, `(8, 5)`, and `(11, 6)` (Caveat 3: `4 * 11 = 44 > 42 = 7 * 6`).** -/
theorem balanced_g2_c1_no_prim_pos_cycle_low_rays :
    (∀ {s0 m0 : ℕ} {B0 B1 : List Bool} {x0 x1 : ℤ},
      2 ≤ s0 → 1 ≤ m0 → (3 : ℤ) ^ m0 < (2 : ℤ) ^ s0 → 1 ≤ x0 → 1 ≤ x1 →
      B0.length = s0 → B1.length = s0 → blockOnes B0 = m0 → blockOnes B1 = m0 → B0 ≠ B1 →
      (2 : ℤ) ^ s0 * x1 = (3 : ℤ) ^ m0 * x0 + blockCarry B0 →
      (2 : ℤ) ^ s0 * x0 = (3 : ℤ) ^ m0 * x1 + blockCarry B1 →
      (2 : ℤ) ^ (2 * s0) * (min x0 x1) ^ (2 * m0) ≤ (3 * min x0 x1 + 1) ^ (2 * m0) →
      let D0 : ℤ := (2 : ℤ) ^ s0 - (3 : ℤ) ^ m0
      let Q2 : ℤ := (2 : ℤ) ^ s0 + (3 : ℤ) ^ m0
      let k : ℤ := x0 - x1
      k ≠ 0 ∧ blockCarry B1 - blockCarry B0 = k * Q2 ∧
      blockCarry B0 = D0 * x0 - (2 : ℤ) ^ s0 * k ∧
      blockCarry B1 = D0 * x0 + (3 : ℤ) ^ m0 * k ∧
      (3 * (3 : ℤ) ^ m0 * |k| < (m0 : ℤ) * (2 : ℤ) ^ s0) ∧
      ((0 < k → 3 * (3 : ℤ) ^ m0 * k < (m0 : ℤ) * (2 : ℤ) ^ s0) ∧
        (k < 0 → 3 * (3 : ℤ) ^ m0 * (-k) < (m0 : ℤ) * (2 : ℤ) ^ s0))) ∧
    (4 * 11 > 7 * 6) ∧
    (∀ pair ∈ ([(2, 1), (5, 3), (7, 4), (8, 5), (11, 6)] : List (ℕ × ℕ)),
      ∀ (B0 B1 : List Bool) (x0 x1 : ℤ), 1 ≤ x0 → 1 ≤ x1 →
        B0.length = pair.1 → B1.length = pair.1 →
        blockOnes B0 = pair.2 → blockOnes B1 = pair.2 → B0 ≠ B1 →
        (2 : ℤ) ^ pair.1 * x1 = (3 : ℤ) ^ pair.2 * x0 + blockCarry B0 →
        (2 : ℤ) ^ pair.1 * x0 = (3 : ℤ) ^ pair.2 * x1 + blockCarry B1 →
        (2 : ℤ) ^ (2 * pair.1) * (min x0 x1) ^ (2 * pair.2) ≤
          (3 * min x0 x1 + 1) ^ (2 * pair.2) → False) := by
  refine ⟨fun {s0 m0 B0 B1 x0 x1} _ hm0 hlo hx0 hx1 hl0 hl1 ho0 ho1 hne hst0 hst1 hup => ?_,
    by decide, ?_⟩
  · intro D0 Q2 k
    have hc_ne : blockCarry B0 ≠ blockCarry B1 := fun heq =>
      hne (blockCarry_mod_two_pow_injective_fixed_weight (hl0.trans hl1.symm)
        (ho0.trans ho1.symm) (by rw [heq]))
    have hdiff : blockCarry B1 - blockCarry B0 = k * Q2 := by dsimp [k, Q2]; linarith
    have hred := (reduced_ray_pure_int_g_cancellation le_rfl (by omega) (by decide : 1 ≤ 2)
      (by simpa only [← pow_mul, mul_comm m0 2, mul_comm s0 2] using
        pow_lt_pow_left₀ hlo (by positivity) (by decide : 2 ≠ 0)) hup).2
    have hxm_bd : 3 * D0 * min x0 x1 ≤ (m0 : ℤ) * (2 : ℤ) ^ s0 := by
      simpa only [one_mul] using (reduced_ray_log_and_int_ceiling le_rfl (by omega) hm0 hlo hred).2.2
    have hpos_bd : 0 < k → 3 * (3 : ℤ) ^ m0 * k < (m0 : ℤ) * (2 : ℤ) ^ s0 := fun hkpos => by
      rw [min_eq_right (by dsimp [k] at hkpos; omega)] at hxm_bd
      have hc0p : 1 ≤ blockCarry B0 := blockCarry_pos_of_ones_pos (P := B0) (by omega)
      have hD0x1 : D0 * x1 = blockCarry B0 + (3 : ℤ) ^ m0 * k := by dsimp [D0, k]; linarith
      nlinarith [hc0p, hD0x1, hxm_bd]
    have hneg_bd : k < 0 → 3 * (3 : ℤ) ^ m0 * (-k) < (m0 : ℤ) * (2 : ℤ) ^ s0 := fun hkneg => by
      rw [min_eq_left (by dsimp [k] at hkneg; omega)] at hxm_bd
      have hc1p : 1 ≤ blockCarry B1 := blockCarry_pos_of_ones_pos (P := B1) (by omega)
      have hD0x0 : D0 * x0 = blockCarry B1 + (3 : ℤ) ^ m0 * (-k) := by dsimp [D0, k]; linarith
      nlinarith [hc1p, hD0x0, hxm_bd]
    have hk_ne : k ≠ 0 := fun h0 => hc_ne (by rw [h0, zero_mul] at hdiff; linarith)
    refine ⟨hk_ne, hdiff, by dsimp [D0, k]; linarith, by dsimp [D0, k]; linarith,
      by rcases lt_or_gt_of_ne hk_ne with h | h
         · rw [abs_of_neg h]; exact hneg_bd h
         · rw [abs_of_pos h]; exact hpos_bd h,
      hpos_bd, hneg_bd⟩
  · intro pair hmem B0 B1 x0 x1 hx0 hx1 hl0 hl1 ho0 ho1 hne hst0 hst1 hup
    have hkill : ∀ (s0 m0 xc : ℕ), 1 ≤ m0 → (3 : ℤ) ^ m0 < (2 : ℤ) ^ s0 →
        B0.length = s0 → B1.length = s0 → blockOnes B0 = m0 → blockOnes B1 = m0 →
        (2 : ℤ) ^ s0 * x1 = (3 : ℤ) ^ m0 * x0 + blockCarry B0 →
        (2 : ℤ) ^ s0 * x0 = (3 : ℤ) ^ m0 * x1 + blockCarry B1 →
        (2 : ℤ) ^ (2 * s0) * (min x0 x1) ^ (2 * m0) ≤ (3 * min x0 x1 + 1) ^ (2 * m0) →
        (3 * ((xc : ℤ) + 1) + 1) ^ m0 < ((xc : ℤ) + 1) ^ m0 * (2 : ℤ) ^ s0 →
        ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0) * (xc : ℤ) <
          (3 : ℤ) ^ m0 + ((3 : ℤ) ^ m0 - (2 : ℤ) ^ m0) → False :=
      fun s0 m0 xc hm0 hlo hl0' hl1' ho0' ho1' hst0' hst1' hup' hcone hgap => by
        have hred := (reduced_ray_pure_int_g_cancellation le_rfl (by omega) (by decide : 1 ≤ 2)
          (by simpa only [← pow_mul, mul_comm m0 2, mul_comm s0 2] using
            pow_lt_pow_left₀ hlo (by positivity) (by decide : 2 ≠ 0)) hup').2
        have hxm_le : min x0 x1 ≤ (xc : ℤ) := by
          by_contra hgt; push Not at hgt
          have hlt := pos_cycle_rational_cone_exclusion le_rfl (by omega) hm0 hm0 hred
            (rational_cone_mono_x0 le_rfl (by omega) (by omega) hm0 hcone)
          exact absurd hlt (by rw [mul_comm s0 m0]; exact lt_irrefl _)
        have hc_ne : blockCarry B0 ≠ blockCarry B1 := fun heq =>
          hne (blockCarry_mod_two_pow_injective_fixed_weight (hl0'.trans hl1'.symm)
            (ho0'.trans ho1'.symm) (by rw [heq]))
        have hc0_min := cdg_blockCarry_min B0; rw [ho0'] at hc0_min
        have hc1_min := cdg_blockCarry_min B1; rw [ho1'] at hc1_min
        have hdx := mul_le_mul_of_nonneg_left hxm_le (by linarith : (0 : ℤ) ≤ (2 : ℤ) ^ s0 - (3 : ℤ) ^ m0)
        by_cases hle : x0 ≤ x1
        · have hk : 1 ≤ x1 - x0 := by
            by_contra h0; have heq : x0 = x1 := by omega
            have hQ : blockCarry B1 - blockCarry B0 = (x0 - x1) * ((2 : ℤ) ^ s0 + (3 : ℤ) ^ m0) := by linarith
            rw [heq, sub_self, zero_mul] at hQ
            exact hc_ne (by linarith)
          rw [min_eq_left hle] at hdx
          nlinarith [hst1', hc1_min, hdx, hgap, show (0 : ℤ) < (3 : ℤ) ^ m0 by positivity]
        · rw [min_eq_right (by omega)] at hdx
          nlinarith [hst0', hc0_min, hdx, hgap, show (0 : ℤ) < (3 : ℤ) ^ m0 by positivity]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact hkill 2 1 1 (by decide) (by norm_num) hl0 hl1 ho0 ho1 hst0 hst1 hup (by norm_num) (by norm_num)
    · exact hkill 5 3 5 (by decide) (by norm_num) hl0 hl1 ho0 ho1 hst0 hst1 hup (by norm_num) (by norm_num)
    · exact hkill 7 4 2 (by decide) (by norm_num) hl0 hl1 ho0 ho1 hst0 hst1 hup (by norm_num) (by norm_num)
    · exact hkill 8 5 31 (by decide) (by norm_num) hl0 hl1 ho0 ho1 hst0 hst1 hup (by norm_num) (by norm_num)
    · exact hkill 11 6 1 (by decide) (by norm_num) hl0 hl1 ho0 ho1 hst0 hst1 hup (by norm_num) (by norm_num)

end

end CollatzAnalytic.CoupledDispersionAndBalancedG2Base

/- APAF Bioinformatics | CoupledDispersionAndBalancedG2Base.lean | Approved | 2026-12-30 -/
