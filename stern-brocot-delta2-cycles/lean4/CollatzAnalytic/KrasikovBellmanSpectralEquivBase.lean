/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.KrasikovFeketeSupermultBase

/-!
# Krasikov-Bellman-Fekete Spectral Equivalence Base (`#643` Base)

Defines the finite-level nonlinear min-lift Bellman / Collatz-Wielandt spectral radius
`klBellmanRadius p c B α` on `coprimeModP p B` and proves unconditionally (`0` axioms;
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides;
`collatz_conjecture_closed = false`) across every odd prime `p ≥ 3`, `p ∤ c`, `α > 0`, `B ≥ 1`:

1. **Level monotonicity:** `klBellmanRadius p c B α ≤ klBellmanRadius p c (B + 1) α`.
2. **Exact odd-`c` invariance:** `klBellmanRadius p c B α = klBellmanRadius p 1 B α`.
3. **Exact telescoping lower bound:**
   `(minSyracuseDensity p 1 α B) ^ (1 / B) * kirchhoffLamP p α ≤ klBellmanRadius p c B α`.
4. **Exact upper bound & zero-gap limit (`Collatz-Wielandt = Fekete`):**
   `klBellmanRadius p c B α ≤ feketeKrasikovFloor p α * kirchhoffLamP p α ≤ kirchhoffLamP p α`
   and `⨆ B, klBellmanRadius p c B α = lim_{B → ∞} klBellmanRadius p c B α = ρ_*(p, α) * λ_p(α)`.
-/

namespace CollatzAnalytic.KrasikovBellmanSpectralEquivBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase

/-! ## 1. Definitions: Admissible Set, Bellman Ratio, & Spectral Radius -/

/-- Set of admissible Collatz-Wielandt lower bounds `ρ` at level `B` for `klCycleSum`. -/
def klBellmanAdmissible (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) : Set ℝ :=
  {ρ : ℝ | ∃ v : ℕ → ℝ,
    (∀ u ∈ coprimeModP p B, 0 < v u) ∧
    ∀ r ∈ coprimeModP p (B + 1), ρ * v (r % p ^ B) ≤ klCycleSum p c (B + 1) α v r}

/-- Finite-level minimum ratio `(T v)(r) / v(r % p^B)` over `coprimeModP p (B + 1)`. -/
def klBellmanRatio (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) (v : ℕ → ℝ) : ℝ :=
  if h : (coprimeModP p (B + 1)).Nonempty then
    (coprimeModP p (B + 1)).inf' h (fun r => klCycleSum p c (B + 1) α v r / v (r % p ^ B))
  else 0

/-- Finite-level nonlinear min-lift Bellman / Collatz-Wielandt spectral radius `ρ_NL(p, c, B, α)`. -/
def klBellmanRadius (p : ℕ) (c : ℤ) (B : ℕ) (α : ℝ) : ℝ :=
  sSup (klBellmanAdmissible p c B α)

/-! ## 2. Basic Properties: Nonemptiness, Boundedness, & Odd-`c` Conjugacy -/

private lemma klLiftIter_add_eq {p : ℕ} {c : ℤ} {α : ℝ} {k₀ : ℕ} (f : ℕ → ℝ) (a b : ℕ) :
    ∀ s : ℕ, klLiftIter p c α (k₀ + a) (klLiftIter p c α k₀ f a) b s =
      klLiftIter p c α k₀ f (a + b) s := by
  induction b with
  | zero => intro _; simp [klLiftIter]
  | succ b ih =>
      intro s
      change klCycleSum p c (k₀ + a + b + 1) α
          (klLiftIter p c α (k₀ + a) (klLiftIter p c α k₀ f a) b) s =
        klCycleSum p c (k₀ + (a + b) + 1) α (klLiftIter p c α k₀ f (a + b)) s
      rw [show k₀ + a + b + 1 = k₀ + (a + b) + 1 by omega]
      exact klCycleSum_congr_on (fun u _ => ih u) s

private lemma klLiftIter_mod_congr_eq {p : ℕ} {c : ℤ} {α : ℝ} {k₀ : ℕ}
    (hp : p.Prime) (f : ℕ → ℝ) :
    ∀ (m s : ℕ), s ∈ coprimeModP p (k₀ + m) →
      klLiftIter p c α k₀ (fun u => f (u % p ^ k₀)) m s = klLiftIter p c α k₀ f m s
  | 0, s, hs => by
      simp only [klLiftIter]
      rw [Nat.mod_eq_of_lt (by simpa using (coprimeModP_mem_iff.mp hs).1)]
  | m + 1, s, _ =>
      klCycleSum_congr_on (fun u hu =>
        klLiftIter_mod_congr_eq hp f m u
          (by simpa [show k₀ + m + 1 - 1 = k₀ + m by omega] using hu)) s

lemma lift_exists_coprime_mod {p m k r₀ : ℕ} (hp : p.Prime) (hmk : m ≤ k)
    (hr₀ : r₀ ∈ coprimeModP p m) :
    ∃ r ∈ coprimeModP p k, r % p ^ m = r₀ := by
  rw [coprimeModP_mem_iff] at hr₀
  refine ⟨r₀, coprimeModP_mem_iff.mpr
    ⟨hr₀.1.trans_le (Nat.pow_le_pow_right hp.pos hmk), hr₀.2⟩, Nat.mod_eq_of_lt hr₀.1⟩

lemma klBellmanAdmissible_zero_mem {p : ℕ} {c : ℤ} {B : ℕ} {α : ℝ}
    (hp : p.Prime) (hα : 0 < α) :
    (0 : ℝ) ∈ klBellmanAdmissible p c B α :=
  ⟨fun _ => 1, fun _ _ => one_pos, fun r _ => by
    rw [zero_mul]
    exact klCycleSum_nonneg hp hα (fun _ _ => by norm_num) r⟩

lemma klBellmanRatio_mem_admissible {p : ℕ} {c : ℤ} {B : ℕ} {α : ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) {v : ℕ → ℝ} (hv : ∀ u ∈ coprimeModP p B, 0 < v u) :
    klBellmanRatio p c B α v ∈ klBellmanAdmissible p c B α := by
  have hne : (coprimeModP p (B + 1)).Nonempty := coprimeModP_nonempty hp (by omega)
  refine ⟨v, hv, fun r hr => ?_⟩
  have hmod : r % p ^ B ∈ coprimeModP p B := by
    simpa only [show B + 1 - 1 = B by omega] using
      mod_pred_mem_coprimeModP hp (by omega : 2 ≤ B + 1) hr
  have hvp : 0 < v (r % p ^ B) := hv _ hmod
  have hinf : klBellmanRatio p c B α v ≤ klCycleSum p c (B + 1) α v r / v (r % p ^ B) := by
    unfold klBellmanRatio; rw [dite_eq_left hne]; exact Finset.inf'_le _ hr
  exact (le_div_iff₀ hvp).mp hinf

lemma klBellmanAdmissible_le_kirchhoff {p : ℕ} {c : ℤ} {B : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) {ρ : ℝ} (hρ : ρ ∈ klBellmanAdmissible p c B α) :
    ρ ≤ kirchhoffLamP p α := by
  rcases hρ with ⟨v, hv_pos, hsub⟩
  have hne : (coprimeModP p B).Nonempty := coprimeModP_nonempty hp hB
  have hsum_v : 0 < ∑ u ∈ coprimeModP p B, v u :=
    Finset.sum_pos (fun u hu => hv_pos u hu) hne
  have hsum_lhs : ∑ r ∈ coprimeModP p (B + 1), ρ * v (r % p ^ B) =
      ρ * (p : ℝ) * ∑ u ∈ coprimeModP p B, v u := by
    have hfiber : ∀ u ∈ coprimeModP p B,
        ((coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u)).card = p := fun u hu => by
      have hcard_eq : ((coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u)) =
          (Finset.range p).image (fun j => u + j * p ^ B) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hr, hrm⟩
          obtain ⟨hdec, hj⟩ := lift_decomp_eq hp (by omega : 2 ≤ B + 1) (coprimeModP_mem_iff.mp hr).1
          rw [show B + 1 - 1 = B by omega] at hdec hj
          exact ⟨r / p ^ B, hj, by rw [← hrm]; exact hdec⟩
        · rintro ⟨j, hj, rfl⟩
          have hu' := coprimeModP_mem_iff.mp hu
          have hpow : p ^ (B + 1) = p * p ^ B := by rw [pow_succ']
          refine ⟨coprimeModP_mem_iff.mpr ⟨by nlinarith, ?_⟩, ?_⟩
          · have hd : p ∣ p ^ B := dvd_pow_self p (by omega : B ≠ 0)
            rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hd, mul_zero,
              Nat.zero_mod, add_zero, Nat.mod_mod]
            exact hu'.2
          · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu'.1]
      rw [hcard_eq, Finset.card_image_of_injective _ (fun a b hab => by
        have hpos : 0 < p ^ B := pow_pos hp.pos B
        exact Nat.eq_of_mul_eq_mul_right hpos (by omega)), Finset.card_range]
    have hpart : ∑ r ∈ coprimeModP p (B + 1), v (r % p ^ B) =
        ∑ u ∈ coprimeModP p B, ∑ _r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u), v u := by
      have h1 : ∑ u ∈ coprimeModP p B, ∑ _r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u), v u =
          ∑ u ∈ coprimeModP p B, ∑ r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u), v (r % p ^ B) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r hr => by
          rw [(Finset.mem_filter.mp hr).2]
      rw [h1, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun r _ => rfl
        ext r; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hr => ⟨r % p ^ B, mod_pred_mem_coprimeModP hp (by omega : 2 ≤ B + 1) hr, hr, rfl⟩,
               fun ⟨_, _, hr, _⟩ => hr⟩
      · intro u₁ _ u₂ _ hne_u
        refine Finset.disjoint_left.mpr fun r h₁ h₂ => hne_u ?_
        rw [← (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
    rw [← Finset.mul_sum, hpart]
    have hcongr : ∑ u ∈ coprimeModP p B,
          ∑ _r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u), v u =
        (p : ℝ) * ∑ u ∈ coprimeModP p B, v u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_const, hfiber u hu, nsmul_eq_mul]
    rw [hcongr]; ring
  have hsum_rhs : ∑ r ∈ coprimeModP p (B + 1), klCycleSum p c (B + 1) α v r =
      (p : ℝ) * kirchhoffLamP p α * ∑ u ∈ coprimeModP p B, v u := by
    have havg := klCycleSum_avg_eq_kirchhoff_lam hp hp_odd hc (by omega : 2 ≤ B + 1) hα v
    simpa only [show B + 1 - 1 = B by omega] using havg
  have hle : ∑ r ∈ coprimeModP p (B + 1), ρ * v (r % p ^ B) ≤
      ∑ r ∈ coprimeModP p (B + 1), klCycleSum p c (B + 1) α v r :=
    Finset.sum_le_sum fun r hr => hsub r hr
  rw [hsum_lhs, hsum_rhs] at hle
  have hpos_fac : 0 < (p : ℝ) * ∑ u ∈ coprimeModP p B, v u :=
    mul_pos (by exact_mod_cast hp.pos) hsum_v
  nlinarith

lemma klBellmanAdmissible_bddAbove {p : ℕ} {c : ℤ} {B : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) :
    BddAbove (klBellmanAdmissible p c B α) :=
  ⟨kirchhoffLamP p α, fun _ hρ => klBellmanAdmissible_le_kirchhoff hp hp_odd hc hB hα hρ⟩

lemma klBellmanRadius_nonneg {p : ℕ} {c : ℤ} {B : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) :
    0 ≤ klBellmanRadius p c B α :=
  le_csSup (klBellmanAdmissible_bddAbove hp hp_odd hc hB hα) (klBellmanAdmissible_zero_mem hp hα)

lemma klBellmanRadius_le_kirchhoff {p : ℕ} {c : ℤ} {B : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) :
    klBellmanRadius p c B α ≤ kirchhoffLamP p α :=
  csSup_le ⟨0, klBellmanAdmissible_zero_mem hp hα⟩
    (fun _ hρ => klBellmanAdmissible_le_kirchhoff hp hp_odd hc hB hα hρ)

/-! ## 3. Level Monotonicity & Exact Odd-`c` Invariance -/

/-- **Level Monotonicity:** `ρ_NL(p, c, B, α) ≤ ρ_NL(p, c, B + 1, α)` for all `B ≥ 1`. -/
theorem klBellmanRadius_mono_level {p : ℕ} {c : ℤ} {B : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) :
    klBellmanRadius p c B α ≤ klBellmanRadius p c (B + 1) α := by
  refine csSup_le_csSup (klBellmanAdmissible_bddAbove hp hp_odd hc (by omega) hα)
    ⟨0, klBellmanAdmissible_zero_mem hp hα⟩ fun ρ ⟨v, hv_pos, hsub⟩ => ?_
  refine ⟨fun u => v (u % p ^ B),
    fun u hu => hv_pos _ (mod_pred_mem_coprimeModP hp (by omega : 2 ≤ B + 1) hu),
    fun r hr => ?_⟩
  dsimp only
  rw [klCycleSum_lift_compat hp hp_odd hc hB (by omega : B + 1 < B + 2) hα v hr,
    Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : B ≤ B + 1))]
  simpa only [show B + 2 - 1 = B + 1 by omega,
    Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : B ≤ B + 1))] using
    hsub _ (mod_pred_mem_coprimeModP hp (by omega : 2 ≤ B + 2) hr)

private lemma scaleModP_mod_dvd {p : ℕ} {c : ℤ} {B r : ℕ} (hp : p.Prime) :
    scaleModP p c (B + 1) r % p ^ B = scaleModP p c B (r % p ^ B) := by
  have hpB_pos : (0 : ℤ) < ((p ^ B : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos B
  have hpB1_pos : (0 : ℤ) < ((p ^ (B + 1) : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos (B + 1)
  have hdvd : ((p ^ B : ℕ) : ℤ) ∣ ((p ^ (B + 1) : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_dvd_pow p (by omega : B ≤ B + 1)
  apply Int.ofNat.inj
  unfold scaleModP
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_emod,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpB1_pos.ne'),
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpB_pos.ne'), Int.emod_emod_of_dvd _ hdvd]
  have hr_eq : (r : ℤ) ≡ ((r % p ^ B : ℕ) : ℤ) [ZMOD ((p ^ B : ℕ) : ℤ)] := by
    rw [Int.natCast_emod]; exact (Int.mod_modEq (r : ℤ) ((p ^ B : ℕ) : ℤ)).symm
  exact hr_eq.mul_left c

private lemma klBellmanAdmissible_odd_c_sub {p : ℕ} {c : ℤ} {B : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hB : 1 ≤ B) :
    klBellmanAdmissible p 1 B α ⊆ klBellmanAdmissible p c B α := by
  intro ρ ⟨v, hv_pos, hsub⟩
  have hbijB := scaleModP_bijOn hp hc (k := B)
  have hbijB1 := scaleModP_bijOn hp hc (k := B + 1)
  let g : ℕ → ℝ := fun u =>
    if h : ∃ u₀ ∈ coprimeModP p B, scaleModP p c B u₀ = u then v h.choose else 1
  have hg_eq : ∀ u₀ ∈ coprimeModP p B, g (scaleModP p c B u₀) = v u₀ := fun u₀ hu₀ => by
    have hex : ∃ x ∈ coprimeModP p B, scaleModP p c B x = scaleModP p c B u₀ := ⟨u₀, hu₀, rfl⟩
    dsimp only [g]; rw [dite_eq_left hex]
    exact congrArg v (hbijB.2.1 hex.choose_spec.1 hu₀ hex.choose_spec.2)
  refine ⟨g, fun u hu => ?_, fun s hs => ?_⟩
  · rcases hbijB.2.2 hu with ⟨u₀, hu₀, rfl⟩
    rw [hg_eq u₀ hu₀]; exact hv_pos u₀ hu₀
  · rcases hbijB1.2.2 hs with ⟨r, hr, rfl⟩
    have hrm : r % p ^ B ∈ coprimeModP p B := by
      simpa only [show B + 1 - 1 = B by omega] using
        mod_pred_mem_coprimeModP hp (by omega : 2 ≤ B + 1) hr
    rw [scaleModP_mod_dvd hp, hg_eq _ hrm,
      klCycleSum_odd_c_conjugacy hp hp_odd hc (by omega : 2 ≤ B + 1) v g hg_eq hr]
    exact hsub r hr

/-- **Exact Odd-`c` Invariance:** `ρ_NL(p, c, B, α) = ρ_NL(p, 1, B, α)` for all `p ∤ c`. -/
theorem klBellmanRadius_odd_c_eq_one {p : ℕ} {c : ℤ} {B : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) :
    klBellmanRadius p c B α = klBellmanRadius p 1 B α := by
  have hsub1 := klBellmanAdmissible_odd_c_sub (α := α) hp hp_odd hc hB
  have hrev : klBellmanAdmissible p c B α ⊆ klBellmanAdmissible p 1 B α := by
    intro ρ ⟨g, hg_pos, hsub⟩
    have hbijB := scaleModP_bijOn hp hc (k := B)
    have hbijB1 := scaleModP_bijOn hp hc (k := B + 1)
    let v : ℕ → ℝ := fun u => g (scaleModP p c B u)
    refine ⟨v, fun u hu => hg_pos _ (hbijB.1 hu), fun r hr => ?_⟩
    have hconj := klCycleSum_odd_c_conjugacy (α := α) hp hp_odd hc (by omega : 2 ≤ B + 1)
      v g (fun _ _ => rfl) hr
    rw [← hconj]
    have h := hsub _ (hbijB1.1 hr)
    rwa [scaleModP_mod_dvd hp] at h
  have heq : klBellmanAdmissible p c B α = klBellmanAdmissible p 1 B α :=
    Set.Subset.antisymm hrev hsub1
  unfold klBellmanRadius; rw [heq]

/-! ## 4. Exact Telescoping Lower Bound & Zero-Gap Fekete Limit -/

private lemma klCycleSum_sum_nat {p : ℕ} {c : ℤ} {k : ℕ} {α : ℝ}
    (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (r : ℕ) :
    klCycleSum p c k α (fun u => ∑ i ∈ s, f i u) r =
      ∑ i ∈ s, klCycleSum p c k α (f i) r := by
  unfold klCycleSum dualCP
  have hinner : ∀ s' : ℕ,
      (∑ r₀ ∈ coprimeModP p (k - 1),
        if oddChildModP p c k r₀ = s' then ∑ i ∈ s, f i r₀ else 0) =
      ∑ i ∈ s, ∑ r₀ ∈ coprimeModP p (k - 1),
        if oddChildModP p c k r₀ = s' then f i r₀ else 0 := fun s' => by
    have hrw : ∀ r₀ : ℕ,
        (if oddChildModP p c k r₀ = s' then ∑ i ∈ s, f i r₀ else 0) =
        ∑ i ∈ s, if oddChildModP p c k r₀ = s' then f i r₀ else 0 := fun r₀ => by
      split_ifs <;> simp
    simp_rw [hrw]; exact Finset.sum_comm
  simp_rw [hinner, Finset.mul_sum]; exact Finset.sum_comm

private lemma klCycleSum_tel_term {p : ℕ} {c : ℤ} {B k : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (_hB : 1 ≤ B) (hα : 0 < α) (hk_lt : k < B) {r : ℕ} (hr : r ∈ coprimeModP p (B + 1)) :
    klCycleSum p c (B + 1) α
      (fun u => klLiftIter p c α 1 (fun _ => 1) k (u % p ^ (1 + k))) r =
    klLiftIter p c α 1 (fun _ => 1) (k + 1) (r % p ^ (1 + (k + 1))) := by
  by_cases hlast : k + 1 = B
  · have heq1 : 1 + k = B := by omega
    have heq2 : 1 + (k + 1) = B + 1 := by omega
    have hr_lt : r < p ^ (B + 1) := (coprimeModP_mem_iff.mp hr).1
    rw [heq1, heq2, Nat.mod_eq_of_lt hr_lt]
    rw [klCycleSum_congr_on (fun u hu => by
      have hu' : u < p ^ B := by
        simpa only [show B + 1 - 1 = B by omega] using (coprimeModP_mem_iff.mp hu).1
      rw [Nat.mod_eq_of_lt hu'])]
    have heq_k : B + 1 = 1 + k + 1 := by omega
    rw [heq_k]; rfl
  · exact klCycleSum_lift_compat hp hp_odd hc (by omega : 1 ≤ 1 + k)
      (by omega : 1 + k + 1 < B + 1) hα (klLiftIter p c α 1 (fun _ => 1) k) hr

/-- **Exact Telescoping Lower Bound:**
`(minSyracuseDensity p 1 α B) ^ (1 / B) * kirchhoffLamP p α ≤ klBellmanRadius p c B α`. -/
theorem telescoping_lower_bound_le_klBellmanRadius {p : ℕ} {c : ℤ} {B : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) :
    (minSyracuseDensity p 1 α B) ^ ((1 : ℝ) / (B : ℝ)) * kirchhoffLamP p α ≤
      klBellmanRadius p c B α := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  by_cases hpos : 0 < minSyracuseDensity p 1 α B
  · set ρ_B : ℝ := (minSyracuseDensity p 1 α B) ^ ((1 : ℝ) / (B : ℝ)) * kirchhoffLamP p α
    have hρ_pos : 0 < ρ_B := mul_pos (Real.rpow_pos_of_pos hpos _) hlam_pos
    have hρ_pow : ρ_B ^ B = minSyracuseDensity p 1 α B * (kirchhoffLamP p α) ^ B := by
      dsimp only [ρ_B]; rw [mul_pow, ← Real.rpow_natCast _ B, ← Real.rpow_mul hpos.le,
        one_div_mul_cancel (by exact_mod_cast (by omega : B ≠ 0)), Real.rpow_one]
    let v_B : ℕ → ℝ := fun u =>
      ∑ k ∈ Finset.range B, (ρ_B ^ k)⁻¹ * klLiftIter p c α 1 (fun _ => 1) k (u % p ^ (1 + k))
    have hv_pos : ∀ u ∈ coprimeModP p B, 0 < v_B u := fun u hu => by
      dsimp only [v_B]
      have h0_mem : 0 ∈ Finset.range B := Finset.mem_range.mpr (by omega)
      have hterm_nn : ∀ k ∈ Finset.range B,
          0 ≤ (ρ_B ^ k)⁻¹ * klLiftIter p c α 1 (fun _ => 1) k (u % p ^ (1 + k)) := fun k hk => by
        have hk_lt := Finset.mem_range.mp hk
        have hmod : u % p ^ (1 + k) ∈ coprimeModP p (1 + k) := by
          rw [coprimeModP_mem_iff] at hu ⊢
          refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
          rw [Nat.mod_mod_of_dvd u (dvd_pow_self p (by omega))]; exact hu.2
        exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hρ_pos.le k))
          (klLiftIter_nonneg_on hp hα (fun _ _ => by norm_num) k _ hmod)
      have h0_val : (ρ_B ^ 0)⁻¹ * klLiftIter p c α 1 (fun _ => 1) 0 (u % p ^ (1 + 0)) = 1 := by
        simp [klLiftIter]
      have hle := Finset.single_le_sum hterm_nn h0_mem
      linarith
    have hsub : ∀ r ∈ coprimeModP p (B + 1), ρ_B * v_B (r % p ^ B) ≤ klCycleSum p c (B + 1) α v_B r := by
      intro r hr
      have hT_eq : klCycleSum p c (B + 1) α v_B r =
          ∑ k ∈ Finset.range B, (ρ_B ^ k)⁻¹ * klLiftIter p c α 1 (fun _ => 1) (k + 1) (r % p ^ (1 + (k + 1))) := by
        change klCycleSum p c (B + 1) α
            (fun u => ∑ k ∈ Finset.range B, (ρ_B ^ k)⁻¹ * klLiftIter p c α 1 (fun _ => 1) k (u % p ^ (1 + k))) r = _
        rw [klCycleSum_sum_nat (Finset.range B)]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [klCycleSum_const_mul, klCycleSum_tel_term hp hp_odd hc hB hα (Finset.mem_range.mp hk) hr]
      have hstep1 : ∑ k ∈ Finset.range B,
            (ρ_B ^ k)⁻¹ * klLiftIter p c α 1 (fun _ => 1) (k + 1) (r % p ^ (1 + (k + 1))) =
          ρ_B * ∑ k ∈ Finset.range B,
            (ρ_B ^ (k + 1))⁻¹ * klLiftIter p c α 1 (fun _ => 1) (k + 1) (r % p ^ (1 + (k + 1))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ]; field_simp [hρ_pos.ne']
      have hshift : (∑ k ∈ Finset.range B,
            (ρ_B ^ (k + 1))⁻¹ * klLiftIter p c α 1 (fun _ => 1) (k + 1) (r % p ^ (1 + (k + 1)))) + 1 =
          ∑ k ∈ Finset.range (B + 1),
            (ρ_B ^ k)⁻¹ * klLiftIter p c α 1 (fun _ => 1) k (r % p ^ (1 + k)) := by
        rw [Finset.sum_range_succ']; simp [klLiftIter]
      have hsplit : ∑ k ∈ Finset.range (B + 1),
            (ρ_B ^ k)⁻¹ * klLiftIter p c α 1 (fun _ => 1) k (r % p ^ (1 + k)) =
          v_B (r % p ^ B) + (ρ_B ^ B)⁻¹ * klLiftIter p c α 1 (fun _ => 1) B r := by
        rw [Finset.sum_range_succ]
        congr 1
        · dsimp only [v_B]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk_lt := Finset.mem_range.mp hk
          rw [Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : 1 + k ≤ B))]
        · rw [show 1 + B = B + 1 by omega, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr).1]
      have hgB_lb : ρ_B ^ B ≤ klLiftIter p c α 1 (fun _ => 1) B r := by
        rw [hρ_pow, ← minSyracuseDensity_eq_one hp hp_odd hc hα]
        have hle := minSyracuseDensity_le hp (by simpa [add_comm] using hr : r ∈ coprimeModP p (1 + B))
          (c := c) (α := α) (M := B)
        unfold normalizedSyracuseDensity at hle
        exact (le_div_iff₀ (pow_pos hlam_pos B)).mp hle
      have hterm_ge1 : 1 ≤ (ρ_B ^ B)⁻¹ * klLiftIter p c α 1 (fun _ => 1) B r := by
        calc (1 : ℝ) = (ρ_B ^ B)⁻¹ * ρ_B ^ B := (inv_mul_cancel₀ (pow_pos hρ_pos B).ne').symm
          _ ≤ (ρ_B ^ B)⁻¹ * klLiftIter p c α 1 (fun _ => 1) B r :=
            mul_le_mul_of_nonneg_left hgB_lb (inv_nonneg.mpr (pow_nonneg hρ_pos.le B))
      rw [hT_eq, hstep1]; nlinarith [hshift, hsplit, hterm_ge1, hρ_pos]
    exact le_csSup (klBellmanAdmissible_bddAbove hp hp_odd hc hB hα) ⟨v_B, hv_pos, hsub⟩
  · have h0 : minSyracuseDensity p 1 α B = 0 :=
      le_antisymm (le_of_not_gt hpos) (minSyracuseDensity_nonneg hp hα)
    rw [h0, Real.zero_rpow (by positivity), zero_mul]
    exact klBellmanRadius_nonneg hp hp_odd hc hB hα

/-- **Exact Upper Bound:** `klBellmanRadius p c B α ≤ feketeKrasikovFloor p α * kirchhoffLamP p α`. -/
theorem klBellmanRadius_le_fekete_mul_lam {p : ℕ} {c : ℤ} {B : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) :
    klBellmanRadius p c B α ≤ feketeKrasikovFloor p α * kirchhoffLamP p α := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hbdd_f : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨M, rfl⟩
    have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => by
      have := Int.le_of_dvd (by norm_num) h; have := hp.two_le; omega
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd hc1 hα) (by positivity)
  have hfek_nn : 0 ≤ feketeKrasikovFloor p α :=
    (Real.rpow_nonneg (minSyracuseDensity_nonneg hp hα) _).trans (le_ciSup hbdd_f ⟨1, le_rfl⟩)
  refine csSup_le ⟨0, klBellmanAdmissible_zero_mem hp hα⟩ fun ρ ⟨v, hv_pos, hsub⟩ => ?_
  by_cases hρ_pos : 0 < ρ
  · have hneB : (coprimeModP p B).Nonempty := coprimeModP_nonempty hp hB
    set m_v : ℝ := (coprimeModP p B).inf' hneB v
    set M_v : ℝ := (coprimeModP p B).sup' hneB v
    have hm_pos : 0 < m_v := (Finset.lt_inf'_iff hneB).mpr fun u hu => hv_pos u hu
    have hM_pos : 0 < M_v := lt_of_lt_of_le hm_pos
      ((Finset.inf'_le _ hneB.choose_spec).trans (Finset.le_sup' _ hneB.choose_spec))
    have hiter : ∀ M : ℕ, ∀ r ∈ coprimeModP p (B + M),
        ρ ^ M * v (r % p ^ B) ≤ klLiftIter p c α B v M r := fun M => by
      induction M with
      | zero =>
          intro r hr; rw [pow_zero, one_mul]; simp only [klLiftIter]
          rw [Nat.mod_eq_of_lt (by simpa using (coprimeModP_mem_iff.mp hr).1)]
      | succ M ih =>
          intro r hr
          have hmono := klCycleSum_mono (c := c) (k := B + M + 1) hp hα
            (fun u hu => ih u (by simpa [show B + M + 1 - 1 = B + M by omega] using hu)) r
          rw [klCycleSum_const_mul] at hmono
          have hstep : ρ * v (r % p ^ B) ≤ klCycleSum p c (B + M + 1) α (fun u => v (u % p ^ B)) r := by
            by_cases hM0 : M = 0
            · subst hM0
              rw [klCycleSum_congr_on (fun u hu => by
                rw [Nat.mod_eq_of_lt (by simpa using (coprimeModP_mem_iff.mp hu).1)])]
              exact hsub r hr
            · rw [klCycleSum_lift_compat hp hp_odd hc hB (by omega : B + 1 < B + M + 1) hα v hr]
              have hr_mod : r % p ^ (B + 1) ∈ coprimeModP p (B + 1) := by
                rw [coprimeModP_mem_iff] at hr ⊢
                refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
                rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (Nat.succ_ne_zero B))]; exact hr.2
              have hs := hsub (r % p ^ (B + 1)) hr_mod
              rwa [Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : B ≤ B + 1))] at hs
          rw [pow_succ, mul_assoc]
          exact (mul_le_mul_of_nonneg_left hstep (pow_nonneg hρ_pos.le M)).trans hmono
    have hlb_M : ∀ M : ℕ, 1 ≤ M →
        (ρ / kirchhoffLamP p α) * (m_v / M_v) ^ ((1 : ℝ) / (M : ℝ)) ≤
          (minSyracuseDensity p 1 α M) ^ ((1 : ℝ) / (M : ℝ)) := fun M hM => by
      have hmin_ge : (ρ / kirchhoffLamP p α) ^ M * (m_v / M_v) ≤ minSyracuseDensity p 1 α M := by
        rw [← minSyracuseDensity_eq_one hp hp_odd hc hα, minSyracuseDensity_eq_inf' hp]
        refine Finset.le_inf' _ _ fun r₀ hr₀ => ?_
        obtain ⟨r, hr, hrm⟩ := lift_exists_coprime_mod hp (by omega : 1 + M ≤ B + M) hr₀
        have h1 := hiter M r hr
        have h2 : ρ ^ M * m_v ≤ ρ ^ M * v (r % p ^ B) :=
          mul_le_mul_of_nonneg_left
            (Finset.inf'_le _ (by
              rw [coprimeModP_mem_iff] at hr ⊢
              refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
              rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]; exact hr.2))
            (pow_nonneg hρ_pos.le M)
        have h3 : klLiftIter p c α B v M r ≤ M_v * klLiftIter p c α B (fun _ => 1) M r := by
          have hm := klLiftIter_mono_on (c := c) (k₀ := B) hp hα
            (f := v) (g := fun _ => M_v * 1)
            (fun u hu => by rw [mul_one]; exact Finset.le_sup' _ hu) M r hr
          rwa [klLiftIter_const_mul] at hm
        have h4 : klLiftIter p c α B (fun _ => 1) M r = klLiftIter p c α 1 (fun _ => 1) M r₀ := by
          by_cases hB1 : B = 1
          · subst hB1; rw [← hrm, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr).1]
          · have hc' := klLiftIter_lift_compat (c := c) hp hp_odd hc hα
              (k₀ := 1) (k₁ := B) le_rfl (by omega : 1 < B) (fun _ => 1) M hr
            simpa [hrm] using hc'
        rw [h4] at h3
        unfold normalizedSyracuseDensity
        rw [le_div_iff₀ (pow_pos hlam_pos M)]
        have htot : ρ ^ M * m_v ≤ M_v * klLiftIter p c α 1 (fun _ => 1) M r₀ := h2.trans (h1.trans h3)
        rw [div_pow, show ρ ^ M / (kirchhoffLamP p α) ^ M * (m_v / M_v) * (kirchhoffLamP p α) ^ M =
            (ρ ^ M * m_v) / M_v by field_simp [hlam_pos.ne', hM_pos.ne']]
        exact (div_le_iff₀ hM_pos).mpr (by linarith)
      have hp_r := Real.rpow_le_rpow (by positivity) hmin_ge (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
      rwa [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (ρ / kirchhoffLamP p α) M,
        ← Real.rpow_mul (div_pos hρ_pos hlam_pos).le,
        mul_one_div_cancel (by exact_mod_cast (by omega : M ≠ 0)), Real.rpow_one] at hp_r
    have ht_one : Tendsto (fun M : ℕ => (m_v / M_v) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) := by
      have hc := (Real.continuousAt_const_rpow (div_pos hm_pos hM_pos).ne').tendsto.comp
        tendsto_one_div_atTop_nhds_zero_nat
      rwa [Real.rpow_zero] at hc
    have ht_lim : Tendsto (fun M : ℕ => (ρ / kirchhoffLamP p α) * (m_v / M_v) ^ ((1 : ℝ) / (M : ℝ)))
        atTop (nhds (ρ / kirchhoffLamP p α)) := by simpa using ht_one.const_mul (ρ / kirchhoffLamP p α)
    have hdiv_le : ρ / kirchhoffLamP p α ≤ feketeKrasikovFloor p α :=
      le_of_tendsto ht_lim (Filter.eventually_atTop.mpr ⟨1, fun M hM =>
        (hlb_M M hM).trans (le_ciSup hbdd_f ⟨M, hM⟩)⟩)
    exact (div_le_iff₀ hlam_pos).mp hdiv_le
  · linarith [mul_nonneg hfek_nn hlam_pos.le]

/-- **Exact Zero-Gap Limit (`Collatz-Wielandt = Fekete`):**
`⨆ B ≥ 1, ρ_NL(p, c, B, α) = ρ_*(p, α) * λ_p(α)` and `ρ_NL(p, c, B, α) → ρ_*(p, α) * λ_p(α)`. -/
theorem klBellmanRadius_iSup_and_tendsto_fekete {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    (⨆ B : {B : ℕ // 1 ≤ B}, klBellmanRadius p c B.1 α) =
      feketeKrasikovFloor p α * kirchhoffLamP p α ∧
    Tendsto (fun B : ℕ => klBellmanRadius p c B α) atTop
      (nhds (feketeKrasikovFloor p α * kirchhoffLamP p α)) := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hbdd : BddAbove (Set.range fun B : {B : ℕ // 1 ≤ B} => klBellmanRadius p c B.1 α) :=
    ⟨feketeKrasikovFloor p α * kirchhoffLamP p α,
      by rintro _ ⟨B, rfl⟩; exact klBellmanRadius_le_fekete_mul_lam hp hp_odd hc B.2 hα⟩
  have hbdd_f : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨M, rfl⟩
    have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => by
      have := Int.le_of_dvd (by norm_num) h; have := hp.two_le; omega
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd hc1 hα) (by positivity)
  have hsup_eq : (⨆ B : {B : ℕ // 1 ≤ B}, klBellmanRadius p c B.1 α) =
      feketeKrasikovFloor p α * kirchhoffLamP p α := by
    refine le_antisymm
      (ciSup_le fun B => klBellmanRadius_le_fekete_mul_lam hp hp_odd hc B.2 hα) ?_
    have hf_le : feketeKrasikovFloor p α ≤
        (⨆ B : {B : ℕ // 1 ≤ B}, klBellmanRadius p c B.1 α) / kirchhoffLamP p α :=
      ciSup_le fun M => (le_div_iff₀ hlam_pos).mpr
        ((telescoping_lower_bound_le_klBellmanRadius hp hp_odd hc M.2 hα).trans (le_ciSup hbdd M))
    exact (le_div_iff₀ hlam_pos).mp hf_le
  have hmono : ∀ B₁ B₂ : ℕ, 1 ≤ B₁ → B₁ ≤ B₂ →
      klBellmanRadius p c B₁ α ≤ klBellmanRadius p c B₂ α := by
    intro B₁ B₂ hB₁ hle
    induction B₂ with
    | zero => omega
    | succ B₂ ih =>
        by_cases heq : B₁ = B₂ + 1
        · subst heq; exact le_rfl
        · exact (ih (by omega)).trans (klBellmanRadius_mono_level hp hp_odd hc (by omega) hα)
  have htend : Tendsto (fun B : ℕ => klBellmanRadius p c B α) atTop
      (nhds (feketeKrasikovFloor p α * kirchhoffLamP p α)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt : feketeKrasikovFloor p α * kirchhoffLamP p α - ε <
        ⨆ B : {B : ℕ // 1 ≤ B}, klBellmanRadius p c B.1 α := by rw [hsup_eq]; linarith
    obtain ⟨⟨B₀, hB₀⟩, hB₀_gt⟩ := exists_lt_of_lt_ciSup hlt
    refine ⟨B₀, fun B hB => ?_⟩
    have hle1 := klBellmanRadius_le_fekete_mul_lam hp hp_odd hc (by omega : 1 ≤ B) hα
    have hge1 := hmono B₀ B hB₀ hB
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
  exact ⟨hsup_eq, htend⟩

end

end CollatzAnalytic.KrasikovBellmanSpectralEquivBase

/- APAF Bioinformatics | KrasikovBellmanSpectralEquivBase.lean | Approved | 2026-12-24 -/
