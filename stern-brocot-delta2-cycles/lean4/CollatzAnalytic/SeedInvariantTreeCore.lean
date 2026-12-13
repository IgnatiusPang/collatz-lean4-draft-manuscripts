import CollatzAnalytic.CycleWordFoundations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Seed-Invariant Krasikov-Lagarias Backward-Tree Identities (`CollatzAnalytic.SeedInvariantTreeCore`)

Generalises exact Krasikov-Lagarias backward-tree modular identities mod `3^k`
from `ReachesOne` to any backward Collatz-closed predicate `IsBackwardCollatzClosed S`
and seed reachability predicate `ReachesSeed x₀`.
-/

namespace CollatzAnalytic.SeedInvariantBackwardTree

open CollatzLean
open CollatzAnalytic.CycleWordFoundations

/-! ## 1. Seed Reachability and General Backward Collatz Closure -/

/-- A predicate `S : ℕ → Prop` on positive integers is backward Collatz-closed if it is closed
under doubling `n ↦ 2 * n` and under odd Collatz preimages `m ↦ (2 * m - 1) / 3` whenever
`m ≡ 2 (mod 3)`. -/
def IsBackwardCollatzClosed (S : ℕ → Prop) : Prop :=
  (∀ n : ℕ, 1 ≤ n → S n → S (2 * n)) ∧
  (∀ m : ℕ, 1 ≤ m → S m → m % 3 = 2 → S ((2 * m - 1) / 3))

/-- Bounded-horizon version of backward Collatz closure inside `[1, X]`. -/
def IsBoundedBackwardClosed (X : ℕ) (S : ℕ → Prop) : Prop :=
  (∀ n : ℕ, 1 ≤ n → 2 * n ≤ X → S n → S (2 * n)) ∧
  (∀ m : ℕ, 1 ≤ m → m ≤ X → S m → m % 3 = 2 → S ((2 * m - 1) / 3))

lemma IsBackwardCollatzClosed.toBounded {S : ℕ → Prop} (hS : IsBackwardCollatzClosed S) (X : ℕ) :
    IsBoundedBackwardClosed X S :=
  ⟨fun n hn _ hSn => hS.1 n hn hSn, fun m hm _ hSm hm3 => hS.2 m hm hSm hm3⟩

/-- `n` reaches `x₀` in finitely many compressed shortcut Collatz steps `iterShortcut`. -/
def ReachesSeed (x₀ n : ℕ) : Prop :=
  ∃ t : ℕ, iterShortcut t n = x₀

theorem reachesSeed_self (x₀ : ℕ) : ReachesSeed x₀ x₀ :=
  ⟨0, rfl⟩

theorem reachesSeed_trans {a b c : ℕ} (hab : ReachesSeed b a) (hbc : ReachesSeed c b) :
    ReachesSeed c a := by
  rcases hab with ⟨t₁, ht₁⟩
  rcases hbc with ⟨t₂, ht₂⟩
  exact ⟨t₁ + t₂, by rw [iterShortcut_add, ht₁, ht₂]⟩

theorem reachesSeed_isBackwardClosed (x₀ : ℕ) : IsBackwardCollatzClosed (ReachesSeed x₀) := by
  refine ⟨?_, ?_⟩
  · intro n _ ⟨t, ht⟩
    refine ⟨t + 1, ?_⟩
    have hstep : shortcutStep (2 * n) = n := by
      unfold shortcutStep
      have heven : (2 * n) % 2 = 0 := by omega
      simp [heven]
    simpa [iterShortcut, hstep] using ht
  · intro m hm ⟨t, ht⟩ hm3
    refine ⟨t + 1, ?_⟩
    have hp_eq : 3 * ((2 * m - 1) / 3) + 1 = 2 * m := by omega
    have hp_odd : ((2 * m - 1) / 3) % 2 = 1 := by omega
    have hstep : shortcutStep ((2 * m - 1) / 3) = m := by
      unfold shortcutStep
      have hne : ((2 * m - 1) / 3) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      omega
    simpa [iterShortcut, hstep] using ht

/-- Unbounded shortcut Collatz orbits. -/
def UnboundedOrbit (x : ℕ) : Prop :=
  ∀ B : ℕ, ∃ t : ℕ, B < iterShortcut t x

theorem unboundedOrbit_of_reachesSeed {x₀ n : ℕ} (hreach : ReachesSeed x₀ n)
    (hunb : UnboundedOrbit x₀) : UnboundedOrbit n := by
  rcases hreach with ⟨t₀, ht₀⟩
  intro B
  rcases hunb B with ⟨t₁, ht₁⟩
  refine ⟨t₀ + t₁, ?_⟩
  simpa [iterShortcut_add, ht₀] using ht₁

private lemma iterShortcut_le_of_all_even (x : ℕ) :
    ∀ t : ℕ, (∀ s < t, iterShortcut s x % 2 = 0) → iterShortcut t x ≤ x
  | 0, _ => le_rfl
  | t + 1, hev => by
    have hs0 : iterShortcut 0 x % 2 = 0 := hev 0 (by omega)
    have hx_even : x % 2 = 0 := hs0
    have hstep : shortcutStep x = x / 2 := by
      unfold shortcutStep
      simp [hx_even]
    have hsub : ∀ s < t, iterShortcut s (shortcutStep x) % 2 = 0 := by
      intro s hs
      exact hev (s + 1) (by omega)
    have ih := iterShortcut_le_of_all_even (shortcutStep x) t hsub
    simpa [iterShortcut, hstep] using ih.trans (hstep ▸ Nat.div_le_self x 2)

private lemma even_orbit_pow_eq (x : ℕ) :
    ∀ t : ℕ, (∀ s < t, iterShortcut s x % 2 = 0) → 2 ^ t * iterShortcut t x = x
  | 0, _ => by simp [iterShortcut]
  | t + 1, hev => by
    have hx_even : x % 2 = 0 := hev 0 (by omega)
    have hstep : shortcutStep x = x / 2 := by
      unfold shortcutStep
      simp [hx_even]
    have hsub : ∀ s < t, iterShortcut s (shortcutStep x) % 2 = 0 := by
      intro s hs
      exact hev (s + 1) (by omega)
    have ih := even_orbit_pow_eq (shortcutStep x) t hsub
    rw [iterShortcut, pow_succ, mul_comm (2 ^ t) 2, mul_assoc, ih, hstep]
    omega

/-- Any single unbounded shortcut Collatz orbit enters an unbounded state `x₁ ≥ 1` with `3 ∤ x₁`. -/
theorem unbounded_orbit_exists_coprime3_seed {x : ℕ} (hx : 1 ≤ x) (hunb : UnboundedOrbit x) :
    ∃ x₁ : ℕ, 1 ≤ x₁ ∧ x₁ % 3 ≠ 0 ∧ UnboundedOrbit x₁ ∧
      (∀ n : ℕ, ReachesSeed x₁ n → UnboundedOrbit n) := by
  rcases hunb x with ⟨t, ht⟩
  have hex : ∃ s < t, iterShortcut s x % 2 ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hle := iterShortcut_le_of_all_even x t hnone
    omega
  rcases hex with ⟨s, _, hs_odd⟩
  let u := iterShortcut s x
  have hstep_u : shortcutStep u = (3 * u + 1) / 2 := by
    unfold shortcutStep
    split_ifs with h
    · exact absurd h hs_odd
    · rfl
  let x₁ := iterShortcut (s + 1) x
  have hx1_eq : x₁ = (3 * u + 1) / 2 := by
    dsimp [x₁]
    rw [iterShortcut_succ_right]
    exact hstep_u
  have hx1_pos : 1 ≤ x₁ := iterShortcut_pos hx (s + 1)
  have hx1_mod3 : x₁ % 3 = 2 := by omega
  have hunb_x1 : UnboundedOrbit x₁ := by
    intro B
    rcases hunb B with ⟨t₂, ht₂⟩
    by_cases hle : s + 1 ≤ t₂
    · refine ⟨t₂ - (s + 1), ?_⟩
      have hadd : (s + 1) + (t₂ - (s + 1)) = t₂ := by omega
      dsimp [x₁]
      rw [← iterShortcut_add, hadd]
      exact ht₂
    · have hmax : ∃ t₃, (B + (Finset.range (s + 2)).sup (fun j => iterShortcut j x)) < iterShortcut t₃ x :=
        hunb (B + (Finset.range (s + 2)).sup (fun j => iterShortcut j x))
      rcases hmax with ⟨t₃, ht₃⟩
      have ht3_gt : s + 1 < t₃ := by
        by_contra hle3
        have hmem : t₃ ∈ Finset.range (s + 2) := Finset.mem_range.mpr (by omega)
        have hsup := Finset.le_sup (f := fun j => iterShortcut j x) hmem
        omega
      refine ⟨t₃ - (s + 1), ?_⟩
      have hadd : (s + 1) + (t₃ - (s + 1)) = t₃ := by omega
      dsimp [x₁]
      rw [← iterShortcut_add, hadd]
      omega
  refine ⟨x₁, hx1_pos, by omega, hunb_x1, fun n hn => unboundedOrbit_of_reachesSeed hn hunb_x1⟩

/-- Any nontrivial cycle (`iterShortcut S x = x`, `S ≥ 1`, never hitting `1`) hits a periodic seed
`x₁ ≥ 1` with `3 ∤ x₁` whose entire backward tree never reaches `1`. -/
theorem nontrivial_cycle_exists_coprime3_seed {x S : ℕ} (hx : 1 ≤ x) (hS : 1 ≤ S)
    (hcyc : iterShortcut S x = x) (hno1 : ∀ t : ℕ, iterShortcut t x ≠ 1) :
    ∃ x₁ : ℕ, 1 ≤ x₁ ∧ x₁ % 3 ≠ 0 ∧ iterShortcut S x₁ = x₁ ∧
      (∀ t : ℕ, iterShortcut t x₁ ≠ 1) ∧
      (∀ n : ℕ, ReachesSeed x₁ n → ∀ t : ℕ, iterShortcut t n ≠ 1) := by
  have hex : ∃ s < S, iterShortcut s x % 2 ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have heq := even_orbit_pow_eq x S hnone
    rw [hcyc] at heq
    have h2S : 2 ≤ 2 ^ S := by
      have : 2 ^ 1 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
      simpa using this
    nlinarith
  rcases hex with ⟨s, _, hs_odd⟩
  let u := iterShortcut s x
  have hstep_u : shortcutStep u = (3 * u + 1) / 2 := by
    unfold shortcutStep
    split_ifs with h
    · exact absurd h hs_odd
    · rfl
  let x₁ := iterShortcut (s + 1) x
  have hx1_eq : x₁ = (3 * u + 1) / 2 := by
    dsimp [x₁]
    rw [iterShortcut_succ_right]
    exact hstep_u
  have hx1_pos : 1 ≤ x₁ := iterShortcut_pos hx (s + 1)
  have hx1_mod3 : x₁ % 3 = 2 := by omega
  have hx1_cyc : iterShortcut S x₁ = x₁ := by
    dsimp [x₁]
    rw [← iterShortcut_add, Nat.add_comm (s + 1) S, iterShortcut_add, hcyc]
  have hx1_no1 : ∀ t : ℕ, iterShortcut t x₁ ≠ 1 := by
    intro t
    dsimp [x₁]
    rw [← iterShortcut_add]
    exact hno1 ((s + 1) + t)
  have htree_no1 : ∀ n : ℕ, ReachesSeed x₁ n → ∀ t : ℕ, iterShortcut t n ≠ 1 := by
    intro n ⟨t₀, ht₀⟩ t h1
    by_cases ht : t₀ ≤ t
    · have hadd : t₀ + (t - t₀) = t := by omega
      rw [← hadd, iterShortcut_add, ht₀] at h1
      exact hx1_no1 (t - t₀) h1
    · have hadd : t + (t₀ - t) = t₀ := by omega
      rw [← hadd, iterShortcut_add, h1] at ht₀
      -- If `1` reaches `x₁`, then `iterShortcut (t₀ - t) 1 = x₁`, which cycles with `S`!
      -- Specifically `shortcutStep 1 = 2`, `shortcutStep 2 = 1` so `iterShortcut k 1 ∈ {1, 2}`:
      have h12 : ∀ k : ℕ, iterShortcut k 1 = 1 ∨ iterShortcut k 1 = 2 := by
        intro k
        induction k with
        | zero => left; rfl
        | succ k ih =>
          rw [iterShortcut_succ_right]
          rcases ih with hk | hk <;> rw [hk]
          · right; decide
          · left; decide
      -- Since `x₁ = iterShortcut (t₀ - t) 1`, `1` appears on the `x₁`-cycle at `iterShortcut 1 1 = 2`, `iterShortcut 2 1 = 1`:
      rcases h12 (t₀ - t) with hq1 | hq2
      · rw [hq1] at ht₀
        exact hx1_no1 0 (by simpa [iterShortcut] using ht₀.symm)
      · rw [hq2] at ht₀
        have hx1_step : shortcutStep x₁ = 1 := by rw [← ht₀]; decide
        exact hx1_no1 1 (by simpa [iterShortcut] using hx1_step)
  exact ⟨x₁, hx1_pos, by omega, hx1_cyc, hx1_no1, htree_no1⟩

/-! ## 2. Pure-Kernel Binary Trie & Modular Arithmetic Mod `3^k` -/

/-- Binary radix trie storing natural-number LP weights at keys `r < 3^k`. -/
inductive BitTrie (α : Type*) where
  | empty : BitTrie α
  | leaf : α → BitTrie α
  | node : BitTrie α → BitTrie α → BitTrie α
  deriving Repr, DecidableEq

/-- Depth-first LSB-first lookup in a `BitTrie ℕ` (returns `0` on missing branch). -/
def trieGet : BitTrie ℕ → ℕ → ℕ
  | .empty, _ => 0
  | .leaf v, _ => v
  | .node l r, k =>
      if k == 0 then trieGet l 0
      else if k % 2 == 0 then trieGet l (k / 2)
      else trieGet r (k / 2)

/-- Reduced residue classes coprime to `3` modulo `3^k`. -/
def coprimeClasses (k : ℕ) : Finset ℕ :=
  (Finset.range (3 ^ k)).filter (fun r => r % 3 ≠ 0)

/-- Inverse of `2` modulo `3^k`: `(3^k + 1) / 2`. -/
def inv2Mod3Pow (k : ℕ) : ℕ :=
  (3 ^ k + 1) / 2

/-- Even branch map `r ↦ (2 * r) % 3^k` on residues mod `3^k`. -/
def mul2Mod (k r : ℕ) : ℕ :=
  (2 * r) % 3 ^ k

/-- Odd inverse child map `r₀ ↦ ((3 * r₀ + 1) * 2⁻¹) % 3^k`. -/
def oddChildMod (k r₀ : ℕ) : ℕ :=
  ((3 * r₀ + 1) * inv2Mod3Pow k) % 3 ^ k

/-- Boolean test whether `r` admits an odd Collatz preimage `(2 * r - 1) / 3` coprime to `3`. -/
def isOddChildClass (r : ℕ) : Bool :=
  decide (r % 3 = 2) && decide (((2 * r - 1) / 3) % 3 ≠ 0)

/-- Dual LP weight `a_r = λ_{r mod 3^(k-1)} + μ_r`. -/
def dualA (k : ℕ) (lamTree muTree : BitTrie ℕ) (r : ℕ) : ℕ :=
  trieGet lamTree (r % 3 ^ (k - 1)) + trieGet muTree r

/-- Dual odd-branch weight `c_r`. -/
def dualC (k : ℕ) (lamTree : BitTrie ℕ) (r : ℕ) : ℕ :=
  if isOddChildClass r then trieGet lamTree (((2 * r - 1) / 3) % 3 ^ (k - 1)) else 0

/-- Single-row pure-kernel integer certificate check. -/
def lpRowCheck (k D N₂ N₃₂ maxA : ℕ) (lamTree muTree : BitTrie ℕ) (r : ℕ) : Bool :=
  if r < 3 ^ k && decide (r % 3 ≠ 0) then
    let ar := dualA k lamTree muTree r
    let a2r := dualA k lamTree muTree (mul2Mod k r)
    let cr := dualC k lamTree r
    decide (ar ≤ maxA) && decide (D * ar + 1 ≤ N₂ * a2r + N₃₂ * cr)
  else
    true

/-- Fast precomputed-modulus single-row pure-kernel checker. -/
def lpRowCheckFast (powK powPred D N₂ N₃₂ maxA : ℕ) (lamTree muTree : BitTrie ℕ) (r : ℕ) : Bool :=
  if r < powK && decide (r % 3 ≠ 0) then
    let ar := trieGet lamTree (r % powPred) + trieGet muTree r
    let a2r := trieGet lamTree (((2 * r) % powK) % powPred) + trieGet muTree ((2 * r) % powK)
    let cr := if isOddChildClass r then trieGet lamTree (((2 * r - 1) / 3) % powPred) else 0
    decide (ar ≤ maxA) && decide (D * ar + 1 ≤ N₂ * a2r + N₃₂ * cr)
  else
    true

lemma lpRowCheckFast_eq (k D N₂ N₃₂ maxA : ℕ) (lamTree muTree : BitTrie ℕ) :
    lpRowCheckFast (3 ^ k) (3 ^ (k - 1)) D N₂ N₃₂ maxA lamTree muTree =
      lpRowCheck k D N₂ N₃₂ maxA lamTree muTree := by
  funext r; rfl

/-- Bounded binary-halving verifier over `[lo, lo + 2^d)` short-circuiting above `cap`. -/
def checkBinPowCap (p : ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < cap then p lo else true
  | d + 1, lo =>
    if cap ≤ lo then true
    else checkBinPowCap p cap d lo && checkBinPowCap p cap d (lo + 2 ^ d)

theorem checkBinPowCap_sound {p : ℕ → Bool} {cap d lo : ℕ}
    (h : checkBinPowCap p cap d lo = true) :
    ∀ r, lo ≤ r → r < lo + 2 ^ d → r < cap → p r = true := by
  induction d generalizing lo with
  | zero =>
    intro r hr_lo _ hrcap
    have hreq : r = lo := by omega
    subst hreq
    unfold checkBinPowCap at h
    split_ifs at h
    exact h
  | succ d ih =>
    intro r hr_lo hr_hi hrcap
    unfold checkBinPowCap at h
    split_ifs at h with hbad
    · exfalso; omega
    · rw [Bool.and_eq_true] at h
      rw [pow_succ, Nat.mul_two] at hr_hi
      by_cases hmid : r < lo + 2 ^ d
      · exact ih h.1 r hr_lo hmid hrcap
      · exact ih h.2 r (by omega) (by omega) hrcap

/-- Binary-halving verifier over `[lo, lo + 2^d)`. -/
def checkBinPow (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => p lo
  | d + 1, lo => checkBinPow p d lo && checkBinPow p d (lo + 2 ^ d)

theorem checkBinPow_sound {p : ℕ → Bool} {d lo : ℕ} (h : checkBinPow p d lo = true) :
    ∀ r, lo ≤ r → r < lo + 2 ^ d → p r = true := by
  induction d generalizing lo with
  | zero =>
    intro r hr_lo hr_hi
    have hreq : r = lo := by omega
    subst hreq; exact h
  | succ d ih =>
    intro r hr_lo hr_hi
    unfold checkBinPow at h
    rw [Bool.and_eq_true] at h
    rw [pow_succ, Nat.mul_two] at hr_hi
    by_cases hmid : r < lo + 2 ^ d
    · exact ih h.1 r hr_lo hmid
    · exact ih h.2 r (by omega) (by omega)

/-- Coprime residue classes mod `3^k` reducing to `r₀ mod 3^(k-1)`. -/
def coprimeLifts (k r₀ : ℕ) : Finset ℕ :=
  (coprimeClasses k).filter (fun r => r % 3 ^ (k - 1) = r₀)

private lemma three_pow_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma two_mul_inv2Mod3Pow (k : ℕ) : 2 * inv2Mod3Pow k = 3 ^ k + 1 := by
  unfold inv2Mod3Pow
  have h := three_pow_mod_two k
  omega

private lemma three_dvd_three_pow {k : ℕ} (hk : 1 ≤ k) : 3 ∣ 3 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ]; exact dvd_mul_left 3 _

lemma mod_three_of_mod_three_pow (n k : ℕ) (hk : 1 ≤ k) : (n % 3 ^ k) % 3 = n % 3 :=
  Nat.mod_mod_of_dvd n (three_dvd_three_pow hk)

lemma mod_three_pow_pred_of_mod_three_pow (n k : ℕ) (_hk : 1 ≤ k) :
    (n % 3 ^ k) % 3 ^ (k - 1) = n % 3 ^ (k - 1) :=
  Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 3 (Nat.sub_le k 1))

theorem mul2Mod_mem_coprimeClasses {k r : ℕ} (hk : 1 ≤ k) (hr : r ∈ coprimeClasses k) :
    mul2Mod k r ∈ coprimeClasses k := by
  rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr ⊢
  refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
  unfold mul2Mod
  rw [mod_three_of_mod_three_pow _ k hk]
  omega

private lemma mul2Mod_inv_left {k r : ℕ} (hr : r < 3 ^ k) :
    (mul2Mod k r * inv2Mod3Pow k) % 3 ^ k = r := by
  unfold mul2Mod
  rw [Nat.mod_mul_mod]
  have heq : 2 * r * inv2Mod3Pow k = r * 3 ^ k + r := by
    calc 2 * r * inv2Mod3Pow k = r * (2 * inv2Mod3Pow k) := by ring
      _ = r * (3 ^ k + 1) := by rw [two_mul_inv2Mod3Pow]
      _ = r * 3 ^ k + r := by ring
  rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]

theorem mul2Mod_injOn (k : ℕ) : Set.InjOn (mul2Mod k) (coprimeClasses k) := by
  intro r₁ hr₁ r₂ hr₂ heq
  rw [Finset.mem_coe, coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
  have h1 := mul2Mod_inv_left hr₁.1
  have h2 := mul2Mod_inv_left hr₂.1
  rw [heq] at h1
  exact h1.symm.trans h2

lemma two_mul_oddChildMod_modEq {k r₀ : ℕ} :
    (2 * oddChildMod k r₀) % 3 ^ k = (3 * r₀ + 1) % 3 ^ k := by
  unfold oddChildMod
  have hmod : (2 * ((3 * r₀ + 1) * inv2Mod3Pow k % 3 ^ k)) % 3 ^ k =
      ((3 * r₀ + 1) * (2 * inv2Mod3Pow k)) % 3 ^ k := by
    rw [Nat.mul_mod 2 _, Nat.mod_mod, ← Nat.mul_mod,
      show 2 * ((3 * r₀ + 1) * inv2Mod3Pow k) = (3 * r₀ + 1) * (2 * inv2Mod3Pow k) by ring]
  rw [hmod, two_mul_inv2Mod3Pow k, mul_add, mul_one,
    show (3 * r₀ + 1) * 3 ^ k + (3 * r₀ + 1) = 3 ^ k * (3 * r₀ + 1) + (3 * r₀ + 1) by ring,
    Nat.mul_add_mod_self_left]

theorem oddChildMod_mem_and_mod3 {k r₀ : ℕ} (hk : 2 ≤ k) :
    oddChildMod k r₀ ∈ coprimeClasses k ∧ oddChildMod k r₀ % 3 = 2 ∧ oddChildMod k r₀ ≠ 1 := by
  have hlt : oddChildMod k r₀ < 3 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have h2m := two_mul_oddChildMod_modEq (k := k) (r₀ := r₀)
  have hmod3_2m : (2 * oddChildMod k r₀) % 3 = (3 * r₀ + 1) % 3 := by
    rw [← mod_three_of_mod_three_pow (2 * oddChildMod k r₀) k (by omega), h2m,
      mod_three_of_mod_three_pow (3 * r₀ + 1) k (by omega)]
  have hmod3 : oddChildMod k r₀ % 3 = 2 := by omega
  rw [coprimeClasses, Finset.mem_filter, Finset.mem_range]
  exact ⟨⟨hlt, by omega⟩, hmod3, by omega⟩

theorem oddChildMod_injOn {k : ℕ} (hk : 2 ≤ k) :
    Set.InjOn (oddChildMod k) (coprimeClasses (k - 1)) := by
  intro r₁ hr₁ r₂ hr₂ heq
  rw [Finset.mem_coe, coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have h2 : (2 * oddChildMod k r₁) % 3 ^ k = (2 * oddChildMod k r₂) % 3 ^ k := by rw [heq]
  rw [two_mul_oddChildMod_modEq, two_mul_oddChildMod_modEq,
    Nat.mod_eq_of_lt (by omega : 3 * r₁ + 1 < 3 ^ k),
    Nat.mod_eq_of_lt (by omega : 3 * r₂ + 1 < 3 ^ k)] at h2
  omega

theorem lifts_mem_iff {k r₀ r : ℕ} :
    r ∈ coprimeLifts k r₀ ↔ r ∈ coprimeClasses k ∧ r % 3 ^ (k - 1) = r₀ := by
  unfold coprimeLifts; rw [Finset.mem_filter]

lemma dualC_of_oddChildMod {k r₀ : ℕ} (hk : 2 ≤ k) (hr₀ : r₀ ∈ coprimeClasses (k - 1))
    (lamTree : BitTrie ℕ) :
    dualC k lamTree (oddChildMod k r₀) = trieGet lamTree r₀ := by
  rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr₀
  have hchild := oddChildMod_mem_and_mod3 (k := k) (r₀ := r₀) hk
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have hlt : 3 * r₀ + 1 < 3 ^ k := by rw [hpow]; omega
  let m := oddChildMod k r₀
  let p := (2 * m - 1) / 3
  have hm3 : m % 3 = 2 := hchild.2.1
  have h3p1 : 3 * p + 1 = 2 * m := by dsimp [m, p]; omega
  have hmod_2m : (2 * m) % 3 ^ k = (3 * r₀ + 1) % 3 ^ k := two_mul_oddChildMod_modEq
  have hmod_lhs : (3 * p + 1) % 3 ^ k = 3 * (p % 3 ^ (k - 1)) + 1 := by
    have hdiv := Nat.div_add_mod p (3 ^ (k - 1))
    have hlt_rem : p % 3 ^ (k - 1) < 3 ^ (k - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hrearr : 3 * p + 1 = (p / 3 ^ (k - 1)) * 3 ^ k + (3 * (p % 3 ^ (k - 1)) + 1) := by
      rw [hpow]; linarith
    rw [hrearr, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
  have hmod_pred : p % 3 ^ (k - 1) = r₀ := by
    rw [← h3p1] at hmod_2m
    rw [hmod_lhs, Nat.mod_eq_of_lt hlt] at hmod_2m
    omega
  have his : isOddChildClass m = true := by
    unfold isOddChildClass
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    have hp_mod3 : p % 3 ≠ 0 := by
      rw [← mod_three_of_mod_three_pow p (k - 1) (by omega), hmod_pred]
      exact hr₀.2
    exact ⟨hchild.2.1, hp_mod3⟩
  unfold dualC
  change (if isOddChildClass m = true then trieGet lamTree (p % 3 ^ (k - 1)) else 0) = trieGet lamTree r₀
  simp only [his, ↓reduceIte, hmod_pred]

lemma oddChildClass_iff_exists_preimage {k r : ℕ} (hk : 2 ≤ k) :
    (r ∈ coprimeClasses k ∧ isOddChildClass r = true) ↔
      ∃ r₀ ∈ coprimeClasses (k - 1), oddChildMod k r₀ = r := by
  constructor
  · rintro ⟨hr, his⟩
    rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr
    unfold isOddChildClass at his
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at his
    let p := (2 * r - 1) / 3
    let r₀ := p % 3 ^ (k - 1)
    have h3p1 : 3 * p + 1 = 2 * r := by dsimp [p]; omega
    have hr₀_lt : r₀ < 3 ^ (k - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hp_mod3 : p % 3 ≠ 0 := his.2
    have hr₀_mod3 : r₀ % 3 ≠ 0 := by
      dsimp [r₀]; rw [mod_three_of_mod_three_pow _ (k - 1) (by omega)]; exact hp_mod3
    have hr₀_mem : r₀ ∈ coprimeClasses (k - 1) := by
      rw [coprimeClasses, Finset.mem_filter, Finset.mem_range]; exact ⟨hr₀_lt, hr₀_mod3⟩
    refine ⟨r₀, hr₀_mem, ?_⟩
    have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    have hcong : (2 * oddChildMod k r₀) % 3 ^ k = (2 * r) % 3 ^ k := by
      rw [two_mul_oddChildMod_modEq, ← h3p1]
      have hdiv := Nat.div_add_mod p (3 ^ (k - 1))
      have hrearr : 3 * p + 1 = (p / 3 ^ (k - 1)) * 3 ^ k + (3 * r₀ + 1) := by
        dsimp [r₀]; rw [hpow]; linarith
      rw [hrearr, Nat.mul_add_mod_self_right]
    have hmem_child := (oddChildMod_mem_and_mod3 (k := k) (r₀ := r₀) hk).1
    have hr_mem : r ∈ coprimeClasses k := by
      rw [coprimeClasses, Finset.mem_filter, Finset.mem_range]; exact hr
    exact mul2Mod_injOn k hmem_child hr_mem hcong
  · rintro ⟨r₀, hr₀, rfl⟩
    have hchild := oddChildMod_mem_and_mod3 (k := k) (r₀ := r₀) hk
    refine ⟨hchild.1, ?_⟩
    rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr₀
    have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    let m := oddChildMod k r₀
    let p := (2 * m - 1) / 3
    have hm3 : m % 3 = 2 := hchild.2.1
    have h3p1 : 3 * p + 1 = 2 * m := by dsimp [m, p]; omega
    have hmod_2m : (2 * m) % 3 ^ k = (3 * r₀ + 1) % 3 ^ k := two_mul_oddChildMod_modEq
    have hmod_lhs : (3 * p + 1) % 3 ^ k = 3 * (p % 3 ^ (k - 1)) + 1 := by
      have hdiv := Nat.div_add_mod p (3 ^ (k - 1))
      have hlt_rem : p % 3 ^ (k - 1) < 3 ^ (k - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hrearr : 3 * p + 1 = (p / 3 ^ (k - 1)) * 3 ^ k + (3 * (p % 3 ^ (k - 1)) + 1) := by
        rw [hpow]; linarith
      rw [hrearr, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
    have hmod_rhs : (3 * r₀ + 1) % 3 ^ k = 3 * r₀ + 1 := Nat.mod_eq_of_lt (by rw [hpow]; omega)
    have hmod_pred : p % 3 ^ (k - 1) = r₀ := by
      rw [← h3p1] at hmod_2m
      rw [hmod_lhs, hmod_rhs] at hmod_2m
      omega
    have hp_mod3 : p % 3 ≠ 0 := by
      rw [← mod_three_of_mod_three_pow p (k - 1) (by omega), hmod_pred]
      exact hr₀.2
    unfold isOddChildClass
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨hm3, hp_mod3⟩

/-! ## 3. General Backward-Closed Reachability Sets & Disjoint Injections -/

section ClassicalReach

open Classical

/-- Integers `n ∈ [1, X]` satisfying `n ≡ r (mod 3^k)` and `S n`. -/
noncomputable def seedReachSet (S : ℕ → Prop) (k r X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n => n % 3 ^ k = r ∧ S n)

/-- Odd integers `n ∈ [1, X]` satisfying `n ≡ r₀ (mod 3^(k-1))` and `S n`. -/
noncomputable def seedReachSetOddFiber (S : ℕ → Prop) (k r₀ X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n => n % 3 ^ (k - 1) = r₀ ∧ Odd n ∧ S n)

/-- Total cardinality `#{1 ≤ n ≤ X : S n}`. -/
noncomputable def seedReachCount (S : ℕ → Prop) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter S).card

/-- Coprime-to-`3` cardinality `#{1 ≤ n ≤ X : n % 3 ≠ 0 ∧ S n}`. -/
noncomputable def seedReachCountCoprime3 (S : ℕ → Prop) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun n => n % 3 ≠ 0 ∧ S n)).card

lemma seedReachCountCoprime3_le_seedReachCount (S : ℕ → Prop) (X : ℕ) :
    seedReachCountCoprime3 S X ≤ seedReachCount S X := by
  classical
  unfold seedReachCountCoprime3 seedReachCount
  exact Finset.card_le_card (fun n hn => by rw [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.2⟩)

theorem seedReachSetOddFiber_eq_biUnion (S : ℕ → Prop) {k r₀ X : ℕ}
    (hk : 2 ≤ k) (hr₀ : r₀ ∈ coprimeClasses (k - 1)) :
    seedReachSetOddFiber S k r₀ X =
      (coprimeLifts k r₀).biUnion (fun r => (seedReachSet S k r X).filter Odd) := by
  classical
  rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr₀
  ext n
  rw [Finset.mem_biUnion]
  constructor
  · intro hn
    rw [seedReachSetOddFiber, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨hnX, hmod_pred, hodd, hS⟩
    have hmod3 : n % 3 ≠ 0 := by
      rw [← mod_three_of_mod_three_pow n (k - 1) (by omega), hmod_pred]
      exact hr₀.2
    have hmod_r : n % 3 ^ k ∈ coprimeLifts k r₀ := by
      rw [coprimeLifts, Finset.mem_filter, coprimeClasses, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt n (Nat.pow_pos (by decide)), ?_⟩, ?_⟩
      · rw [mod_three_of_mod_three_pow n k (by omega)]; exact hmod3
      · rw [mod_three_pow_pred_of_mod_three_pow n k (by omega)]; exact hmod_pred
    refine ⟨n % 3 ^ k, hmod_r, Finset.mem_filter.mpr ?_⟩
    exact ⟨by rw [seedReachSet, Finset.mem_filter, Finset.mem_Icc]; exact ⟨hnX, rfl, hS⟩, hodd⟩
  · rintro ⟨r, hr, hn⟩
    rw [Finset.mem_filter, seedReachSet, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [coprimeLifts, Finset.mem_filter] at hr
    rw [seedReachSetOddFiber, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨hn.1.1, ?_, hn.2, hn.1.2.2⟩
    rw [← mod_three_pow_pred_of_mod_three_pow n k (by omega), hn.1.2.1, hr.2]

theorem even_doubling_subset_seedReachSet_bounded {S : ℕ → Prop} {X : ℕ}
    (hS : IsBoundedBackwardClosed X S) (k r : ℕ) :
    (seedReachSet S k r (X / 2)).image (2 * ·) ⊆ (seedReachSet S k (mul2Mod k r) X).filter Even := by
  classical
  intro y hy
  rw [Finset.mem_image] at hy
  rcases hy with ⟨n, hn, rfl⟩
  rw [seedReachSet, Finset.mem_filter, Finset.mem_Icc] at hn
  rcases hn with ⟨⟨hn1, hnX⟩, hmod, hSn⟩
  rw [Finset.mem_filter, seedReachSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨⟨by omega, by omega⟩, ?_, hS.1 n hn1 (by omega) hSn⟩, ⟨n, by omega⟩⟩
  unfold mul2Mod
  rw [← Nat.mul_mod_mod 2 n (3 ^ k), hmod]

theorem even_doubling_subset_seedReachSet {S : ℕ → Prop} (hS : IsBackwardCollatzClosed S)
    (k r X : ℕ) :
    (seedReachSet S k r (X / 2)).image (2 * ·) ⊆ (seedReachSet S k (mul2Mod k r) X).filter Even :=
  even_doubling_subset_seedReachSet_bounded (hS.toBounded X) k r

theorem odd_preimage_subset_seedReachSetOddFiber_bounded {S : ℕ → Prop} {k r₀ X : ℕ}
    (hS : IsBoundedBackwardClosed X S) (hk : 2 ≤ k) (hr₀ : r₀ ∈ coprimeClasses (k - 1)) :
    (seedReachSet S k (oddChildMod k r₀) X).image (fun m => (2 * m - 1) / 3) ⊆
      seedReachSetOddFiber S k r₀ X := by
  classical
  rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr₀
  intro n hn
  rw [Finset.mem_image] at hn
  rcases hn with ⟨m, hm, rfl⟩
  rw [seedReachSet, Finset.mem_filter, Finset.mem_Icc] at hm
  rcases hm with ⟨⟨hm1, hmX⟩, hmod, hSm⟩
  have hchild := oddChildMod_mem_and_mod3 (k := k) (r₀ := r₀) hk
  have hm3 : m % 3 = 2 := by
    rw [← mod_three_of_mod_three_pow m k (by omega), hmod]; exact hchild.2.1
  let q := m / 3
  have hmq : m = 3 * q + 2 := by dsimp [q]; omega
  let p := (2 * m - 1) / 3
  have hp_eq : p = 2 * q + 1 := by dsimp [p]; omega
  have h3p1 : 3 * p + 1 = 2 * m := by omega
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have hmod_2m : (2 * m) % 3 ^ k = (3 * r₀ + 1) % 3 ^ k := by
    rw [← Nat.mul_mod_mod 2 m (3 ^ k), hmod]; exact two_mul_oddChildMod_modEq
  have hmod_lhs : (3 * p + 1) % 3 ^ k = 3 * (p % 3 ^ (k - 1)) + 1 := by
    have hdiv := Nat.div_add_mod p (3 ^ (k - 1))
    have hlt_rem : p % 3 ^ (k - 1) < 3 ^ (k - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hrearr : 3 * p + 1 = (p / 3 ^ (k - 1)) * 3 ^ k + (3 * (p % 3 ^ (k - 1)) + 1) := by
      rw [hpow]; linarith
    rw [hrearr, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
  have hmod_rhs : (3 * r₀ + 1) % 3 ^ k = 3 * r₀ + 1 := Nat.mod_eq_of_lt (by rw [hpow]; omega)
  have hmod_pred : p % 3 ^ (k - 1) = r₀ := by
    rw [← h3p1] at hmod_2m
    rw [hmod_lhs, hmod_rhs] at hmod_2m
    omega
  rw [seedReachSetOddFiber, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by omega, by omega⟩, hmod_pred, ⟨q, by omega⟩, hS.2 m hm1 hmX hSm hm3⟩

theorem odd_preimage_subset_seedReachSetOddFiber {S : ℕ → Prop} (hS : IsBackwardCollatzClosed S)
    {k r₀ X : ℕ} (hk : 2 ≤ k) (hr₀ : r₀ ∈ coprimeClasses (k - 1)) :
    (seedReachSet S k (oddChildMod k r₀) X).image (fun m => (2 * m - 1) / 3) ⊆
      seedReachSetOddFiber S k r₀ X :=
  odd_preimage_subset_seedReachSetOddFiber_bounded (hS.toBounded X) hk hr₀

theorem preimage_odd_injOn_seed (S : ℕ → Prop) (k r₀ X : ℕ) (hk : 2 ≤ k) :
    Set.InjOn (fun m => (2 * m - 1) / 3) (seedReachSet S k (oddChildMod k r₀) X) := by
  intro m₁ hm₁ m₂ hm₂ heq
  rw [Finset.mem_coe, seedReachSet, Finset.mem_filter] at hm₁ hm₂
  have hchild := oddChildMod_mem_and_mod3 (k := k) (r₀ := r₀) hk
  have hm₁_mod : m₁ % 3 = 2 := by
    rw [← mod_three_of_mod_three_pow m₁ k (by omega), hm₁.2.1]; exact hchild.2.1
  have hm₂_mod : m₂ % 3 = 2 := by
    rw [← mod_three_of_mod_three_pow m₂ k (by omega), hm₂.2.1]; exact hchild.2.1
  dsimp only at heq
  omega

theorem preimage_odd_strict_lt_seed {S : ℕ → Prop} {k r₀ X m : ℕ} (hk : 2 ≤ k)
    (hm : m ∈ seedReachSet S k (oddChildMod k r₀) X) :
    3 * ((2 * m - 1) / 3) < 2 * m := by
  rw [seedReachSet, Finset.mem_filter] at hm
  have hchild := oddChildMod_mem_and_mod3 (k := k) (r₀ := r₀) hk
  have hm3 : m % 3 = 2 := by
    rw [← mod_three_of_mod_three_pow m k (by omega), hm.2.1]; exact hchild.2.1
  omega

theorem seed_mem_seedReachSet {S : ℕ → Prop} {k x₀ X : ℕ}
    (hx0 : 1 ≤ x₀) (hX : x₀ ≤ X) (hSx0 : S x₀) :
    x₀ ∈ seedReachSet S k (x₀ % 3 ^ k) X := by
  rw [seedReachSet, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hx0, hX⟩, rfl, hSx0⟩

end ClassicalReach

end CollatzAnalytic.SeedInvariantBackwardTree

-- APAF Bioinformatics | SeedInvariantTreeCore.lean | Approved | 2026-12-10
