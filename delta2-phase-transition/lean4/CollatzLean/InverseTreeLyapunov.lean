import CollatzLean.TwoAdicConjugacy
import CollatzLean.Sieve2MB
import CollatzLean.TerrasDensity
import CollatzLean.CycleCarryLaw

namespace CollatzLean

/-!
# Phase 15E: Crandall–Applegate–Lagarias Inverse Syracuse Tree & `2^21` Lyapunov Bridge

Extends `CycleCarryLaw.lean` (`syracuseStep`, `syracuseStep_embeds`), `TwoAdicConjugacy.lean`
(`CarryLyapunovAt`), `Sieve2MB.lean` (`collatz_verified_up_to_2097152`), and `TerrasDensity.lean`
(`iterShortcut_upper_drift`):

1. **`invSyracuse_sound` & `invSyracuse_injective`:**
   Defines the inverse Syracuse preimage operator `invSyracuse k m = (2^k * m - 1) / 3`, proving
   exact preimage soundness (`syracuseStep (invSyracuse k m) = m`) and global injectivity in `(k, m)`.
2. **`invSyracuse_infinite_branches` & `crandall_one_step_family_reaches_one`:**
   Proves that every odd convergent integer `m` with `m % 3 ≠ 0` generates infinitely many
   distinct convergent odd Syracuse predecessors (`CollatzReachesOne (invSyracuse k m)`),
   instantiating `(4^j - 1) / 3` (`j ≥ 1`) as an explicit infinite convergent family above `2^21`.
3. **`lyapunov_2m_implies_collatz` & `drift_contraction_above_2m_implies_collatz`:**
   Upgrades the global core radius from `500,000` (`lyapunov_500k_implies_collatz`) to
   **`2,097,152 = 2^21`** (`CarryLyapunovAt 2097152 → CollatzConjecture`).
-/

/-- Inverse Syracuse preimage operator `m ↦ (2^k * m - 1) / 3`. -/
def invSyracuse (k m : Nat) : Nat :=
  (2 ^ k * m - 1) / 3

private theorem oddPart_two_mul (z : Nat) (hz : 1 ≤ z) : oddPart (2 * z) = oddPart z := by
  rw [oddPart]
  have hev : 0 < 2 * z ∧ (2 * z) % 2 = 0 := by omega
  split
  · have hdiv : (2 * z) / 2 = z := by omega
    rw [hdiv]
  · contradiction

private theorem oddPart_of_odd (m : Nat) (hm : m % 2 = 1) : oddPart m = m := by
  rw [oddPart]
  split
  · omega
  · rfl

private theorem oddPart_two_pow_mul (k m : Nat) (hm : 1 ≤ m) (hodd : m % 2 = 1) :
    oddPart (2 ^ k * m) = m := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul]
    exact oddPart_of_odd m hodd
  | succ k ih =>
    have hpow : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    have hpos : 1 ≤ 2 ^ k * m := Nat.mul_pos (one_le_pow_pos 2 k (by omega)) hm
    rw [hpow, oddPart_two_mul _ hpos, ih]

/-- Soundness of Inverse Syracuse Preimages:
    whenever `k ≥ 1`, `m ≥ 1` is odd, and `3 ∣ (2^k * m - 1)`, `x := (2^k * m - 1) / 3`
    is a valid positive odd integer satisfying `3 * x + 1 = 2^k * m` and `syracuseStep x = m`. -/
theorem invSyracuse_sound (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) (hodd : m % 2 = 1)
    (hdiv3 : (2 ^ k * m - 1) % 3 = 0) :
    1 ≤ invSyracuse k m ∧
    (invSyracuse k m) % 2 = 1 ∧
    3 * invSyracuse k m + 1 = 2 ^ k * m ∧
    syracuseStep (invSyracuse k m) = m := by
  have h2k : 2 ≤ 2 ^ k := by
    have hsplit : k = 1 + (k - 1) := by omega
    rw [hsplit, Nat.pow_add]
    have hpos : 1 ≤ 2 ^ (k - 1) := one_le_pow_pos 2 _ (by omega)
    omega
  have h2km_ge : 2 ≤ 2 ^ k * m := by
    calc
      2 = 2 * 1 := (Nat.mul_one 2).symm
      _ ≤ 2 ^ k * m := Nat.mul_le_mul h2k hm
  have hev : (2 ^ k * m) % 2 = 0 := by
    have hsplit : k = 1 + (k - 1) := by omega
    rw [hsplit, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
    omega
  let x := invSyracuse k m
  have hx_eq : 3 * x + 1 = 2 ^ k * m := by
    dsimp [x, invSyracuse]
    omega
  have hx_odd : x % 2 = 1 := by omega
  have hx_pos : 1 ≤ x := by omega
  have hsy : syracuseStep x = m := by
    dsimp [syracuseStep]
    rw [hx_eq, oddPart_two_pow_mul k m hm hodd]
  exact ⟨hx_pos, hx_odd, hx_eq, hsy⟩

private theorem odd_mul_two_pow_inj (k1 m1 k2 m2 : Nat)
    (hm1 : 1 ≤ m1) (ho1 : m1 % 2 = 1) (hm2 : 1 ≤ m2) (ho2 : m2 % 2 = 1)
    (heq : 2 ^ k1 * m1 = 2 ^ k2 * m2) : k1 = k2 ∧ m1 = m2 := by
  have h1 := oddPart_two_pow_mul k1 m1 hm1 ho1
  have h2 := oddPart_two_pow_mul k2 m2 hm2 ho2
  rw [heq, h2] at h1
  subst h1
  rcases Nat.lt_or_ge k1 k2 with hlt | hge
  · exfalso
    have hsplit : k2 = k1 + (k2 - k1) := by omega
    rw [hsplit, Nat.pow_add, Nat.mul_assoc] at heq
    have hpos : 0 < 2 ^ k1 := one_le_pow_pos 2 k1 (by omega)
    have hm_eq := Nat.eq_of_mul_eq_mul_left hpos heq
    have hsplit2 : k2 - k1 = 1 + (k2 - k1 - 1) := by omega
    rw [hsplit2, Nat.pow_add, Nat.pow_one, Nat.mul_assoc] at hm_eq
    omega
  · rcases Nat.lt_or_ge k2 k1 with hlt2 | hle
    · exfalso
      have hsplit : k1 = k2 + (k1 - k2) := by omega
      rw [hsplit, Nat.pow_add, Nat.mul_assoc] at heq
      have hpos : 0 < 2 ^ k2 := one_le_pow_pos 2 k2 (by omega)
      have hm_eq := Nat.eq_of_mul_eq_mul_left hpos heq.symm
      have hsplit2 : k1 - k2 = 1 + (k1 - k2 - 1) := by omega
      rw [hsplit2, Nat.pow_add, Nat.pow_one, Nat.mul_assoc] at hm_eq
      omega
    · exact ⟨by omega, rfl⟩

/-- Disjointness & Injectivity of Inverse Syracuse Preimages:
    distinct `(k, m)` pairs produce strictly distinct odd preimages `(2^k * m - 1) / 3`. -/
theorem invSyracuse_injective (k1 m1 k2 m2 : Nat)
    (hk1 : 1 ≤ k1) (hm1 : 1 ≤ m1) (ho1 : m1 % 2 = 1) (hd1 : (2 ^ k1 * m1 - 1) % 3 = 0)
    (hk2 : 1 ≤ k2) (hm2 : 1 ≤ m2) (ho2 : m2 % 2 = 1) (hd2 : (2 ^ k2 * m2 - 1) % 3 = 0)
    (heq : invSyracuse k1 m1 = invSyracuse k2 m2) :
    k1 = k2 ∧ m1 = m2 := by
  have hs1 := invSyracuse_sound k1 m1 hk1 hm1 ho1 hd1
  have hs2 := invSyracuse_sound k2 m2 hk2 hm2 ho2 hd2
  have h2pow : 2 ^ k1 * m1 = 2 ^ k2 * m2 := by omega
  exact odd_mul_two_pow_inj k1 m1 k2 m2 hm1 ho1 hm2 ho2 h2pow

/-- Preimage Reachability Preservation: if `m` reaches `1`, every valid `invSyracuse k m` reaches `1`. -/
theorem invSyracuse_reaches_one (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) (hodd : m % 2 = 1)
    (hdiv3 : (2 ^ k * m - 1) % 3 = 0) (hreach : CollatzReachesOne m) :
    CollatzReachesOne (invSyracuse k m) := by
  have hs := invSyracuse_sound k m hk hm hodd hdiv3
  obtain ⟨w, _, hw⟩ := syracuseStep_embeds (invSyracuse k m) hs.2.1
  rw [hs.2.2.2] at hw
  obtain ⟨r, hr⟩ := hreach
  exact ⟨w + r, by rw [iterCollatz_add, hw]; exact hr⟩

private theorem four_pow_mod_three : ∀ j : Nat, (4 ^ j) % 3 = 1 := by
  intro j
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- Infinite Preimage Branching Theorem:
    every odd convergent integer `m` not divisible by `3` (`m % 3 ≠ 0`) generates an infinite
    family of convergent odd preimages (`k ∈ {2j, 2j + 1}` for every `j ≥ 1`). -/
theorem invSyracuse_infinite_branches (m : Nat) (hm : 1 ≤ m) (hodd : m % 2 = 1)
    (hmod3 : m % 3 ≠ 0) (hreach : CollatzReachesOne m) :
    ∀ j, 1 ≤ j →
      ∃ k, 2 * j ≤ k ∧ k ≤ 2 * j + 1 ∧
        (2 ^ k * m - 1) % 3 = 0 ∧
        syracuseStep (invSyracuse k m) = m ∧
        CollatzReachesOne (invSyracuse k m) := by
  intro j hj
  have h4 : (2 ^ (2 * j)) % 3 = 1 := by
    rw [Nat.pow_mul]
    exact four_pow_mod_three j
  rcases Nat.lt_or_ge (m % 3) 2 with hm1 | hm2
  · have hm_eq1 : m % 3 = 1 := by omega
    have hdiv3 : (2 ^ (2 * j) * m - 1) % 3 = 0 := by
      have hmul : (2 ^ (2 * j) * m) % 3 = 1 := by rw [Nat.mul_mod, h4, hm_eq1]
      have hpos : 1 ≤ 2 ^ (2 * j) * m :=
        Nat.mul_pos (one_le_pow_pos 2 _ (by omega)) hm
      omega
    have hs := invSyracuse_sound (2 * j) m (by omega) hm hodd hdiv3
    have hr := invSyracuse_reaches_one (2 * j) m (by omega) hm hodd hdiv3 hreach
    exact ⟨2 * j, by omega, by omega, hdiv3, hs.2.2.2, hr⟩
  · have hm_lt : m % 3 < 3 := Nat.mod_lt m (by omega)
    have hm_eq2 : m % 3 = 2 := by omega
    have h2j1 : (2 ^ (2 * j + 1)) % 3 = 2 := by
      rw [Nat.pow_succ, Nat.mul_mod, h4]
    have hdiv3 : (2 ^ (2 * j + 1) * m - 1) % 3 = 0 := by
      have hmul : (2 ^ (2 * j + 1) * m) % 3 = 1 := by rw [Nat.mul_mod, h2j1, hm_eq2]
      have hpos : 1 ≤ 2 ^ (2 * j + 1) * m :=
        Nat.mul_pos (one_le_pow_pos 2 _ (by omega)) hm
      omega
    have hs := invSyracuse_sound (2 * j + 1) m (by omega) hm hodd hdiv3
    have hr := invSyracuse_reaches_one (2 * j + 1) m (by omega) hm hodd hdiv3 hreach
    exact ⟨2 * j + 1, by omega, by omega, hdiv3, hs.2.2.2, hr⟩

/-- Crandall 1-Step Convergent Family:
    all integers `(4^j - 1) / 3` (`j ≥ 1`, e.g. `1, 5, 21, 85, 341, 1365, ...`) satisfy
    `CollatzReachesOne ((4^j - 1) / 3)` unconditionally for arbitrarily large `j`. -/
theorem crandall_one_step_family_reaches_one (j : Nat) (hj : 1 ≤ j) :
    CollatzReachesOne ((4 ^ j - 1) / 3) := by
  have h4 : (4 ^ j) % 3 = 1 := four_pow_mod_three j
  have h22 : (2 ^ 2 : Nat) = 4 := rfl
  have h2j_eq : (2 ^ (2 * j) * 1 - 1) / 3 = (4 ^ j - 1) / 3 := by
    rw [Nat.pow_mul, h22, Nat.mul_one]
  have hdiv3 : (2 ^ (2 * j) * 1 - 1) % 3 = 0 := by
    rw [Nat.pow_mul, h22, Nat.mul_one]
    have hpos : 1 ≤ 4 ^ j := one_le_pow_pos 4 j (by omega)
    omega
  rw [← h2j_eq]
  exact invSyracuse_reaches_one (2 * j) 1 (by omega) (by omega) rfl hdiv3 ⟨0, rfl⟩

private theorem lyapunov_reaches_core_2m (E K : Nat → Nat)
    (hdrop : ∀ n, 2097152 < n → 1 ≤ K n ∧ E (iterCollatz (K n) n) < E n) :
    ∀ n, 1 ≤ n → ∃ k, 1 ≤ iterCollatz k n ∧ iterCollatz k n ≤ 2097152 := by
  intro n hn
  have aux : ∀ e m, 1 ≤ m → E m ≤ e →
      ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m ≤ 2097152 := by
    intro e
    refine Nat.strongRecOn (motive := fun e => ∀ m, 1 ≤ m → E m ≤ e →
      ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m ≤ 2097152) e ?_
    intro e ih m hm he
    rcases Nat.lt_or_ge 2097152 m with hm_gt | hm_le
    · obtain ⟨hk_pos, hEd⟩ := hdrop m hm_gt
      have hm'_pos : 1 ≤ iterCollatz (K m) m := iterCollatz_pos (K m) m hm
      obtain ⟨k', hk1, hk2⟩ := ih (E (iterCollatz (K m) m)) (by omega)
        (iterCollatz (K m) m) hm'_pos (Nat.le_refl _)
      exact ⟨K m + k', by rw [iterCollatz_add]; exact hk1, by rw [iterCollatz_add]; exact hk2⟩
    · exact ⟨0, hm, hm_le⟩
  exact aux (E n) n hn (Nat.le_refl _)

/-- Conditional Core Completion Theorem at `M = 2,097,152 = 2^21`:
    any strict Carry-Lyapunov potential reducing all integers above `2,097,152` implies
    the unconditional global `CollatzConjecture`. -/
theorem lyapunov_2m_implies_collatz (hL : CarryLyapunovAt 2097152) : CollatzConjecture := by
  obtain ⟨E, K, hdrop⟩ := hL
  intro n hn
  obtain ⟨k1, hk1_pos, hk1_le⟩ := lyapunov_reaches_core_2m E K hdrop n hn
  obtain ⟨k2, hk2⟩ := collatz_verified_up_to_2097152 (iterCollatz k1 n) hk1_pos hk1_le
  exact ⟨k1 + k2, by rw [iterCollatz_add]; exact hk2⟩

/-- Drift-Adjusted Shortcut Contraction Above `2^21`:
    if every `n > 2,097,152` satisfies `3^{O_k(n)} * (n + 2^k) ≤ 2^k * n` for some `k ≥ 1`,
    then `CarryLyapunovAt 2097152` holds (with `E = id`) and hence global `CollatzConjecture` holds. -/
theorem drift_contraction_above_2m_implies_collatz
    (hcontr : ∀ n, 2097152 < n →
      ∃ k, 1 ≤ k ∧ 3 ^ oddShortcutCount k n * (n + 2 ^ k) ≤ 2 ^ k * n) :
    CollatzConjecture := by
  have hL : CarryLyapunovAt 2097152 := by
    refine ⟨id, fun n =>
      if h : 2097152 < n then
        let k := Classical.choose (hcontr n h)
        Classical.choose (iterShortcut_embeds k n)
      else 1, ?_⟩
    intro n hn
    simp only [hn, ↓reduceDIte, id_eq]
    let k := Classical.choose (hcontr n hn)
    have hk_spec := Classical.choose_spec (hcontr n hn)
    let s := Classical.choose (iterShortcut_embeds k n)
    have hs_eq : iterCollatz s n = iterShortcut k n :=
      Classical.choose_spec (iterShortcut_embeds k n)
    have hdr := iterShortcut_upper_drift k n
    have h2k_pos : 0 < 2 ^ k := one_le_pow_pos 2 k (by omega)
    have hcomb : 2 ^ k * (iterShortcut k n + 1) ≤ 2 ^ k * n :=
      Nat.le_trans hdr hk_spec.2
    have hlt : iterShortcut k n < n := by
      have hsucc : iterShortcut k n + 1 ≤ n := Nat.le_of_mul_le_mul_left hcomb h2k_pos
      omega
    have hs_pos : 1 ≤ s := by
      by_cases hs0 : s = 0
      · rw [hs0] at hs_eq
        have h0 : iterCollatz 0 n = n := rfl
        omega
      · omega
    exact ⟨hs_pos, by rw [hs_eq]; exact hlt⟩
  exact lyapunov_2m_implies_collatz hL

end CollatzLean
