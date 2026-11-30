import CollatzLean.Sieve2MB
import CollatzLean.SimonsDeWeger

namespace CollatzLean

/-!
# Phase 14B: Simons–de Weger at `2^21`, `m`-Circuit Telescoping, Baker `m ≤ 6`, & Laurent Two-Log

Combines `Sieve2MB.lean` (`nontrivial_cycle_all_ge_2097153`) with `SimonsDeWeger.lean` and
`BakerSteiner.lean`:

1. `simons_de_weger_68_circuits_m2m_bound`: upgrades the unconditional `m ≤ 68`-circuit lower
   bound from `M = 500,001` (`p ≥ 30,506`) to `M = 2,097,153` (`2^21 + 1`), forcing every
   nontrivial Collatz cycle with `≤ 68` canonical circuits to satisfy:
   **`15,601 ≤ totalOddCircuits cs`**, **`24,727 ≤ totalStepsCircuits cs`**, and
   Collatz period **`40,328 ≤ totalCollatzPeriodCircuits cs`**.
2. `rotate_circuits_to_min_vertex` & `m_circuit_odd_sum_bound`: proves unconditionally in pure
   `ℕ` arithmetic that every closed `m`-circuit chain `(cs, x_min)` satisfies
   **`2 ^ totalOddCircuits cs ≤ (x_min + 1) ^ (2 ^ cs.length - 1)`**.
3. `baker_implies_no_nontrivial_le_six_circuits`: extends `BakerSteiner.lean` (`m = 1`) to prove
   conditionally from `EffectiveBaker23` that **NO nontrivial `m`-circuit Collatz cycle exists
   for ANY `1 ≤ m ≤ 6`**.
4. `EffectiveLaurent23`, `laurent_implies_no_nontrivial_one_circuit`, & `laurent_m_circuit_odd_bound`:
   formalizes the sharp Rhin / Laurent–Mignotte–Nesterenko two-logarithm lower bound via binary
   bit-length (`2 ^ (30 * (bitLen A) ^ 2)`), ruling out all 1-circuits without needing a degree-10
   polynomial assumption and establishing effective finiteness for arbitrary `m`.
-/

private theorem rising_chain_embeds_2m (a x : Nat) (hodd : AllOddSteps a x) :
    iterCollatz (2 * a) x = iterShortcut a x := by
  induction a generalizing x with
  | zero => simp [iterCollatz, iterShortcut]
  | succ a ih =>
    obtain ⟨hxodd, hrest⟩ := hodd
    have hne : x % 2 ≠ 0 := by omega
    have hev1 : (3 * x + 1) % 2 = 0 := by omega
    have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; simp [hne]
    have h2 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by unfold collatzStep; simp [hev1]
    have hsx : shortcutStep x = (3 * x + 1) / 2 := by unfold shortcutStep; simp [hne]
    have htwo : iterCollatz 2 x = shortcutStep x := by simp only [iterCollatz, h1, h2, hsx]
    have h2a : 2 * (a + 1) = 2 + 2 * a := by omega
    rw [h2a, iterCollatz_add, htwo]
    exact ih (shortcutStep x) hrest

private theorem falling_chain_embeds_2m (b y : Nat) (heven : AllEvenSteps b y) :
    iterCollatz b y = iterShortcut b y := by
  induction b generalizing y with
  | zero => simp [iterCollatz, iterShortcut]
  | succ b ih =>
    obtain ⟨hyeven, hrest⟩ := heven
    have h1 : collatzStep y = y / 2 := by unfold collatzStep; simp [hyeven]
    have hsx : shortcutStep y = y / 2 := by unfold shortcutStep; simp [hyeven]
    have hone : iterCollatz 1 y = shortcutStep y := by simp only [iterCollatz, h1, hsx]
    have h1b : b + 1 = 1 + b := by omega
    rw [h1b, iterCollatz_add, hone, ih (shortcutStep y) hrest, iterShortcut_add 1 b y]
    rfl

private theorem circuits_embed_it_2m (cs : List (Nat × Nat)) (x : Nat) (hv : ValidCircuits cs x) :
    iterCollatz (totalCollatzPeriodCircuits cs) x = iterShortcut (totalStepsCircuits cs) x := by
  induction cs generalizing x with
  | nil => simp [totalCollatzPeriodCircuits, totalStepsCircuits, iterCollatz, iterShortcut]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨_, _, hodd, heven, hrest⟩ := hv
    have hr := rising_chain_embeds_2m a x hodd
    have hf := falling_chain_embeds_2m b (iterShortcut a x) heven
    have hstep : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr, hf, ← iterShortcut_add]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits]
    rw [iterCollatz_add, hstep, ih (iterShortcut (a + b) x) hrest, ← iterShortcut_add]

private theorem one_circuit_upper_step_ge (X a b x : Nat) (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (hx_ge : X ≤ x) (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    2 ^ (a + b) * X * iterShortcut (a + b) x ≤ 3 ^ a * (X + 1) * x := by
  have hrise := steiner_rising_chain a x hodd
  have hfall := steiner_falling_chain b (iterShortcut a x) heven
  rw [← iterShortcut_add] at hfall
  rw [← hfall] at hrise
  have h1c : 2 ^ (a + b) * iterShortcut (a + b) x + 2 ^ a = 3 ^ a * (x + 1) := by
    calc
      2 ^ (a + b) * iterShortcut (a + b) x + 2 ^ a
          = (2 ^ a * 2 ^ b) * iterShortcut (a + b) x + 2 ^ a * 1 := by rw [Nat.pow_add, Nat.mul_one]
      _ = 2 ^ a * (2 ^ b * iterShortcut (a + b) x + 1) := by rw [Nat.mul_add, Nat.mul_assoc]
      _ = 3 ^ a * (x + 1) := hrise
  have hle : 2 ^ (a + b) * iterShortcut (a + b) x ≤ 3 ^ a * (x + 1) :=
    Nat.le_trans (Nat.le_add_right _ (2 ^ a)) (Nat.le_of_eq h1c)
  have hm := Nat.mul_le_mul_right X hle
  have hprod : (x + 1) * X ≤ x * (X + 1) := by
    calc
      (x + 1) * X = x * X + 1 * X := Nat.add_mul x 1 X
      _ = x * X + X := by rw [Nat.one_mul]
      _ ≤ x * X + x := Nat.add_le_add_left hx_ge _
      _ = x * (X + 1) := by rw [Nat.mul_add, Nat.mul_one]
  have hr : 3 ^ a * ((x + 1) * X) ≤ 3 ^ a * (x * (X + 1)) := Nat.mul_le_mul_left _ hprod
  calc
    2 ^ (a + b) * X * iterShortcut (a + b) x
        = (2 ^ (a + b) * iterShortcut (a + b) x) * X := Nat.mul_right_comm _ _ _
    _ ≤ 3 ^ a * (x + 1) * X := hm
    _ = 3 ^ a * ((x + 1) * X) := Nat.mul_assoc _ _ _
    _ ≤ 3 ^ a * (x * (X + 1)) := hr
    _ = 3 ^ a * (X + 1) * x := by rw [Nat.mul_comm x (X + 1), ← Nat.mul_assoc]

/-- Predicate asserting that every circuit start vertex in `cs` (from `x`) is at least `X`. -/
def AllStartsGe (X : Nat) : List (Nat × Nat) → Nat → Prop
  | [], _ => True
  | (a, b) :: rest, x => X ≤ x ∧ AllStartsGe X rest (iterShortcut (a + b) x)

private theorem sdw_chain_ge_aux (X : Nat) :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      AllStartsGe X cs x → ValidCircuits cs x →
      2 ^ totalStepsCircuits cs * X ^ cs.length * iterShortcut (totalStepsCircuits cs) x ≤
        3 ^ totalOddCircuits cs * (X + 1) ^ cs.length * x := by
  intro cs
  induction cs with
  | nil =>
    intro x _ _
    simp [totalStepsCircuits, totalOddCircuits, iterShortcut]
  | cons ab rest ih =>
    intro x hge hv
    rcases ab with ⟨a, b⟩
    obtain ⟨hx_ge, hge_rest⟩ := hge
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    have hstep1 := one_circuit_upper_step_ge X a b x ha hb hx_ge hodd heven
    let x' := iterShortcut (a + b) x
    have ih' := ih x' hge_rest hrest
    let S2 := totalStepsCircuits rest
    let A2 := totalOddCircuits rest
    let m2 := rest.length
    have hL_eq :
        2 ^ (a + b + S2) * X ^ (m2 + 1) * iterShortcut (a + b + S2) x =
          (2 ^ (a + b) * X) * (2 ^ S2 * X ^ m2 * iterShortcut S2 x') := by
      rw [Nat.pow_add, Nat.pow_succ, iterShortcut_add]
      calc
        (2 ^ (a + b) * 2 ^ S2) * (X ^ m2 * X) * iterShortcut S2 x'
            = ((2 ^ (a + b) * X) * (2 ^ S2 * X ^ m2)) * iterShortcut S2 x' := by
                have hsw :
                    (2 ^ (a + b) * 2 ^ S2) * (X ^ m2 * X) =
                      (2 ^ (a + b) * X) * (2 ^ S2 * X ^ m2) := by
                  calc
                    (2 ^ (a + b) * 2 ^ S2) * (X ^ m2 * X)
                        = 2 ^ (a + b) * (2 ^ S2 * (X ^ m2 * X)) := Nat.mul_assoc _ _ _
                    _ = 2 ^ (a + b) * ((2 ^ S2 * X ^ m2) * X) := by
                          rw [← Nat.mul_assoc (2 ^ S2)]
                    _ = 2 ^ (a + b) * (X * (2 ^ S2 * X ^ m2)) := by
                          rw [Nat.mul_comm _ X]
                    _ = (2 ^ (a + b) * X) * (2 ^ S2 * X ^ m2) := (Nat.mul_assoc _ _ _).symm
                rw [hsw]
        _ = (2 ^ (a + b) * X) * (2 ^ S2 * X ^ m2 * iterShortcut S2 x') := Nat.mul_assoc _ _ _
    have hm1 :
        (2 ^ (a + b) * X) * (2 ^ S2 * X ^ m2 * iterShortcut S2 x') ≤
          (2 ^ (a + b) * X) * (3 ^ A2 * (X + 1) ^ m2 * x') :=
      Nat.mul_le_mul_left _ ih'
    have hm2_eq :
        (2 ^ (a + b) * X) * (3 ^ A2 * (X + 1) ^ m2 * x') =
          (3 ^ A2 * (X + 1) ^ m2) * (2 ^ (a + b) * X * x') := by
      calc
        (2 ^ (a + b) * X) * (3 ^ A2 * (X + 1) ^ m2 * x')
            = ((2 ^ (a + b) * X) * (3 ^ A2 * (X + 1) ^ m2)) * x' := (Nat.mul_assoc _ _ _).symm
        _ = ((3 ^ A2 * (X + 1) ^ m2) * (2 ^ (a + b) * X)) * x' := by
              rw [Nat.mul_comm (2 ^ (a + b) * X)]
        _ = (3 ^ A2 * (X + 1) ^ m2) * (2 ^ (a + b) * X * x') := Nat.mul_assoc _ _ _
    have hm3 :
        (3 ^ A2 * (X + 1) ^ m2) * (2 ^ (a + b) * X * x') ≤
          (3 ^ A2 * (X + 1) ^ m2) * (3 ^ a * (X + 1) * x) :=
      Nat.mul_le_mul_left _ hstep1
    have hR_eq :
        (3 ^ A2 * (X + 1) ^ m2) * (3 ^ a * (X + 1) * x) =
          3 ^ (a + A2) * (X + 1) ^ (m2 + 1) * x := by
      rw [Nat.pow_add, Nat.pow_succ]
      have hsw :
          (3 ^ A2 * (X + 1) ^ m2) * (3 ^ a * (X + 1)) =
            (3 ^ a * 3 ^ A2) * ((X + 1) ^ m2 * (X + 1)) := by
        calc
          (3 ^ A2 * (X + 1) ^ m2) * (3 ^ a * (X + 1))
              = 3 ^ A2 * ((X + 1) ^ m2 * (3 ^ a * (X + 1))) := Nat.mul_assoc _ _ _
          _ = 3 ^ A2 * (3 ^ a * ((X + 1) ^ m2 * (X + 1))) := by
                rw [Nat.mul_left_comm ((X + 1) ^ m2)]
          _ = (3 ^ a * 3 ^ A2) * ((X + 1) ^ m2 * (X + 1)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ A2) (3 ^ a)]
      rw [← Nat.mul_assoc, hsw]
    simp only [totalStepsCircuits, totalOddCircuits, List.length_cons]
    calc
      2 ^ (a + b + S2) * X ^ (m2 + 1) * iterShortcut (a + b + S2) x
          = (2 ^ (a + b) * X) * (2 ^ S2 * X ^ m2 * iterShortcut S2 x') := hL_eq
      _ ≤ (2 ^ (a + b) * X) * (3 ^ A2 * (X + 1) ^ m2 * x') := hm1
      _ = (3 ^ A2 * (X + 1) ^ m2) * (2 ^ (a + b) * X * x') := hm2_eq
      _ ≤ (3 ^ A2 * (X + 1) ^ m2) * (3 ^ a * (X + 1) * x) := hm3
      _ = 3 ^ (a + A2) * (X + 1) ^ (m2 + 1) * x := hR_eq

private theorem allStartsGe_of_all_collatz (X : Nat) :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      ValidCircuits cs x → (∀ j, X ≤ iterCollatz j x) → AllStartsGe X cs x := by
  intro cs
  induction cs with
  | nil => intro _ _ _; trivial
  | cons ab rest ih =>
    intro x hv hcol
    rcases ab with ⟨a, b⟩
    obtain ⟨_, _, hodd, heven, hrest⟩ := hv
    have hx_ge : X ≤ x := by simpa [iterCollatz] using hcol 0
    have hr := rising_chain_embeds_2m a x hodd
    have hf := falling_chain_embeds_2m b (iterShortcut a x) heven
    have hstep : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr, hf, ← iterShortcut_add]
    refine ⟨hx_ge, ih (iterShortcut (a + b) x) hrest ?_⟩
    intro j
    rw [← hstep, ← iterCollatz_add]
    exact hcol ((2 * a + b) + j)

/-- Parametric `m`-Circuit Linear-Form Squeeze for any circuit-start floor `X ≥ cs.length`:
    `2^S * (X + 1 - m) ≤ 3^A * (X + 1)` and `(2^S - 3^A) * (X + 1 - m) ≤ 3^A * m`. -/
theorem m_circuit_vertex_squeeze (X : Nat) (cs : List (Nat × Nat)) (n : Nat)
    (hnonempty : cs ≠ []) (hX_pos : 1 ≤ X) (hm_le : cs.length ≤ X) (hn : 1 ≤ n)
    (hge : AllStartsGe X cs n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs ∧
    2 ^ totalStepsCircuits cs * X ^ cs.length ≤ 3 ^ totalOddCircuits cs * (X + 1) ^ cs.length ∧
    2 ^ totalStepsCircuits cs * (X + 1 - cs.length) ≤ 3 ^ totalOddCircuits cs * (X + 1) ∧
    (2 ^ totalStepsCircuits cs - 3 ^ totalOddCircuits cs) * (X + 1 - cs.length) ≤
      3 ^ totalOddCircuits cs * cs.length := by
  obtain ⟨hratio, _⟩ :=
    simons_de_weger_m_circuit_sandwich cs n hnonempty hn hv hcyc hnontriv
  have hchain := sdw_chain_ge_aux X cs n hge hv
  rw [hcyc] at hchain
  have hsand := Nat.le_of_mul_le_mul_right hchain hn
  have hbern := bernoulli_nat_pow (X + 1) cs.length (by omega)
  have hsub1 : (X + 1) - 1 = X := by omega
  rw [hsub1] at hbern
  have hmul1 :
      2 ^ totalStepsCircuits cs * (X + 1 - cs.length) * X ^ cs.length ≤
        3 ^ totalOddCircuits cs * (X + 1) * X ^ cs.length := by
    have hL :
        2 ^ totalStepsCircuits cs * (X + 1 - cs.length) * X ^ cs.length =
          (2 ^ totalStepsCircuits cs * X ^ cs.length) * (X + 1 - cs.length) :=
      Nat.mul_right_comm _ _ _
    have hm_a :
        (2 ^ totalStepsCircuits cs * X ^ cs.length) * (X + 1 - cs.length) ≤
          (3 ^ totalOddCircuits cs * (X + 1) ^ cs.length) * (X + 1 - cs.length) :=
      Nat.mul_le_mul_right _ hsand
    have hmid :
        (3 ^ totalOddCircuits cs * (X + 1) ^ cs.length) * (X + 1 - cs.length) =
          3 ^ totalOddCircuits cs * ((X + 1) ^ cs.length * (X + 1 - cs.length)) :=
      Nat.mul_assoc _ _ _
    have hm_b :
        3 ^ totalOddCircuits cs * ((X + 1) ^ cs.length * (X + 1 - cs.length)) ≤
          3 ^ totalOddCircuits cs * ((X + 1) * X ^ cs.length) :=
      Nat.mul_le_mul_left _ hbern
    have hR :
        3 ^ totalOddCircuits cs * ((X + 1) * X ^ cs.length) =
          3 ^ totalOddCircuits cs * (X + 1) * X ^ cs.length :=
      (Nat.mul_assoc _ _ _).symm
    calc
      2 ^ totalStepsCircuits cs * (X + 1 - cs.length) * X ^ cs.length
          = (2 ^ totalStepsCircuits cs * X ^ cs.length) * (X + 1 - cs.length) := hL
      _ ≤ (3 ^ totalOddCircuits cs * (X + 1) ^ cs.length) * (X + 1 - cs.length) := hm_a
      _ = 3 ^ totalOddCircuits cs * ((X + 1) ^ cs.length * (X + 1 - cs.length)) := hmid
      _ ≤ 3 ^ totalOddCircuits cs * ((X + 1) * X ^ cs.length) := hm_b
      _ = 3 ^ totalOddCircuits cs * (X + 1) * X ^ cs.length := hR
  have hlin : 2 ^ totalStepsCircuits cs * (X + 1 - cs.length) ≤
      3 ^ totalOddCircuits cs * (X + 1) :=
    Nat.le_of_mul_le_mul_right hmul1 (one_le_pow_pos X cs.length hX_pos)
  have hdiff :
      (2 ^ totalStepsCircuits cs - 3 ^ totalOddCircuits cs) * (X + 1 - cs.length) ≤
        3 ^ totalOddCircuits cs * cs.length := by
    rw [Nat.sub_mul]
    have h1 : 3 ^ totalOddCircuits cs * (X + 1 - cs.length) + 3 ^ totalOddCircuits cs * cs.length =
        3 ^ totalOddCircuits cs * (X + 1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have h2 : 3 ^ totalOddCircuits cs * (X + 1 - cs.length) ≤
        2 ^ totalStepsCircuits cs * (X + 1 - cs.length) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hratio)
    omega
  exact ⟨hratio, hsand, hlin, hdiff⟩

private theorem pow_le_pow_left_14b {x y m : Nat} (h : x ≤ y) : x ^ m ≤ y ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

set_option exponentiation.threshold 4096 in
private theorem conv_sdw_2m_facts :
    2 ^ 1054 < 3 ^ 665 ∧
    3 ^ 306 * 979 ≤ 2 ^ 485 * 978 ∧
    3 ^ 665 * 22906 ≤ 2 ^ 1054 * 22907 := by
  decide

private theorem sdw_2m_d1_contra :
    978 * 22907 ^ 22 * 2097154 < 979 * 22906 ^ 22 * 2097086 := by
  decide

private theorem bernoulli_29411_665 :
    29411 ^ 665 * 28746 ≤ 29411 * 29410 ^ 665 := by
  have h := bernoulli_nat_pow 29411 665 (by decide)
  have h1 : 29411 - 665 = 28746 := rfl
  have h2 : 29411 - 1 = 29410 := rfl
  rw [h1, h2] at h
  exact h

private theorem sdw_2m_d2_contra :
    29411 * 22907 * 22907 < 4 * (15107 * 15107) * 28746 := by
  decide

private theorem pow_ratio_mono_14b (a b k N : Nat) (hab : a ≤ b) (hk : k ≤ N) :
    a ^ N * b ^ k ≤ b ^ N * a ^ k := by
  have hsplit : N = k + (N - k) := by omega
  rw [hsplit, Nat.pow_add, Nat.pow_add]
  have h1 : a ^ (N - k) ≤ b ^ (N - k) := pow_le_pow_left_14b hab
  have hm := Nat.mul_le_mul_left (a ^ k * b ^ k) h1
  have hL : (a ^ k * b ^ k) * a ^ (N - k) = (a ^ k * a ^ (N - k)) * b ^ k := by
    rw [Nat.mul_right_comm]
  have hR : (a ^ k * b ^ k) * b ^ (N - k) = (b ^ k * b ^ (N - k)) * a ^ k := by
    rw [Nat.mul_comm (a ^ k) (b ^ k), Nat.mul_right_comm]
  rw [hL, hR] at hm
  exact hm

set_option exponentiation.threshold 4096 in
private theorem sdw_68_2m_d1_excl (A S : Nat) (hA : 1 ≤ A) (hlt : A < 15601)
    (hD1 : 665 * S - 1054 * A = 1) (hgap : 1054 * A + 1 ≤ 665 * S)
    (hlin : 2 ^ S * 2097086 ≤ 3 ^ A * 2097154) : False := by
  have heq_d1 : 665 * S = 1054 * A + 1 := by omega
  have hmod : 665 * (359 * S) = 665 * (569 * A) + (A + 359) := by
    calc
      665 * (359 * S) = 359 * (665 * S) := by rw [Nat.mul_left_comm]
      _ = 359 * (1054 * A + 1) := by rw [heq_d1]
      _ = 378386 * A + 359 := by omega
      _ = 665 * (569 * A) + (A + 359) := by omega
  let q := 359 * S - 569 * A
  have hq_pos : 1 ≤ q := by
    have hgt : 665 * (569 * A) < 665 * (359 * S) := by omega
    have hlt' : 569 * A < 359 * S := Nat.lt_of_mul_lt_mul_left hgt
    omega
  have hA359 : A + 359 = 665 * q := by omega
  let k := q - 1
  have hq_eq : q = k + 1 := by omega
  have hA_eq : A = 306 + 665 * k := by omega
  have hS_eq : S = 485 + 1054 * k := by omega
  have hk_le : k ≤ 22 := by omega
  have hlow_k : (3 ^ 665 * 22906) ^ k ≤ (2 ^ 1054 * 22907) ^ k :=
    pow_le_pow_left_14b conv_sdw_2m_facts.2.2
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hlow_k
  have hprod_k := Nat.mul_le_mul conv_sdw_2m_facts.2.1 hlow_k
  have hL_A : (3 ^ 306 * 979) * (3 ^ (665 * k) * 22906 ^ k) =
      3 ^ A * (979 * 22906 ^ k) := by
    rw [hA_eq, Nat.pow_add]
    calc
      (3 ^ 306 * 979) * (3 ^ (665 * k) * 22906 ^ k)
          = 3 ^ 306 * (979 * (3 ^ (665 * k) * 22906 ^ k)) := Nat.mul_assoc _ _ _
      _ = 3 ^ 306 * (3 ^ (665 * k) * (979 * 22906 ^ k)) := by rw [Nat.mul_left_comm 979]
      _ = (3 ^ 306 * 3 ^ (665 * k)) * (979 * 22906 ^ k) := (Nat.mul_assoc _ _ _).symm
  have hR_S : (2 ^ 485 * 978) * (2 ^ (1054 * k) * 22907 ^ k) =
      2 ^ S * (978 * 22907 ^ k) := by
    rw [hS_eq, Nat.pow_add]
    calc
      (2 ^ 485 * 978) * (2 ^ (1054 * k) * 22907 ^ k)
          = 2 ^ 485 * (978 * (2 ^ (1054 * k) * 22907 ^ k)) := Nat.mul_assoc _ _ _
      _ = 2 ^ 485 * (2 ^ (1054 * k) * (978 * 22907 ^ k)) := by rw [Nat.mul_left_comm 978]
      _ = (2 ^ 485 * 2 ^ (1054 * k)) * (978 * 22907 ^ k) := (Nat.mul_assoc _ _ _).symm
  rw [hL_A, hR_S] at hprod_k
  have hmono := pow_ratio_mono_14b 22906 22907 k 22 (by decide) hk_le
  have hbound22 : 3 ^ A * (979 * 22906 ^ 22) ≤ 2 ^ S * (978 * 22907 ^ 22) := by
    have hm1 := Nat.mul_le_mul_right (22907 ^ 22) hprod_k
    have hm2 := Nat.mul_le_mul_left (3 ^ A * 979) hmono
    have hstep1 :
        3 ^ A * (979 * 22906 ^ 22) * 22907 ^ k ≤ 3 ^ A * (979 * 22906 ^ k) * 22907 ^ 22 := by
      have hl : 3 ^ A * (979 * 22906 ^ 22) * 22907 ^ k =
          (3 ^ A * 979) * (22906 ^ 22 * 22907 ^ k) := by
        rw [← Nat.mul_assoc (3 ^ A) 979 (22906 ^ 22), Nat.mul_assoc (3 ^ A * 979)]
      have hr : 3 ^ A * (979 * 22906 ^ k) * 22907 ^ 22 =
          (3 ^ A * 979) * (22907 ^ 22 * 22906 ^ k) := by
        rw [← Nat.mul_assoc (3 ^ A) 979 (22906 ^ k), Nat.mul_assoc (3 ^ A * 979),
            Nat.mul_comm (22906 ^ k)]
      rw [hl, hr]
      exact hm2
    have hstep2 := Nat.le_trans hstep1 hm1
    have hr_swap : 2 ^ S * (978 * 22907 ^ k) * 22907 ^ 22 =
        2 ^ S * (978 * 22907 ^ 22) * 22907 ^ k := by
      calc
        2 ^ S * (978 * 22907 ^ k) * 22907 ^ 22
            = (2 ^ S * 978) * 22907 ^ k * 22907 ^ 22 := by
                rw [← Nat.mul_assoc (2 ^ S) 978 (22907 ^ k)]
        _ = (2 ^ S * 978) * (22907 ^ k * 22907 ^ 22) := Nat.mul_assoc _ _ _
        _ = (2 ^ S * 978) * (22907 ^ 22 * 22907 ^ k) := by
                rw [Nat.mul_comm (22907 ^ k) (22907 ^ 22)]
        _ = (2 ^ S * 978) * 22907 ^ 22 * 22907 ^ k := (Nat.mul_assoc _ _ _).symm
        _ = 2 ^ S * (978 * 22907 ^ 22) * 22907 ^ k := by
                rw [Nat.mul_assoc (2 ^ S) 978 (22907 ^ 22)]
    rw [hr_swap] at hstep2
    exact Nat.le_of_mul_le_mul_right hstep2 (one_le_pow_pos 22907 k (by omega))
  have hcomb := Nat.mul_le_mul hbound22 hlin
  have hL_fin :
      (3 ^ A * (979 * 22906 ^ 22)) * (2 ^ S * 2097086) =
        (3 ^ A * 2 ^ S) * (979 * 22906 ^ 22 * 2097086) := by
    calc
      (3 ^ A * (979 * 22906 ^ 22)) * (2 ^ S * 2097086)
          = 3 ^ A * ((979 * 22906 ^ 22) * (2 ^ S * 2097086)) := Nat.mul_assoc _ _ _
      _ = 3 ^ A * (2 ^ S * (979 * 22906 ^ 22 * 2097086)) := by
            rw [Nat.mul_left_comm (979 * 22906 ^ 22)]
      _ = (3 ^ A * 2 ^ S) * (979 * 22906 ^ 22 * 2097086) := (Nat.mul_assoc _ _ _).symm
  have hR_fin :
      (2 ^ S * (978 * 22907 ^ 22)) * (3 ^ A * 2097154) =
        (3 ^ A * 2 ^ S) * (978 * 22907 ^ 22 * 2097154) := by
    calc
      (2 ^ S * (978 * 22907 ^ 22)) * (3 ^ A * 2097154)
          = 2 ^ S * ((978 * 22907 ^ 22) * (3 ^ A * 2097154)) := Nat.mul_assoc _ _ _
      _ = 2 ^ S * (3 ^ A * (978 * 22907 ^ 22 * 2097154)) := by
            rw [Nat.mul_left_comm (978 * 22907 ^ 22)]
      _ = (3 ^ A * 2 ^ S) * (978 * 22907 ^ 22 * 2097154) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ S) (3 ^ A)]
  rw [hL_fin, hR_fin] at hcomb
  have hpos : 0 < 3 ^ A * 2 ^ S :=
    Nat.mul_pos (one_le_pow_pos 3 A (by omega)) (one_le_pow_pos 2 S (by omega))
  have hfin := Nat.le_of_mul_le_mul_left hcomb hpos
  exact Nat.not_le_of_lt sdw_2m_d1_contra hfin

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 4096 in
private theorem sdw_68_2m_d2_excl (A S : Nat) (hlt : A < 15601)
    (hgap2 : 2 ≤ 665 * S - 1054 * A) (hlin : 2 ^ S * 29410 ≤ 3 ^ A * 29411) : False := by
  have hp1 : (2 ^ S * 29410) ^ 665 ≤ (3 ^ A * 29411) ^ 665 := pow_le_pow_left_14b hlin
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm S 665, Nat.mul_comm A 665] at hp1
  have hconv_A : (3 ^ 665 * 22906) ^ A ≤ (2 ^ 1054 * 22907) ^ A :=
    pow_le_pow_left_14b conv_sdw_2m_facts.2.2
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hconv_A
  have hL_mul :
      2 ^ (665 * S) * 29410 ^ 665 * 22906 ^ A ≤ (3 ^ (665 * A) * 29411 ^ 665) * 22906 ^ A :=
    Nat.mul_le_mul_right (22906 ^ A) hp1
  have hR_mul :
      (3 ^ (665 * A) * 29411 ^ 665) * 22906 ^ A ≤ (2 ^ (1054 * A) * 22907 ^ A) * 29411 ^ 665 := by
    have hm := Nat.mul_le_mul_right (29411 ^ 665) hconv_A
    calc
      (3 ^ (665 * A) * 29411 ^ 665) * 22906 ^ A
          = (3 ^ (665 * A) * 22906 ^ A) * 29411 ^ 665 := Nat.mul_right_comm _ _ _
      _ ≤ (2 ^ (1054 * A) * 22907 ^ A) * 29411 ^ 665 := hm
  have hcomb := Nat.le_trans hL_mul hR_mul
  have hsplitD : 665 * S = 1054 * A + (665 * S - 1054 * A) := by omega
  have h4D : 4 ≤ 2 ^ (665 * S - 1054 * A) := by
    have hsplit2 : 665 * S - 1054 * A = 2 + (665 * S - 1054 * A - 2) := by omega
    rw [hsplit2, Nat.pow_add]
    have hpos : 1 ≤ 2 ^ (665 * S - 1054 * A - 2) := one_le_pow_pos 2 _ (by omega)
    have h22 : 2 ^ 2 = 4 := rfl
    omega
  rw [hsplitD, Nat.pow_add] at hcomb
  have hreL :
      2 ^ (1054 * A) * 2 ^ (665 * S - 1054 * A) * 29410 ^ 665 * 22906 ^ A =
        2 ^ (1054 * A) * (2 ^ (665 * S - 1054 * A) * 22906 ^ A * 29410 ^ 665) := by
    calc
      2 ^ (1054 * A) * 2 ^ (665 * S - 1054 * A) * 29410 ^ 665 * 22906 ^ A
          = 2 ^ (1054 * A) * (2 ^ (665 * S - 1054 * A) * 29410 ^ 665 * 22906 ^ A) := by
              rw [Nat.mul_assoc (2 ^ (1054 * A)), Nat.mul_assoc (2 ^ (1054 * A))]
      _ = 2 ^ (1054 * A) * (2 ^ (665 * S - 1054 * A) * 22906 ^ A * 29410 ^ 665) := by
              rw [Nat.mul_right_comm (2 ^ (665 * S - 1054 * A))]
  have hreR :
      (2 ^ (1054 * A) * 22907 ^ A) * 29411 ^ 665 =
        2 ^ (1054 * A) * (22907 ^ A * 29411 ^ 665) := Nat.mul_assoc _ _ _
  rw [hreL, hreR] at hcomb
  have hcancel := Nat.le_of_mul_le_mul_left hcomb (one_le_pow_pos 2 (1054 * A) (by omega))
  have h4cancel :
      4 * 22906 ^ A * 29410 ^ 665 ≤ 2 ^ (665 * S - 1054 * A) * 22906 ^ A * 29410 ^ 665 :=
    Nat.mul_le_mul_right (29410 ^ 665) (Nat.mul_le_mul_right (22906 ^ A) h4D)
  have h_core : 4 * 22906 ^ A * 29410 ^ 665 ≤ 22907 ^ A * 29411 ^ 665 :=
    Nat.le_trans h4cancel hcancel
  have hbernA := bernoulli_nat_pow_sq 22907 A (by omega)
  have ha_low1 : 15107 ≤ 22907 - A / 2 := by omega
  have ha_low2 : 15107 ≤ 22907 - (A - A / 2) := by omega
  have ha_prod : 15107 * 15107 ≤ (22907 - A / 2) * (22907 - (A - A / 2)) :=
    Nat.mul_le_mul ha_low1 ha_low2
  have hbernA' : 22907 ^ A * (15107 * 15107) ≤ (22907 * 22907) * 22906 ^ A :=
    Nat.le_trans (Nat.mul_le_mul_left (22907 ^ A) ha_prod) hbernA
  have hp_ab :
      (22907 ^ A * (15107 * 15107)) * (29411 ^ 665 * 28746) ≤
        ((22907 * 22907) * 22906 ^ A) * (29411 * 29410 ^ 665) :=
    Nat.mul_le_mul hbernA' bernoulli_29411_665
  have hp_4 := Nat.mul_le_mul_left 4 hp_ab
  have mul_four_swap : ∀ x y z w : Nat, (x * y) * (z * w) = (y * w) * (x * z) := by
    intro x y z w
    calc
      (x * y) * (z * w) = (x * y) * z * w := (Nat.mul_assoc (x * y) z w).symm
      _ = (x * y) * w * z := Nat.mul_right_comm (x * y) z w
      _ = (x * (y * w)) * z := by rw [Nat.mul_assoc x y w]
      _ = ((y * w) * x) * z := by rw [Nat.mul_comm x (y * w)]
      _ = (y * w) * (x * z) := Nat.mul_assoc (y * w) x z
  have h_scale_core :
      4 * (((22907 * 22907) * 22906 ^ A) * (29411 * 29410 ^ 665)) ≤
        (29411 * 22907 * 22907) * (22907 ^ A * 29411 ^ 665) := by
    have h_core' := Nat.mul_le_mul_left (29411 * 22907 * 22907) h_core
    have hl_eq :
        4 * (((22907 * 22907) * 22906 ^ A) * (29411 * 29410 ^ 665)) =
          (29411 * 22907 * 22907) * (4 * 22906 ^ A * 29410 ^ 665) := by
      have pA :
          ((22907 * 22907) * 22906 ^ A) * (29411 * 29410 ^ 665) =
            (29411 * (22907 * 22907)) * (22906 ^ A * 29410 ^ 665) := by
        calc
          ((22907 * 22907) * 22906 ^ A) * (29411 * 29410 ^ 665)
              = (22907 * 22907) * (22906 ^ A * (29411 * 29410 ^ 665)) := Nat.mul_assoc _ _ _
          _ = (22907 * 22907) * (29411 * (22906 ^ A * 29410 ^ 665)) := by
                rw [Nat.mul_left_comm (22906 ^ A)]
          _ = (29411 * (22907 * 22907)) * (22906 ^ A * 29410 ^ 665) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (22907 * 22907) 29411]
      rw [pA, Nat.mul_left_comm 4 (29411 * (22907 * 22907)),
          ← Nat.mul_assoc 29411 22907 22907, ← Nat.mul_assoc 4 (22906 ^ A) (29410 ^ 665)]
    rw [hl_eq]
    exact h_core'
  have hreL2 :
      4 * ((22907 ^ A * (15107 * 15107)) * (29411 ^ 665 * 28746)) =
        (4 * (15107 * 15107) * 28746) * (22907 ^ A * 29411 ^ 665) := by
    rw [mul_four_swap (22907 ^ A) (15107 * 15107) (29411 ^ 665) 28746,
        ← Nat.mul_assoc 4, ← Nat.mul_assoc 4 (15107 * 15107) 28746]
  rw [hreL2] at hp_4
  have hcomb2 := Nat.le_trans hp_4 h_scale_core
  have hposR : 0 < 22907 ^ A * 29411 ^ 665 :=
    Nat.mul_pos (one_le_pow_pos 22907 A (by omega)) (one_le_pow_pos 29411 665 (by omega))
  have hfinal := Nat.le_of_mul_le_mul_right hcomb2 hposR
  exact Nat.not_le_of_lt sdw_2m_d2_contra hfinal

private theorem totalCollatzPeriod_eq_sum_14b (cs : List (Nat × Nat)) :
    totalCollatzPeriodCircuits cs = totalOddCircuits cs + totalStepsCircuits cs := by
  induction cs with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [totalCollatzPeriodCircuits, totalOddCircuits, totalStepsCircuits, ih]
    omega

/-- Upgraded Unconditional Simons–de Weger `m ≤ 68` Circuits Theorem (using `M = 2,097,153`):
    any nontrivial Collatz cycle decomposing into `m ≤ 68` canonical circuits satisfies
    **`15,601 ≤ totalOddCircuits cs`**, **`24,727 ≤ totalStepsCircuits cs`**, and Collatz period
    **`40,328 ≤ totalCollatzPeriodCircuits cs`**. -/
theorem simons_de_weger_68_circuits_m2m_bound (cs : List (Nat × Nat)) (n : Nat)
    (hnonempty : cs ≠ []) (hm68 : cs.length ≤ 68) (hn : 1 ≤ n)
    (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    15601 ≤ totalOddCircuits cs ∧
    24727 ≤ totalStepsCircuits cs ∧
    40328 ≤ totalCollatzPeriodCircuits cs := by
  have hcol : iterCollatz (totalCollatzPeriodCircuits cs) n = n := by
    rw [circuits_embed_it_2m cs n hv, hcyc]
  have hp_pos : 1 ≤ totalCollatzPeriodCircuits cs := by
    cases cs with
    | nil => contradiction
    | cons ab rest =>
      rcases ab with ⟨a, b⟩
      obtain ⟨ha, hb, _⟩ := hv
      simp only [totalCollatzPeriodCircuits]
      omega
  have hcol_ge := nontrivial_cycle_all_ge_2097153 n (totalCollatzPeriodCircuits cs) hn hp_pos hcol hnontriv
  have hstarts := allStartsGe_of_all_collatz 2097153 cs n hv hcol_ge
  obtain ⟨hratio, _, hlin_2m, _⟩ :=
    m_circuit_vertex_squeeze 2097153 cs n hnonempty (by omega) (by omega) hn hstarts hv hcyc hnontriv
  have hA_pos : 1 ≤ totalOddCircuits cs := by
    cases cs with
    | nil => contradiction
    | cons ab rest =>
      rcases ab with ⟨a, b⟩
      obtain ⟨ha, _⟩ := hv
      simp only [totalOddCircuits]
      omega
  have hgap : 1054 * totalOddCircuits cs + 1 ≤ 665 * totalStepsCircuits cs :=
    stern_brocot_lower_conv_step 665 1054 (totalOddCircuits cs) (totalStepsCircuits cs)
      hA_pos conv_sdw_2m_facts.1 hratio
  have hle_2097086 : 2 ^ totalStepsCircuits cs * 2097086 ≤ 3 ^ totalOddCircuits cs * 2097154 := by
    have hm := Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) (by omega : 2097086 ≤ 2097154 - cs.length)
    exact Nat.le_trans hm hlin_2m
  have hratio_29411 : 2097154 * 29410 ≤ 2097086 * 29411 := by
    decide
  have h29411 : 2 ^ totalStepsCircuits cs * 29410 ≤ 3 ^ totalOddCircuits cs * 29411 := by
    have hm1 := Nat.mul_le_mul_left (2 ^ totalStepsCircuits cs) hratio_29411
    have hm2 := Nat.mul_le_mul_right 29411 hle_2097086
    have hL : 2 ^ totalStepsCircuits cs * (2097154 * 29410) =
        2097154 * (2 ^ totalStepsCircuits cs * 29410) := Nat.mul_left_comm _ _ _
    have hmid1 : 2 ^ totalStepsCircuits cs * (2097086 * 29411) =
        (2 ^ totalStepsCircuits cs * 2097086) * 29411 := (Nat.mul_assoc _ _ _).symm
    have hR : (3 ^ totalOddCircuits cs * 2097154) * 29411 =
        2097154 * (3 ^ totalOddCircuits cs * 29411) := by
      rw [Nat.mul_comm (3 ^ totalOddCircuits cs) 2097154, Nat.mul_assoc]
    have hcomb : 2097154 * (2 ^ totalStepsCircuits cs * 29410) ≤
        2097154 * (3 ^ totalOddCircuits cs * 29411) := by
      calc
        2097154 * (2 ^ totalStepsCircuits cs * 29410)
            = 2 ^ totalStepsCircuits cs * (2097154 * 29410) := hL.symm
        _ ≤ 2 ^ totalStepsCircuits cs * (2097086 * 29411) := hm1
        _ = (2 ^ totalStepsCircuits cs * 2097086) * 29411 := hmid1
        _ ≤ (3 ^ totalOddCircuits cs * 2097154) * 29411 := hm2
        _ = 2097154 * (3 ^ totalOddCircuits cs * 29411) := hR
    exact Nat.le_of_mul_le_mul_left hcomb (by decide : 0 < 2097154)
  have hA_ge : 15601 ≤ totalOddCircuits cs := by
    rcases Nat.lt_or_ge (totalOddCircuits cs) 15601 with hlt | hge
    · exfalso
      rcases (by omega : 665 * totalStepsCircuits cs - 1054 * totalOddCircuits cs = 1 ∨
          2 ≤ 665 * totalStepsCircuits cs - 1054 * totalOddCircuits cs) with hD1 | hD2
      · exact sdw_68_2m_d1_excl (totalOddCircuits cs) (totalStepsCircuits cs) hA_pos hlt
          hD1 hgap hle_2097086
      · exact sdw_68_2m_d2_excl (totalOddCircuits cs) (totalStepsCircuits cs) hlt hD2 h29411
    · exact hge
  have hS_ge : 24727 ≤ totalStepsCircuits cs := by omega
  have hP_eq := totalCollatzPeriod_eq_sum_14b cs
  have hP_ge : 40328 ≤ totalCollatzPeriodCircuits cs := by omega
  exact ⟨hA_ge, hS_ge, hP_ge⟩

private theorem one_circuit_exit_bound (a b x : Nat) (_ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    2 ^ a ≤ x + 1 ∧ iterShortcut (a + b) x + 1 ≤ (x + 1) * (x + 1) := by
  have hmin : 2 ^ a - 1 ≤ x := circuit_local_min_divisibility a x hodd
  have h2a_pos : 1 ≤ 2 ^ a := one_le_pow_pos 2 a (by omega)
  have h2a_le : 2 ^ a ≤ x + 1 := by omega
  have hrise := steiner_rising_chain a x hodd
  have hfall := steiner_falling_chain b (iterShortcut a x) heven
  rw [← iterShortcut_add] at hfall
  rw [← hfall] at hrise
  have h1c : 2 ^ (a + b) * iterShortcut (a + b) x + 2 ^ a = 3 ^ a * (x + 1) := by
    calc
      2 ^ (a + b) * iterShortcut (a + b) x + 2 ^ a
          = (2 ^ a * 2 ^ b) * iterShortcut (a + b) x + 2 ^ a * 1 := by rw [Nat.pow_add, Nat.mul_one]
      _ = 2 ^ a * (2 ^ b * iterShortcut (a + b) x + 1) := by rw [Nat.mul_add, Nat.mul_assoc]
      _ = 3 ^ a * (x + 1) := hrise
  have h2b : 2 ≤ 2 ^ b := by
    have hsplit : b = 1 + (b - 1) := by omega
    rw [hsplit, Nat.pow_add]
    have hpos : 1 ≤ 2 ^ (b - 1) := one_le_pow_pos 2 _ (by omega)
    omega
  have h2a2 : 2 * 2 ^ a * iterShortcut (a + b) x ≤ 2 ^ (a + b) * iterShortcut (a + b) x := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ a) (2 ^ b)]
    have hm := Nat.mul_le_mul_right (2 ^ a * iterShortcut (a + b) x) h2b
    rw [← Nat.mul_assoc 2 (2 ^ a), ← Nat.mul_assoc (2 ^ b) (2 ^ a)] at hm
    exact hm
  have h3a_le_4a : 3 ^ a ≤ 2 ^ a * 2 ^ a := by
    rw [← Nat.mul_pow]
    exact pow_le_pow_left_14b (by omega)
  have h2a_sq_pos : 1 ≤ 2 ^ a * 2 ^ a := Nat.mul_pos h2a_pos h2a_pos
  have hcomb : 2 * 2 ^ a * (iterShortcut (a + b) x + 1) ≤ (2 * 2 ^ a) * (2 ^ a * (x + 1)) := by
    calc
      2 * 2 ^ a * (iterShortcut (a + b) x + 1)
          = 2 * 2 ^ a * iterShortcut (a + b) x + 2 * 2 ^ a := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ 2 ^ (a + b) * iterShortcut (a + b) x + 2 ^ a + 2 ^ a := by omega
      _ = 3 ^ a * (x + 1) + 2 ^ a := by rw [h1c]
      _ ≤ 3 ^ a * (x + 1) + (x + 1) := Nat.add_le_add_left h2a_le _
      _ = (3 ^ a + 1) * (x + 1) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (2 * (2 ^ a * 2 ^ a)) * (x + 1) := Nat.mul_le_mul_right (x + 1) (by omega)
      _ = (2 * 2 ^ a) * (2 ^ a * (x + 1)) := by
            rw [← Nat.mul_assoc 2 (2 ^ a) (2 ^ a), Nat.mul_assoc (2 * 2 ^ a) (2 ^ a) (x + 1)]
  have hpos_2a : 0 < 2 * 2 ^ a := by omega
  have hexit1 : iterShortcut (a + b) x + 1 ≤ 2 ^ a * (x + 1) :=
    Nat.le_of_mul_le_mul_left hcomb hpos_2a
  have hexit2 : 2 ^ a * (x + 1) ≤ (x + 1) * (x + 1) :=
    Nat.mul_le_mul_right (x + 1) h2a_le
  exact ⟨h2a_le, Nat.le_trans hexit1 hexit2⟩

/-- Exact `m`-Circuit Odd-Sum Telescoping Bound:
    along ANY valid circuit chain `(cs, x)` of length `m`,
    `2 ^ totalOddCircuits cs ≤ (x + 1) ^ (2 ^ cs.length - 1)`. -/
theorem m_circuit_odd_sum_bound :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      ValidCircuits cs x →
      2 ^ totalOddCircuits cs ≤ (x + 1) ^ (2 ^ cs.length - 1) := by
  intro cs
  induction cs with
  | nil =>
    intro x _
    simp [totalOddCircuits]
  | cons ab rest ih =>
    intro x hv
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    obtain ⟨h2a, hexit⟩ := one_circuit_exit_bound a b x ha hb hodd heven
    have ih' := ih (iterShortcut (a + b) x) hrest
    have hpow_ge : 1 ≤ 2 ^ rest.length := one_le_pow_pos 2 rest.length (by omega)
    have hmono := Nat.le_trans ih' (pow_le_pow_left_14b hexit)
    rw [← Nat.pow_two (x + 1), ← Nat.pow_mul] at hmono
    have hm := Nat.mul_le_mul h2a hmono
    have hexp_eq : 1 + 2 * (2 ^ rest.length - 1) = 2 ^ (rest.length + 1) - 1 := by
      rw [Nat.pow_succ]
      omega
    simp only [totalOddCircuits, List.length_cons]
    rw [Nat.pow_add]
    calc
      2 ^ a * 2 ^ totalOddCircuits rest
          ≤ (x + 1) * (x + 1) ^ (2 * (2 ^ rest.length - 1)) := hm
      _ = (x + 1) ^ 1 * (x + 1) ^ (2 * (2 ^ rest.length - 1)) := by rw [Nat.pow_one]
      _ = (x + 1) ^ (1 + 2 * (2 ^ rest.length - 1)) := (Nat.pow_add _ _ _).symm
      _ = (x + 1) ^ (2 ^ (rest.length + 1) - 1) := by rw [hexp_eq]

private theorem validCircuits_append (cs1 cs2 : List (Nat × Nat)) (x : Nat) :
    ValidCircuits (cs1 ++ cs2) x ↔
      ValidCircuits cs1 x ∧ ValidCircuits cs2 (iterShortcut (totalStepsCircuits cs1) x) := by
  induction cs1 generalizing x with
  | nil =>
    simp [ValidCircuits, totalStepsCircuits, iterShortcut]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [List.cons_append, ValidCircuits, totalStepsCircuits, iterShortcut_add]
    have hih := ih (iterShortcut b (iterShortcut a x))
    constructor
    · intro h
      obtain ⟨ha, hb, hodd, heven, hrest⟩ := h
      obtain ⟨hv1, hv2⟩ := hih.mp hrest
      exact ⟨⟨ha, hb, hodd, heven, hv1⟩, hv2⟩
    · intro h
      obtain ⟨⟨ha, hb, hodd, heven, hv1⟩, hv2⟩ := h
      exact ⟨ha, hb, hodd, heven, hih.mpr ⟨hv1, hv2⟩⟩

private theorem totalStepsCircuits_append (cs1 cs2 : List (Nat × Nat)) :
    totalStepsCircuits (cs1 ++ cs2) = totalStepsCircuits cs1 + totalStepsCircuits cs2 := by
  induction cs1 with
  | nil => simp [totalStepsCircuits]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [List.cons_append, totalStepsCircuits, ih, Nat.add_assoc]

private theorem totalOddCircuits_append (cs1 cs2 : List (Nat × Nat)) :
    totalOddCircuits (cs1 ++ cs2) = totalOddCircuits cs1 + totalOddCircuits cs2 := by
  induction cs1 with
  | nil => simp [totalOddCircuits]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [List.cons_append, totalOddCircuits, ih, Nat.add_assoc]

private theorem allStartsGe_append (X : Nat) (cs1 cs2 : List (Nat × Nat)) (x : Nat) :
    AllStartsGe X (cs1 ++ cs2) x ↔
      AllStartsGe X cs1 x ∧ AllStartsGe X cs2 (iterShortcut (totalStepsCircuits cs1) x) := by
  induction cs1 generalizing x with
  | nil =>
    simp [AllStartsGe, totalStepsCircuits, iterShortcut]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [List.cons_append, AllStartsGe, totalStepsCircuits, iterShortcut_add]
    have hih := ih (iterShortcut b (iterShortcut a x))
    constructor
    · intro h
      obtain ⟨hge, hrest⟩ := h
      obtain ⟨h1, h2⟩ := hih.mp hrest
      exact ⟨⟨hge, h1⟩, h2⟩
    · intro h
      obtain ⟨⟨hge, h1⟩, h2⟩ := h
      exact ⟨hge, hih.mpr ⟨h1, h2⟩⟩

private theorem min_index_below (f : Nat → Nat) (n : Nat) (hn : 1 ≤ n) :
    ∃ j, j < n ∧ ∀ i, i < n → f j ≤ f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hzero : ∀ i, i < 0 + 1 → f 0 ≤ f i := by
        intro i hi
        have heq0 : i = 0 := by omega
        rw [heq0]
        exact Nat.le_refl _
      exact ⟨0, by omega, hzero⟩
    | succ n' =>
      obtain ⟨j, hj_lt, hj_min⟩ := ih (by omega)
      rcases Nat.lt_or_ge (f (n' + 1)) (f j) with hnew | hold
      · refine ⟨n' + 1, by omega, ?_⟩
        intro i hi
        rcases Nat.lt_or_ge i (n' + 1) with hi_lt | hi_ge
        · exact Nat.le_trans (Nat.le_of_lt hnew) (hj_min i hi_lt)
        · have heq : i = n' + 1 := by omega
          rw [heq]
          exact Nat.le_refl _
      · refine ⟨j, by omega, ?_⟩
        intro i hi
        rcases Nat.lt_or_ge i (n' + 1) with hi_lt | hi_ge
        · exact hj_min i hi_lt
        · have heq : i = n' + 1 := by omega
          rw [heq]
          exact hold

private theorem allStartsGe_iff_forall_idx (X : Nat) :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      AllStartsGe X cs x ↔
        ∀ i, i < cs.length → X ≤ iterShortcut (totalStepsCircuits (cs.take i)) x := by
  intro cs
  induction cs with
  | nil =>
    intro x
    simp [AllStartsGe]
  | cons ab rest ih =>
    intro x
    rcases ab with ⟨a, b⟩
    constructor
    · intro h i hi
      obtain ⟨hge0, hrest⟩ := h
      cases i with
      | zero =>
        simp only [List.take, totalStepsCircuits, iterShortcut]
        exact hge0
      | succ i' =>
        rw [List.take, totalStepsCircuits, iterShortcut_add]
        exact (ih (iterShortcut (a + b) x)).mp hrest i' (by simp at hi; omega)
    · intro hall
      refine ⟨by
        have h0 := hall 0 (by simp)
        simp only [List.take, totalStepsCircuits, iterShortcut] at h0
        exact h0, ?_⟩
      rw [ih (iterShortcut (a + b) x)]
      intro i' hi'
      have hsub := hall (i' + 1) (by simp; omega)
      rw [List.take, totalStepsCircuits, iterShortcut_add] at hsub
      exact hsub

private theorem take_take_le {α : Type} (i j : Nat) (xs : List α) (h : i ≤ j) :
    (xs.take j).take i = xs.take i := by
  induction i generalizing j xs with
  | zero => simp
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases xs with
      | nil => simp
      | cons x xs =>
        simp only [List.take_succ_cons, ih j xs (by omega)]

private theorem take_drop_append {α : Type} (j i : Nat) (xs : List α) :
    ((xs.drop j) ++ (xs.take j)).take i =
      if i < (xs.drop j).length then (xs.drop j).take i
      else (xs.drop j) ++ (xs.take j).take (i - (xs.drop j).length) := by
  by_cases hi : i < (xs.drop j).length
  · simp only [hi, ↓reduceIte]
    exact List.take_append_of_le_length (Nat.le_of_lt hi)
  · simp only [hi, ↓reduceIte]
    rw [List.take_append, List.take_of_length_le (by omega)]

private theorem take_drop_eq_slice {α : Type} (j i : Nat) (xs : List α) (h : j + i ≤ xs.length) :
    xs.take j ++ (xs.drop j).take i = xs.take (j + i) := by
  induction j generalizing i xs with
  | zero => simp
  | succ j ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have hji : j + 1 + i = (j + i) + 1 := by omega
      rw [hji, List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append,
          ih i xs (by simp at h; omega)]

/-- Rotate any closed circuit list `(cs, x₀)` to a minimum circuit-start vertex `x_min`,
    preserving length, validity, total odd steps, total shortcut steps, and nontriviality. -/
theorem rotate_circuits_to_min_vertex (cs : List (Nat × Nat)) (x₀ : Nat)
    (hnonempty : cs ≠ []) (hx₀ : 1 ≤ x₀)
    (hv : ValidCircuits cs x₀) (hcyc : iterShortcut (totalStepsCircuits cs) x₀ = x₀)
    (hnontriv : ¬ (x₀ = 1 ∨ x₀ = 2 ∨ x₀ = 4)) :
    ∃ (x_min : Nat) (cs' : List (Nat × Nat)),
      cs' ≠ [] ∧
      cs'.length = cs.length ∧
      1 ≤ x_min ∧
      ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4) ∧
      ValidCircuits cs' x_min ∧
      iterShortcut (totalStepsCircuits cs') x_min = x_min ∧
      totalOddCircuits cs' = totalOddCircuits cs ∧
      totalStepsCircuits cs' = totalStepsCircuits cs ∧
      AllStartsGe x_min cs' x_min := by
  have hm_pos : 1 ≤ cs.length := by
    cases cs with
    | nil => contradiction
    | cons _ _ => simp
  let startAt := fun i => iterShortcut (totalStepsCircuits (cs.take i)) x₀
  obtain ⟨j, hj_lt, hj_min⟩ := min_index_below startAt cs.length hm_pos
  let cs1 := cs.take j
  let cs2 := cs.drop j
  let cs' := cs2 ++ cs1
  let x_min := startAt j
  have hsplit_cs : cs1 ++ cs2 = cs := List.take_append_drop j cs
  have hv_split := (validCircuits_append cs1 cs2 x₀).mp (by rw [hsplit_cs]; exact hv)
  have hlen_cs2 : cs2.length = cs.length - j := List.length_drop
  have hlen_cs1 : cs1.length = j := List.length_take_of_le (by omega)
  have hne_cs2 : cs2 ≠ [] := by
    intro hnil
    have : cs2.length = 0 := by rw [hnil]; rfl
    omega
  have hne_cs' : cs' ≠ [] := by
    intro hnil
    have : cs'.length = 0 := by rw [hnil]; rfl
    simp [cs', hlen_cs2, hlen_cs1] at this
    omega
  have hlen_cs' : cs'.length = cs.length := by
    dsimp [cs']
    rw [List.length_append, hlen_cs2, hlen_cs1]
    omega
  have hsteps_cs' : totalStepsCircuits cs' = totalStepsCircuits cs := by
    dsimp [cs']
    rw [totalStepsCircuits_append, Nat.add_comm, ← totalStepsCircuits_append, hsplit_cs]
  have hodd_cs' : totalOddCircuits cs' = totalOddCircuits cs := by
    dsimp [cs']
    rw [totalOddCircuits_append, Nat.add_comm, ← totalOddCircuits_append, hsplit_cs]
  have hcyc_xmin : iterShortcut (totalStepsCircuits cs') x_min = x_min := by
    dsimp only [x_min, startAt]
    rw [hsteps_cs', ← iterShortcut_add, Nat.add_comm (totalStepsCircuits (List.take j cs)),
        iterShortcut_add, hcyc]
  have hcyc_cs2_back : iterShortcut (totalStepsCircuits cs2) x_min = x₀ := by
    dsimp [x_min]
    rw [← iterShortcut_add, ← totalStepsCircuits_append, hsplit_cs, hcyc]
  have hv_cs' : ValidCircuits cs' x_min := by
    dsimp [cs']
    rw [validCircuits_append, hcyc_cs2_back]
    exact ⟨hv_split.2, hv_split.1⟩
  have hx_pos : 1 ≤ x_min := iterShortcut_pos (totalStepsCircuits cs1) x₀ hx₀
  have hx_nontriv : ¬ (x_min = 1 ∨ x_min = 2 ∨ x_min = 4) := by
    intro htriv
    obtain ⟨u, hu⟩ := iterShortcut_embeds (totalStepsCircuits cs2) x_min
    rw [hcyc_cs2_back] at hu
    have hreach_min : CollatzReachesOne x_min := by
      rcases htriv with hm1 | hm2 | hm4
      · exact ⟨0, by rw [hm1]; rfl⟩
      · exact ⟨1, by rw [hm2]; rfl⟩
      · exact ⟨2, by rw [hm4]; rfl⟩
    obtain ⟨w, hw⟩ := hreach_min
    have hsc1 : ∃ w0, iterCollatz w0 x₀ = x_min := iterShortcut_embeds (totalStepsCircuits cs1) x₀
    obtain ⟨w0, hw0⟩ := hsc1
    have hreach_x0 : CollatzReachesOne x₀ := ⟨w0 + w, by rw [iterCollatz_add, hw0]; exact hw⟩
    have hcol_p : iterCollatz (totalCollatzPeriodCircuits cs) x₀ = x₀ := by
      rw [circuits_embed_it_2m cs x₀ hv, hcyc]
    have hp_pos : 1 ≤ totalCollatzPeriodCircuits cs := by
      cases cs with
      | nil => contradiction
      | cons ab rest =>
        rcases ab with ⟨a, b⟩
        obtain ⟨ha, hb, _⟩ := hv
        simp only [totalCollatzPeriodCircuits]
        omega
    exact hnontriv (periodic_reaches_one_in_trivial_cycle x₀ (totalCollatzPeriodCircuits cs)
      hp_pos hcol_p hreach_x0)
  have hge_cs' : AllStartsGe x_min cs' x_min := by
    rw [allStartsGe_iff_forall_idx]
    intro i hi
    rw [hlen_cs'] at hi
    dsimp only [cs']
    rw [take_drop_append j i cs]
    by_cases hdi : i < (cs.drop j).length
    · simp only [hdi, ↓reduceIte]
      dsimp only [x_min, startAt]
      rw [← iterShortcut_add, ← totalStepsCircuits_append]
      change startAt j ≤ iterShortcut (totalStepsCircuits (cs.take j ++ (cs.drop j).take i)) x₀
      rw [take_drop_eq_slice j i cs (by rw [List.length_drop] at hdi; omega)]
      exact hj_min (j + i) (by rw [List.length_drop] at hdi; omega)
    · simp only [hdi, ↓reduceIte]
      dsimp only [x_min, startAt]
      rw [totalStepsCircuits_append, iterShortcut_add]
      have hback :
          iterShortcut (totalStepsCircuits (cs.drop j))
            (iterShortcut (totalStepsCircuits (cs.take j)) x₀) = x₀ := by
        rw [← iterShortcut_add, ← totalStepsCircuits_append, List.take_append_drop, hcyc]
      have hsub_lt : i - (cs.drop j).length < j := by
        rw [List.length_drop] at hdi ⊢
        omega
      rw [hback, take_take_le _ j cs (Nat.le_of_lt hsub_lt)]
      exact hj_min (i - (cs.drop j).length) (Nat.lt_trans hsub_lt hj_lt)
  exact ⟨x_min, cs', hne_cs', hlen_cs', hx_pos, hx_nontriv, hv_cs', hcyc_xmin, hodd_cs', hsteps_cs', hge_cs'⟩

private theorem pow_le_pow_exp_14b {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

set_option exponentiation.threshold 4096 in
private theorem baker6_base_243 :
    7 * (64 * 243 + 63) ^ 10 < 2 ^ 243 := by
  decide

private theorem baker6_step_ratio :
    244 ^ 10 < 2 * 243 ^ 10 := by
  decide

private theorem baker6_poly_lt_pow2 (k : Nat) (hk : 243 ≤ k) :
    7 * (64 * k + 63) ^ 10 < 2 ^ k := by
  have aux : ∀ d, 7 * (64 * (243 + d) + 63) ^ 10 < 2 ^ (243 + d) := by
    intro d
    induction d with
    | zero => exact baker6_base_243
    | succ d ih =>
      let m := 243 + d
      have hm : 243 ≤ m := by omega
      have hlin : 243 * (64 * (m + 1) + 63) ≤ 244 * (64 * m + 63) := by omega
      have hpow : (243 * (64 * (m + 1) + 63)) ^ 10 ≤ (244 * (64 * m + 63)) ^ 10 :=
        pow_le_pow_left_14b hlin
      rw [Nat.mul_pow, Nat.mul_pow] at hpow
      have hm_pos : 0 < (64 * m + 63) ^ 10 := one_le_pow_pos _ 10 (by omega)
      have hlt_mul :
          243 ^ 10 * (64 * (m + 1) + 63) ^ 10 < 243 ^ 10 * (2 * (64 * m + 63) ^ 10) := by
        calc
          243 ^ 10 * (64 * (m + 1) + 63) ^ 10
              ≤ 244 ^ 10 * (64 * m + 63) ^ 10 := hpow
          _ < (2 * 243 ^ 10) * (64 * m + 63) ^ 10 := Nat.mul_lt_mul_of_pos_right baker6_step_ratio hm_pos
          _ = 243 ^ 10 * (2 * (64 * m + 63) ^ 10) := by rw [Nat.mul_comm 2 (243 ^ 10), Nat.mul_assoc]
      have hstep : (64 * (m + 1) + 63) ^ 10 < 2 * (64 * m + 63) ^ 10 :=
        Nat.lt_of_mul_lt_mul_left hlt_mul
      have hnext : 243 + (d + 1) = m + 1 := by omega
      have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hnext, hpow2]
      calc
        7 * (64 * (m + 1) + 63) ^ 10 < 7 * (2 * (64 * m + 63) ^ 10) :=
          Nat.mul_lt_mul_of_pos_left hstep (by omega)
        _ = 2 * (7 * (64 * m + 63) ^ 10) := Nat.mul_left_comm 7 2 _
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by omega)
  have h := aux (k - 243)
  have hsplit : 243 + (k - 243) = k := by omega
  rw [hsplit] at h
  exact h

private theorem pow2_gt_baker6 (A : Nat) (hA : 15601 ≤ A) :
    (6 * (A ^ 10 + 1)) ^ 63 < 2 ^ A := by
  have hk : 243 ≤ A / 64 := by omega
  have hdm : A ≤ 64 * (A / 64) + 63 := by omega
  have hstep1 : 6 * (A ^ 10 + 1) ≤ 7 * A ^ 10 := by
    have ha10 : 6 ≤ A ^ 10 := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) A)
    omega
  have hstep2 : 7 * A ^ 10 ≤ 7 * (64 * (A / 64) + 63) ^ 10 :=
    Nat.mul_le_mul_left 7 (pow_le_pow_left_14b hdm)
  have hbase : 6 * (A ^ 10 + 1) < 2 ^ (A / 64) :=
    Nat.lt_of_le_of_lt (Nat.le_trans hstep1 hstep2) (baker6_poly_lt_pow2 (A / 64) hk)
  have hlt63 : (6 * (A ^ 10 + 1)) ^ 63 < (2 ^ (A / 64)) ^ 63 := by
    have aux : ∀ p, 1 ≤ p → ∀ x y : Nat, x < y → x ^ p < y ^ p := by
      intro p hp
      induction p with
      | zero => omega
      | succ p ih =>
        intro x y hxy
        cases p with
        | zero =>
          rw [Nat.pow_one, Nat.pow_one]
          exact hxy
        | succ p' =>
          have ih' := ih (by omega) x y hxy
          rw [Nat.pow_succ, Nat.pow_succ]
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt ih'))
            (Nat.mul_lt_mul_of_pos_left hxy (one_le_pow_pos y (p' + 1) (by omega)))
    exact aux 63 (by omega) _ _ hbase
  rw [← Nat.pow_mul] at hlt63
  have hexp : (A / 64) * 63 ≤ A := by omega
  exact Nat.lt_of_lt_of_le hlt63 (pow_le_pow_exp_14b (by omega) hexp)

/-- Conditional Baker Closure for ALL `1 ≤ m ≤ 6` Circuits:
    any effective polynomial linear-form bound `EffectiveBaker23` unconditionally rules out
    every nontrivial Collatz cycle having at most `6` canonical circuits. -/
theorem baker_implies_no_nontrivial_le_six_circuits (hbaker : EffectiveBaker23) :
    ∀ (cs : List (Nat × Nat)) (x₀ : Nat),
      cs ≠ [] → cs.length ≤ 6 → 1 ≤ x₀ →
      ValidCircuits cs x₀ → iterShortcut (totalStepsCircuits cs) x₀ = x₀ →
      x₀ = 1 ∨ x₀ = 2 ∨ x₀ = 4 := by
  intro cs x₀ hne hm6 hx₀ hv hcyc
  by_cases htriv : x₀ = 1 ∨ x₀ = 2 ∨ x₀ = 4
  · exact htriv
  · exfalso
    obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
      rotate_circuits_to_min_vertex cs x₀ hne hx₀ hv hcyc htriv
    have hm6' : cs'.length ≤ 6 := by omega
    obtain ⟨hA_ge, _, _⟩ :=
      simons_de_weger_68_circuits_m2m_bound cs' x_min hne' (by omega) hx_min_pos hv' hcyc' hx_min_nontriv
    have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
      rw [circuits_embed_it_2m cs' x_min hv', hcyc']
    have hp_pos' : 1 ≤ totalCollatzPeriodCircuits cs' := by
      cases cs' with
      | nil => contradiction
      | cons ab _ =>
        rcases ab with ⟨a, b⟩
        obtain ⟨ha, hb, _⟩ := hv'
        simp only [totalCollatzPeriodCircuits]
        omega
    have hx_min_2m : 2097153 ≤ x_min := by
      simpa [iterCollatz] using
        nontrivial_cycle_all_ge_2097153 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
          hcol' hx_min_nontriv 0
    obtain ⟨hratio, _, _, hdiff⟩ :=
      m_circuit_vertex_squeeze x_min cs' x_min hne' hx_min_pos (by omega) hx_min_pos
        hge' hv' hcyc' hx_min_nontriv
    have hbak := hbaker (totalOddCircuits cs') (totalStepsCircuits cs') (by omega) hratio
    have hbak_m := Nat.mul_le_mul_right cs'.length hbak
    rw [Nat.mul_right_comm, Nat.mul_assoc (2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs')] at hbak_m
    have hcomb := Nat.le_trans hdiff hbak_m
    have hdiff_pos : 0 < 2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs' := by omega
    have hcancel := Nat.le_of_mul_le_mul_left hcomb hdiff_pos
    have hxmin_bd : x_min + 1 ≤ 6 * (totalOddCircuits cs' ^ 10 + 1) := by
      have hlen_le : cs'.length * totalOddCircuits cs' ^ 10 + cs'.length ≤
          6 * totalOddCircuits cs' ^ 10 + 6 := by
        have hm := Nat.mul_le_mul_right (totalOddCircuits cs' ^ 10) hm6'
        omega
      omega
    have hsum := m_circuit_odd_sum_bound cs' x_min hv'
    have hpow2_le : 2 ^ cs'.length - 1 ≤ 63 := by
      have hmono : 2 ^ cs'.length ≤ 2 ^ 6 := two_pow_mono_le hm6'
      have h26 : 2 ^ 6 = 64 := rfl
      omega
    have hx_pow_mono :
        (x_min + 1) ^ (2 ^ cs'.length - 1) ≤ (6 * (totalOddCircuits cs' ^ 10 + 1)) ^ 63 :=
      Nat.le_trans (pow_le_pow_left_14b hxmin_bd)
        (pow_le_pow_exp_14b (by omega) hpow2_le)
    have hfinal := Nat.le_trans hsum hx_pow_mono
    have hgt := pow2_gt_baker6 (totalOddCircuits cs') hA_ge
    omega

/-- Binary bit-length `⌊log₂ n⌋ + 1` for natural numbers (`bitLen 0 = 0`). -/
def bitLen (n : Nat) : Nat :=
  if h : n = 0 then 0 else bitLen (n / 2) + 1
termination_by n
decreasing_by omega

theorem lt_two_pow_bitLen (n : Nat) : n < 2 ^ bitLen n := by
  refine Nat.strongRecOn (motive := fun z => z < 2 ^ bitLen z) n ?_
  intro z ih
  rw [bitLen]
  split
  · rename_i hz
    subst hz
    decide
  · rename_i hnz
    have ih' := ih (z / 2) (by omega)
    rw [Nat.pow_succ]
    omega

theorem two_pow_bitLen_sub_one_le (n : Nat) (hn : 1 ≤ n) : 2 ^ (bitLen n - 1) ≤ n := by
  refine Nat.strongRecOn (motive := fun z => 1 ≤ z → 2 ^ (bitLen z - 1) ≤ z) n ?_ hn
  intro z ih hz
  rw [bitLen]
  split
  · omega
  · rename_i hnz
    rcases Nat.eq_zero_or_pos (z / 2) with h0 | hpos
    · have hz1 : z = 1 := by omega
      subst hz1
      have hbl : bitLen 0 = 0 := by rw [bitLen]; simp
      rw [hbl]
      decide
    · have ih' := ih (z / 2) (by omega) hpos
      have hbl_pos : 1 ≤ bitLen (z / 2) := by
        rw [bitLen]
        split
        · omega
        · omega
      have hsub : bitLen (z / 2) + 1 - 1 = (bitLen (z / 2) - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      omega

/-- Sharp Rhin / Laurent–Mignotte–Nesterenko Effective Two-Log Hypothesis:
    `|2^S - 3^A| ≥ 3^A / 2^(30 * (bitLen A)^2)` for `11,801 ≤ A`, `3^A < 2^S`. -/
def EffectiveLaurent23 : Prop :=
  ∀ A S : Nat, 11801 ≤ A → 3 ^ A < 2 ^ S →
    3 ^ A ≤ (2 ^ S - 3 ^ A) * 2 ^ (30 * (bitLen A) ^ 2)

private theorem laurent_base_14 : 30 * 14 ^ 2 < 2 ^ 13 := by
  decide

private theorem laurent_step_ratio (b : Nat) (hb : 14 ≤ b) :
    30 * (b + 1) ^ 2 < 2 * (30 * b ^ 2) := by
  have hb_mul : 2 * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
  have h4b : 4 * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
  have hsq : (b + 1) ^ 2 = b * b + 2 * b + 1 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add b b 1, Nat.one_mul, Nat.mul_one]
    omega
  calc
    30 * (b + 1) ^ 2 = 30 * (b * b + 2 * b + 1) := by rw [hsq]
    _ < 30 * (b * b + b * b) := by omega
    _ = 2 * (30 * b ^ 2) := by rw [Nat.pow_two]; omega

private theorem laurent_30_sq_lt_pow2 (b : Nat) (hb : 14 ≤ b) : 30 * b ^ 2 < 2 ^ (b - 1) := by
  have aux : ∀ d, 30 * (14 + d) ^ 2 < 2 ^ (13 + d) := by
    intro d
    induction d with
    | zero => exact laurent_base_14
    | succ d ih =>
      let m := 14 + d
      have hm : 14 ≤ m := by omega
      have hstep := laurent_step_ratio m hm
      have h1 : 14 + (d + 1) = m + 1 := by omega
      have h2 : 13 + (d + 1) = (13 + d) + 1 := by omega
      rw [h1, h2, Nat.pow_succ 2 (13 + d), Nat.mul_comm _ 2]
      exact Nat.lt_trans hstep (Nat.mul_lt_mul_of_pos_left ih (by omega))
  have h := aux (b - 14)
  have h1 : 14 + (b - 14) = b := by omega
  have h2 : 13 + (b - 14) = b - 1 := by omega
  rw [h1, h2] at h
  exact h

private theorem laurent_exp_lt_self (A : Nat) (hA : 13101 ≤ A) :
    30 * (bitLen A) ^ 2 < A := by
  have hbl_ge : 14 ≤ bitLen A := by
    rcases Nat.lt_or_ge (bitLen A) 14 with hlt | hge
    · have hpow := lt_two_pow_bitLen A
      have h213 : 2 ^ bitLen A ≤ 2 ^ 13 := two_pow_mono_le (by omega)
      have hval : 2 ^ 13 = 8192 := rfl
      omega
    · exact hge
  exact Nat.lt_of_lt_of_le (laurent_30_sq_lt_pow2 (bitLen A) hbl_ge)
    (two_pow_bitLen_sub_one_le A (by omega))

/-- Sharp Conditional 1-Circuit Closure via Laurent–Mignotte–Nesterenko:
    `EffectiveLaurent23` (weaker than `EffectiveBaker23` on polynomial exponent growth)
    still suffices to rule out ALL nontrivial 1-circuit Collatz cycles (`NoNontrivialOneCircuitCycles`). -/
theorem laurent_implies_no_nontrivial_one_circuit (hlaurent : EffectiveLaurent23) :
    NoNontrivialOneCircuitCycles := by
  intro a b n ha hb hn hodd heven hcyc
  by_cases htriv : n = 1 ∨ n = 2 ∨ n = 4
  · exact htriv
  · exfalso
    obtain ⟨ha_ge, hlt, _, hsq⟩ :=
      steiner_one_circuit_exponential_squeeze a b n ha hb hn hodd heven hcyc htriv
    have hl := hlaurent a (a + b) (by omega) hlt
    have hcomb := Nat.lt_of_lt_of_le hsq hl
    have hdiff_pos : 0 < 2 ^ (a + b) - 3 ^ a := by omega
    have hmul_lt : 2 ^ a - 1 < 2 ^ (30 * (bitLen a) ^ 2) := by
      rcases Nat.lt_or_ge (2 ^ a - 1) (2 ^ (30 * (bitLen a) ^ 2)) with hok | hge
      · exact hok
      · have := Nat.mul_le_mul_left (2 ^ (a + b) - 3 ^ a) hge
        omega
    have hexp_lt : 30 * (bitLen a) ^ 2 < a := laurent_exp_lt_self a ha_ge
    have hpow_le : 2 ^ (30 * (bitLen a) ^ 2) ≤ 2 ^ (a - 1) := two_pow_mono_le (by omega)
    have h2a_split : 2 ^ a = 2 * 2 ^ (a - 1) := by
      have ha1 : (a - 1) + 1 = a := by omega
      have h2a_pow : 2 ^ ((a - 1) + 1) = 2 * 2 ^ (a - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      exact Eq.trans (congrArg (2 ^ ·) ha1.symm) h2a_pow
    have hpow_pos : 1 ≤ 2 ^ (a - 1) := one_le_pow_pos 2 _ (by omega)
    omega

/-- Conditional `EffectiveLaurent23` Arbitrary `m`-Circuit Odd-Step Finiteness Bound:
    for ANY nontrivial `m`-circuit cycle (`1 ≤ m ≤ 68`), `EffectiveLaurent23` forces
    `A < (2^m - 1) * (bitLen m + 30 * (bitLen A)^2 + 1)`. -/
theorem laurent_m_circuit_odd_bound (hlaurent : EffectiveLaurent23)
    (cs : List (Nat × Nat)) (x₀ : Nat)
    (hne : cs ≠ []) (hm68 : cs.length ≤ 68) (hx₀ : 1 ≤ x₀)
    (hv : ValidCircuits cs x₀) (hcyc : iterShortcut (totalStepsCircuits cs) x₀ = x₀)
    (hnontriv : ¬ (x₀ = 1 ∨ x₀ = 2 ∨ x₀ = 4)) :
    totalOddCircuits cs <
      (2 ^ cs.length - 1) * (bitLen cs.length + 30 * (bitLen (totalOddCircuits cs)) ^ 2 + 1) := by
  obtain ⟨x_min, cs', hne', hlen', hx_min_pos, hx_min_nontriv, hv', hcyc', hodd', hsteps', hge'⟩ :=
    rotate_circuits_to_min_vertex cs x₀ hne hx₀ hv hcyc hnontriv
  obtain ⟨hA_ge, _, _⟩ :=
    simons_de_weger_68_circuits_m2m_bound cs' x_min hne' (by omega) hx_min_pos hv' hcyc' hx_min_nontriv
  have hcol' : iterCollatz (totalCollatzPeriodCircuits cs') x_min = x_min := by
    rw [circuits_embed_it_2m cs' x_min hv', hcyc']
  have hp_pos' : 1 ≤ totalCollatzPeriodCircuits cs' := by
    cases cs' with
    | nil => contradiction
    | cons ab _ =>
      rcases ab with ⟨a, b⟩
      obtain ⟨ha, hb, _⟩ := hv'
      simp only [totalCollatzPeriodCircuits]
      omega
  have hx_min_2m : 2097153 ≤ x_min :=
    nontrivial_cycle_all_ge_2097153 x_min (totalCollatzPeriodCircuits cs') hx_min_pos hp_pos'
      hcol' hx_min_nontriv 0
  obtain ⟨hratio, _, _, hdiff⟩ :=
    m_circuit_vertex_squeeze x_min cs' x_min hne' hx_min_pos (by omega) hx_min_pos
      hge' hv' hcyc' hx_min_nontriv
  have hl := hlaurent (totalOddCircuits cs') (totalStepsCircuits cs') (by omega) hratio
  have hmul := Nat.mul_le_mul_right cs'.length hl
  rw [Nat.mul_right_comm, Nat.mul_assoc (2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs')] at hmul
  have hcomb := Nat.le_trans hdiff hmul
  have hcancel := Nat.le_of_mul_le_mul_left hcomb (by omega : 0 < 2 ^ totalStepsCircuits cs' - 3 ^ totalOddCircuits cs')
  have hxm_lt : x_min + 1 < 2 ^ (bitLen cs'.length + 30 * (bitLen (totalOddCircuits cs')) ^ 2 + 1) := by
    have hm_lt : cs'.length < 2 ^ bitLen cs'.length := lt_two_pow_bitLen cs'.length
    have hpow_pos : 1 ≤ 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) :=
      one_le_pow_pos 2 _ (by omega)
    have hmul_lt : cs'.length * (2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) + 1) ≤
        cs'.length * (2 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2)) :=
      Nat.mul_le_mul_left _ (by omega)
    have hm_lt2 : cs'.length * (2 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2)) <
        2 ^ bitLen cs'.length * (2 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2)) :=
      Nat.mul_lt_mul_of_pos_right hm_lt (by omega)
    have heq_pow :
        2 ^ bitLen cs'.length * (2 * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2)) =
          2 ^ (bitLen cs'.length + 30 * (bitLen (totalOddCircuits cs')) ^ 2 + 1) := by
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
      rw [Nat.mul_comm 2 (2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2)), Nat.mul_assoc]
    have hx_le : x_min + 1 ≤ cs'.length * (2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) + 1) := by
      have hcancel' : x_min + 1 - cs'.length ≤ cs'.length * 2 ^ (30 * (bitLen (totalOddCircuits cs')) ^ 2) :=
        hcancel
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hlt_pow := Nat.lt_of_le_of_lt (Nat.le_trans hx_le hmul_lt) hm_lt2
    rw [heq_pow] at hlt_pow
    exact hlt_pow
  have hsum := m_circuit_odd_sum_bound cs' x_min hv'
  have hm_ge1 : 1 ≤ 2 ^ cs'.length - 1 := by
    have hp : 1 ≤ cs'.length := by cases cs' with | nil => contradiction | cons _ _ => simp
    have : 2 ≤ 2 ^ cs'.length := by
      have hsplit : cs'.length = 1 + (cs'.length - 1) := by omega
      rw [hsplit, Nat.pow_add]
      have hpos : 1 ≤ 2 ^ (cs'.length - 1) := one_le_pow_pos 2 _ (by omega)
      omega
    omega
  have hpow_strict :
      ∀ p, 1 ≤ p → ∀ a b : Nat, a < b → a ^ p < b ^ p := by
    intro p hp
    induction p with
    | zero => omega
    | succ p ih =>
      intro a b hab
      cases p with
      | zero =>
        rw [Nat.pow_one, Nat.pow_one]
        exact hab
      | succ p' =>
        have ih' := ih (by omega) a b hab
        rw [Nat.pow_succ, Nat.pow_succ]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt ih'))
          (Nat.mul_lt_mul_of_pos_left hab (one_le_pow_pos b (p' + 1) (by omega)))
  have hfin := Nat.lt_of_le_of_lt hsum
    (hpow_strict (2 ^ cs'.length - 1) hm_ge1 _ _ hxm_lt)
  rw [← Nat.pow_mul] at hfin
  rw [hlen', hodd', Nat.mul_comm (bitLen cs.length + 30 * (bitLen (totalOddCircuits cs)) ^ 2 + 1)
      (2 ^ cs.length - 1)] at hfin
  rcases Nat.lt_or_ge (totalOddCircuits cs)
      ((2 ^ cs.length - 1) * (bitLen cs.length + 30 * (bitLen (totalOddCircuits cs)) ^ 2 + 1)) with
      hok | hge_bad
  · exact hok
  · have hbad_le := two_pow_mono_le hge_bad
    exact absurd hfin (Nat.not_lt_of_ge hbad_le)

end CollatzLean
