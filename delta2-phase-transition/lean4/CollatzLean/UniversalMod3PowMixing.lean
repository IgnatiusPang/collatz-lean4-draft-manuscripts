import CollatzLean.UniversalHaarShift

namespace CollatzLean

/-!
# Phase 20D: Universal `(ℤ/3^kℤ)ˣ` Primitive Root, Kernel Positivity, & Dobrushin Mixing (`∀ k ≥ 2`)

Elevates Phase 6C (`(ℤ/9ℤ)ˣ`), Phase 13C (`(ℤ/27ℤ)ˣ`), and Phase 14D (`(ℤ/81ℤ)ˣ`) from finite
kernel matrices into a single **infinite family theorem** valid across **all `3`-adic moduli `3^k`**
(`k ≥ 2`) simultaneously:

1. **`two_pow_generates_units_mod_three_pow`:**
   For every `k ≥ 1` and every `w : Nat` with `w % 3 ≠ 0`, there exists `1 ≤ a ≤ 2 * 3 ^ (k - 1)`
   such that `(2 ^ a) % 3 ^ k = w % 3 ^ k` (`2` is a primitive root modulo every `3^k`).
2. **`syracForwardWeight_pos_all_mod_three_pow`:**
   For every `k ≥ 2` and every `x, y : Nat` with `y % 3 ≠ 0`,
   `1 ≤ syracForwardWeightMod3Pow k x y` (full topological mixing / strict positivity of every
   matrix entry across all levels `k ≥ 2`).
3. **`syracRowSum_all_mod_three_pow`:**
   Every row of `syracMatrixMod3Pow k` (`k ≥ 1`) has exact constant weight `2 ^ (2 * 3 ^ (k - 1)) - 1`.
4. **`universal_dobrushin_contraction_all_mod_three_pow` & `universal_mod3pow_exponential_tv_decay`:**
   Proves that for **every `k ≥ 2`**, all pairwise row `ℓ¹` distances satisfy
   `l1DistVec81 (rowMod3Pow k u) (rowMod3Pow k v) + 4 * 3 ^ (k - 1) ≤ 2 * (2 ^ (2 * 3 ^ (k - 1)) - 1)`,
   yielding universal geometric total-variation decay along `syracMatrixMod3Pow k` for every `k ≥ 2`.
-/

private def sumRange20d (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumRange20d k f + f k

private theorem sumRange20d_add (n : Nat) (f g : Nat → Nat) :
    sumRange20d n (fun i => f i + g i) = sumRange20d n f + sumRange20d n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange20d, ih]
    omega

private theorem sumRange20d_mul_left (n c : Nat) (f : Nat → Nat) :
    sumRange20d n (fun i => c * f i) = c * sumRange20d n f := by
  induction n with
  | zero => simp [sumRange20d]
  | succ n ih => simp only [sumRange20d, ih, Nat.mul_add]

private theorem sumRange20d_comm (n m : Nat) (g : Nat → Nat → Nat) :
    sumRange20d n (fun i => sumRange20d m (fun j => g i j)) =
      sumRange20d m (fun j => sumRange20d n (fun i => g i j)) := by
  induction n with
  | zero =>
    induction m with
    | zero => rfl
    | succ m ihm => simp only [sumRange20d, Nat.add_zero]; exact ihm
  | succ n ihn =>
    simp only [sumRange20d, ihn]
    exact (sumRange20d_add m _ _).symm

private theorem foldl_range20d (n : Nat) (f : Nat → Nat) (init : Nat) :
    (List.range n).foldl (fun acc i => acc + f i) init = init + sumRange20d n f := by
  induction n generalizing init with
  | zero => simp [sumRange20d]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, sumRange20d]
    omega

private theorem foldl_filter_range20d (n : Nat) (p : Nat → Bool) (f : Nat → Nat) (init : Nat) :
    ((List.range n).filter p).foldl (fun acc i => acc + f i) init =
      init + sumRange20d n (fun i => if p i then f i else 0) := by
  induction n generalizing init with
  | zero => simp [sumRange20d]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.foldl_append, ih]
    simp only [List.filter_cons, List.filter_nil, sumRange20d]
    cases hp : p n
    · simp [Nat.add_zero]
    · simp [Nat.add_assoc]

private theorem sumNatVec_map20d (xs : List Nat) (f : Nat → Nat) :
    sumNatVec (xs.map f) = xs.foldl (fun acc x => acc + f x) 0 := by
  have aux : ∀ (l : List Nat) (init : Nat),
      init + sumNatVec (l.map f) = l.foldl (fun acc x => acc + f x) init := by
    intro l
    induction l with
    | nil => intro init; simp [sumNatVec]
    | cons y ys ih =>
      intro init
      simp only [List.map_cons, sumNatVec, List.foldl_cons]
      rw [← ih (init + f y)]
      omega
  have h := aux xs 0
  omega

private theorem sumRange20d_unique (N target : Nat) (P : Nat → Prop) [DecidablePred P] :
    sumRange20d N (fun r => if P r ∧ r = target then 1 else 0) =
      if target < N ∧ P target then 1 else 0 := by
  induction N with
  | zero => simp [sumRange20d]
  | succ N ih =>
    simp only [sumRange20d, ih]
    by_cases hlt : target < N
    · have hne : N ≠ target := by omega
      have hlt' : target < N + 1 := by omega
      simp only [hlt, hlt', hne, and_false, ↓reduceIte, Nat.add_zero]
    · by_cases heq : target = N
      · subst heq
        have hnot : ¬ target < target := by omega
        have hlt' : target < target + 1 := by omega
        by_cases hP : P target <;> simp [hnot, hlt', hP]
      · have hgt : ¬ target < N + 1 := by omega
        have hne : N ≠ target := by omega
        simp [hlt, hgt, hne]

private theorem two_pow_mod_three_ne_zero_20d : ∀ (e : Nat), 2 ^ e % 3 ≠ 0 := by
  intro e
  induction e with
  | zero => decide
  | succ e ih => rw [Nat.pow_succ]; omega

private theorem two_pow_phi_mod_three_pow (k : Nat) (hk : 1 ≤ k) :
    2 ^ (2 * 3 ^ (k - 1)) % 3 ^ k = 1 := by
  obtain ⟨u, _, hu_eq⟩ := two_order_three_pow_lift k hk
  have hmod1 : (1 + 3 ^ k * u) % 3 ^ k = 1 % 3 ^ k := by
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  rw [hu_eq, hmod1]
  have hlt : 1 < 3 ^ k := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [hk1, Nat.pow_succ]
    have hpos : 1 ≤ 3 ^ (k - 1) := one_le_pow_pos 3 _ (by omega)
    omega
  exact Nat.mod_eq_of_lt hlt

private theorem two_pow_phi_t_mod (m u : Nat)
    (hlift : 2 ^ (2 * 3 ^ m) = 1 + 3 ^ (m + 1) * u) :
    ∀ t, (2 ^ (t * (2 * 3 ^ m))) % (3 * 3 ^ (m + 1)) =
      (1 + t * (3 ^ (m + 1) * u)) % (3 * 3 ^ (m + 1)) := by
  intro t
  let P := 3 ^ (m + 1)
  let phi := 2 * 3 ^ m
  have hP_three : P = 3 * 3 ^ m := by
    dsimp [P]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hdvd_P2 : (3 * P) ∣ (P * P) := by
    refine ⟨3 ^ m, ?_⟩
    calc
      P * P = (3 * 3 ^ m) * P := by rw [← hP_three]
      _ = (3 * P) * 3 ^ m := Nat.mul_right_comm 3 (3 ^ m) P
  induction t with
  | zero => simp
  | succ t ih =>
    have hexp : (t + 1) * phi = t * phi + phi := by rw [Nat.add_mul, Nat.one_mul]
    rw [hexp, Nat.pow_add]
    calc
      (2 ^ (t * phi) * 2 ^ phi) % (3 * P)
          = ((2 ^ (t * phi) % (3 * P)) * (2 ^ phi % (3 * P))) % (3 * P) := Nat.mul_mod _ _ _
      _ = (((1 + t * (P * u)) % (3 * P)) * ((1 + P * u) % (3 * P))) % (3 * P) := by
            rw [ih, hlift]
      _ = ((1 + t * (P * u)) * (1 + P * u)) % (3 * P) := (Nat.mul_mod _ _ _).symm
      _ = (1 + (t + 1) * (P * u) + (t * u * u) * (P * P)) % (3 * P) := by
            congr 1
            have hmul1 : (1 + t * (P * u)) * (1 + P * u) =
                (1 + t * (P * u)) + (1 + t * (P * u)) * (P * u) := by
              rw [Nat.mul_add, Nat.mul_one]
            have hmul2 : (1 + t * (P * u)) * (P * u) =
                P * u + t * u * u * (P * P) := by
              rw [Nat.add_mul, Nat.one_mul]
              congr 1
              calc
                t * (P * u) * (P * u) = t * ((P * u) * (P * u)) := Nat.mul_assoc _ _ _
                _ = t * (P * (u * (P * u))) := by rw [Nat.mul_assoc P u (P * u)]
                _ = t * (P * (P * (u * u))) := by rw [Nat.mul_left_comm u P u]
                _ = t * ((P * P) * (u * u)) := by rw [← Nat.mul_assoc P P (u * u)]
                _ = t * ((u * u) * (P * P)) := by rw [Nat.mul_comm (P * P) (u * u)]
                _ = (t * u * u) * (P * P) := by
                      rw [← Nat.mul_assoc t (u * u) (P * P), ← Nat.mul_assoc t u u]
            have ht1 : (t + 1) * (P * u) = t * (P * u) + P * u := by rw [Nat.add_mul, Nat.one_mul]
            rw [hmul1, hmul2, ht1]
            omega
      _ = (1 + (t + 1) * (P * u)) % (3 * P) := by
            obtain ⟨qP, hqP⟩ := hdvd_P2
            have hmod0 : ((t * u * u) * (P * P)) % (3 * P) = 0 := by
              have hre : (t * u * u) * (P * P) = (3 * P) * ((t * u * u) * qP) := by
                calc
                  (t * u * u) * (P * P) = (t * u * u) * ((3 * P) * qP) := by rw [hqP]
                  _ = (3 * P) * ((t * u * u) * qP) := Nat.mul_left_comm _ (3 * P) qP
              rw [hre]
              exact Nat.mul_mod_right (3 * P) _
            rw [Nat.add_mod, hmod0, Nat.add_zero, Nat.mod_mod]

private theorem mod3_solve_lin (q0 qw d : Nat) (hq0 : q0 < 3) (hqw : qw < 3) (hd : d = 1 ∨ d = 2) :
    let t := if d = 1 then (3 + qw - q0) % 3 else (2 * (3 + qw - q0)) % 3
    t < 3 ∧ (q0 + t * d) % 3 = qw := by
  have hq0_c : q0 = 0 ∨ q0 = 1 ∨ q0 = 2 := by omega
  have hqw_c : qw = 0 ∨ qw = 1 ∨ qw = 2 := by omega
  rcases hq0_c with rfl | rfl | rfl <;> rcases hqw_c with rfl | rfl | rfl <;> rcases hd with rfl | rfl <;> decide

/-- Universal Primitive Root Theorem Modulo `3^k`:
    for every `k ≥ 1` and every `w` coprime to `3` (`w % 3 ≠ 0`), `2 ^ a ≡ w (mod 3^k)`
    for some `1 ≤ a ≤ 2 * 3 ^ (k - 1)`. -/
theorem two_pow_generates_units_mod_three_pow (k w : Nat) (hk : 1 ≤ k) (hw : w % 3 ≠ 0) :
    ∃ a, 1 ≤ a ∧ a ≤ 2 * 3 ^ (k - 1) ∧ (2 ^ a) % 3 ^ k = w % 3 ^ k := by
  have aux : ∀ m w, w % 3 ≠ 0 →
      ∃ a, 1 ≤ a ∧ a ≤ 2 * 3 ^ m ∧ (2 ^ a) % 3 ^ (m + 1) = w % 3 ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro w hw'
      have hpow0 : 2 * (3 : Nat) ^ 0 = 2 := rfl
      have h31 : (3 : Nat) ^ (0 + 1) = 3 := rfl
      rcases Nat.lt_or_ge (w % 3) 2 with h1 | h2
      · refine ⟨2, by decide, by rw [hpow0]; decide, ?_⟩
        have hw1 : w % 3 = 1 := by omega
        rw [h31, hw1]
      · have hmod : w % 3 = 2 := by have := Nat.mod_lt w (by decide : 0 < 3); omega
        refine ⟨1, by decide, by rw [hpow0]; decide, ?_⟩
        rw [h31, hmod]
    | succ m ih =>
      intro w hw'
      obtain ⟨a0, ha0_pos, ha0_le, ha0_mod⟩ := ih w hw'
      obtain ⟨u, hu_mod, hu_eq⟩ := two_order_three_pow_lift (m + 1) (by omega)
      have hsp_lift : (m + 1) - 1 = m := rfl
      rw [hsp_lift] at hu_eq
      let P := 3 ^ (m + 1)
      let phi := 2 * 3 ^ m
      have hP_three : P = 3 * 3 ^ m := by
        dsimp [P]
        rw [Nat.pow_succ, Nat.mul_comm]
      have h3P : 3 ^ (m + 2) = 3 * P := by rw [Nat.pow_succ, Nat.mul_comm]
      have hP_pos : 0 < P := one_le_pow_pos 3 (m + 1) (by omega)
      have hP3 : 3 ∣ P := ⟨3 ^ m, hP_three⟩
      have ha0_3 : (2 ^ a0) % 3 ≠ 0 := two_pow_mod_three_ne_zero_20d a0
      let r0 := (2 ^ a0) % (3 * P)
      let rw_v := w % (3 * P)
      let q0 := r0 / P
      let qw := rw_v / P
      have hq0_lt : q0 < 3 := by
        dsimp [q0, r0]
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (by omega))
      have hqw_lt : qw < 3 := by
        dsimp [qw, rw_v]
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (by omega))
      have hdvd_P : P ∣ (3 * P) := ⟨3, Nat.mul_comm _ _⟩
      have hr0_modP : r0 % P = w % P := by
        dsimp [r0]
        rw [Nat.mod_mod_of_dvd (2 ^ a0) hdvd_P]
        exact ha0_mod
      have hrw_modP : rw_v % P = w % P := by
        dsimp [rw_v]
        exact Nat.mod_mod_of_dvd w hdvd_P
      have hr0_split : r0 = P * q0 + w % P := by
        have hdm := Nat.div_add_mod r0 P
        dsimp [q0]
        rw [hr0_modP] at hdm
        exact hdm.symm
      have hrw_split : rw_v = P * qw + w % P := by
        have hdm := Nat.div_add_mod rw_v P
        dsimp [qw]
        rw [hrw_modP] at hdm
        exact hdm.symm
      let d := (2 ^ a0 * u) % 3
      have hd12 : d = 1 ∨ d = 2 := by
        dsimp [d]
        rw [Nat.mul_mod]
        have hx_lt := Nat.mod_lt (2 ^ a0) (by decide : 0 < 3)
        have hy_lt := Nat.mod_lt u (by decide : 0 < 3)
        have hx12 : 2 ^ a0 % 3 = 1 ∨ 2 ^ a0 % 3 = 2 := by omega
        have hy12 : u % 3 = 1 ∨ u % 3 = 2 := by omega
        rcases hx12 with hx | hx <;> rcases hy12 with hy | hy <;> simp [hx, hy]
      let t := if d = 1 then (3 + qw - q0) % 3 else (2 * (3 + qw - q0)) % 3
      have hlin := mod3_solve_lin q0 qw d hq0_lt hqw_lt hd12
      have ht_lt : t < 3 := hlin.1
      have ht_cong : (q0 + t * d) % 3 = qw := hlin.2
      have hphi_t := two_pow_phi_t_mod m u hu_eq t
      have hpow_step : (2 ^ (a0 + t * phi)) % (3 * P) = (2 ^ a0 + t * (2 ^ a0 * (P * u))) % (3 * P) := by
        rw [Nat.pow_add]
        calc
          (2 ^ a0 * 2 ^ (t * phi)) % (3 * P)
              = ((2 ^ a0 % (3 * P)) * (2 ^ (t * phi) % (3 * P))) % (3 * P) := Nat.mul_mod _ _ _
          _ = ((2 ^ a0 % (3 * P)) * ((1 + t * (P * u)) % (3 * P))) % (3 * P) := by rw [hphi_t]
          _ = (2 ^ a0 * (1 + t * (P * u))) % (3 * P) := (Nat.mul_mod _ _ _).symm
          _ = (2 ^ a0 + t * (2 ^ a0 * (P * u))) % (3 * P) := by
                congr 1
                rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (2 ^ a0) t (P * u)]
      have hdiv_d : ∃ K, 2 ^ a0 * u = 3 * K + d :=
        ⟨(2 ^ a0 * u) / 3, (Nat.div_add_mod (2 ^ a0 * u) 3).symm⟩
      obtain ⟨K, hK⟩ := hdiv_d
      have hterm_eq : (2 ^ a0 + t * (2 ^ a0 * (P * u))) % (3 * P) =
          (r0 + P * (t * d)) % (3 * P) := by
        have hK_P : t * (2 ^ a0 * (P * u)) = (3 * P) * (t * K) + P * (t * d) := by
          calc
            t * (2 ^ a0 * (P * u)) = t * (P * (2 ^ a0 * u)) := by rw [Nat.mul_left_comm (2 ^ a0) P u]
            _ = t * (P * (3 * K + d)) := by rw [hK]
            _ = t * (3 * P * K + P * d) := by
                  rw [Nat.mul_add P (3 * K) d, Nat.mul_left_comm P 3 K, Nat.mul_assoc 3 P K]
            _ = (3 * P) * (t * K) + P * (t * d) := by
                  rw [Nat.mul_add, Nat.mul_left_comm t (3 * P) K, Nat.mul_left_comm t P d]
        rw [hK_P]
        have hre : 2 ^ a0 + ((3 * P) * (t * K) + P * (t * d)) =
            (2 ^ a0 + P * (t * d)) + (3 * P) * (t * K) := by omega
        have hr0_mod : r0 % (3 * P) = r0 := Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
        rw [hre, Nat.add_mul_mod_self_left, Nat.add_mod]
        change (r0 + P * (t * d) % (3 * P)) % (3 * P) = (r0 + P * (t * d)) % (3 * P)
        rw [Nat.add_mod r0 (P * (t * d)) (3 * P), hr0_mod]
      have hdiv_qw : ∃ M, q0 + t * d = 3 * M + qw := by
        refine ⟨(q0 + t * d) / 3, ?_⟩
        have hdm := Nat.div_add_mod (q0 + t * d) 3
        rw [ht_cong] at hdm
        exact hdm.symm
      obtain ⟨M, hM⟩ := hdiv_qw
      have hfin_mod : (2 ^ (a0 + t * phi)) % (3 * P) = rw_v := by
        rw [hpow_step, hterm_eq]
        have hsum_P : P * q0 + P * (t * d) = P * (q0 + t * d) := (Nat.mul_add P q0 (t * d)).symm
        have hrew : r0 + P * (t * d) = (3 * P) * M + (P * qw + w % P) := by
          calc
            r0 + P * (t * d) = (P * q0 + w % P) + P * (t * d) := by rw [hr0_split]
            _ = (P * q0 + P * (t * d)) + w % P := by omega
            _ = P * (q0 + t * d) + w % P := by rw [hsum_P]
            _ = P * (3 * M + qw) + w % P := by rw [hM]
            _ = (3 * P) * M + (P * qw + w % P) := by
                  rw [Nat.mul_add, Nat.mul_left_comm P 3 M, (Nat.mul_assoc 3 P M).symm, Nat.add_assoc]
        have hlt_rw : P * qw + w % P < 3 * P := by
          have hwm := Nat.mod_lt w hP_pos
          have hqw2 : qw ≤ 2 := by omega
          have hm2 : P * qw ≤ P * 2 := Nat.mul_le_mul_left P hqw2
          omega
        rw [hrew, Nat.add_comm ((3 * P) * M), Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hlt_rw, ← hrw_split]
      refine ⟨a0 + t * phi, by omega, ?_, ?_⟩
      · have hphi_3 : 3 * phi = 2 * 3 ^ (m + 1) := by
          dsimp [phi]
          rw [Nat.pow_succ, Nat.mul_comm (3 ^ m) 3, Nat.mul_left_comm 3 2 (3 ^ m)]
        have ht2 : t ≤ 2 := by omega
        calc
          a0 + t * phi ≤ phi + 2 * phi := Nat.add_le_add ha0_le (Nat.mul_le_mul_right phi ht2)
          _ = 3 * phi := by omega
          _ = 2 * 3 ^ (m + 1) := hphi_3
      · rw [h3P]
        exact hfin_mod
  obtain ⟨a, ha1, ha2, ha_mod⟩ := aux (k - 1) w hw
  have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  rw [hk_eq] at ha_mod
  exact ⟨a, ha1, ha2, ha_mod⟩

/-- Universal Forward Syracuse Kernel Positivity (`∀ k ≥ 2`):
    for EVERY `3`-adic level `k ≥ 2` and EVERY `(x, y)` with `y % 3 ≠ 0`,
    the transfer weight satisfies `1 ≤ syracForwardWeightMod3Pow k x y`. -/
theorem syracForwardWeight_pos_all_mod_three_pow (k x y : Nat) (hk : 2 ≤ k) (hy : y % 3 ≠ 0) :
    1 ≤ syracForwardWeightMod3Pow k x y := by
  let phi := 2 * 3 ^ (k - 1)
  let m := 3 ^ k
  have hk1 : 1 ≤ k := by omega
  have hb3 : (3 * x + 1) % 3 ≠ 0 := by omega
  obtain ⟨ay, hay_pos, hay_le, hay_mod⟩ := two_pow_generates_units_mod_three_pow k y hk1 hy
  obtain ⟨ax, hax_pos, hax_le, hax_mod⟩ := two_pow_generates_units_mod_three_pow k (3 * x + 1) hk1 hb3
  let a := if ay < ax then ax - ay else phi + ax - ay
  have ha_pos : 1 ≤ a := by dsimp [a]; split <;> omega
  have ha_le : a ≤ phi := by
    dsimp [a]
    split
    · omega
    · exact Nat.sub_le_of_le_add (by omega)
  have hay_a : (ay + a) % phi = ax % phi := by
    dsimp [a]
    split
    · have heq : ay + (ax - ay) = ax := by omega
      rw [heq]
    · have heq : ay + (phi + ax - ay) = ax + phi := by omega
      rw [heq, Nat.add_mod_right]
  have h2phi : 2 ^ phi % m = 1 := two_pow_phi_mod_three_pow k hk1
  have hpow_mod : ∀ q r, (2 ^ (q * phi + r)) % m = (2 ^ r) % m := by
    intro q r
    induction q generalizing r with
    | zero => simp
    | succ q ih =>
      have hexp : (q + 1) * phi + r = (q * phi + r) + phi := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hexp, Nat.pow_add, Nat.mul_mod, h2phi, Nat.mul_one, Nat.mod_mod]
      exact ih r
  have hpow_ax : (2 ^ (ay + a)) % m = (2 ^ ax) % m := by
    have hdm1 := Nat.div_add_mod (ay + a) phi
    have hdm2 := Nat.div_add_mod ax phi
    rw [Nat.mul_comm phi _] at hdm1 hdm2
    rw [← hdm1, ← hdm2, hpow_mod, hpow_mod, hay_a]
  have hmatch : (3 * x + 1) % m = (y * 2 ^ a) % m := by
    calc
      (3 * x + 1) % m = (2 ^ ax) % m := hax_mod.symm
      _ = (2 ^ (ay + a)) % m := hpow_ax.symm
      _ = (2 ^ ay * 2 ^ a) % m := by rw [Nat.pow_add]
      _ = (((2 ^ ay) % m) * ((2 ^ a) % m)) % m := Nat.mul_mod _ _ _
      _ = ((y % m) * ((2 ^ a) % m)) % m := by rw [hay_mod]
      _ = (y * 2 ^ a) % m := (Nat.mul_mod y (2 ^ a) m).symm
  unfold syracForwardWeightMod3Pow
  rw [foldl_range20d, Nat.zero_add]
  let idx0 := a - 1
  have hidx0_lt : idx0 < phi := by omega
  have hidx0_eq : idx0 + 1 = a := by omega
  have hterm_ge : ∀ N, idx0 < N →
      1 ≤ sumRange20d N (fun idx =>
        if (3 * x + 1) % m == (y * 2 ^ (idx + 1)) % m then 2 ^ (phi - (idx + 1)) else 0) := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      simp only [sumRange20d]
      rcases Nat.lt_or_ge idx0 N with hlt | hge
      · have := ih hlt; omega
      · have heq : N = idx0 := by omega
        subst heq
        rw [hidx0_eq]
        have hbeq : ((3 * x + 1) % m == (y * 2 ^ a) % m) = true := beq_iff_eq.mpr hmatch
        simp only [hbeq, ↓reduceIte]
        have h2p : 1 ≤ 2 ^ (phi - a) := one_le_pow_pos 2 _ (by decide)
        omega
  exact hterm_ge phi hidx0_lt

/-- Row vector of `syracMatrixMod3Pow k` indexed by `unitsMod3Pow k`. -/
def rowMod3Pow (k x : Nat) : List Nat :=
  (unitsMod3Pow k).map (fun y => syracForwardWeightMod3Pow k x y)

/-- Explicit parametric Syracuse transition matrix on `(ℤ/3^kℤ)ˣ` of dimension `φ(3^k) = 2 * 3^(k-1)`. -/
def syracMatrixMod3Pow (k : Nat) : List (List Nat) :=
  (unitsMod3Pow k).map (rowMod3Pow k)

private theorem sumRange20d_units_count (q : Nat) :
    sumRange20d (3 * q) (fun i => if decide (i % 3 ≠ 0) = true then 1 else 0) = 2 * q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have h1 : 3 * (q + 1) = (3 * q + 2) + 1 := by omega
    have h2 : 3 * q + 2 = (3 * q + 1) + 1 := by omega
    rw [h1, sumRange20d, h2, sumRange20d, sumRange20d, ih]
    have hm0 : (3 * q) % 3 = 0 := by omega
    have hm1 : (3 * q + 1) % 3 = 1 := by omega
    have hm2 : (3 * q + 2) % 3 = 2 := by omega
    simp [hm0, hm1, hm2]
    omega

private theorem unitsMod3Pow_length (k : Nat) (hk : 1 ≤ k) :
    (unitsMod3Pow k).length = 2 * 3 ^ (k - 1) := by
  have hfilter_len : ∀ l : List Nat, ∀ p : Nat → Bool,
      (l.filter p).length = l.foldl (fun acc x => acc + if p x then 1 else 0) 0 := by
    intro l p
    have aux : ∀ l : List Nat, ∀ init : Nat,
        init + (l.filter p).length = l.foldl (fun acc x => acc + if p x then 1 else 0) init := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init
        simp only [List.filter_cons, List.foldl_cons]
        cases hpx : p x
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ih init
        · simp only [↓reduceIte, List.length_cons]
          rw [← ih (init + 1)]
          omega
    have h := aux l 0
    omega
  unfold unitsMod3Pow
  rw [hfilter_len, foldl_range20d, Nat.zero_add]
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    have hsp : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    calc
      3 ^ k = 3 ^ ((k - 1) + 1) := by rw [← hsp]
      _ = 3 ^ (k - 1) * 3 := Nat.pow_succ 3 (k - 1)
      _ = 3 * 3 ^ (k - 1) := Nat.mul_comm _ 3
  rw [h3k, sumRange20d_units_count]

private theorem pow2_geom_sum_eq (N : Nat) :
    sumRange20d N (fun idx => 2 ^ (N - (idx + 1))) = 2 ^ N - 1 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hshift : sumRange20d (N + 1) (fun idx => 2 ^ (N + 1 - (idx + 1))) =
        2 ^ N + sumRange20d N (fun idx => 2 ^ (N - (idx + 1))) := by
      have aux : ∀ n (g : Nat → Nat), sumRange20d (n + 1) g = g 0 + sumRange20d n (fun i => g (i + 1)) := by
        intro n g
        induction n with
        | zero => simp [sumRange20d]
        | succ n ihn =>
          change sumRange20d (n + 1) g + g (n + 1) = g 0 + (sumRange20d n (fun i => g (i + 1)) + g (n + 1))
          rw [ihn, Nat.add_assoc]
      rw [aux]
      have h0 : N + 1 - (0 + 1) = N := by omega
      have hfn : (fun i => 2 ^ (N + 1 - (i + 1 + 1))) = (fun idx => 2 ^ (N - (idx + 1))) := by
        funext idx
        have h : N + 1 - (idx + 1 + 1) = N - (idx + 1) := by omega
        rw [h]
      rw [h0, hfn]
    rw [hshift, ih]
    have hp : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ N := one_le_pow_pos 2 N (by decide)
    omega

private theorem three_dvd_three_pow_20d (e : Nat) (he : 1 ≤ e) : 3 ∣ 3 ^ e := by
  have hsp : e = (e - 1) + 1 := (Nat.sub_add_cancel he).symm
  rw [hsp, Nat.pow_succ]
  exact ⟨3 ^ (e - 1), Nat.mul_comm _ 3⟩

/-- Constant Row-Sum Theorem Across All `(ℤ/3^kℤ)ˣ` (`∀ k ≥ 1`):
    every row of `syracMatrixMod3Pow k` has exact total mass `2 ^ (2 * 3 ^ (k - 1)) - 1`. -/
theorem syracRowSum_all_mod_three_pow (k x : Nat) (hk : 1 ≤ k) :
    sumNatVec (rowMod3Pow k x) = 2 ^ (2 * 3 ^ (k - 1)) - 1 := by
  let phi := 2 * 3 ^ (k - 1)
  let m := 3 ^ k
  unfold rowMod3Pow
  rw [sumNatVec_map20d]
  unfold unitsMod3Pow
  rw [foldl_filter_range20d, Nat.zero_add]
  have hinner : ∀ y,
      (if decide (y % 3 ≠ 0) = true then syracForwardWeightMod3Pow k x y else 0) =
      sumRange20d phi (fun idx =>
        2 ^ (phi - (idx + 1)) *
          if y % 3 ≠ 0 ∧ (3 * x + 1) % m = (y * 2 ^ (idx + 1)) % m then 1 else 0) := by
    intro y
    unfold syracForwardWeightMod3Pow
    rw [foldl_range20d, Nat.zero_add]
    by_cases hy : y % 3 ≠ 0
    · have hyb : decide (y % 3 ≠ 0) = true := decide_eq_true hy
      rw [ite_eq_left_of_eq_true _ _ (eq_true hyb)]
      simp only [eq_true hy, true_and]
      have aux : ∀ M,
          sumRange20d M (fun idx =>
            if ((3 * x + 1) % m == (y * 2 ^ (idx + 1)) % m) = true then 2 ^ (phi - (idx + 1)) else 0) =
          sumRange20d M (fun idx =>
            2 ^ (phi - (idx + 1)) * if (3 * x + 1) % m = (y * 2 ^ (idx + 1)) % m then 1 else 0) := by
        intro M
        induction M with
        | zero => rfl
        | succ M ih =>
          simp only [sumRange20d, ih]
          by_cases hcmp : (3 * x + 1) % m = (y * 2 ^ (M + 1)) % m <;> simp [hcmp]
      exact aux phi
    · have hyb : decide (y % 3 ≠ 0) = false := decide_eq_false hy
      rw [hyb]
      simp only [Bool.false_eq_true, ↓reduceIte, eq_false hy, false_and]
      have aux : ∀ M, 0 = sumRange20d M (fun _ => 0) := by
        intro M
        induction M with
        | zero => rfl
        | succ M ih => simp only [sumRange20d, ← ih, Nat.zero_add]
      exact aux phi
  have hsum_rew :
      sumRange20d m (fun y => if decide (y % 3 ≠ 0) = true then syracForwardWeightMod3Pow k x y else 0) =
      sumRange20d m (fun y =>
        sumRange20d phi (fun idx =>
          2 ^ (phi - (idx + 1)) *
            if y % 3 ≠ 0 ∧ (3 * x + 1) % m = (y * 2 ^ (idx + 1)) % m then 1 else 0)) := by
    have aux : ∀ M,
        sumRange20d M (fun y => if decide (y % 3 ≠ 0) = true then syracForwardWeightMod3Pow k x y else 0) =
        sumRange20d M (fun y =>
          sumRange20d phi (fun idx =>
            2 ^ (phi - (idx + 1)) *
              if y % 3 ≠ 0 ∧ (3 * x + 1) % m = (y * 2 ^ (idx + 1)) % m then 1 else 0)) := by
      intro M
      induction M with
      | zero => rfl
      | succ M ih =>
        simp only [sumRange20d, ih]
        exact congrArg (_ + ·) (hinner M)
    exact aux m
  rw [hsum_rew, sumRange20d_comm]
  have h2phi : 2 ^ phi % m = 1 := two_pow_phi_mod_three_pow k hk
  have hm_pos : 0 < m := one_le_pow_pos 3 k (by omega)
  have hper_idx : ∀ idx, idx < phi →
      sumRange20d m (fun y =>
        2 ^ (phi - (idx + 1)) *
          if y % 3 ≠ 0 ∧ (3 * x + 1) % m = (y * 2 ^ (idx + 1)) % m then 1 else 0) =
      2 ^ (phi - (idx + 1)) := by
    intro idx hidx
    rw [sumRange20d_mul_left]
    let a := idx + 1
    let b := phi - a
    have hab : a + b = phi := by dsimp [a, b]; omega
    let y0 := ((3 * x + 1) * 2 ^ b) % m
    have hy0_lt : y0 < m := Nat.mod_lt _ hm_pos
    have hdvd3 : 3 ∣ m := three_dvd_three_pow_20d k hk
    have hy0_3 : y0 % 3 ≠ 0 := by
      dsimp [y0]
      rw [Nat.mod_mod_of_dvd _ hdvd3, Nat.mul_mod]
      have hb3 : (3 * x + 1) % 3 = 1 := by omega
      have h2b3 := two_pow_mod_three_ne_zero_20d b
      rw [hb3, Nat.one_mul, Nat.mod_mod]
      exact h2b3
    have hy0_eq : (3 * x + 1) % m = (y0 * 2 ^ a) % m := by
      dsimp [y0]
      calc
        (3 * x + 1) % m = ((3 * x + 1) * 1) % m := by rw [Nat.mul_one]
        _ = ((3 * x + 1) * (2 ^ phi % m)) % m := by rw [h2phi]
        _ = (((3 * x + 1) % m) * (2 ^ phi % m)) % m := by rw [Nat.mul_mod, Nat.mod_mod]
        _ = ((3 * x + 1) * 2 ^ phi) % m := (Nat.mul_mod _ _ _).symm
        _ = ((3 * x + 1) * (2 ^ b * 2 ^ a)) % m := by rw [← Nat.pow_add, Nat.add_comm b a, hab]
        _ = (((3 * x + 1) * 2 ^ b) * 2 ^ a) % m := by rw [Nat.mul_assoc]
        _ = ((((3 * x + 1) * 2 ^ b) % m) * (2 ^ a % m)) % m := Nat.mul_mod _ _ _
        _ = ((((3 * x + 1) * 2 ^ b) % m % m) * (2 ^ a % m)) % m := by rw [Nat.mod_mod]
        _ = (y0 * 2 ^ a) % m := (Nat.mul_mod y0 (2 ^ a) m).symm
    have huniq_eq : ∀ y, y < m →
        ((y % 3 ≠ 0 ∧ (3 * x + 1) % m = (y * 2 ^ a) % m) ↔ (y % 3 ≠ 0 ∧ y = y0)) := by
      intro y hy
      constructor
      · intro ⟨hy3, heq⟩
        refine ⟨hy3, ?_⟩
        have hy_mod : y % m = y0 := by
          calc
            y % m = (y * 1) % m := by rw [Nat.mul_one]
            _ = (y * (2 ^ phi % m)) % m := by rw [h2phi]
            _ = ((y % m) * (2 ^ phi % m)) % m := by rw [Nat.mul_mod, Nat.mod_mod]
            _ = (y * 2 ^ phi) % m := (Nat.mul_mod _ _ _).symm
            _ = ((y * 2 ^ a) * 2 ^ b) % m := by rw [← hab, Nat.pow_add, Nat.mul_assoc]
            _ = (((y * 2 ^ a) % m) * (2 ^ b % m)) % m := Nat.mul_mod _ _ _
            _ = (((3 * x + 1) % m) * (2 ^ b % m)) % m := by rw [← heq]
            _ = ((3 * x + 1) * 2 ^ b) % m := (Nat.mul_mod _ _ _).symm
        rw [Nat.mod_eq_of_lt hy] at hy_mod
        exact hy_mod
      · intro ⟨hy3, heq⟩
        subst heq
        exact ⟨hy3, hy0_eq⟩
    have hsum_y :
        sumRange20d m (fun y => if y % 3 ≠ 0 ∧ (3 * x + 1) % m = (y * 2 ^ a) % m then 1 else 0) =
        sumRange20d m (fun y => if y % 3 ≠ 0 ∧ y = y0 then 1 else 0) := by
      have aux : ∀ M, M ≤ m →
          sumRange20d M (fun y => if y % 3 ≠ 0 ∧ (3 * x + 1) % m = (y * 2 ^ a) % m then 1 else 0) =
          sumRange20d M (fun y => if y % 3 ≠ 0 ∧ y = y0 then 1 else 0) := by
        intro M hM
        induction M with
        | zero => rfl
        | succ M ihM =>
          simp only [sumRange20d, ihM (by omega)]
          have hev := huniq_eq M (by omega)
          by_cases hcond : M % 3 ≠ 0 ∧ (3 * x + 1) % m = (M * 2 ^ a) % m
          · have hcond' := hev.mp hcond
            simp [hcond, hcond']
          · have hcond' : ¬ (M % 3 ≠ 0 ∧ M = y0) := fun h => hcond (hev.mpr h)
            simp [hcond, hcond']
      exact aux m (Nat.le_refl m)
    rw [hsum_y, sumRange20d_unique m y0 (fun y => y % 3 ≠ 0)]
    simp only [eq_true hy0_lt, eq_true hy0_3, and_self, ↓reduceIte, Nat.mul_one]
  have houter : ∀ M, M ≤ phi →
      sumRange20d M (fun idx =>
        sumRange20d m (fun y =>
          2 ^ (phi - (idx + 1)) *
            if y % 3 ≠ 0 ∧ (3 * x + 1) % m = (y * 2 ^ (idx + 1)) % m then 1 else 0)) =
      sumRange20d M (fun idx => 2 ^ (phi - (idx + 1))) := by
    intro M hM
    induction M with
    | zero => rfl
    | succ M ih => simp only [sumRange20d, ih (by omega), hper_idx M (by omega)]
  rw [houter phi (Nat.le_refl phi), pow2_geom_sum_eq]

private theorem l1DistVec81_add_gap_le (xs ys : List Nat) (hxs : ∀ a ∈ xs, 1 ≤ a) (hys : ∀ b ∈ ys, 1 ≤ b)
    (hlen : xs.length = ys.length) :
    l1DistVec81 xs ys + 2 * xs.length ≤ sumNatVec xs + sumNatVec ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [l1DistVec81, sumNatVec]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      have hx1 : 1 ≤ x := hxs x (by simp)
      have hy1 : 1 ≤ y := hys y (by simp)
      have hxs' : ∀ a ∈ xs, 1 ≤ a := fun a ha => hxs a (by simp [ha])
      have hys' : ∀ b ∈ ys, 1 ≤ b := fun b hb => hys b (by simp [hb])
      have ih' := ih ys hxs' hys' (by omega)
      simp only [l1DistVec81, List.length_cons, sumNatVec]
      by_cases hxy : x ≥ y <;> simp only [hxy, ↓reduceIte] <;> omega

/-- Universal `(ℤ/3^kℤ)ˣ` Dobrushin `ℓ¹` Contraction Theorem (`∀ k ≥ 2`):
    for EVERY `3`-adic level `k ≥ 2` and EVERY pair of residues `u, v`,
    `l1DistVec81 (rowMod3Pow k u) (rowMod3Pow k v) ≤ 2 * (2^(φ(3^k)) - 1) - 4 * 3^(k-1) < 2 * R`. -/
theorem universal_dobrushin_contraction_all_mod_three_pow (k u v : Nat) (hk : 2 ≤ k) :
    l1DistVec81 (rowMod3Pow k u) (rowMod3Pow k v) + 4 * 3 ^ (k - 1) ≤
      2 * (2 ^ (2 * 3 ^ (k - 1)) - 1) := by
  have hk1 : 1 ≤ k := by omega
  have hpos_x : ∀ a ∈ rowMod3Pow k u, 1 ≤ a := by
    intro a ha
    unfold rowMod3Pow unitsMod3Pow at ha
    rw [List.mem_map] at ha
    obtain ⟨y, hy, rfl⟩ := ha
    rw [List.mem_filter] at hy
    have hy3 : y % 3 ≠ 0 := of_decide_eq_true hy.2
    exact syracForwardWeight_pos_all_mod_three_pow k u y hk hy3
  have hpos_y : ∀ b ∈ rowMod3Pow k v, 1 ≤ b := by
    intro b hb
    unfold rowMod3Pow unitsMod3Pow at hb
    rw [List.mem_map] at hb
    obtain ⟨y, hy, rfl⟩ := hb
    rw [List.mem_filter] at hy
    have hy3 : y % 3 ≠ 0 := of_decide_eq_true hy.2
    exact syracForwardWeight_pos_all_mod_three_pow k v y hk hy3
  have hlen1 : (rowMod3Pow k u).length = 2 * 3 ^ (k - 1) := by
    unfold rowMod3Pow
    rw [List.length_map, unitsMod3Pow_length k hk1]
  have hlen2 : (rowMod3Pow k v).length = 2 * 3 ^ (k - 1) := by
    unfold rowMod3Pow
    rw [List.length_map, unitsMod3Pow_length k hk1]
  have hbound := l1DistVec81_add_gap_le (rowMod3Pow k u) (rowMod3Pow k v) hpos_x hpos_y (by omega)
  rw [hlen1, syracRowSum_all_mod_three_pow k u hk1, syracRowSum_all_mod_three_pow k v hk1] at hbound
  omega

/-- Universal `(ℤ/3^kℤ)ˣ` Exponential Total-Variation Decay (`∀ k ≥ 2`):
    across EVERY `3`-adic level `k ≥ 2`, `t` iterations of `syracMatrixMod3Pow k` contract every
    zero-sum signed measure `d` geometrically with explicit contraction factor
    `(2 * R - 4 * 3^(k-1)) / (2 * R) < 1`. -/
theorem universal_mod3pow_exponential_tv_decay (k t : Nat) (hk : 2 ≤ k) (d : List Int)
    (hd_len : d.length = 2 * 3 ^ (k - 1)) (hzero : sumInt d = 0) :
    let R := 2 ^ (2 * 3 ^ (k - 1)) - 1
    let C := 2 * R - 4 * 3 ^ (k - 1)
    C < 2 * R ∧
    2 ^ t * l1NormInt (iterMatVecMul (2 * 3 ^ (k - 1)) t (syracMatrixMod3Pow k) d) ≤
      C ^ t * l1NormInt d := by
  have hk1 : 1 ≤ k := by omega
  let m := 2 * 3 ^ (k - 1)
  let R := 2 ^ m - 1
  let C := 2 * R - 4 * 3 ^ (k - 1)
  have hm_pos : 1 ≤ 4 * 3 ^ (k - 1) := by
    have h3 : 1 ≤ 3 ^ (k - 1) := one_le_pow_pos 3 _ (by decide)
    omega
  have hR_pos : 2 * 3 ^ (k - 1) ≤ R := by
    have hm_ge : 6 ≤ m := by
      have h3 : 3 ≤ 3 ^ (k - 1) := by
        have h1 : 1 ≤ k - 1 := by omega
        calc
          3 = 3 ^ 1 := rfl
          _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by decide) h1
      omega
    have h2m_ge : 2 * m ≤ 2 ^ m := by
      clear hk1 hd_len hzero
      have aux : ∀ n, 6 ≤ n → 2 * n + 1 ≤ 2 ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ih =>
          rcases Nat.lt_or_ge n 6 with hlt | hge
          · have : n = 5 := by omega
            subst this
            decide
          · have ih' := ih hge
            rw [Nat.pow_succ]
            omega
      have h2m_step := aux m hm_ge
      have h4 : 2 * m = 4 * 3 ^ (k - 1) := by dsimp [m]; omega
      rw [h4] at h2m_step
      omega
    omega
  have hC_lt : C < 2 * R := by dsimp [C]; omega
  refine ⟨hC_lt, ?_⟩
  have hsq : (syracMatrixMod3Pow k).length = m := by
    unfold syracMatrixMod3Pow
    rw [List.length_map, unitsMod3Pow_length k hk1]
  have hW_len : ∀ r ∈ syracMatrixMod3Pow k, r.length = m := by
    intro r hr
    unfold syracMatrixMod3Pow at hr
    rw [List.mem_map] at hr
    obtain ⟨u, _, rfl⟩ := hr
    unfold rowMod3Pow
    rw [List.length_map, unitsMod3Pow_length k hk1]
  have hW_sum : ∀ r ∈ syracMatrixMod3Pow k, sumNatVec r = R := by
    intro r hr
    unfold syracMatrixMod3Pow at hr
    rw [List.mem_map] at hr
    obtain ⟨u, _, rfl⟩ := hr
    exact syracRowSum_all_mod_three_pow k u hk1
  have hC : ∀ r ∈ syracMatrixMod3Pow k, ∀ r' ∈ syracMatrixMod3Pow k,
      l1DistVec81 r r' ≤ C := by
    intro r hr r' hr'
    unfold syracMatrixMod3Pow at hr hr'
    rw [List.mem_map] at hr hr'
    obtain ⟨u, _, rfl⟩ := hr
    obtain ⟨v, _, rfl⟩ := hr'
    have hcon := universal_dobrushin_contraction_all_mod_three_pow k u v hk
    dsimp [C, R, m]
    omega
  exact dobrushin_exponential_decay m R C t (syracMatrixMod3Pow k) d hsq hd_len hW_len hW_sum hC hzero

end CollatzLean
