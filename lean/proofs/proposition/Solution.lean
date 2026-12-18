import Target

open MvPolynomial

/-!
Disproof at k = 4. The witness polynomial
P = X0^2 (X0 + X1 + X2) + X0 X1
is the counterexample of the fixed TruReTuring proof
D5/S3/StatisticalMechanics/RandomWalks/RenewalMinorantMaximalityRefutation.lean
(commit 5f1bb01d92f79c036c93b564d2a7931573620ef4, Apache License 2.0), which refutes the first
clause of Nikolov and Savov's Conjecture 3.7. The degree bound and the renewal lower bound below
are adapted from that file. Here the polynomial is checked against the restricted class:
its cumulative specializations are X0, X0 X1 and X0^2 X2 + X0 X1 - X0^2, of total degree
at most 1, 2 and 3. At the point (1/4, 1/4, 1/4) it exceeds Q4 by 1/64.
-/

/-- The counterexample polynomial in three free coordinates. -/
noncomputable def EbcfCx.P : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ 2 * (X 0 + X 1 + X 2) + X 0 * X 1

theorem EbcfCx.totalDegree_le : (EbcfCx.P).totalDegree ≤ 3 := by
  unfold EbcfCx.P
  have h01 : (X (0 : Fin 3) + X 1 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (by simp)
  have h012 : (X (0 : Fin 3) + X 1 + X 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (by simpa using h01)
  have hleft : (X (0 : Fin 3) ^ 2 * (X 0 + X 1 + X 2) :
      MvPolynomial (Fin 3) ℝ).totalDegree ≤ 3 := by
    apply (totalDegree_mul _ _).trans
    have hpow := totalDegree_pow (X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) 2
    simp only [totalDegree_X] at hpow
    omega
  have hright : (X (0 : Fin 3) * X 1 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by simp)
  exact (totalDegree_add _ _).trans (max_le hleft (hright.trans (by omega)))

/-- The renewal lower bound: if the masses lie in the simplex and `u` solves the renewal
recurrence with four step lengths, then `b ≤ u n` for every `n`. -/
theorem EbcfCx.lower_bound (x y z : ℝ) (u : ℕ → ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z ≤ 1)
    (hu0 : u 0 = 1) (hu1 : u 1 = x) (hu2 : u 2 = x ^ 2 + y)
    (hu3 : u 3 = x ^ 3 + 2 * x * y + z)
    (hrec : ∀ n, 4 ≤ n → u n = x * u (n - 1) + y * u (n - 2) + z * u (n - 3) +
      (1 - x - y - z) * u (n - 4)) :
    ∀ n, x ^ 2 * (x + y + z) + x * y ≤ u n := by
  set w := 1 - x - y - z with hwdef
  set b := x ^ 2 * (x + y + z) + x * y with hbdef
  have hw : 0 ≤ w := by rw [hwdef]; linarith
  have hx1 : x ≤ 1 := by linarith
  have hb1 : b ≤ x := by
    have cert : x - b = x * (z + (1 + x) * w) := by rw [hbdef, hwdef]; ring
    have := mul_nonneg hx (add_nonneg hz (mul_nonneg (by linarith : 0 ≤ 1 + x) hw))
    linarith
  have hb2 : b ≤ x ^ 2 + y := by
    have cert : x ^ 2 + y - b = x ^ 2 * w + y * (1 - x) := by rw [hbdef, hwdef]; ring
    have := add_nonneg (mul_nonneg (sq_nonneg x) hw) (mul_nonneg hy (by linarith : 0 ≤ 1 - x))
    linarith
  have hb3 : b ≤ x ^ 3 + 2 * x * y + z := by
    have cert : x ^ 3 + 2 * x * y + z - b = x * y * (1 - x) + z * (1 - x ^ 2) := by
      rw [hbdef]; ring
    have hsq : 0 ≤ 1 - x ^ 2 := by nlinarith
    have := add_nonneg
      (mul_nonneg (mul_nonneg hx hy) (by linarith : 0 ≤ 1 - x)) (mul_nonneg hz hsq)
    linarith
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0; rw [hu0]; exact hb1.trans hx1
    by_cases h1 : n = 1
    · subst h1; rw [hu1]; exact hb1
    by_cases h2 : n = 2
    · subst h2; rw [hu2]; exact hb2
    by_cases h3 : n = 3
    · subst h3; rw [hu3]; exact hb3
    have hn : 4 ≤ n := by omega
    rw [hrec n hn]
    have hA := mul_le_mul_of_nonneg_left (ih (n - 1) (by omega)) hx
    have hB := mul_le_mul_of_nonneg_left (ih (n - 2) (by omega)) hy
    have hC := mul_le_mul_of_nonneg_left (ih (n - 3) (by omega)) hz
    have hD := mul_le_mul_of_nonneg_left (ih (n - 4) (by omega)) hw
    have weights : x * b + y * b + z * b + w * b = b := by rw [hwdef]; ring
    linarith

theorem EbcfCx.deg_of_eq {Q R : MvPolynomial (Fin 3) ℝ} {d : ℕ} (h : Q = R)
    (hR : R.totalDegree ≤ d) : Q.totalDegree ≤ d := h ▸ hR

theorem EbcfCx.deg_three :
    (X 0 ^ 2 * X 2 + X 0 * X 1 - X 0 ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 3 := by
  have hsq : (X (0 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 := by
    have := totalDegree_pow (X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) 2
    simp only [totalDegree_X] at this
    omega
  have ha : (X (0 : Fin 3) ^ 2 * X 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 3 := by
    apply (totalDegree_mul _ _).trans
    simp only [totalDegree_X]
    omega
  have hb : (X (0 : Fin 3) * X 1 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 3 :=
    (totalDegree_mul _ _).trans (by simp)
  apply (totalDegree_sub _ _).trans
  exact max_le ((totalDegree_add _ _).trans (max_le ha hb)) (hsq.trans (by omega))

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨-, hmax⟩ := h 4 (by norm_num)
  have key := hmax EbcfCx.P ?_ (fun _ => 1 / 4) ?_
  · revert key
    simp [EbcfCx.P, Finset.prod, Fin.sum_univ_succ]
    norm_num
  · refine ⟨EbcfCx.totalDegree_le, ?_, ?_⟩
    · show ∀ p : Fin 3 → ℝ, ((∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ 1) →
        ∀ u : ℕ → ℝ, (u 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n → u n = ∑ i : Fin (min n 4),
          (if hi : (i : ℕ) < 3 then p ⟨i, hi⟩ else if (i : ℕ) + 1 = 4 then 1 - ∑ j, p j else 0) *
            u (n - ((i : ℕ) + 1))) →
        ∀ n : ℕ, 1 ≤ n → eval p EbcfCx.P ≤ u n
      intro p hp u hu n _
      obtain ⟨hp0, hps⟩ := hp
      obtain ⟨hu0, hrec⟩ := hu
      have hr : ∀ n : ℕ, 1 ≤ n → u n = ∑ i ∈ Finset.range (min n 4),
          (if hi : i < 3 then p ⟨i, hi⟩ else if i + 1 = 4 then 1 - ∑ j, p j else 0) *
            u (n - (i + 1)) := by
        intro n hn
        rw [hrec n hn]
        exact Fin.sum_univ_eq_sum_range (fun i => (if hi : i < 3 then p ⟨i, hi⟩
          else if i + 1 = 4 then 1 - ∑ j, p j else 0) * u (n - (i + 1))) _
      have hs3 : ∑ j, p j = p 0 + p 1 + p 2 := Fin.sum_univ_three p
      have hu1 : u 1 = p 0 := by
        rw [hr 1 le_rfl]
        simp [hu0]
      have hu2 : u 2 = p 0 ^ 2 + p 1 := by
        rw [hr 2 (by norm_num)]
        simp [Finset.sum_range_succ, hu0, hu1]
        ring
      have hu3 : u 3 = p 0 ^ 3 + 2 * p 0 * p 1 + p 2 := by
        rw [hr 3 (by norm_num)]
        simp [Finset.sum_range_succ, hu0, hu1, hu2]
        ring
      have hr4 : ∀ m, 4 ≤ m → u m = p 0 * u (m - 1) + p 1 * u (m - 2) + p 2 * u (m - 3) +
          (1 - p 0 - p 1 - p 2) * u (m - 4) := by
        intro m hm
        rw [hr m (by omega), min_eq_right hm]
        simp [Finset.sum_range_succ, hs3]
        exact Or.inl (by ring)
      have heval : eval p EbcfCx.P = p 0 ^ 2 * (p 0 + p 1 + p 2) + p 0 * p 1 := by
        simp [EbcfCx.P]
      rw [heval]
      exact EbcfCx.lower_bound (p 0) (p 1) (p 2) u (hp0 0) (hp0 1) (hp0 2) (hs3 ▸ hps)
        hu0 hu1 hu2 hu3 hr4 n
    · intro j hj1 hj3
      have hj : j ≤ 3 := hj3
      interval_cases j
      · simp [EbcfCx.P]
        exact EbcfCx.deg_of_eq (R := X 0) (by ring) (by simp)
      · simp [EbcfCx.P]
        exact EbcfCx.deg_of_eq (R := X 0 * X 1) (by ring)
          ((totalDegree_mul _ _).trans (by simp))
      · simp [EbcfCx.P]
        exact EbcfCx.deg_of_eq (R := X 0 ^ 2 * X 2 + X 0 * X 1 - X 0 ^ 2) (by ring)
          EbcfCx.deg_three
  · show (∀ _i : Fin 3, (0 : ℝ) ≤ 1 / 4) ∧ ∑ _i : Fin 3, (1 / 4 : ℝ) ≤ 1
    norm_num
