import Mathlib

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    let inSimplex := fun (p : Fin (k - 1) → ℝ) =>
      (∀ i, 0 ≤ p i) ∧ Finset.sum Finset.univ p ≤ 1
    let stepMass := fun (p : Fin (k - 1) → ℝ) (i : ℕ) =>
      if hi : i < k - 1 then p ⟨i, hi⟩
      else if i + 1 = k then 1 - Finset.sum Finset.univ p else 0
    let renewalLaw := fun (p : Fin (k - 1) → ℝ) (u : ℕ → ℝ) =>
      u 0 = 1 ∧
        ∀ n : ℕ, 1 ≤ n →
          u n = Finset.sum (Finset.univ : Finset (Fin (min n k))) (fun i =>
            stepMass p i.val * u (n - (i.val + 1)))
    let restrictedPolynomial := fun (P : MvPolynomial (Fin (k - 1)) ℝ) (j : ℕ) =>
      let cumulative : Fin (k - 1) → MvPolynomial (Fin (k - 1)) ℝ :=
        fun i => if i.val < j then MvPolynomial.X i else 1
      MvPolynomial.eval₂Hom (MvPolynomial.C : ℝ →+* MvPolynomial (Fin (k - 1)) ℝ)
        (fun i =>
          cumulative i -
            (if 0 < i.val then
              cumulative ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩
            else 0)) P
    let inRestrictedClass := fun (P : MvPolynomial (Fin (k - 1)) ℝ) =>
      P.totalDegree ≤ k - 1 ∧
        (∀ p, inSimplex p → ∀ u, renewalLaw p u →
          ∀ n : ℕ, 1 ≤ n → MvPolynomial.eval p P ≤ u n) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ k - 1 → (restrictedPolynomial P j).totalDegree ≤ j)
    let Q : MvPolynomial (Fin (k - 1)) ℝ :=
      Finset.prod (Finset.univ : Finset (Fin (k - 1))) (fun j =>
        Finset.sum (Finset.univ : Finset (Fin (k - 1))) (fun i =>
          if i ≤ j then MvPolynomial.X i else 0))
    inRestrictedClass Q ∧
      ∀ (P : MvPolynomial (Fin (k - 1)) ℝ), inRestrictedClass P →
        ∀ p, inSimplex p → MvPolynomial.eval p P ≤ MvPolynomial.eval p Q
