module

public import OrbitalBeta.Foundations.DunklGradedPairing
public import OrbitalBeta.Foundations.DunklTaylor

/-! Actual homogeneous terms of the constructed finite-degree Dunkl Taylor
polynomials, their stable components, and their exact joint recurrence. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {R σ : Type*} [CommRing R] [IsDomain R] [Fintype σ] [DecidableEq σ]

omit [IsDomain R] [Fintype σ] [DecidableEq σ] in
lemma pderiv_homogeneousComponent (i : σ) (n : ℕ) (p : MvPolynomial σ R) :
    pderiv i (homogeneousComponent (n+1) p) = homogeneousComponent n (pderiv i p) := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_pderiv, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_pderiv]
  simp only [map_add, Finsupp.degree_single]
  by_cases hd : d.degree = n
  · simp [hd]
  · simp [hd]

/-- Homogeneous projection commutes with the actual Dunkl operator with its degree shift. -/
theorem dunklPolynomial_homogeneousComponent (κ : R) (i : σ) (n : ℕ)
    (p : MvPolynomial σ R) :
    dunklPolynomial κ i (homogeneousComponent (n+1) p) =
      homogeneousComponent n (dunklPolynomial κ i p) := by
  simp only [dunklPolynomial_apply, pderiv_homogeneousComponent,
    swapDividedDifference_homogeneousComponent, map_add,
    homogeneousComponent_C_mul, map_sum]

/-- A homogeneous test sees only the matching homogeneous component in the right argument. -/
theorem dunklPairing_homogeneousComponent_right (κ : R) (m : ℕ)
    (p q : MvPolynomial σ R) (hp : p.IsHomogeneous m) :
    dunklPairing κ p (homogeneousComponent m q) = dunklPairing κ p q := by
  symm
  calc
    _ = dunklPairing κ p (∑ k ∈ Finset.range (q.totalDegree+1), homogeneousComponent k q) :=
      congrArg (dunklPairing κ p) (sum_homogeneousComponent q).symm
    _ = ∑ k ∈ Finset.range (q.totalDegree+1), dunklPairing κ p (homogeneousComponent k q) :=
      dunklPairing_sum_right κ _ p _
    _ = _ := by
      apply Finset.sum_eq_single m
      · intro k _ hkm
        exact dunklPairing_eq_zero_of_isHomogeneous_of_ne (R := R) κ m k p
          (homogeneousComponent k q) hp (homogeneousComponent_isHomogeneous k q) (Ne.symm hkm)
      · intro hm
        have ht : q.totalDegree < m := by
          simp only [Finset.mem_range, not_lt] at hm
          omega
        rw [homogeneousComponent_eq_zero m q ht, dunklPairing_zero_right]

section Real

/-- The actual homogeneous Taylor term, extracted from the constructed representer. -/
def dunklHomogeneousTaylor (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (n : ℕ) :
    MvPolynomial σ ℝ := homogeneousComponent n (dunklTaylorPolynomial κ hκ a n)

theorem dunklHomogeneousTaylor_isHomogeneous (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) : (dunklHomogeneousTaylor κ hκ a n).IsHomogeneous n :=
  homogeneousComponent_isHomogeneous n _

@[simp] theorem dunklHomogeneousTaylor_zero (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) : dunklHomogeneousTaylor κ hκ a 0 = 1 := by
  simp [dunklHomogeneousTaylor]

/-- The actual homogeneous terms satisfy the joint Dunkl recurrence. -/
theorem dunklPolynomial_dunklHomogeneousTaylor (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) (i : σ) :
    dunklPolynomial κ i (dunklHomogeneousTaylor κ hκ a (n+1)) =
      a i • dunklHomogeneousTaylor κ hκ a n := by
  simp only [dunklHomogeneousTaylor, dunklPolynomial_homogeneousComponent,
    dunklPolynomial_dunklTaylorPolynomial, map_smul]

/-- Every sufficiently large finite representer has the same exact homogeneous component. -/
theorem homogeneousComponent_dunklTaylorPolynomial_stable (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (m n : ℕ) (hmn : m ≤ n) :
    homogeneousComponent m (dunklTaylorPolynomial κ hκ a n) =
      dunklHomogeneousTaylor κ hκ a m := by
  induction m generalizing n with
  | zero => simp [homogeneousComponent_zero]
  | succ m ih =>
      cases n with
      | zero => omega
      | succ n =>
          apply dunklPolynomial_eq_of_derivatives_eq κ hκ
          · intro i
            rw [dunklPolynomial_homogeneousComponent, dunklPolynomial_dunklTaylorPolynomial,
              map_smul, dunklPolynomial_dunklHomogeneousTaylor, ih n (by omega)]
          · simp [dunklHomogeneousTaylor, coeff_homogeneousComponent]

/-- The homogeneous Taylor term represents evaluation on the matching homogeneous space. -/
theorem dunklPairing_dunklHomogeneousTaylor (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) (p : MvPolynomial σ ℝ) (hp : p.IsHomogeneous n) :
    dunklPairing κ p (dunklHomogeneousTaylor κ hκ a n) = eval a p := by
  rw [dunklHomogeneousTaylor, dunklPairing_homogeneousComponent_right κ n _ _ hp]
  exact dunklPairing_dunklTaylorPolynomial κ hκ a n p hp.totalDegree_le

/-- Each finite Taylor representer is exactly the sum of its stable homogeneous terms. -/
theorem dunklTaylorPolynomial_eq_sum_homogeneous (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) :
    dunklTaylorPolynomial κ hκ a n =
      ∑ k ∈ Finset.range (n+1), dunklHomogeneousTaylor κ hκ a k := by
  let Q := dunklTaylorPolynomial κ hκ a n
  have hd : Q.totalDegree ≤ n := dunklTaylorPolynomial_totalDegree_le κ hκ a n
  have he : (∑ k ∈ Finset.range (Q.totalDegree+1), homogeneousComponent k Q) =
      ∑ k ∈ Finset.range (n+1), homogeneousComponent k Q := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    apply homogeneousComponent_eq_zero k Q
    simp only [Finset.mem_range, not_lt] at hk
    omega
  calc
    _ = ∑ k ∈ Finset.range (n+1), homogeneousComponent k Q :=
      (sum_homogeneousComponent Q).symm.trans he
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      exact homogeneousComponent_dunklTaylorPolynomial_stable κ hκ a k n
        (by simp only [Finset.mem_range] at hk; omega)

/-- Euler form of the actual homogeneous joint recurrence. -/
theorem dunklHomogeneousTaylor_euler (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) :
    (∑ i : σ, X i*dunklPolynomial κ i (dunklHomogeneousTaylor κ hκ a (n+1))) =
      (∑ i : σ, C (a i)*X i)*dunklHomogeneousTaylor κ hκ a n := by
  simp_rw [dunklPolynomial_dunklHomogeneousTaylor, MvPolynomial.smul_eq_C_mul,
    ← mul_assoc, mul_comm (X _) (C _), ← Finset.sum_mul]

end Real
end OrbitalBeta.Foundations
