module

public import OrbitalBeta.Foundations.DunklSymmetricCommutator

/-! Actual permutation covariance of polynomial Dunkl action and preservation
of native symmetric polynomials by the power-sum and radial operators.
No symmetric submodule is redefined here. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

section Generic
variable {R : Type*} [CommRing R] [IsDomain R]

/-- The actual polynomial Dunkl action is covariant under variable permutations. -/
theorem dunklAction_rename (κ : R) (e : Equiv.Perm σ) (p q : MvPolynomial σ R) :
    rename e (dunklAction κ p q) = dunklAction κ (rename e p) (rename e q) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C c => simp [Algebra.algebraMap_eq_smul_one]
  | add p r hp hr => simp only [map_add, LinearMap.add_apply, hp, hr]
  | mul_X p i hp =>
    rw [dunklAction_mul_apply, dunklAction_X, hp, map_mul, rename_X,
      dunklAction_mul_apply, dunklAction_X, dunklPolynomial_rename]

/-- Symmetric operator polynomials preserve symmetric input polynomials. -/
theorem dunklAction_preserves_isSymmetric (κ : R) (p q : MvPolynomial σ R)
    (hp : p.IsSymmetric) (hq : q.IsSymmetric) : (dunklAction κ p q).IsSymmetric := by
  intro e
  rw [dunklAction_rename, hp e, hq e]

end Generic

/-- Every actual power-sum operator preserves native symmetry, at arbitrary
real coupling and including index zero. -/
theorem dunklPowerSumOperator_preserves_isSymmetric (κ : ℝ) (k : ℕ)
    (p : MvPolynomial σ ℝ) (hp : p.IsSymmetric) :
    (dunklPowerSumOperator κ k p).IsSymmetric := by
  rw [dunklPowerSumOperator_eq_action]
  exact dunklAction_preserves_isSymmetric κ _ p (psum_isSymmetric _ _ _) hp

/-- Actual radial operator covariance, proved by reindexing the genuine sum. -/
theorem dunklRadialOperator_rename (κ : ℝ) (e : Equiv.Perm σ) (p : MvPolynomial σ ℝ) :
    rename e (dunklRadialOperator κ p) = dunklRadialOperator κ (rename e p) := by
  simp only [dunklRadialOperator_apply, map_sum, map_mul, rename_X,
    ← dunklPolynomial_rename]
  exact Equiv.sum_comp e (fun j => X j*dunklPolynomial κ j (dunklPolynomial κ j (rename e p)))

/-- The actual radial operator preserves native symmetric polynomials at
arbitrary real coupling, including empty variable types. -/
theorem dunklRadialOperator_preserves_isSymmetric (κ : ℝ)
    (p : MvPolynomial σ ℝ) (hp : p.IsSymmetric) : (dunklRadialOperator κ p).IsSymmetric := by
  intro e
  rw [dunklRadialOperator_rename, hp e]

end OrbitalBeta.Foundations
