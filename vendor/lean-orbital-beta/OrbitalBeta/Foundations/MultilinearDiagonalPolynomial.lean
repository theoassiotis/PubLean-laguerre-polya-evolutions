module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Complex.Basic

/-! A concrete homogeneous polynomial for the diagonal of an arbitrary
continuous complex multilinear form on a finite complex coordinate space.
The finite basis expansion is proved directly. No symmetry, abstract
representation theorem, or holomorphic-to-analytic converse is assumed. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators Classical
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ]

/-- The actual finite-basis polynomial of the diagonal. The sum ranges over
all choices of a coordinate in each slot; repeated coordinates are retained. -/
def multilinearDiagonalPolynomial {n : ℕ}
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ) : MvPolynomial σ ℂ := by
  classical
  exact ∑ f : Fin n → σ,
    C (T (fun k => Pi.single (f k) 1)) * ∏ k : Fin n, X (f k)

/-- Expand every slot of the actual multilinear form in the coordinate basis.
This identity includes the empty slot family and empty variable type. -/
theorem multilinear_diagonal_eq_basis_sum {n : ℕ}
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ) (z : σ → ℂ) :
    T (fun _ => z) =
      ∑ f : Fin n → σ, (∏ k : Fin n, z (f k)) * T (fun k => Pi.single (f k) 1) := by
  classical
  have hz : z = ∑ i : σ, z i • Pi.single i (1 : ℂ) := by
    funext j
    simp [Pi.single_apply]
  calc
    _ = T (fun _ : Fin n => ∑ i : σ, z i • Pi.single i (1 : ℂ)) := by rw [← hz]
    _ = ∑ f : Fin n → σ, T (fun k => z (f k) • Pi.single (f k) (1 : ℂ)) :=
      T.map_sum (fun _k i => z i • Pi.single i (1 : ℂ))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      simpa only [smul_eq_mul] using
        T.map_smul_univ (fun k => z (f k)) (fun k => Pi.single (f k) (1 : ℂ))

/-- Evaluation of the constructed polynomial is the actual multilinear
diagonal, rather than an assumed representation. -/
theorem eval_multilinearDiagonalPolynomial {n : ℕ}
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ) (z : σ → ℂ) :
    eval z (multilinearDiagonalPolynomial T) = T (fun _ => z) := by
  classical
  rw [multilinearDiagonalPolynomial, multilinear_diagonal_eq_basis_sum T z]
  simp only [map_sum, map_mul, eval_C, map_prod, eval_X]
  apply Finset.sum_congr rfl
  intro f _
  exact mul_comm _ _

/-- Every basis term has exact degree n; zero forms also satisfy this
homogeneous predicate, without a nonzero or positive-degree hypothesis. -/
theorem multilinearDiagonalPolynomial_isHomogeneous {n : ℕ}
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ) :
    (multilinearDiagonalPolynomial T).IsHomogeneous n := by
  classical
  unfold multilinearDiagonalPolynomial
  apply IsHomogeneous.sum
  intro f _
  have hprod : (∏ k : Fin n, (X (f k) : MvPolynomial σ ℂ)).IsHomogeneous n := by
    simpa using IsHomogeneous.prod Finset.univ
      (fun k : Fin n => (X (f k) : MvPolynomial σ ℂ)) (fun _ => 1)
      (fun k _ => isHomogeneous_X ℂ (f k))
  exact hprod.C_mul _

/-- A constructed witness for the exact homogeneous polynomial diagonal. -/
theorem exists_homogeneous_polynomial_multilinear_diagonal {n : ℕ}
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ) :
    ∃ p : MvPolynomial σ ℂ, p.IsHomogeneous n ∧ ∀ z, eval z p = T (fun _ => z) :=
  ⟨multilinearDiagonalPolynomial T, multilinearDiagonalPolynomial_isHomogeneous T,
    eval_multilinearDiagonalPolynomial T⟩

end OrbitalBeta.Foundations
