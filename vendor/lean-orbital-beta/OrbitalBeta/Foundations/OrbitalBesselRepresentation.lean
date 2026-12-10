module

public import OrbitalBeta.Foundations.OrbitalBesselRealRepresentation
public import OrbitalBeta.Foundations.EntireRealSliceUniqueness
public import OrbitalBeta.Foundations.FiniteJointLaplaceAnalytic
public import OrbitalBeta.Foundations.SymmetricDunklComplexSpectralKernel

/-! Actual general finite orbital/Bessel representation. The real-argument
identity is extended to every complex vector by the scalar identity theorem
one coordinate at a time. Weak decreasing rows include all repeated entries.
Source: arXiv:1905.08684v2, Proposition6.6, theta=beta/2. -/
@[expose] public section
noncomputable section
open MvPolynomial
namespace OrbitalBeta.Foundations
open Draft

theorem finiteJointDiagonalLaplace_eq_symmetricDunklTaylorSum
    (t : PositiveTheta) (n : ℕ) (b : Row (n+1)) (z : Fin (n+1) → ℂ) :
    finiteJointDiagonalLaplace t n (n+1) b le_rfl z =
      symmetricDunklTaylorSum t.val t.property.le b.val z := by
  have hreal (a : Fin (n+1) → ℝ) :
      finiteJointDiagonalLaplace t n (n+1) b le_rfl (fun i => (a i : ℂ)) =
        symmetricDunklTaylorSum t.val t.property.le b.val (fun i => (a i : ℂ)) := by
    rw [finiteJointDiagonalLaplace_real_eq_symmetricDunklTaylorSum t n b a]
    exact symmetricDunklTaylorSum_real_eval_swap t.val t.property.le a b.val
  exact congrFun (differentiable_eq_of_eq_on_real_slice
    (finiteJointDiagonalLaplace t n (n+1) b le_rfl)
    (symmetricDunklTaylorSum t.val t.property.le b.val)
    (differentiable_finiteJointDiagonalLaplace t n (n+1) b le_rfl)
    (differentiable_symmetricDunklTaylorSum t.val t.property.le b.val) hreal) z

theorem finiteJointDiagonalLaplace_eq_symmetricDunklComplexSpectralKernel
    (t : PositiveTheta) (n : ℕ) (b : Row (n+1)) (z : Fin (n+1) → ℂ) :
    finiteJointDiagonalLaplace t n (n+1) b le_rfl z =
      symmetricDunklComplexSpectralKernel t.val t.property.le (fun i => (b.val i : ℂ)) z := by
  rw [symmetricDunklComplexSpectralKernel_of_real]
  exact finiteJointDiagonalLaplace_eq_symmetricDunklTaylorSum t n b z

end OrbitalBeta.Foundations
