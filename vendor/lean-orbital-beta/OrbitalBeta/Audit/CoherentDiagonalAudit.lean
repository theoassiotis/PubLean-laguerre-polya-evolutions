module

public import OrbitalBeta.Boundary.CoherentDiagonalMixtures

/-! Individual scalar laws for every finite-positive coherent law. -/
@[expose] public section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta.Audit
open Draft Foundations

example (t : PositiveTheta) (M : Law)
    (hM : Coherent (OrbitalBeta.dixonAnderson (.finite t)) M) (k : ℕ) :
    Measure.map (fun a : Draft.Array => diagonal a k) (M : Measure Draft.Array) =
      finiteDiagonalKernel t ∘ₘ Measure.map ovBoundary (M : Measure Draft.Array) :=
  OrbitalBeta.coherent_finite_diagonalLaw_eq_mixture t M hM k

#print axioms OrbitalBeta.coherent_tailConditionalArrayLaw_diagonalLaw_ae
#print axioms OrbitalBeta.coherent_finite_diagonalLaw_eq_mixture
#print axioms OrbitalBeta.coherent_finite_diagonalLaw_eq
#print axioms OrbitalBeta.extremal_finite_diagonalLaw_eq

end OrbitalBeta.Audit
