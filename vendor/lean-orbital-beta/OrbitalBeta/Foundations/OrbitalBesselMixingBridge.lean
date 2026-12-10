module

public import OrbitalBeta.Foundations.OrbitalBesselRepresentation
public import OrbitalBeta.Foundations.SymmetricDunklTransform
public import OrbitalBeta.Boundary.JointDiagonalInjectivity
public import OrbitalBeta.Boundary.JointDiagonalCharacteristic

/-! Actual mixed finite orbital diagonal characteristic functions are the
chamber Bessel integral transforms. This identifies the remaining inversion
obligation exactly; it does not prove chamber-transform injectivity. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators BoundedContinuousFunction
namespace OrbitalBeta.Foundations
open Draft

/-- The actual imaginary Bessel test restricted to the signed weak chamber. -/
def chamberBesselImaginaryTest (t : PositiveTheta) (k : ℕ) (x : Fin (k+1) → ℝ) :
    Row (k+1) →ᵇ ℂ :=
  (symmetricDunklImaginaryTest t.val t.property.le x).compContinuous
    ⟨Subtype.val, continuous_subtype_val⟩

/-- The actual chamber transform on arbitrary top-row probability measures. -/
def chamberBesselTransform (t : PositiveTheta) (k : ℕ)
    (μ : ProbabilityMeasure (Row (k+1))) (x : Fin (k+1) → ℝ) : ℂ :=
  ∫ b, chamberBesselImaginaryTest t k x b ∂(μ : Measure (Row (k+1)))

theorem chamberBesselTransform_eq_integral (t : PositiveTheta) (k : ℕ)
    (μ : ProbabilityMeasure (Row (k+1))) (x : Fin (k+1) → ℝ) :
    chamberBesselTransform t k μ x =
      ∫ b, symmetricDunklTaylorSum t.val t.property.le b.val
        (fun i => Complex.I * (x i : ℂ)) ∂(μ : Measure (Row (k+1))) := rfl

theorem integrable_chamberBesselImaginaryTest (t : PositiveTheta) (k : ℕ)
    (μ : ProbabilityMeasure (Row (k+1))) (x : Fin (k+1) → ℝ) :
    Integrable (chamberBesselImaginaryTest t k x) (μ : Measure (Row (k+1))) :=
  (chamberBesselImaginaryTest t k x).integrable _

/-- The genuine bounded characteristic test is exactly the imaginary-axis
finite diagonal exponential, on every finite prefix. -/
theorem probCharDual_prefixDiagonal_eq_integrand (k : ℕ) (x : Fin (k+1) → ℝ)
    (p : OrbitalPrefix (k+1)) :
    BoundedContinuousFunction.probCharDual (OrbitalBeta.jointDiagonalLinearForm x)
      (prefixDiagonalVector k p) =
        finiteJointDiagonalIntegrand le_rfl (imaginaryCoordinates x) p := by
  rw [BoundedContinuousFunction.probCharDual_apply, OrbitalBeta.jointDiagonalLinearForm_apply]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, finiteJointDiagonalIntegrand,
    imaginaryCoordinates, prefixDiagonalVector, Fin.castLE_refl]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Kernel Fubini for the actual bounded prefix characteristic test, followed
by the proved orbital representation. No envelope or integrability premise is
passed in: bounded continuity supplies actual integrability for arbitrary μ. -/
theorem jointDiagonalFourier_mixed_eq_chamberBesselTransform
    (t : PositiveTheta) (k : ℕ) (μ : ProbabilityMeasure (Row (k+1)))
    (x : Fin (k+1) → ℝ) :
    OrbitalBeta.jointDiagonalFourier
      (OrbitalBeta.finiteOrbitalJointDiagonalLaw t k (μ : Measure (Row (k+1)))) x =
        chamberBesselTransform t k μ x := by
  let g : OrbitalPrefix (k+1) →ᵇ ℂ :=
    (BoundedContinuousFunction.probCharDual (OrbitalBeta.jointDiagonalLinearForm x)).compContinuous
      ⟨prefixDiagonalVector k, continuous_prefixDiagonalVector k⟩
  have hcomp : (∫ p, g p ∂orbitalBetaPrefixMeasure (.finite t) k (μ : Measure (Row (k+1)))) =
      ∫ b, ∫ p, g p ∂orbitalBetaPrefix (.finite t) k b ∂(μ : Measure (Row (k+1))) := by
    change (∫ p, g p ∂(orbitalBetaPrefix (.finite t) k ∘ₘ (μ : Measure (Row (k+1))))) = _
    rw [Measure.comp_eq_comp_const_apply]
    exact Kernel.integral_comp (g.integrable _)
  rw [OrbitalBeta.jointDiagonalFourier, OrbitalBeta.finiteOrbitalJointDiagonalLaw,
    charFunDual, integral_map (measurable_prefixDiagonalVector k).aemeasurable
      (BoundedContinuousFunction.probCharDual (OrbitalBeta.jointDiagonalLinearForm x)).continuous.aestronglyMeasurable]
  change (∫ p, g p ∂orbitalBetaPrefixMeasure (.finite t) k (μ : Measure (Row (k+1)))) = _
  rw [hcomp, chamberBesselTransform_eq_integral]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun b => by
    calc
      _ = finiteJointDiagonalLaplace t k (k+1) b le_rfl (imaginaryCoordinates x) := by
        unfold finiteJointDiagonalLaplace
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun p => probCharDual_prefixDiagonal_eq_integrand k x p
      _ = _ := finiteJointDiagonalLaplace_eq_symmetricDunklTaylorSum t k b _

/-- The same actual mixture identity for an arbitrary continuous real dual
linear form, on the existing finite Pi normed space. -/
theorem charFunDual_mixed_eq_chamberBesselTransform
    (t : PositiveTheta) (k : ℕ) (μ : ProbabilityMeasure (Row (k+1)))
    (L : StrongDual ℝ (Fin (k+1) → ℝ)) :
    charFunDual (OrbitalBeta.finiteOrbitalJointDiagonalLaw t k (μ : Measure (Row (k+1)))) L =
      chamberBesselTransform t k μ (fun i => L (Pi.single i 1)) := by
  simpa only [OrbitalBeta.jointDiagonalFourier, OrbitalBeta.jointDiagonalLinearForm_coefficients] using
    jointDiagonalFourier_mixed_eq_chamberBesselTransform t k μ (fun i => L (Pi.single i 1))

end OrbitalBeta.Foundations

namespace OrbitalBeta
open Draft Foundations

/-- The exact remaining Bessel inversion obligation on ALL probability
measures on the signed weak chamber. This is a proposition, not a provider. -/
def FiniteChamberBesselTransformInjective (t : PositiveTheta) : Prop :=
  ∀ (k : ℕ) (μ ν : ProbabilityMeasure (Row (k+1))),
    chamberBesselTransform t k μ = chamberBesselTransform t k ν → μ = ν

/-- Exact equivalence of the original finite orbital diagonal transform
input and chamber Bessel-transform injectivity. Only the dual-coordinate
parametrization and actual mixed-transform identity are used; neither
injectivity assertion is proved here. -/
theorem finiteOrbitalDiagonalTransformInjective_iff_chamberBessel (t : PositiveTheta) :
    FiniteOrbitalDiagonalTransformInjective t ↔ FiniteChamberBesselTransformInjective t := by
  constructor
  · intro h k μ ν heq
    apply h k μ ν
    funext L
    rw [← jointDiagonalLinearForm_coefficients L]
    change jointDiagonalFourier (finiteOrbitalJointDiagonalLaw t k (μ : Measure (Row (k+1)))) _ =
      jointDiagonalFourier (finiteOrbitalJointDiagonalLaw t k (ν : Measure (Row (k+1)))) _
    rw [jointDiagonalFourier_mixed_eq_chamberBesselTransform,
      jointDiagonalFourier_mixed_eq_chamberBesselTransform, heq]
  · intro h k μ ν heq
    apply h k μ ν
    funext x
    rw [← jointDiagonalFourier_mixed_eq_chamberBesselTransform,
      ← jointDiagonalFourier_mixed_eq_chamberBesselTransform]
    exact congrFun heq (jointDiagonalLinearForm x)

end OrbitalBeta
