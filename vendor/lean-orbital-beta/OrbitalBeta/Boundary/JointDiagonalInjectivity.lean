module

public import OrbitalBeta.Boundary.JointDiagonalClassification
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Coherent joint-diagonal injectivity reduces to finite orbital diagonal
mixture inversion. The finite inversion input is explicit. Ordinary Fourier
uniqueness only identifies diagonal-vector laws; it does not itself invert
the orbital mixture or supply a Dunkl-transform inversion theorem. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
namespace OrbitalBeta
open Draft Foundations

/-- The actual law of the entire diagonal vector in a finite orbital
prefix, with its top row mixed by the supplied measure. -/
def finiteOrbitalJointDiagonalLaw (t : PositiveTheta) (k : ℕ)
    (μ : Measure (Row (k+1))) : Measure (Fin (k+1) → ℝ) :=
  Measure.map (prefixDiagonalVector k) (orbitalBetaPrefixMeasure (.finite t) k μ)

instance finiteOrbitalJointDiagonalLaw_isProbabilityMeasure
    (t : PositiveTheta) (k : ℕ) (μ : Measure (Row (k+1))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (finiteOrbitalJointDiagonalLaw t k μ) := by
  unfold finiteOrbitalJointDiagonalLaw
  infer_instance

/-- The finite-rank orbital/Bessel inversion obligation on arbitrary
top-row probability measures. This is not a supplied theorem or instance. -/
def FiniteOrbitalDiagonalMixingInjective (t : PositiveTheta) : Prop :=
  ∀ (k : ℕ) (μ ν : ProbabilityMeasure (Row (k+1))),
    finiteOrbitalJointDiagonalLaw t k (μ : Measure (Row (k+1))) =
      finiteOrbitalJointDiagonalLaw t k (ν : Measure (Row (k+1))) → μ = ν

/-- The same finite inversion obligation stated through the ordinary
multivariate characteristic functions of the actual mixed diagonal laws. -/
def FiniteOrbitalDiagonalTransformInjective (t : PositiveTheta) : Prop :=
  ∀ (k : ℕ) (μ ν : ProbabilityMeasure (Row (k+1))),
    charFunDual (finiteOrbitalJointDiagonalLaw t k (μ : Measure (Row (k+1)))) =
      charFunDual (finiteOrbitalJointDiagonalLaw t k (ν : Measure (Row (k+1)))) → μ = ν

/-- Finite ordinary Fourier uniqueness equates the two exact formulations
of the remaining orbital inversion input. -/
theorem finiteOrbitalDiagonalMixingInjective_iff_transform (t : PositiveTheta) :
    FiniteOrbitalDiagonalMixingInjective t ↔ FiniteOrbitalDiagonalTransformInjective t := by
  constructor
  · intro h k μ ν heq
    exact h k μ ν (Measure.ext_of_charFunDual heq)
  · intro h k μ ν heq
    exact h k μ ν (congrArg charFunDual heq)

/-- The actual coherent prefix factorization supplies the mixed finite
diagonal law from the row marginal, with no factorization premise left over. -/
theorem finiteOrbitalJointDiagonalLaw_rowMarginal_eq (t : PositiveTheta)
    (M : Draft.Law) (hM : Coherent (dixonAnderson (.finite t)) M) (k : ℕ) :
    finiteOrbitalJointDiagonalLaw t k
      (lawRowMarginals M k : Measure (Row (k+1))) =
      Measure.map (initialCoordinates k) (diagonalLaw M) := by
  have hprefix := coherent_prefix_marginal (dixonAnderson (.finite t)) M hM k
  change Measure.map (prefixDiagonalVector k)
    (prefixMarginal (dixonAnderson (.finite t)) (lawRowMarginals M) k) = _
  rw [← hprefix, Measure.map_map (measurable_prefixDiagonalVector k) (measurable_arrayPrefix k),
    map_initialCoordinates_diagonalLaw]
  congr 1
  funext a
  exact prefixDiagonalVector_arrayPrefix k a

/-- Finite inversion at every rank and the actual coherent prefix
factorization imply injectivity of the WHOLE joint diagonal law on coherent
array laws. No pure classification, Bessel asymptotics or mixture injectivity
is assumed in this ordinary conditional reduction. -/
theorem coherentJointDiagonalInjective_of_finiteOrbitalDiagonalMixingInjective
    (t : PositiveTheta) (hfinite : FiniteOrbitalDiagonalMixingInjective t) :
    CoherentJointDiagonalInjective t := by
  intro P Q hP hQ hdiag
  apply coherent_law_ext (.finite t) P Q hP hQ
  intro k
  have hrows : lawRowMarginals P k = lawRowMarginals Q k := by
    apply hfinite k
    rw [finiteOrbitalJointDiagonalLaw_rowMarginal_eq t P hP k,
      finiteOrbitalJointDiagonalLaw_rowMarginal_eq t Q hQ k, hdiag]
  exact congrArg (fun μ : ProbabilityMeasure (Row (k+1)) =>
    (μ : Measure (Row (k+1)))) hrows

theorem coherentJointDiagonalInjective_of_finiteOrbitalDiagonalTransformInjective
    (t : PositiveTheta) (hfinite : FiniteOrbitalDiagonalTransformInjective t) :
    CoherentJointDiagonalInjective t :=
  coherentJointDiagonalInjective_of_finiteOrbitalDiagonalMixingInjective t
    ((finiteOrbitalDiagonalMixingInjective_iff_transform t).mpr hfinite)

end OrbitalBeta
