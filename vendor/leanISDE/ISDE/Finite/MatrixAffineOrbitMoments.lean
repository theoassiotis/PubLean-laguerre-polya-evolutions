import ISDE.Finite.MatrixAffineMarkov
import MatrixBougerol.MultiplicativePolynomialMoments

/-! Polynomial moments of the linear factors in the physical affine orbit.
The inverse block of the actual multiplicative equation is a homogeneous
linear SDE on real coordinates. -/

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.MultiplicativeInverseCoordinates
open MatrixBougerol.Equation6CoordinateLipschitz (matrixLinear coordinatesLinear)
open MatrixBougerol.MultiplicativePolynomialMoments (integrable_norm_pow_linear_image)

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def inverseNoiseLinear (scale : ℝ) (u : MatrixDriverIndex N) :
    (MatrixDriver N → ℝ) →L[ℝ] (MatrixDriver N → ℝ) :=
  (coordinatesLinear.comp ((-scale) • (({
    toFun := fun K => matrixDirection (matrixDriver N u) * K
    map_add' := fun K L => mul_add _ K L
    map_smul' := fun r K => mul_smul_comm r _ K
  } : ComplexMatrix N →ₗ[ℝ] ComplexMatrix N).toContinuousLinearMap))).comp matrixLinear

private theorem inverseNoiseLinear_eq (scale : ℝ) (u : MatrixDriverIndex N)
    (z : Bool → MatrixDriver N → ℝ) :
    inverseNoiseLinear scale u (z false) =
      matrixMultiplicativeNoise scale (matrixDriver N u) z false := by
  change coordinatesOfMatrix ((-scale) •
    (matrixDirection (matrixDriver N u) * matrixOfCoordinates (z false))) = _
  rw [← matrixOfCoordinates_multiplicativeNoise_inverse,
    coordinatesOfMatrix_matrixOfCoordinates]

namespace MatrixMultiplicativeSolution

variable {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {scale ν : ℝ}

/-- Every dyadic norm power of the actual inverse block is integrable at
each finite time, with the physical Brownian normalization. -/
theorem integrable_norm_pow_inverse (S : MatrixMultiplicativeSolution D scale ν)
    (k : ℕ) (t : ℝ≥0) : Integrable (fun w => ‖S.inverse t w‖ ^ (2^(k+1))) P := by
  let X (r : ℝ≥0) (w : Ω) := S.Z r w false
  let A := (-ν) • ContinuousLinearMap.id ℝ (MatrixDriver N → ℝ)
  have hXa : StronglyAdapted D.filtration X := fun r =>
    (continuous_apply false).comp_stronglyMeasurable (S.adapted r)
  have hXc : ∀ᵐ w ∂P, Continuous (fun r => X r w) :=
    S.continuous.mono fun _ hw => (continuous_apply false).comp hw
  have hX0 : X 0 =ᵐ[P] fun _ => coordinatesOfMatrix (1 : ComplexMatrix N) := by
    filter_upwards [S.initial] with w hw
    simpa only [coordinatesOfMatrix_matrixOfCoordinates] using
      congrArg coordinatesOfMatrix (hw false)
  have hEq (u : MatrixDriverIndex N) (r : ℝ≥0) (w : Ω) (i : MatrixDriver N) :
      inverseNoiseLinear scale u (X r w) i =
        matrixMultiplicativeNoise scale (matrixDriver N u) (S.Z r w) false i :=
    congrFun (inverseNoiseLinear_eq scale u (S.Z r w)) i
  have hi := MatrixBougerol.LinearSDEFourthMoment.homogeneous_linear_uniform_dyadic_moments k
    D.B D.brownian D.filtration D.adapted D.independent D.cross D.joint
    A (inverseNoiseLinear scale) (coordinatesOfMatrix (1 : ComplexMatrix N)) X hXa hXc hX0
  specialize hi (by
    intro i T
    have hr := S.equation false i T
    convert hr using 1
    congr 1
    funext w
    apply Finset.sum_congr rfl
    intro u _
    congr 1
    funext r v
    exact hEq u r v i) t
  obtain ⟨C, hC⟩ := hi
  exact (integrable_norm_pow_linear_image matrixLinear (X t)
    ((hXa t).mono (D.filtration.le t)).aestronglyMeasurable _ (hC t le_rfl).1).1

/-- The actual affine parameter law inherits inverse-block moments by
measurable pushforward and the checked a.e. inverse identity. -/
theorem integrable_affineParameters_norm_pow (S : MatrixMultiplicativeSolution D scale ν)
    (k : ℕ) (t : ℝ≥0) :
    Integrable (fun q : PositiveMatrixAffineParameters N => ‖q.1‖ ^ (2^(k+1)))
      (P.map (S.affineParameters t)) := by
  apply (integrable_map_measure
    ((continuous_norm.comp continuous_fst).pow _).measurable.aestronglyMeasurable
    (S.measurable_affineParameters t).aemeasurable).2
  apply (S.integrable_norm_pow_inverse k t).congr
  filter_upwards [S.affineParameters_exact] with w hw
  change ‖S.inverse t w‖ ^ (2^(k+1)) = ‖(S.affineParameters t w).1‖ ^ (2^(k+1))
  rw [(hw t).1]

end MatrixMultiplicativeSolution

end ISDE.Finite
