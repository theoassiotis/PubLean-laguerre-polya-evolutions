module

public import MatrixBougerol.MultiplicativePolynomialMomentsCoordinates
public import MatrixBougerol.VariationProcess

/-! Actual real tensor-coordinate representations of the forcing coefficients.
The tensor coordinate q(c,d) represents a product of two real matrix-entry
coordinates. The coefficient maps are defined and linear on ALL tensors;
their rank-one values are proved to be the literal paper coefficients. -/

@[expose] public section

open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.HermitianForcingIntegral

namespace MatrixBougerol.ForcingPolynomialMoments

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real coordinate basis matrix, including the imaginary matrix units. -/
noncomputable def coordinateMatrix (c : n × n × Bool) : Matrix n n ℂ :=
  matrixOfCoordinates (Pi.single c 1)

lemma matrixOfCoordinates_sum (z : n × n × Bool → ℝ) :
    matrixOfCoordinates z = ∑ c, z c • coordinateMatrix c := by
  change Equation6CoordinateLipschitz.matrixLinear z = _
  conv_lhs => rw [pi_eq_sum_univ' z]
  simp only [map_sum,map_smul]
  rfl

/-- The actual real-linear map q ↦ Σ q(c,d) E_c H E_d†. -/
noncomputable def tensorConjugation (H : Matrix n n ℂ) :
    ((n × n × Bool) × (n × n × Bool) → ℝ) →L[ℝ] Matrix n n ℂ :=
  { toFun := fun q => ∑ p, q p • (coordinateMatrix p.1*H*(coordinateMatrix p.2)ᴴ)
    map_add' q v := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' r q := by simp only [Pi.smul_apply,smul_smul,Finset.smul_sum,RingHom.id_apply,smul_eq_mul]
    cont := continuous_finsetSum _ fun p _ => (continuous_apply p).smul continuous_const }

lemma tensorConjugation_apply (H : Matrix n n ℂ)
    (q : (n × n × Bool) × (n × n × Bool) → ℝ) :
    tensorConjugation H q = ∑ c, ∑ d, q (c,d) • (coordinateMatrix c*H*(coordinateMatrix d)ᴴ) := by
  change (∑ p : (n × n × Bool) × (n × n × Bool),
    q p • (coordinateMatrix p.1*H*(coordinateMatrix p.2)ᴴ)) = _
  exact Fintype.sum_prod_type _

/-- The full tensor map agrees with actual matrix conjugation on rank-one
real tensors, including every real/imaginary cross term. -/
lemma tensorConjugation_rankOne (H : Matrix n n ℂ) (z : n × n × Bool → ℝ) :
    tensorConjugation H (fun p => z p.1*z p.2) =
      matrixOfCoordinates z*H*(matrixOfCoordinates z)ᴴ := by
  rw [tensorConjugation_apply,matrixOfCoordinates_sum]
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    Finset.smul_sum,smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_comm (z c) (z d)]

/-- Literal forcing-noise coordinates as a linear map of the tensor state. -/
noncomputable def diffusionLinear (a : n × n × Bool) :
    ((n × n × Bool) × (n × n × Bool) → ℝ) →L[ℝ] (n × n × Bool → ℝ) :=
  Equation6CoordinateLipschitz.coordinatesLinear.comp (tensorConjugation (hermitianDirection a))

/-- Literal forcing drift coordinates as a linear map of the tensor state. -/
noncomputable def driftLinear (μ : ℝ) :
    ((n × n × Bool) × (n × n × Bool) → ℝ) →L[ℝ] (n × n × Bool → ℝ) :=
  Equation6CoordinateLipschitz.coordinatesLinear.comp ((Real.sqrt 2*μ) • tensorConjugation 1)

lemma diffusionLinear_rankOne (a : n × n × Bool) (z : n × n × Bool → ℝ) :
    diffusionLinear a (fun p => z p.1*z p.2) =
      coordinatesOfMatrix (forcingDiffusion (matrixOfCoordinates z) a) := by
  simp only [diffusionLinear,ContinuousLinearMap.comp_apply,tensorConjugation_rankOne]
  rfl

lemma driftLinear_rankOne (μ : ℝ) (z : n × n × Bool → ℝ) :
    driftLinear μ (fun p => z p.1*z p.2) =
      coordinatesOfMatrix (forcingDrift μ (matrixOfCoordinates z)) := by
  simp only [driftLinear,ContinuousLinearMap.comp_apply,_root_.smul_apply,tensorConjugation_rankOne,
    Matrix.mul_one]
  rfl

end MatrixBougerol.ForcingPolynomialMoments
