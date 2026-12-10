module

public import MatrixBougerol.MultiplicativeLawTransport
public import MatrixBougerol.Equation6CoordinateLipschitz

/-! Genuine homogeneous linear coordinate coefficients for the source
multiplicative matrix and its inverse. These adapters prove linearity of
the actual paper coefficients; they assert no moment estimate. -/

@[expose] public section

open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.MultiplicativeInverseCoordinates
open MatrixBougerol.JointSourceMatrices MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixMultiplicativeUniqueness

namespace MatrixBougerol.MultiplicativePolynomialMoments

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Actual scalar drift on all real matrix coordinates. -/
noncomputable def driftLinear (ν : ℝ) : (n × n × Bool → ℝ) →L[ℝ] (n × n × Bool → ℝ) :=
  ν • ContinuousLinearMap.id ℝ _

/-- The paper's right matrix Brownian multiplication, as a real linear map. -/
noncomputable def forwardLinear (a : n × n × Bool) :
    (n × n × Bool → ℝ) →L[ℝ] (n × n × Bool → ℝ) :=
  { toFun := diffusionCoordinates a
    map_add' z w := by
      funext c
      rcases a with ⟨p,q,b⟩
      rcases c with ⟨i,j,d⟩
      by_cases h : q=j <;> cases b <;> cases d <;>
        simp [diffusionCoordinates,h,mul_add]
      ring
    map_smul' r z := by
      funext c
      rcases a with ⟨p,q,b⟩
      rcases c with ⟨i,j,d⟩
      by_cases h : q=j <;> cases b <;> cases d <;>
        simp [diffusionCoordinates,h,smul_eq_mul,mul_left_comm]
    cont := (lipschitzWith_diffusionCoordinates a).continuous }

/-- Literal real-coordinate transpose. -/
noncomputable def transposeLinear :
    (n × n × Bool → ℝ) →L[ℝ] (n × n × Bool → ℝ) :=
  { toFun := transposeCoordinates
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    cont := lipschitzWith_transposeCoordinates.continuous }

/-- The actual inverse diffusion is negative left Brownian multiplication. -/
noncomputable def inverseLinear (a : n × n × Bool) :
    (n × n × Bool → ℝ) →L[ℝ] (n × n × Bool → ℝ) :=
  -((transposeLinear.comp (forwardLinear (transposeDirection a))).comp transposeLinear)

omit [Fintype n] [DecidableEq n] in
lemma driftLinear_apply (ν : ℝ) (z : n × n × Bool → ℝ) :
    driftLinear ν z = driftCoordinates ν z := rfl

lemma forwardLinear_apply (a : n × n × Bool) (z : n × n × Bool → ℝ) :
    forwardLinear a z = diffusionCoordinates a z := rfl

lemma inverseLinear_apply (a : n × n × Bool) (z : n × n × Bool → ℝ) :
    inverseLinear a z = inverseDiffusionCoordinates a z := rfl

/-- Matrix reconstruction is an actual bounded linear operation, so every
finite coordinate moment transfers to the operator matrix norm. -/
lemma norm_matrixOfCoordinates_le (z : n × n × Bool → ℝ) :
    ‖matrixOfCoordinates z‖ ≤ ‖Equation6CoordinateLipschitz.matrixLinear (n := n)‖ * ‖z‖ :=
  (Equation6CoordinateLipschitz.matrixLinear (n := n)).le_opNorm z

end MatrixBougerol.MultiplicativePolynomialMoments
