import ISDE.Intertwiners.CanonicalObservationLaws

/-! Bounded tests depending on finitely many past observations. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators BoundedContinuousFunction NNReal ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

section PastTests

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetrizableSpace E] [SecondCountableTopology E]

/-- A product of tests at finitely many times in the path's past. -/
noncomputable def finitePastProduct {s : Time} (I : Finset (Iic s)) (g : I → C₀(E, ℝ)) : Path E →ᵇ ℝ :=
  ∏ i, pathEvaluationTest (g i) i.val.val

@[simp] theorem finitePastProduct_apply {s : Time} (I : Finset (Iic s)) (g : I → C₀(E, ℝ)) (p : Path E) :
    finitePastProduct I g p = ∏ i, g i (p i.val.val) := by
  simp [finitePastProduct, pathEvaluationTest, BoundedContinuousFunction.prod_apply]

theorem stronglyMeasurable_finitePastProduct {s : Time} (I : Finset (Iic s)) (g : I → C₀(E, ℝ)) :
    StronglyMeasurable[pathFiltration s] (finitePastProduct I g) := by
  have h (J : Finset I) : StronglyMeasurable[pathFiltration s] (fun p : Path E => ∏ i ∈ J, g i (p i.val.val)) := by
    induction J using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact stronglyMeasurable_const
    | @insert j J hj ih =>
      have hjm : StronglyMeasurable[pathFiltration s] (fun p : Path E => g j (p j.val.val)) :=
        (stronglyMeasurable_pathEvaluationTest (g j) j.val.val).mono (pathFiltration.mono j.val.property)
      have he : (fun p : Path E => ∏ i ∈ insert j J, g i (p i.val.val)) =
          (fun p : Path E => g j (p j.val.val)) * (fun p : Path E => ∏ i ∈ J, g i (p i.val.val)) := by
        funext p
        simp only [Finset.prod_insert hj, Pi.mul_apply]
      rw [he]
      exact hjm.mul ih
  have he : (finitePastProduct I g : Path E → ℝ) = fun p => ∏ i, g i (p i.val.val) :=
    funext (finitePastProduct_apply I g)
  rw [he]
  exact h Finset.univ

end PastTests

end ISDE
