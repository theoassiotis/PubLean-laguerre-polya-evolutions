module

public import LaguerreEvolution.Internal.PolynomialLinearFlow
public import LaguerreEvolution.Internal.ForwardLinearODE
import Mathlib.Tactic

/-! Semigroup and joint scalar evaluation continuity of the actual finite-degree flow. -/
public section
open scoped BigOperators
namespace LaguerreGeneral.Internal

lemma linearExponentialFlow_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (v : E) (s t : ℝ) :
    linearExponentialFlow A v (s+t) = linearExponentialFlow A (linearExponentialFlow A v t) s := by
  have h := linearODE_unique A (fun u => linearExponentialFlow A v (u+t))
    (linearExponentialFlow A (linearExponentialFlow A v t))
    (fun u => (hasDerivAt_linearExponentialFlow A v (u+t)).comp_add_const u t)
    (hasDerivAt_linearExponentialFlow A _) (by simp only [zero_add,linearExponentialFlow_zero])
  exact congrFun h s

lemma degreeLinearFlow_add (n k : ℕ) (A : Module.End ℝ (symmetricDegreeSubmodule n k))
    (p : symmetricDegreeSubmodule n k) (s t : ℝ) :
    degreeLinearFlow n k A p (s+t) = degreeLinearFlow n k A (degreeLinearFlow n k A p t) s := by
  simp only [degreeLinearFlow, LinearEquiv.apply_symm_apply, linearExponentialFlow_add]

lemma degreeEvaluation_coordinate_expansion (n k : ℕ) (x : Fin n → ℝ)
    (v : Fin (Module.finrank ℝ (symmetricDegreeSubmodule n k)) → ℝ) :
    degreeEvaluation n k x ((degreeCoordinates n k).symm v) =
      ∑ i, v i * degreeEvaluation n k x ((degreeCoordinates n k).symm (Pi.single i 1)) := by
  have hv : v = ∑ i, v i • Pi.single i 1 := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul]

set_option backward.isDefEq.respectTransparency false in
lemma continuous_degreeLinearFlow_evaluation (n k : ℕ)
    (A : Module.End ℝ (symmetricDegreeSubmodule n k)) (p : symmetricDegreeSubmodule n k) :
    Continuous (fun z : ℝ × (Fin n → ℝ) =>
      MvPolynomial.eval z.2 (degreeLinearFlow n k A p z.1).val) := by
  have hv : Continuous (fun t : ℝ =>
      linearExponentialFlow (degreeCoordinateOperator n k A) (degreeCoordinates n k p) t) := by
    exact continuous_linearExponentialFlow _ _
  change Continuous (fun z : ℝ × (Fin n → ℝ) => degreeEvaluation n k z.2
    ((degreeCoordinates n k).symm
      (linearExponentialFlow (degreeCoordinateOperator n k A) (degreeCoordinates n k p) z.1)))
  have hs : Continuous (fun z : ℝ × (Fin n → ℝ) => ∑ i,
      (linearExponentialFlow (degreeCoordinateOperator n k A) (degreeCoordinates n k p) z.1) i *
        degreeEvaluation n k z.2 ((degreeCoordinates n k).symm (Pi.single i 1))) := by
    apply continuous_finsetSum
    intro i _
    exact (((continuous_apply i).comp hv).comp continuous_fst).mul
      (((degreeCoordinates n k).symm (Pi.single i 1)).val.continuous_eval.comp continuous_snd)
  exact hs.congr fun z => (degreeEvaluation_coordinate_expansion n k z.2 _).symm

end LaguerreGeneral.Internal
