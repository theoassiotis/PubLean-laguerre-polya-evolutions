module

public import LaguerreEvolution.Internal.LinearODE
public import LaguerreEvolution.Internal.PolynomialCoordinates
import Mathlib.Tactic

@[expose] public section

namespace LaguerreGeneral.Internal

noncomputable def degreeCoordinateOperator (n k : ℕ)
    (A : Module.End ℝ (symmetricDegreeSubmodule n k)) :
    (Fin (Module.finrank ℝ (symmetricDegreeSubmodule n k)) → ℝ) →L[ℝ]
      (Fin (Module.finrank ℝ (symmetricDegreeSubmodule n k)) → ℝ) :=
  LinearMap.toContinuousLinearMap
    ((degreeCoordinates n k).toLinearMap.comp (A.comp (degreeCoordinates n k).symm.toLinearMap))

lemma degreeCoordinateOperator_apply (n k : ℕ)
    (A : Module.End ℝ (symmetricDegreeSubmodule n k))
    (v : Fin (Module.finrank ℝ (symmetricDegreeSubmodule n k)) → ℝ) :
    degreeCoordinateOperator n k A v = degreeCoordinates n k (A ((degreeCoordinates n k).symm v)) := by
  simp only [degreeCoordinateOperator, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_coe]

/-- The literal finite-dimensional exponential transported to the actual polynomial space. -/
noncomputable def degreeLinearFlow (n k : ℕ)
    (A : Module.End ℝ (symmetricDegreeSubmodule n k)) (p : symmetricDegreeSubmodule n k) :
    ℝ → symmetricDegreeSubmodule n k :=
  fun t => (degreeCoordinates n k).symm
    (linearExponentialFlow (degreeCoordinateOperator n k A) (degreeCoordinates n k p) t)

lemma degreeLinearFlow_zero (n k : ℕ) (A : Module.End ℝ (symmetricDegreeSubmodule n k))
    (p : symmetricDegreeSubmodule n k) : degreeLinearFlow n k A p 0 = p := by
  simp only [degreeLinearFlow, linearExponentialFlow_zero, LinearEquiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
lemma hasDerivAt_degreeLinearFlow_form (n k : ℕ)
    (A : Module.End ℝ (symmetricDegreeSubmodule n k)) (p : symmetricDegreeSubmodule n k)
    (φ : symmetricDegreeSubmodule n k →ₗ[ℝ] ℝ) (t : ℝ) :
    HasDerivAt (fun s => φ (degreeLinearFlow n k A p s)) (φ (A (degreeLinearFlow n k A p t))) t := by
  let e := degreeCoordinates n k
  let ψ := LinearMap.toContinuousLinearMap (φ.comp e.symm.toLinearMap)
  have h := hasDerivAt_linearExponentialFlow (degreeCoordinateOperator n k A) (e p) t
  have hψ := ψ.hasFDerivAt.comp_hasDerivAt t h
  simpa only [ψ, e, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_coe, Function.comp_def, degreeCoordinateOperator_apply,
    LinearEquiv.symm_apply_apply, degreeLinearFlow] using hψ

set_option backward.isDefEq.respectTransparency false in
lemma degreeLinearFlow_unique (n k : ℕ)
    (A : Module.End ℝ (symmetricDegreeSubmodule n k)) (p : symmetricDegreeSubmodule n k)
    (g : ℝ → symmetricDegreeSubmodule n k) (hg0 : g 0 = p)
    (hg : ∀ (t : ℝ) (x : Fin n → ℝ), StrictMono x →
      HasDerivAt (fun s => degreeEvaluation n k x (g s)) (degreeEvaluation n k x (A (g t))) t) :
    g = degreeLinearFlow n k A p := by
  have hg' (t : ℝ) : HasDerivAt (fun s => degreeCoordinates n k (g s))
      (degreeCoordinateOperator n k A (degreeCoordinates n k (g t))) t := by
    rw [degreeCoordinateOperator_apply, LinearEquiv.symm_apply_apply]
    exact hasDerivAt_degreeCoordinates n k g (A (g t)) t (hg t)
  have hcoord := linearODE_unique (degreeCoordinateOperator n k A)
    (fun s => degreeCoordinates n k (g s))
    (linearExponentialFlow (degreeCoordinateOperator n k A) (degreeCoordinates n k p)) hg'
    (hasDerivAt_linearExponentialFlow _ _) (by rw [hg0, linearExponentialFlow_zero])
  funext t
  apply (degreeCoordinates n k).injective
  rw [congrFun hcoord t]
  simp only [degreeLinearFlow, LinearEquiv.apply_symm_apply]

end LaguerreGeneral.Internal
