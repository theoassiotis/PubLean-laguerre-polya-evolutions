module

public import LaguerreEvolution.Internal.PolynomialLinearFlow
public import LaguerreEvolution.Internal.ForwardSeparation
public import LaguerreEvolution.Internal.DualLinearODE
import Mathlib.Tactic

/-! One-sided polynomial ODE uniqueness and finite-degree dual moment transport.
The final lemma is explicitly conditional on a scalar integral equation. It
does not produce that equation for a Jacobi process or define such a process. -/

public section

open Set

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma continuousOn_degreeCoordinates (n k : ℕ) (f : ℝ → symmetricDegreeSubmodule n k)
    (s : Set ℝ)
    (h : ∀ x : Fin n → ℝ, StrictMono x →
      ContinuousOn (fun t => degreeEvaluation n k x (f t)) s) :
    ContinuousOn (fun t => degreeCoordinates n k (f t)) s := by
  let e := degreeCoordinates n k
  let L (x : {x : Fin n → ℝ // StrictMono x}) := (degreeEvaluation n k x.val).comp e.symm.toLinearMap
  apply continuousOn_of_separating_forms L
  · intro z hz
    have hp : e.symm z = 0 := degreeEvaluation_separates n k _ (fun x hx => hz ⟨x, hx⟩)
    apply e.symm.injective
    simpa only [map_zero] using hp
  · intro x
    simpa only [L, e, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h x.val x.property

set_option backward.isDefEq.respectTransparency false in
lemma hasDerivWithinAt_degreeCoordinates (n k : ℕ) (f : ℝ → symmetricDegreeSubmodule n k)
    (v : symmetricDegreeSubmodule n k) (s : Set ℝ) (t : ℝ)
    (h : ∀ x : Fin n → ℝ, StrictMono x →
      HasDerivWithinAt (fun u => degreeEvaluation n k x (f u)) (degreeEvaluation n k x v) s t) :
    HasDerivWithinAt (fun u => degreeCoordinates n k (f u)) (degreeCoordinates n k v) s t := by
  let e := degreeCoordinates n k
  let L (x : {x : Fin n → ℝ // StrictMono x}) := (degreeEvaluation n k x.val).comp e.symm.toLinearMap
  apply hasDerivWithinAt_of_separating_forms L
  · intro z hz
    have hp : e.symm z = 0 := degreeEvaluation_separates n k _ (fun x hx => hz ⟨x, hx⟩)
    apply e.symm.injective
    simpa only [map_zero] using hp
  · intro x
    simpa only [L, e, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h x.val x.property

set_option backward.isDefEq.respectTransparency false in
lemma degreeLinearFlow_unique_Ici (n k : ℕ)
    (A : Module.End ℝ (symmetricDegreeSubmodule n k)) (p : symmetricDegreeSubmodule n k)
    (g : ℝ → symmetricDegreeSubmodule n k) (hg0 : g 0 = p)
    (hc : ∀ x : Fin n → ℝ, StrictMono x →
      ContinuousOn (fun t => degreeEvaluation n k x (g t)) (Ici 0))
    (hg : ∀ t ∈ Ici 0, ∀ x : Fin n → ℝ, StrictMono x →
      HasDerivWithinAt (fun s => degreeEvaluation n k x (g s))
        (degreeEvaluation n k x (A (g t))) (Ici t) t) :
    EqOn g (degreeLinearFlow n k A p) (Ici 0) := by
  have hg' (t : ℝ) (ht : t ∈ Ici 0) :
      HasDerivWithinAt (fun s => degreeCoordinates n k (g s))
        (degreeCoordinateOperator n k A (degreeCoordinates n k (g t))) (Ici t) t := by
    rw [degreeCoordinateOperator_apply, LinearEquiv.symm_apply_apply]
    exact hasDerivWithinAt_degreeCoordinates n k g (A (g t)) (Ici t) t (hg t ht)
  have hcoord := linearExponentialFlow_unique_Ici (degreeCoordinateOperator n k A)
    (degreeCoordinates n k p) (fun t => degreeCoordinates n k (g t))
    (by rw [hg0]) (continuousOn_degreeCoordinates n k g (Ici 0) hc) hg'
  intro t ht
  apply (degreeCoordinates n k).injective
  exact (hcoord ht).trans (by simp only [degreeLinearFlow, LinearEquiv.apply_symm_apply])

set_option backward.isDefEq.respectTransparency false in
lemma degreeMoments_eq_flow_of_scalar_integral_eq_Ici (n k : ℕ)
    (A : Module.End ℝ (symmetricDegreeSubmodule n k))
    (φ : Module.Dual ℝ (symmetricDegreeSubmodule n k))
    (m : ℝ → Module.Dual ℝ (symmetricDegreeSubmodule n k))
    (hc : ∀ p, ContinuousOn (fun t => m t p) (Ici 0))
    (heq : ∀ t ∈ Ici 0, ∀ p, m t p = φ p + ∫ s in (0 : ℝ)..t, m s (A p)) :
    ∀ t ∈ Ici 0, ∀ p, m t p = φ (degreeLinearFlow n k A p t) := by
  let e := degreeCoordinates n k
  let ψ := LinearMap.toContinuousLinearMap (φ.comp e.symm.toLinearMap)
  let M := fun t => LinearMap.toContinuousLinearMap ((m t).comp e.symm.toLinearMap)
  have hc' : ∀ v, ContinuousOn (fun t => M t v) (Ici 0) := by
    intro v
    exact hc (e.symm v)
  have heq' : ∀ t ∈ Ici 0, ∀ v, M t v = ψ v +
      ∫ s in (0 : ℝ)..t, M s (degreeCoordinateOperator n k A v) := by
    intro t ht v
    simpa only [M, ψ, e, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearEquiv.coe_coe, degreeCoordinateOperator_apply, LinearEquiv.symm_apply_apply] using heq t ht (e.symm v)
  have h := dualExponentialCurve_unique_of_scalar_integral_eq_Ici
    (degreeCoordinateOperator n k A) ψ M hc' heq'
  intro t ht p
  simpa only [M, ψ, e, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, degreeLinearFlow] using h t ht (e p)

end LaguerreGeneral.Internal
