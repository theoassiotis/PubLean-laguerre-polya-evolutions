module

public import LaguerreEvolution.Imports
public import LaguerreEvolution.Internal.SeparatingDerivatives
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

@[expose] public section

open MvPolynomial

namespace LaguerreGeneral.Internal

noncomputable def degreeEvaluation (n k : ℕ) (x : Fin n → ℝ) :
    symmetricDegreeSubmodule n k →ₗ[ℝ] ℝ where
  toFun p := MvPolynomial.eval x p.val
  map_add' p q := by simp only [Submodule.coe_add, map_add]
  map_smul' c p := by
    simp only [Submodule.coe_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, smul_eq_mul, RingHom.id_apply]

lemma degreeEvaluation_apply (n k : ℕ) (x : Fin n → ℝ) (p : symmetricDegreeSubmodule n k) :
    degreeEvaluation n k x p = MvPolynomial.eval x p.val := rfl

/-- Coordinates in an actual finite basis; no norm on the polynomial carrier is invented. -/
noncomputable def degreeCoordinates (n k : ℕ) :
    symmetricDegreeSubmodule n k ≃ₗ[ℝ]
      (Fin (Module.finrank ℝ (symmetricDegreeSubmodule n k)) → ℝ) := by
  letI := finiteDimensional_symmetricDegreeSubmodule n k
  exact (Module.finBasis ℝ (symmetricDegreeSubmodule n k)).equivFun

lemma degreeEvaluation_separates (n k : ℕ) (p : symmetricDegreeSubmodule n k)
    (h : ∀ x : Fin n → ℝ, StrictMono x → degreeEvaluation n k x p = 0) : p = 0 := by
  apply Subtype.ext
  apply polynomial_eq_of_eq_on_strictChamber n
  intro x hx
  simpa only [degreeEvaluation_apply, Submodule.coe_zero, map_zero] using h x hx

set_option backward.isDefEq.respectTransparency false in
lemma hasDerivAt_degreeCoordinates (n k : ℕ) (f : ℝ → symmetricDegreeSubmodule n k)
    (v : symmetricDegreeSubmodule n k) (t : ℝ)
    (h : ∀ x : Fin n → ℝ, StrictMono x →
      HasDerivAt (fun s => degreeEvaluation n k x (f s)) (degreeEvaluation n k x v) t) :
    HasDerivAt (fun s => degreeCoordinates n k (f s)) (degreeCoordinates n k v) t := by
  let e := degreeCoordinates n k
  let L (x : {x : Fin n → ℝ // StrictMono x}) := (degreeEvaluation n k x.val).comp e.symm.toLinearMap
  apply hasDerivAt_of_separating_forms L
  · intro z hz
    have hp : e.symm z = 0 := degreeEvaluation_separates n k _ (fun x hx => hz ⟨x, hx⟩)
    apply e.symm.injective
    simpa only [map_zero] using hp
  · intro x
    simpa only [L, e, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h x.val x.property

end LaguerreGeneral.Internal
