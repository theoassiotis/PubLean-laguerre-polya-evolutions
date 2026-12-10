module

public import OrbitalBeta.Foundations.OrbitalBesselMixingBridge

/-! Actual finite orbital diagonal exchangeability for arbitrary mixed
top-row probability laws. The genuine orbital representation and variable
symmetry of the constructed Bessel candidate supply ordinary Fourier equality.
No orbital-mixture inversion or asymptotic input is used. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- Permuting real Fourier coordinates preserves the actual chamber transform. -/
theorem chamberBesselTransform_permutation (t : PositiveTheta) (k : ℕ)
    (μ : ProbabilityMeasure (Row (k+1))) (e : Equiv.Perm (Fin (k+1)))
    (x : Fin (k+1) → ℝ) :
    chamberBesselTransform t k μ (x ∘ e) = chamberBesselTransform t k μ x := by
  rw [chamberBesselTransform_eq_integral, chamberBesselTransform_eq_integral]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun b =>
    symmetricDunklTaylorSum_permutation_variables t.val t.property.le e b.val
      (imaginaryCoordinates x)

end OrbitalBeta.Foundations

namespace OrbitalBeta
open Draft Foundations

/-- EVERY permutation preserves the actual finite orbital joint diagonal law,
with an arbitrary probability measure on the signed weak upper chamber. -/
theorem finiteOrbitalJointDiagonalLaw_map_perm (t : PositiveTheta) (k : ℕ)
    (μ : ProbabilityMeasure (Row (k+1))) (e : Equiv.Perm (Fin (k+1))) :
    Measure.map (fun x : Fin (k+1) → ℝ => x ∘ e)
        (finiteOrbitalJointDiagonalLaw t k (μ : Measure (Row (k+1)))) =
      finiteOrbitalJointDiagonalLaw t k (μ : Measure (Row (k+1))) := by
  let P : (Fin (k+1) → ℝ) →L[ℝ] (Fin (k+1) → ℝ) :=
    ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (R := ℝ) (e j))
  have hs (i : Fin (k+1)) : P (Pi.single i 1) = Pi.single (e.symm i) 1 := by
    funext j
    have hij : e j = i ↔ j = e.symm i := e.eq_symm_apply.symm
    simp [P, Pi.single_apply, hij]
  apply Measure.ext_of_charFunDual
  funext L
  change charFunDual (Measure.map P
    (finiteOrbitalJointDiagonalLaw t k (μ : Measure (Row (k+1))))) L = _
  rw [charFunDual_map, charFunDual_mixed_eq_chamberBesselTransform,
    charFunDual_mixed_eq_chamberBesselTransform]
  simp only [ContinuousLinearMap.comp_apply, hs]
  exact chamberBesselTransform_permutation t k μ e.symm
    (fun i => L (Pi.single i 1))

end OrbitalBeta
