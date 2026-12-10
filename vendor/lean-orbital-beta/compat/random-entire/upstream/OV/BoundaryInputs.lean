module

public import OV.CoherentArrays

/-!
# Explicit inputs from the Assiotis–Najnudel boundary theorem

Theorem 1.16 supplies the canonical mixture bijection, and Theorem 3.6 supplies
a measurable version of the O–V boundary limit with its prescribed law. This
interface is data passed to the application, not an axiom or a claimed proof of
those two theorems. The integral formula for the mixture is not used by the
application and is not included among its required inputs.
-/

@[expose] public section

open MeasureTheory

namespace OV.Orbital

/-- The parts of AN Theorems 1.16 and 3.6 used in Assiotis Theorem 4.3.
`lawEquiv` is to be instantiated by AN's canonical mixture map nu -> M_nu^theta.
`ae_boundary` is AN's almost-sure O–V assertion together with Law(omega)=nu. -/
structure BoundaryTheorems (θ : ℝ) (hθ : 0 < θ) where
  lawEquiv : ProbabilityMeasure Parameters ≃
    {M : ProbabilityMeasure InterlacingArray // CoherentArrayLaw θ hθ M}
  ae_boundary : ∀ ν : ProbabilityMeasure Parameters,
    ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
      (lawEquiv ν).val.map ω = ν ∧
      ∀ᵐ a ∂((lawEquiv ν).val : Measure InterlacingArray), Conditions a.normalizedRows (ω a)

namespace BoundaryTheorems

/-- The mixing/boundary parameter law nu_M of a coherent array law. -/
noncomputable def boundaryLaw {θ : ℝ} {hθ : 0 < θ} (B : BoundaryTheorems θ hθ)
    (M : ProbabilityMeasure InterlacingArray) (hM : CoherentArrayLaw θ hθ M) :
    ProbabilityMeasure Parameters := B.lawEquiv.symm ⟨M, hM⟩

/-- The coherent array law with prescribed boundary parameter law. -/
noncomputable def mixtureLaw {θ : ℝ} {hθ : 0 < θ} (B : BoundaryTheorems θ hθ)
    (ν : ProbabilityMeasure Parameters) : ProbabilityMeasure InterlacingArray := (B.lawEquiv ν).val

theorem mixtureLaw_coherent {θ : ℝ} {hθ : 0 < θ} (B : BoundaryTheorems θ hθ)
    (ν : ProbabilityMeasure Parameters) : CoherentArrayLaw θ hθ (B.mixtureLaw ν) :=
  (B.lawEquiv ν).property

@[simp] theorem mixtureLaw_boundaryLaw {θ : ℝ} {hθ : 0 < θ} (B : BoundaryTheorems θ hθ)
    (M : ProbabilityMeasure InterlacingArray) (hM : CoherentArrayLaw θ hθ M) :
    B.mixtureLaw (B.boundaryLaw M hM) = M :=
  congrArg Subtype.val (B.lawEquiv.apply_symm_apply ⟨M, hM⟩)

@[simp] theorem boundaryLaw_mixtureLaw {θ : ℝ} {hθ : 0 < θ} (B : BoundaryTheorems θ hθ)
    (ν : ProbabilityMeasure Parameters) :
    B.boundaryLaw (B.mixtureLaw ν) (B.mixtureLaw_coherent ν) = ν :=
  B.lawEquiv.symm_apply_apply ν

/-- Apply the boundary input to an arbitrary coherent law via its mixture representation. -/
theorem exists_boundary {θ : ℝ} {hθ : 0 < θ} (B : BoundaryTheorems θ hθ)
    (M : ProbabilityMeasure InterlacingArray) (hM : CoherentArrayLaw θ hθ M) :
    ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
      M.map ω = B.boundaryLaw M hM ∧
      ∀ᵐ a ∂(M : Measure InterlacingArray), Conditions a.normalizedRows (ω a) := by
  have h := B.ae_boundary (B.boundaryLaw M hM)
  change ∃ ω, Measurable ω ∧ (B.mixtureLaw (B.boundaryLaw M hM)).map ω = _ ∧
    ∀ᵐ a ∂(B.mixtureLaw (B.boundaryLaw M hM) : Measure InterlacingArray), _ at h
  simpa only [B.mixtureLaw_boundaryLaw M hM] using h

end BoundaryTheorems
end OV.Orbital
