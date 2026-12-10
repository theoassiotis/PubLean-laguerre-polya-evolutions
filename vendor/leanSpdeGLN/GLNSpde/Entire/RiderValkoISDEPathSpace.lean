import GLNSpde.Entire.RiderValkoISDEState

/-! Exact compact-open path and weak path-law transport between the
receiving positive enhancement and the pinned positive ISDE boundary. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace GLNSpde
open Draft

def positiveISDEPathHomeomorph : Path UpsilonPlus ≃ₜ Path ISDE.OmegaPlus where
  toEquiv := (Homeomorph.refl Time).continuousMapCongr positiveISDEOmegaHomeomorph
  continuous_toFun := by
    change Continuous (fun p : Path UpsilonPlus =>
      (⟨positiveISDEOmegaHomeomorph,positiveISDEOmegaHomeomorph.continuous⟩ :
        C(UpsilonPlus,ISDE.OmegaPlus)).comp (p.comp (ContinuousMap.id Time)))
    simp only [ContinuousMap.comp_id]
    exact ContinuousMap.continuous_postcomp _
  continuous_invFun := by
    change Continuous (fun p : Path ISDE.OmegaPlus =>
      (⟨positiveISDEOmegaHomeomorph.symm,positiveISDEOmegaHomeomorph.symm.continuous⟩ :
        C(ISDE.OmegaPlus,UpsilonPlus)).comp (p.comp (ContinuousMap.id Time)))
    simp only [ContinuousMap.comp_id]
    exact ContinuousMap.continuous_postcomp _

@[simp] theorem positiveISDEPathHomeomorph_apply (p : Path UpsilonPlus) (t : Time) :
    positiveISDEPathHomeomorph p t = positiveISDEOmega (p t) := rfl

@[simp] theorem positiveISDEPathHomeomorph_symm_apply (p : Path ISDE.OmegaPlus) (t : Time) :
    positiveISDEPathHomeomorph.symm p t = positiveStateOfISDEOmega (p t) := rfl

def positiveISDEPathLaw (μ : PathLaw UpsilonPlus) : PathLaw ISDE.OmegaPlus :=
  μ.map positiveISDEPathHomeomorph

def riderValkoEnhancedPathLaw (μ : PathLaw ISDE.OmegaPlus) : PathLaw UpsilonPlus :=
  μ.map positiveISDEPathHomeomorph.symm

theorem riderValkoEnhancedPathLaw_inverse (μ : PathLaw UpsilonPlus) :
    riderValkoEnhancedPathLaw (positiveISDEPathLaw μ) = μ := by
  apply Subtype.ext
  change ((μ : Measure (Path UpsilonPlus)).map positiveISDEPathHomeomorph).map
    positiveISDEPathHomeomorph.symm = _
  rw [Measure.map_map positiveISDEPathHomeomorph.symm.measurable positiveISDEPathHomeomorph.measurable]
  simp

theorem positiveISDEPathLaw_inverse (μ : PathLaw ISDE.OmegaPlus) :
    positiveISDEPathLaw (riderValkoEnhancedPathLaw μ) = μ := by
  apply Subtype.ext
  change ((μ : Measure (Path ISDE.OmegaPlus)).map positiveISDEPathHomeomorph.symm).map
    positiveISDEPathHomeomorph = _
  rw [Measure.map_map positiveISDEPathHomeomorph.measurable positiveISDEPathHomeomorph.symm.measurable]
  simp

def positiveISDEPathLawHomeomorph : PathLaw UpsilonPlus ≃ₜ PathLaw ISDE.OmegaPlus where
  toEquiv := {
    toFun := positiveISDEPathLaw
    invFun := riderValkoEnhancedPathLaw
    left_inv := riderValkoEnhancedPathLaw_inverse
    right_inv := positiveISDEPathLaw_inverse }
  continuous_toFun := ProbabilityMeasure.continuous_map positiveISDEPathHomeomorph.continuous
  continuous_invFun := ProbabilityMeasure.continuous_map positiveISDEPathHomeomorph.symm.continuous

end GLNSpde
