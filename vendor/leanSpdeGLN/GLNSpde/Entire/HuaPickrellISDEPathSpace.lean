module

public import GLNSpde.Entire.HuaPickrellISDEState

/-! Exact compact-open path and weak path-law transport between the
receiving signed enhancement and the pinned orbital boundary. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace GLNSpde
open Draft

def signedISDEPathHomeomorph : Path Upsilon ≃ₜ Path OrbitalBeta.Draft.Omega where
  toEquiv := (Homeomorph.refl Time).continuousMapCongr signedISDEOmegaHomeomorph
  continuous_toFun := by
    change Continuous (fun p : Path Upsilon =>
      (⟨signedISDEOmegaHomeomorph,signedISDEOmegaHomeomorph.continuous⟩ :
        C(Upsilon,OrbitalBeta.Draft.Omega)).comp (p.comp (ContinuousMap.id Time)))
    simp only [ContinuousMap.comp_id]
    exact ContinuousMap.continuous_postcomp _
  continuous_invFun := by
    change Continuous (fun p : Path OrbitalBeta.Draft.Omega =>
      (⟨signedISDEOmegaHomeomorph.symm,signedISDEOmegaHomeomorph.symm.continuous⟩ :
        C(OrbitalBeta.Draft.Omega,Upsilon)).comp (p.comp (ContinuousMap.id Time)))
    simp only [ContinuousMap.comp_id]
    exact ContinuousMap.continuous_postcomp _

@[simp] theorem signedISDEPathHomeomorph_apply (p : Path Upsilon) (t : Time) :
    signedISDEPathHomeomorph p t = signedISDEOmega (p t) := rfl

@[simp] theorem signedISDEPathHomeomorph_symm_apply (p : Path OrbitalBeta.Draft.Omega) (t : Time) :
    signedISDEPathHomeomorph.symm p t = signedStateOfISDEOmega (p t) := rfl

def signedISDEPathLaw (μ : PathLaw Upsilon) : PathLaw OrbitalBeta.Draft.Omega :=
  μ.map signedISDEPathHomeomorph

def huaPickrellEnhancedPathLaw (μ : PathLaw OrbitalBeta.Draft.Omega) : PathLaw Upsilon :=
  μ.map signedISDEPathHomeomorph.symm

theorem huaPickrellEnhancedPathLaw_inverse (μ : PathLaw Upsilon) :
    huaPickrellEnhancedPathLaw (signedISDEPathLaw μ) = μ := by
  apply Subtype.ext
  change ((μ : Measure (Path Upsilon)).map signedISDEPathHomeomorph).map
    signedISDEPathHomeomorph.symm = _
  rw [Measure.map_map signedISDEPathHomeomorph.symm.measurable signedISDEPathHomeomorph.measurable]
  simp

theorem signedISDEPathLaw_inverse (μ : PathLaw OrbitalBeta.Draft.Omega) :
    signedISDEPathLaw (huaPickrellEnhancedPathLaw μ) = μ := by
  apply Subtype.ext
  change ((μ : Measure (Path OrbitalBeta.Draft.Omega)).map signedISDEPathHomeomorph.symm).map
    signedISDEPathHomeomorph = _
  rw [Measure.map_map signedISDEPathHomeomorph.measurable signedISDEPathHomeomorph.symm.measurable]
  simp

def signedISDEPathLawHomeomorph : PathLaw Upsilon ≃ₜ PathLaw OrbitalBeta.Draft.Omega where
  toEquiv := {
    toFun := signedISDEPathLaw
    invFun := huaPickrellEnhancedPathLaw
    left_inv := huaPickrellEnhancedPathLaw_inverse
    right_inv := signedISDEPathLaw_inverse }
  continuous_toFun := ProbabilityMeasure.continuous_map signedISDEPathHomeomorph.continuous
  continuous_invFun := ProbabilityMeasure.continuous_map signedISDEPathHomeomorph.symm.continuous

end GLNSpde
