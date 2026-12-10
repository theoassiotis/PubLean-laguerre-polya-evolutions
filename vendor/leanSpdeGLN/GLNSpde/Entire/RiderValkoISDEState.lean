import GLNSpde.Entire.PositiveEnhancedLaw
import ISDE.StateTopology

/-! Exact positive enhanced-state bridge to the pinned ISDE formalisation.
The enhanced mass is retained, and the finite embedding divides by rank once. -/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace GLNSpde
open Draft

def positiveISDEOmega (v : UpsilonPlus) : ISDE.OmegaPlus :=
  ⟨(⟨v.val.1,v.property.1⟩, ⟨v.val.2,
    (tsum_nonneg v.property.1.2).trans v.property.2.2⟩),
    (ISDE.partialSumBound_iff _ _).mpr ⟨v.property.2.1,v.property.2.2⟩⟩

def positiveStateOfISDEOmega (a : ISDE.OmegaPlus) : UpsilonPlus :=
  ⟨((ISDE.particles a).val,(ISDE.gamma a : ℝ)),
    (ISDE.particles a).property,ISDE.summable_particles a,ISDE.mass_le_gamma a⟩

@[simp] theorem positiveISDEOmega_particles (v : UpsilonPlus) :
    (ISDE.particles (positiveISDEOmega v)).val = v.val.1 := rfl

@[simp] theorem positiveISDEOmega_gamma (v : UpsilonPlus) :
    (ISDE.gamma (positiveISDEOmega v) : ℝ) = v.val.2 := rfl

@[simp] theorem positiveStateOfISDEOmega_inverse (v : UpsilonPlus) :
    positiveStateOfISDEOmega (positiveISDEOmega v) = v := by
  apply Subtype.ext
  rfl

@[simp] theorem positiveISDEOmega_inverse (a : ISDE.OmegaPlus) :
    positiveISDEOmega (positiveStateOfISDEOmega a) = a := by
  apply Subtype.ext
  rfl

/-- The product topologies agree, including the independent enhanced mass. -/
def positiveISDEOmegaHomeomorph : UpsilonPlus ≃ₜ ISDE.OmegaPlus where
  toFun := positiveISDEOmega
  invFun := positiveStateOfISDEOmega
  left_inv := positiveStateOfISDEOmega_inverse
  right_inv := positiveISDEOmega_inverse
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp ISDE.continuous_particles).prodMk
      (NNReal.continuous_coe.comp ISDE.continuous_gamma)

/-- Both finite carriers use the full closed decreasing positive chamber. -/
def positiveISDERowHomeomorph (n : ℕ) : WPlus n ≃ₜ ISDE.WFin n := Homeomorph.refl _

/-- The native physical embedding agrees with the receiving enhanced row,
including the normalized trace and zero padding. -/
theorem positiveStateOfISDEOmega_embedUnscaled {n : ℕ} (x : WPlus n) :
    positiveStateOfISDEOmega (ISDE.embedUnscaled (positiveISDERowHomeomorph n x)) =
      glFiniteEnhancedRow x := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    rfl
  · change (ISDE.gamma (ISDE.embedUnscaled x) : ℝ) = ∑ i, scaledRow x.val i
    rw [ISDE.gamma_embedUnscaled]
    simp [scaledRow,Finset.sum_div]

@[simp] theorem positiveISDEOmega_glFiniteEnhancedRow {n : ℕ} (x : WPlus n) :
    positiveISDEOmega (glFiniteEnhancedRow x) = ISDE.embedUnscaled (positiveISDERowHomeomorph n x) := by
  rw [← positiveStateOfISDEOmega_embedUnscaled x,positiveISDEOmega_inverse]

end GLNSpde
