module

public import LaguerrePilot.Frozen.AffineBetaMeasure
public import LaguerrePilot.Frozen.DixonAnderson21DensityExpr
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic

@[expose] public section

open scoped ENNReal
open MeasureTheory ProbabilityTheory Set

namespace LaguerrePilot.Internal

/-- Transporting a density through a measurable equivalence. -/
lemma map_withDensity_equiv (e : ℝ ≃ᵐ ℝ) (μ : Measure ℝ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measure.map e (μ.withDensity f) =
      (Measure.map e μ).withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs,
    setLIntegral_map (f := fun y => f (e.symm y)) hs
      (hf.comp e.symm.measurable) e.measurable]
  simp only [e.symm_apply_apply]

/-- The increasing affine change of coordinates on the whole real line. -/
noncomputable def affineEquiv (x1 x2 : ℝ) (h : x1 < x2) : ℝ ≃ᵐ ℝ where
  toFun u := x1 + (x2 - x1) * u
  invFun y := (y - x1) / (x2 - x1)
  left_inv u := by field_simp; ring
  right_inv y := by field_simp; ring
  measurable_toFun := by
    change Measurable (fun u : ℝ => x1 + (x2 - x1) * u)
    fun_prop
  measurable_invFun := by
    change Measurable (fun y : ℝ => (y - x1) / (x2 - x1))
    fun_prop

/-- The reciprocal gap is the Jacobian factor in pushforward Lebesgue measure. -/
lemma affineEquiv_map_volume (x1 x2 : ℝ) (h : x1 < x2) :
    Measure.map (affineEquiv x1 x2 h) volume =
      ENNReal.ofReal (x2 - x1)⁻¹ • volume := by
  have hg : 0 < x2 - x1 := sub_pos.mpr h
  change Measure.map ((fun z : ℝ => x1 + z) ∘ (fun u => (x2 - x1) * u)) volume = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),
    Real.map_volume_mul_left hg.ne', Measure.map_smul _ (by fun_prop), map_add_left_eq_self]
  rw [abs_of_pos (inv_pos.mpr hg)]

/-- Density transport before identifying the Gamma/rpow expression. -/
lemma affineBetaMeasure_density (θ x1 x2 : ℝ) (h : x1 < x2) :
    affineBetaMeasure θ x1 x2 =
      volume.withDensity (fun y => ENNReal.ofReal (x2 - x1)⁻¹ *
        betaPDF θ θ ((y - x1) / (x2 - x1))) := by
  have hpdf : Measurable (betaPDF θ θ) :=
    (measurable_betaPDFReal θ θ).ennreal_ofReal
  change Measure.map (affineEquiv x1 x2 h) (volume.withDensity (betaPDF θ θ)) = _
  rw [map_withDensity_equiv _ _ _ hpdf,
    affineEquiv_map_volume, withDensity_smul_measure]
  have hm : Measurable (fun y => betaPDF θ θ ((affineEquiv x1 x2 h).symm y)) :=
    hpdf.comp (affineEquiv x1 x2 h).symm.measurable
  rw [← withDensity_smul _ hm]
  rfl

end LaguerrePilot.Internal
