module

public import LaguerreGeneral.Definitions
public import LaguerrePilot.Frozen.Density
public import LaguerrePilot.Frozen.Probability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic

public section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace LaguerreGeneral.Internal

/-- The literal higher-dimensional source density agrees with the proved pilot at n=1. -/
lemma dixonAndersonDensityExpr_one (θ a b : ℝ) (y : Fin 1 → ℝ) :
    dixonAndersonDensityExpr 1 θ ![a, b] y =
      LaguerrePilot.dixonAnderson21DensityExpr θ a b (y 0) := by
  unfold dixonAndersonDensityExpr LaguerrePilot.dixonAnderson21DensityExpr
  simp only [Finset.prod_filter, Fin.prod_univ_succ, Fin.prod_univ_zero]
  norm_num
  ring_nf

lemma interlacingRegion_one (a b : ℝ) :
    interlacingRegion 1 ![a, b] =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc a b := by
  ext y
  change (∀ i : Fin 1, (![a, b] : Fin 2 → ℝ) i.castSucc ≤ y i ∧
    y i ≤ (![a, b] : Fin 2 → ℝ) i.succ) ↔ (a ≤ y 0 ∧ y 0 ≤ b)
  rw [Fin.forall_fin_one]
  rfl

/-- Density transport through a genuine measurable equivalence. -/
lemma map_withDensity_measurableEquiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (f : α → ℝ≥0∞) (hf : Measurable f) :
    Measure.map e (μ.withDensity f) =
      (Measure.map e μ).withDensity (fun z => f (e.symm z)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs,
    setLIntegral_map (f := fun z => f (e.symm z)) hs
      (hf.comp e.symm.measurable) e.measurable]
  simp only [e.symm_apply_apply]

/-- Transport through the Fin-one coordinate equivalence gives the literal real density measure. -/
lemma dixonAndersonMeasureExpr_one_map_density (θ a b : ℝ) :
    Measure.map (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (dixonAndersonMeasureExpr 1 θ ![a, b]) =
      (volume.restrict (Icc a b)).withDensity
        (fun t => ENNReal.ofReal (LaguerrePilot.dixonAnderson21DensityExpr θ a b t)) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  unfold dixonAndersonMeasureExpr
  simp_rw [dixonAndersonDensityExpr_one]
  have hf : Measurable (fun y : Fin 1 → ℝ =>
      ENNReal.ofReal (LaguerrePilot.dixonAnderson21DensityExpr θ a b (y 0))) := by
    unfold LaguerrePilot.dixonAnderson21DensityExpr
    fun_prop
  rw [map_withDensity_measurableEquiv _ _ _ hf]
  have he : MeasurePreserving e (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hr : Measure.map e ((volume : Measure (Fin 1 → ℝ)).restrict (interlacingRegion 1 ![a,b])) =
      volume.restrict (Icc a b) := by
    rw [interlacingRegion_one, ← Measure.restrict_map e.measurable measurableSet_Icc,
      he.map_eq]
  rw [hr]
  rfl

/-- Exact compatibility between the general literal kernel and the proved Beta-law pilot. -/
lemma dixonAndersonMeasureExpr_one_map (β θ a b : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2) (ha : 0 ≤ a) (hab : a < b) :
    Measure.map (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (dixonAndersonMeasureExpr 1 θ ![a,b]) = LaguerrePilot.affineBetaMeasure θ a b := by
  rw [dixonAndersonMeasureExpr_one_map_density, ← restrict_Ioo_eq_restrict_Icc,
    ← LaguerrePilot.affineBetaMeasure_eq_dixonAnderson21 β θ a b hβ hθ ha hab]

/-- The n=1 base case of the exact general normalization goal, on its actual Fin-one carrier. -/
lemma dixonAnderson_probability_one (β θ a b : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2) (ha : 0 ≤ a) (hab : a < b) :
    IsProbabilityMeasure (dixonAndersonMeasureExpr 1 θ ![a,b]) := by
  have hm := dixonAndersonMeasureExpr_one_map β θ a b hβ hθ ha hab
  let : IsProbabilityMeasure
      (Measure.map (MeasurableEquiv.funUnique (Fin 1) ℝ)
        (dixonAndersonMeasureExpr 1 θ ![a,b])) := by
    rw [hm]
    exact LaguerrePilot.affineBetaMeasure_isProbabilityMeasure β θ a b hβ hθ
  exact (Measure.isProbabilityMeasure_map_iff
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurable.aemeasurable).mp inferInstance

/-- The normalization base case in the exact arbitrary-Fin-two input form. -/
lemma dixonAnderson_probability_dim_one (β θ : ℝ) (hβ : 1 ≤ β) (hθ : θ = β / 2)
    (x : Fin 2 → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hxs : StrictMono x) :
    IsProbabilityMeasure (dixonAndersonMeasureExpr 1 θ x) := by
  have hvec : x = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  have hp := dixonAnderson_probability_one β θ (x 0) (x 1) hβ hθ (hx0 0)
    (hxs (show (0 : Fin 2) < 1 by decide))
  simpa only [← hvec] using hp

end LaguerreGeneral.Internal
