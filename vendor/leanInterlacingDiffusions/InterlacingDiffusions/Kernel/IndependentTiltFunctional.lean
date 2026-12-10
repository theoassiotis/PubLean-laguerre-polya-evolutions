module

public import InterlacingDiffusions.Kernel.IndependentTriple

/-! Joint input information under the Y-only tilt. The noise observable can
be the entire vector of driving paths, so the results retain independence
of increments from all noise coordinates' past, not just one coordinate. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace InterlacingDiffusions

/-- Equality of an actual full-input law transfers independence of any two
measurable input functionals. -/
theorem indepFun_functionals_of_map_eq {Ω A C D : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace C] [MeasurableSpace D]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Z : Ω → A) (hZ : Measurable Z) (hlaw : Q.map Z = P.map Z)
    (F : A → C) (G : A → D) (hF : Measurable F) (hG : Measurable G)
    (hi : IndepFun (F ∘ Z) (G ∘ Z) P) : IndepFun (F ∘ Z) (G ∘ Z) Q := by
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (hF.comp hZ).aemeasurable (hG.comp hZ).aemeasurable).mpr
  have he (W : A → C × D) (hW : Measurable W) :
      Q.map (W ∘ Z) = P.map (W ∘ Z) := by
    rw [← Measure.map_map hW hZ, hlaw, Measure.map_map hW hZ]
  have hf : Q.map (F ∘ Z) = P.map (F ∘ Z) := by
    rw [← Measure.map_map hF hZ, hlaw, Measure.map_map hF hZ]
  have hg : Q.map (G ∘ Z) = P.map (G ∘ Z) := by
    rw [← Measure.map_map hG hZ, hlaw, Measure.map_map hG hZ]
  rw [hf, hg]
  exact (he (fun a => (F a, G a)) (hF.prodMk hG)).trans
    (hi.map_prod_eq_prod_map_map (hF.comp hZ).aemeasurable (hG.comp hZ).aemeasurable)

/-- Under unit Y-only reweighting, a noise increment independent of the whole
noise past remains independent of that past together with all of Y. -/
theorem independent_tilt_functional_indep_joint {Ω A C D E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace C]
    [MeasurableSpace D] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → A) (Y : Ω → E)
    (w : E → ℝ≥0∞) (hZ : Measurable Z) (hY : Measurable Y) (hw : Measurable w)
    (hind : IndepFun Z Y P) (hmass : ∫⁻ y, w y ∂P.map Y = 1)
    (F : A → C) (G : A → D) (hF : Measurable F) (hG : Measurable G)
    (hi : IndepFun (F ∘ Z) (G ∘ Z) P) :
    IndepFun (F ∘ Z) (fun ω => (G (Z ω), Y ω)) (P.withDensity (w ∘ Y)) := by
  have := isProbabilityMeasure_observable_tilt P Y w hY hw hmass
  have hFG := indepFun_functionals_of_map_eq P _ Z hZ
    (independent_tilt_first_law P Z Y w hZ hY hw hind hmass) F G hF hG hi
  have hpair := (independent_tilt_indepFun P Z Y w hZ hY hw hind hmass).comp
    (hF.prodMk hG) measurable_id
  apply indepFun_pair_of_indep_blocks _ _ _ Y (hF.comp hZ) (hG.comp hZ) hY hFG
  simpa only [Function.comp_def, id_eq] using hpair

end InterlacingDiffusions
