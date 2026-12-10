module

public import InterlacingDiffusions.Kernel.IndependentTilt

/-! Independent blocks and regrouping of actual joint laws. This auxiliary
will allow a Brownian increment to be compared with the joint past of the
noise and an independent autonomous level. Pairwise independence alone is
not assumed sufficient: the entire noise pair is independent of that level. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace InterlacingDiffusions

/-- Independence of (F,G) from Y and of F from G implies independence of F
from (G,Y), by associating the genuine product joint law. -/
theorem indepFun_pair_of_indep_blocks {Ω A B C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → A) (G : Ω → B) (Y : Ω → C)
    (hF : Measurable F) (hG : Measurable G) (hY : Measurable Y)
    (hFG : IndepFun F G P) (hpair : IndepFun (fun ω => (F ω, G ω)) Y P) :
    IndepFun F (fun ω => (G ω, Y ω)) P := by
  have hGY : IndepFun G Y P := by
    simpa only [Function.comp_def, id_eq] using hpair.comp measurable_snd measurable_id
  apply (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable
    (hG.prodMk hY).aemeasurable).mpr
  rw [hGY.map_prod_eq_prod_map_map hG.aemeasurable hY.aemeasurable]
  calc
    P.map (fun ω => (F ω, (G ω, Y ω))) =
        (P.map (fun ω => ((F ω, G ω), Y ω))).map MeasurableEquiv.prodAssoc :=
      (Measure.map_map MeasurableEquiv.prodAssoc.measurable
        ((hF.prodMk hG).prodMk hY)).symm
    _ = (((P.map F).prod (P.map G)).prod (P.map Y)).map MeasurableEquiv.prodAssoc := by
      rw [hpair.map_prod_eq_prod_map_map (hF.prodMk hG).aemeasurable hY.aemeasurable,
        hFG.map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable]
    _ = _ := Measure.prodAssoc_prod

end InterlacingDiffusions
