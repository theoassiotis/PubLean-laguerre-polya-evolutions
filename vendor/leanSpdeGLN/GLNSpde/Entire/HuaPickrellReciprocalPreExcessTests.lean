import GLNSpde.Entire.HuaPickrellReciprocalWeakLaw
import GLNSpde.Entire.HuaPickrellProposition18Reduction

/-! The compensated martingale tests for the finite-coordinate limit
identify the pre-excess weak equation (70) of arXiv:2605.06429v1. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
open MatrixBougerol.RelativeNullAugmentation

namespace GLNSpde
open Draft

/-- The local tests with the drift and bracket of (70) yield its weak
equation on the exact canonical joint law. -/
theorem huaPickrellReciprocalPreExcessWeakEquation_of_localTests (s : ℂ)
    (μ : PathLaw (LP (1/2))) (hAss : assumption17 μ)
    (J : ZeroIndex → Path (LP (1/2)) → Path ℝ)
    (hJ : ∀ i, StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) (fun t p => J i p t))
    (hInt : ∀ᵐ p ∂μ.toMeasure, ∀ i (t : ℝ),
      IntervalIntegrable
        (fun r => hpJointPreExcessDrift s (huaPickrellReciprocalGraphPath p r.toNNReal) i) volume 0 t)
    (hResidual : ∀ᵐ p ∂μ.toMeasure, ∀ i t,
      J i p t = huaPickrellReciprocalParticlePath i p t - huaPickrellReciprocalParticlePath i p 0 -
        timeIntegral (fun r => hpJointPreExcessDrift s (huaPickrellReciprocalGraphPath p r) i) t)
    (hLocal : ∀ i, isLocalMartingale μ.toMeasure (relativeFiltration μ.toMeasure pathFiltration)
      (fun t p => J i p t))
    (hComp : ∀ i j, isLocalMartingale μ.toMeasure (relativeFiltration μ.toMeasure pathFiltration)
      (fun t p => J i p t * J j p t -
        if i = j then 2 * timeIntegral (fun r => huaPickrellReciprocalParticlePath i p r ^ 2) t else 0)) :
    huaPickrellReciprocalPreExcessWeakEquation s μ :=
  huaPickrellReciprocalGraph_solvesSDE_of_localTests (hpJointPreExcessDrift s) μ
    hAss J hJ hInt hResidual hLocal hComp

end GLNSpde
