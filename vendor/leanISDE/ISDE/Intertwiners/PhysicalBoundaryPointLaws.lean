import ISDE.Intertwiners.PhysicalPathLimit
import ISDE.StateApprox
import Mathlib.MeasureTheory.Measure.DiracProba

/-! Point laws of the positive continuous boundary process, obtained
from the finite scaling limit on the continuous mass-preserving
approximants to an enhanced state. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

open ISDE.Finite

theorem continuous_approximateUnscaled (n : ℕ) : Continuous (fun a : OmegaPlus => approximateUnscaled a n) :=
  (continuous_pi fun i => ((continuous_apply i).comp
    (continuous_subtype_val.comp (continuous_approximateScaled n))).const_mul ((n:ℝ)+1)).subtype_mk _

theorem embedUnscaled_approximateUnscaled (a : OmegaPlus) (n : ℕ) :
    embedUnscaled (approximateUnscaled a n) = embedScaled (approximateScaled a n) := by
  exact congrArg embedScaled (scaleFiniteRow_approximateUnscaled a n)

theorem tendsto_embedUnscaled_approximateUnscaled (a : OmegaPlus) :
    Tendsto (fun n => embedUnscaled (approximateUnscaled a n)) atTop (𝓝 a) := by
  simp_rw [embedUnscaled_approximateUnscaled]
  exact tendsto_embedScaled_approximateScaled a

theorem diracProba_map_of_measurable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (g : A → B) (hg : Measurable g) (x : A) : (diracProba x).map g = diracProba (g x) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.dirac x).map g = Measure.dirac (g x)
  exact Measure.map_dirac' hg x

private theorem tendsto_boundaryApproxInitial (a : OmegaPlus) :
    Tendsto (fun n => (diracProba (approximateUnscaled a n)).map embedUnscaled) atTop (𝓝 (diracProba a)) := by
  simp_rw [diracProba_map_of_measurable embedUnscaled continuous_embedUnscaled.measurable]
  exact (continuous_diracProba.tendsto a).comp (tendsto_embedUnscaled_approximateUnscaled a)

/-- The finite path kernels based at the explicit approximating rows. -/
noncomputable def finiteBoundaryApproxPathKernel (η : ℝ) (n : ℕ) : Kernel OmegaPlus (Path OmegaPlus) :=
  ((finiteMatrixSpectralPathKernel η (n+1)).comap (fun a => approximateUnscaled a n)
    (continuous_approximateUnscaled n).measurable).map embedUnscaledPath

instance isMarkovKernel_finiteBoundaryApproxPathKernel (η : ℝ) (n : ℕ) :
    IsMarkovKernel (finiteBoundaryApproxPathKernel η n) :=
  Kernel.IsMarkovKernel.map _ measurable_embedUnscaledPath

theorem finiteBoundaryApproxPathKernel_apply (η : ℝ) (n : ℕ) (a : OmegaPlus) :
    finiteBoundaryApproxPathKernel η n a =
      (finiteMatrixEmbeddedPathLaw η n (diracProba (approximateUnscaled a n))).toMeasure := by
  rw [finiteBoundaryApproxPathKernel, Kernel.map_apply _ measurable_embedUnscaledPath, Kernel.comap_apply]
  change _ = ((finiteMatrixSpectralPathKernel η (n+1)) ∘ₘ Measure.dirac (approximateUnscaled a n)).map embedUnscaledPath
  rw [Measure.dirac_bind (finiteMatrixSpectralPathKernel η (n+1)).measurable]

variable (η : ℝ) (hC : ∀ n, IsGeneratorCore (isFeller_finiteMatrixEigenvalueSemigroup η (n+1)).operator
  (finiteSymmetricCoreTests (n+1)))

/-- The boundary path law from a deterministic enhanced state, under
the finite graph-core hypothesis. -/
noncomputable def inverseLaguerreBoundaryPointPath (a : OmegaPlus) : ProbabilityMeasure (Path OmegaPlus) :=
  Classical.choose (exists_inverseLaguerre_pathLimit_of_finite_symmetric_core η hC
    (fun n => diracProba (approximateUnscaled a n)) (tendsto_boundaryApproxInitial a))

theorem inverseLaguerreBoundaryPointPath_spec (a : OmegaPlus) :
    Tendsto (fun n => (finiteBoundaryApproxPathKernel η n a).toProbabilityMeasure) atTop
      (𝓝 (inverseLaguerreBoundaryPointPath η hC a)) ∧
    timeLaw (inverseLaguerreBoundaryPointPath η hC a) 0 = diracProba a ∧
    MarkovOnPathPast (inverseLaguerreBoundarySemigroup η) (inverseLaguerreBoundaryPointPath η hC a).toMeasure := by
  have h := Classical.choose_spec (exists_inverseLaguerre_pathLimit_of_finite_symmetric_core η hC
    (fun n => diracProba (approximateUnscaled a n)) (tendsto_boundaryApproxInitial a))
  refine ⟨h.1.congr (fun n => ?_),h.2⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [Measure.coe_toProbabilityMeasure, finiteBoundaryApproxPathKernel_apply]

end ISDE
