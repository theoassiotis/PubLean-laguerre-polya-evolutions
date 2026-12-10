module

public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Measurable sampling by one fixed probability noise law. This construction
uses a proved jointly measurable sampler, not totalised nonmeasurable pushforwards. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta.Foundations

variable {X W Y Z : Type*} [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace Y] [MeasurableSpace Z]

def samplingKernel (noise : ProbabilityMeasure W) (f : X × W → Y) (hf : Measurable f) :
    Kernel X Y where
  toFun x := Measure.map (fun w => f (x,w)) (noise : Measure W)
  measurable' := by
    have h := (Measure.measurable_map f hf).comp
      (Measurable.map_prodMk_left : Measurable (fun x : X =>
        Measure.map (Prod.mk x) (noise : Measure W)))
    convert h using 1
    funext x
    change Measure.map (fun w => f (x,w)) (noise : Measure W) =
      Measure.map f (Measure.map (Prod.mk x) (noise : Measure W))
    exact (Measure.map_map hf (measurable_const.prodMk measurable_id)).symm

@[simp] lemma samplingKernel_apply (noise : ProbabilityMeasure W) (f : X × W → Y)
    (hf : Measurable f) (x : X) :
    samplingKernel noise f hf x = Measure.map (fun w => f (x,w)) (noise : Measure W) := rfl

instance samplingKernel_isMarkov (noise : ProbabilityMeasure W) (f : X × W → Y)
    (hf : Measurable f) : IsMarkovKernel (samplingKernel noise f hf) := by
  constructor
  intro x
  change IsProbabilityMeasure (Measure.map (fun w => f (x,w)) (noise : Measure W))
  infer_instance

lemma samplingKernel_map (noise : ProbabilityMeasure W) (f : X × W → Y)
    (hf : Measurable f) (g : Y → Z) (hg : Measurable g) (x : X) :
    Measure.map g (samplingKernel noise f hf x) =
      Measure.map (fun w => g (f (x,w))) (noise : Measure W) := by
  change Measure.map g (Measure.map (fun w => f (x,w)) (noise : Measure W)) = _
  exact Measure.map_map hg (hf.comp (measurable_const.prodMk measurable_id))

lemma samplingKernel_ae_of_forall (noise : ProbabilityMeasure W) (f : X × W → Y)
    (hf : Measurable f) (P : X → Y → Prop)
    (hP : ∀ x, MeasurableSet {y | P x y}) (hall : ∀ x w, P x (f (x,w))) (x : X) :
    ∀ᵐ y ∂samplingKernel noise f hf x, P x y := by
  rw [samplingKernel_apply]
  apply (ae_map_iff (hf.comp measurable_prodMk_left).aemeasurable (hP x)).mpr
  exact ae_of_all _ (hall x)

end OrbitalBeta.Foundations
