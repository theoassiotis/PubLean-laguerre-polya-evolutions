module

public import GLNSpde.Boundary.PositiveOrbitalWeakTopology
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! The jointly weakly continuous positive GL boundary transition kernels. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology

namespace GLNSpde
open Draft

private instance : PseudoMetrizableSpace UpsilonPlus :=
  (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : UpsilonPlus → PositiveData)).isInducing.pseudoMetrizableSpace

private def closedGLPathKernel (θ : ℝ) (n : ℕ) : Kernel (WPlus n) (Path (WPlus n)) :=
  ⟨fun x => closedGLFiniteLaw θ x, measurable_measure_of_continuous_probability
    (closedGLFiniteLaw θ) (continuous_closedGLFiniteLaw θ n)⟩

private instance (θ : ℝ) (n : ℕ) : IsMarkovKernel (closedGLPathKernel θ n) :=
  ⟨fun x => (closedGLFiniteLaw (n := n) θ x).property⟩

/-- Joint continuity of evolving the initial finite probability and the
time. Integrating full compact-open paths supplies a genuine joint law. -/
theorem continuous_closedGLTransitionKernel_comp (θ : ℝ) (n : ℕ) :
    Continuous (fun q : Time × ProbabilityMeasure (WPlus n) =>
      (closedGLTransitionKernel θ q.1 ∘ₘ (q.2 : Measure (WPlus n))).toProbabilityMeasure) := by
  let L := closedGLPathKernel θ n
  let r (μ : ProbabilityMeasure (WPlus n)) := (L ∘ₘ (μ : Measure (WPlus n))).toProbabilityMeasure
  have hr : Continuous r := continuous_probabilityKernel_comp L (continuous_closedGLFiniteLaw θ n)
  let P (q : Time × ProbabilityMeasure (WPlus n)) := (diracProba q.1).prod (r q.2)
  have hP : Continuous P := ProbabilityMeasure.continuous_prod.comp
    ((continuous_diracProba.comp continuous_fst).prodMk (hr.comp continuous_snd))
  let ev (z : Time × Path (WPlus n)) : WPlus n := z.2 z.1
  have hev : Continuous ev := continuous_eval.comp (continuous_snd.prodMk continuous_fst)
  apply ((ProbabilityMeasure.continuous_map hev).comp hP).congr
  intro q
  apply Subtype.ext
  change ((Measure.dirac q.1).prod (L ∘ₘ (q.2 : Measure (WPlus n)))).map ev =
    closedGLTransitionKernel θ q.1 ∘ₘ (q.2 : Measure (WPlus n))
  have hm : Measurable (Prod.mk q.1 : Path (WPlus n) → Time × Path (WPlus n)) :=
    measurable_const.prodMk measurable_id
  have he : ev ∘ Prod.mk q.1 = (fun p : Path (WPlus n) => p q.1) := rfl
  rw [Measure.dirac_prod, Measure.map_map hev.measurable hm, he,
    Measure.map_bind L.aemeasurable (ContinuousMap.measurable_eval q.1).aemeasurable]
  rfl

private theorem glPositiveTransitionProjection_joint (h : GlPositiveOrbitalClassification)
    (θ : ℝ) (k : ℕ) : Continuous (fun z : Time × UpsilonPlus =>
      glPositiveProjections (glPositiveTransitionProbability h θ z.1 z.2) k) := by
  let f (z : Time × UpsilonPlus) : Time × ProbabilityMeasure (WPlus (k + 1)) :=
    (z.1, (glPositiveOrbitalBoundaryLink k z.2).toProbabilityMeasure)
  have hf : Continuous f := continuous_fst.prodMk ((continuous_glPositiveOrbitalBoundaryLink k).comp continuous_snd)
  apply ((continuous_closedGLTransitionKernel_comp θ (k + 1)).comp hf).congr
  intro z
  apply ProbabilityMeasure.toMeasure_injective
  exact (glPositiveTransitionProbability_projects h θ z.1 z.2 k).symm

attribute [local irreducible] glPositiveTransitionProbability glPositiveProjections in
theorem glPositiveTransitionProbability_joint (h : GlPositiveOrbitalClassification) (θ : ℝ) :
    Continuous (fun q : Time × UpsilonPlus => glPositiveTransitionProbability h θ q.1 q.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro a q ha
  let u (n : ℕ) := glPositiveTransitionProbability h θ (a n).1 (a n).2
  let v := glPositiveTransitionProbability h θ q.1 q.2
  exact (glPositiveProjections_tendsto_iff u v).mpr fun k =>
    ((glPositiveTransitionProjection_joint h θ k).tendsto q).comp ha

attribute [local irreducible] glPositiveTransitionProbability in
theorem measurable_glPositiveTransitionProbability (h : GlPositiveOrbitalClassification) (θ : ℝ) (t : Time) :
    Measurable (fun x => (glPositiveTransitionProbability h θ t x : Measure UpsilonPlus)) := by
  have hc := glPositiveTransitionProbability_joint h θ
  have ht : Continuous (fun x : UpsilonPlus => (t, x)) := continuous_const.prodMk continuous_id
  have hct : Continuous (glPositiveTransitionProbability h θ t) := hc.comp ht
  exact measurable_measure_of_continuous_probability (A := UpsilonPlus) (S := UpsilonPlus)
    (glPositiveTransitionProbability h θ t) hct

/-- The actual positive boundary Markov kernel, with classification and
measurability supplied by checked results. -/
def glPositiveBoundaryKernel (θ : ℝ) (t : Time) : Kernel UpsilonPlus UpsilonPlus :=
  glPositiveTransitionKernel glPositiveOrbitalClassification_proved θ t
    (measurable_glPositiveTransitionProbability glPositiveOrbitalClassification_proved θ t)

instance glPositiveBoundaryKernel_markov (θ : ℝ) (t : Time) :
    IsMarkovKernel (glPositiveBoundaryKernel θ t) := by unfold glPositiveBoundaryKernel; infer_instance

theorem glPositiveBoundaryKernel_joint (θ : ℝ) :
    Continuous (fun q : Time × UpsilonPlus => (glPositiveBoundaryKernel θ q.1 q.2).toProbabilityMeasure) :=
  glPositiveTransitionProbability_joint glPositiveOrbitalClassification_proved θ

theorem glPositiveBoundaryKernel_intertwines (θ : ℝ) (t : Time) (k : ℕ) :
    glPositiveOrbitalBoundaryLink k ∘ₖ glPositiveBoundaryKernel θ t =
      closedGLTransitionKernel θ t ∘ₖ glPositiveOrbitalBoundaryLink k :=
  glPositiveTransitionKernel_intertwines _ _ _ _ _

private theorem glPositiveBoundaryKernel_ext {A : Type*} [MeasurableSpace A]
    {K L : Kernel A UpsilonPlus} [IsMarkovKernel K] [IsMarkovKernel L]
    (h : ∀ k, glPositiveOrbitalBoundaryLink k ∘ₖ K = glPositiveOrbitalBoundaryLink k ∘ₖ L) : K = L := by
  ext1 a
  have he : (K a).toProbabilityMeasure = (L a).toProbabilityMeasure :=
    glPositiveOrbitalBoundary_probability_ext fun k => congrArg (fun M : Kernel A (WPlus (k + 1)) => M a) (h k)
  exact congrArg ProbabilityMeasure.toMeasure he

@[simp] theorem glPositiveBoundaryKernel_zero (θ : ℝ) : glPositiveBoundaryKernel θ 0 = Kernel.id := by
  apply glPositiveBoundaryKernel_ext
  intro k
  rw [glPositiveBoundaryKernel_intertwines, closedGLTransitionKernel_zero, Kernel.id_comp, Kernel.comp_id]

theorem glPositiveBoundaryKernel_comp (θ : ℝ) (s t : Time) :
    glPositiveBoundaryKernel θ t ∘ₖ glPositiveBoundaryKernel θ s = glPositiveBoundaryKernel θ (s + t) := by
  apply glPositiveBoundaryKernel_ext
  intro k
  rw [← Kernel.comp_assoc, glPositiveBoundaryKernel_intertwines, Kernel.comp_assoc,
    glPositiveBoundaryKernel_intertwines, ← Kernel.comp_assoc, closedGLTransitionKernel_comp,
    glPositiveBoundaryKernel_intertwines]

end GLNSpde
