module

public import OrbitalBeta.Boundary.FiniteBottomDirichlet
public import OrbitalBeta.Foundations.ReverseConditionalTail
public import Mathlib.Probability.Kernel.CondDistrib

/-! A regular conditional bottom law given the raw full-tail sigma algebra.
The conditioning space need not be standard Borel; only the real-valued
bottom observable uses Mathlib's standard-Borel disintegration theorem. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction
namespace OrbitalBeta
open Draft Foundations

def arrayBottom (a : Draft.Array) : ℝ := (a 0).val 0

theorem measurable_arrayBottom : Measurable arrayBottom :=
  (measurable_pi_apply 0).comp (measurable_subtype_coe.comp (measurable_pi_apply 0))

def tailConditionalBottomKernel (M : Draft.Law) :
    @Kernel Draft.Array ℝ arrayTailSigma inferInstance :=
  @condDistrib Draft.Array Draft.Array ℝ inferInstance inferInstance inferInstance
    (inferInstance : MeasurableSpace Draft.Array) arrayTailSigma
    arrayBottom id (M : Measure Draft.Array) inferInstance

instance tailConditionalBottomKernel_isMarkov (M : Draft.Law) :
    IsMarkovKernel (tailConditionalBottomKernel M) := by
  unfold tailConditionalBottomKernel
  infer_instance

def tailConditionalBottomLaw (M : Draft.Law) (a : Draft.Array) : ProbabilityMeasure ℝ :=
  (tailConditionalBottomKernel M a).toProbabilityMeasure

theorem measurable_tailConditionalBottomLaw (M : Draft.Law) :
    Measurable (tailConditionalBottomLaw M) :=
  ((tailConditionalBottomKernel M).measurable.mono arrayTailSigma_le_array le_rfl).subtype_mk

theorem condExp_arrayBottom_eq_integral_tailConditionalBottomLaw (M : Draft.Law)
    (f : ℝ →ᵇ ℝ) :
    (M : Measure Draft.Array)[fun a => f (arrayBottom a) | arrayTailSigma] =ᵐ[(M : Measure Draft.Array)]
      fun a => ∫ x, f x ∂(tailConditionalBottomLaw M a : Measure ℝ) := by
  have hX : @Measurable Draft.Array Draft.Array inferInstance arrayTailSigma id := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_id]
    exact arrayTailSigma_le_array
  have h := condExp_ae_eq_integral_condDistrib (μ := (M : Measure Draft.Array)) hX
    measurable_arrayBottom.aemeasurable f.continuous.stronglyMeasurable
    (integrable_bounded_prefix _ _ (f.continuous.measurable.comp measurable_arrayBottom)
      ‖f‖ (fun a => f.norm_coe_le_norm (arrayBottom a)))
  simpa only [MeasurableSpace.comap_id, tailConditionalBottomLaw,
    tailConditionalBottomKernel, Measure.coe_toProbabilityMeasure, id_eq] using h

theorem coherent_bottomIntegral_ae_tendsto_conditional (θ : Theta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M) (f : ℝ →ᵇ ℝ) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      Tendsto (fun n => ∫ x, f x ∂finiteBottomKernel θ n (a n)) atTop
        (𝓝 (∫ x, f x ∂(tailConditionalBottomLaw M a : Measure ℝ))) := by
  let F : OrbitalPrefix 1 → ℝ := fun p => f (bottomValue 0 p)
  have hFm : Measurable F := f.continuous.measurable.comp (measurable_bottomValue 0)
  have hFb : ∀ p, ‖F p‖ ≤ ‖f‖ := fun p => f.norm_coe_le_norm _
  have hX : MemLp (fun a : Draft.Array => f (arrayBottom a)) 2 (M : Measure Draft.Array) :=
    MemLp.of_bound (f.continuous.measurable.comp measurable_arrayBottom).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun a => f.norm_coe_le_norm _)
  have hlim := ae_tendsto_condExp_iInf (M : Measure Draft.Array) tailSigma
    tailSigma_le_array tailSigma_antitone hX
  have hce := dixonAnderson_condExp_prefix_ae_all θ M hM 0 F hFm ‖f‖ hFb
  filter_upwards [hlim, hce, condExp_arrayBottom_eq_integral_tailConditionalBottomLaw M f]
    with a ha hca htail
  rw [show (⨅ n, tailSigma n) = arrayTailSigma from rfl, htail] at ha
  convert ha using 1
  funext n
  change (∫ x, f x ∂finiteBottomKernel θ n (a n)) =
    (M : Measure Draft.Array)[fun a => F (arrayPrefix 0 a) | tailSigma n] a
  rw [hca n (Nat.zero_le n)]
  rw [orbitalPrefixExpectation_eq_integral_projection _ 0 n (Nat.zero_le n) F hFm]
  have hmap := finiteOrbitalProjection_bottom θ n (a n)
  rw [← hmap, integral_map (measurable_bottomValue 0).aemeasurable
    f.continuous.aestronglyMeasurable]

end OrbitalBeta
