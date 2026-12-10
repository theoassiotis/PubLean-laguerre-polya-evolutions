module

public import InterlacingDiffusions.Kernel.ProcessDoob
import Mathlib.Tactic

/-! Actual future conditional laws and retention of a past-measurable
variable, used to normalize terminal/initial Doob densities without an
initial h moment assumption. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]

/-- Genuine latent transition FDD imply the original natural-filtration
Markov property, by the checked identity-link process closure. -/
theorem hasNaturalMarkovProperty_of_markovFDD
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure A) [IsProbabilityMeasure ν]
    (Q : MarkovTransitionFamily A) (Z : ℝ≥0 → Ω → A)
    (hZ : ∀ t, StronglyMeasurable (Z t))
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z ν Q) :
    HasNaturalMarkovProperty μ Z hZ Q := by
  have hs (a : A) : ∀ᵐ b ∂(Kernel.id : Kernel A A) a, id b = a := by
    rw [Kernel.id_apply]
    exact ae_eq_dirac id
  have hi : HasMarkovFiniteDimensionalLaws μ Z ((Kernel.id : Kernel A A) ∘ₘ ν) Q := by
    simpa only [Measure.id_comp] using hFDD
  exact markovFunctions_natural_markov μ ν Q Q Kernel.id id measurable_id hs
    (fun s t _ => by simp) Z (fun t => (hZ t).measurable) hZ hi

set_option backward.isDefEq.respectTransparency false in
/-- A full natural-filtration bounded-test Markov property gives the actual
future measure law on every original natural-past event. -/
theorem natural_markov_future_law
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (Q : MarkovTransitionFamily A) (Z : ℝ≥0 → Ω → A)
    (hZ : ∀ t, StronglyMeasurable (Z t))
    (hMarkov : HasNaturalMarkovProperty μ Z hZ Q)
    (s t : ℝ≥0) (hst : s ≤ t) (C : Set Ω)
    (hC : MeasurableSet[Filtration.natural Z hZ s] C) :
    (μ.restrict C).map (Z t) = Q.kernel s t ∘ₘ ((μ.restrict C).map (Z s)) := by
  classical
  apply Measure.ext
  intro U hU
  let f : A → ℝ := U.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hU
  have hbound (a : A) : ‖f a‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    by_cases ha : a ∈ U <;> simp [f, ha]
  have hfi : Integrable (fun ω => f (Z t ω)) μ :=
    markov_bounded_integrable μ _ (hf.comp (hZ t).measurable) 1 (fun ω => hbound _)
  have hcond := hMarkov s t hst f hf 1 hbound
  have hCE := setIntegral_condExp ((Filtration.natural Z hZ).le s) hfi hC
  have hreal : (∫ a, f a ∂(μ.restrict C).map (Z t)) =
      ∫ a, f a ∂(Q.kernel s t ∘ₘ ((μ.restrict C).map (Z s))) := by
    rw [integral_map_of_stronglyMeasurable (hZ t).measurable hf.stronglyMeasurable,
      markov_integral_measure_comp _ (Q.kernel s t) f hf 1 hbound,
      integral_map_of_stronglyMeasurable (hZ s).measurable hf.stronglyMeasurable.integral_kernel]
    exact hCE.symm.trans (integral_congr_ae (ae_restrict_of_ae hcond))
  have he := congrArg ENNReal.ofReal hreal
  simpa only [f, integral_indicator hU, ofReal_setIntegral_one] using he


set_option backward.isDefEq.respectTransparency false in
/-- Retain an arbitrary past-measurable variable in the actual future law.
This joint law is proved from full natural-past transition laws on rectangles. -/
theorem natural_markov_retained_joint_law
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (Q : MarkovTransitionFamily A) (Z : ℝ≥0 → Ω → A)
    (hZ : ∀ t, StronglyMeasurable (Z t))
    (hMarkov : HasNaturalMarkovProperty μ Z hZ Q)
    (s t : ℝ≥0) (hst : s ≤ t)
    (V : Ω → A) (hV : @Measurable Ω A (Filtration.natural Z hZ s) inferInstance V)
    (C : Set Ω) (hC : MeasurableSet[Filtration.natural Z hZ s] C) :
    (μ.restrict C).map (fun ω => (V ω, Z t ω)) =
      (((μ.restrict C).map (fun ω => (V ω, Z s ω))) ⊗ₘ
        (Q.kernel s t).comap Prod.snd measurable_snd).map
          (fun z : (A × A) × A => (z.1.1, z.2)) := by
  have hVm : Measurable V := hV.mono ((Filtration.natural Z hZ).le s) le_rfl
  have hpair : Measurable (fun ω => (V ω, Z s ω)) := hVm.prodMk (hZ s).measurable
  have hmap : Measurable (fun z : (A × A) × A => (z.1.1, z.2)) := by fun_prop
  apply Measure.ext_prod
  intro U W hU hW
  have hCU : MeasurableSet[Filtration.natural Z hZ s] (V ⁻¹' U ∩ C) := (hV hU).inter hC
  have hfuture := natural_markov_future_law μ Q Z hZ hMarkov s t hst (V ⁻¹' U ∩ C) hCU
  have he := congrArg (fun ν : Measure A => ν W) hfuture
  rw [Measure.map_apply (hZ t).measurable hW, Measure.restrict_apply ((hZ t).measurable hW),
    Measure.bind_apply hW (Q.kernel s t).aemeasurable,
    lintegral_map ((Q.kernel s t).measurable_coe hW) (hZ s).measurable] at he
  rw [Measure.map_apply (hVm.prodMk (hZ t).measurable) (hU.prod hW),
    Measure.restrict_apply ((hVm.prodMk (hZ t).measurable) (hU.prod hW)),
    Measure.map_apply hmap (hU.prod hW)]
  have hpre : (fun z : (A × A) × A => (z.1.1, z.2)) ⁻¹' (U ×ˢ W) =
      (U ×ˢ (univ : Set A)) ×ˢ W := by ext z; simp
  rw [hpre, Measure.compProd_apply_prod (hU.prod MeasurableSet.univ) hW]
  simp only [Kernel.comap_apply]
  have hmi := setLIntegral_map (μ := μ.restrict C) (hU.prod MeasurableSet.univ)
    ((Q.kernel s t).measurable_coe hW |>.comp measurable_snd) hpair
  simp only [Function.comp_def] at hmi
  rw [hmi]
  have hpairpre : (fun ω => (V ω, Z s ω)) ⁻¹' (U ×ˢ (univ : Set A)) = V ⁻¹' U := by
    ext ω; simp
  rw [hpairpre, Measure.restrict_restrict (hVm hU)]
  convert he using 1
  congr 1
  ext ω
  simp [and_assoc, and_comm]

end InterlacingDiffusions
