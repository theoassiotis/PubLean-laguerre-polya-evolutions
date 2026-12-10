module

public import InterlacingDiffusions.Kernel.ProcessDoobFuture
import Mathlib.Tactic

/-! Actual normalization and finite-horizon consistency of Doob densities.
Only the initial h-value is cancelled; zero values at later/cemetery states
are permitted, and no initial h-integrability premise is imposed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]

omit [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A] in
/-- The exact eigenintegral transforms a terminal/retained-initial ratio.
There is no division by h at the intermediate state x. -/
theorem ProcessDoobEigenData.lintegral_ratio
    {Q : MarkovTransitionFamily A} {h : A → ℝ≥0∞} {r : ℝ≥0 → ℝ≥0∞}
    (E : ProcessDoobEigenData Q h r) (s t : ℝ≥0) (hst : s ≤ t) (a x : A) :
    (∫⁻ y, r t * h y / h a ∂Q.kernel s t x) = r s * h x / h a := by
  have hrt : r t = r s * r (t-s) := by
    rw [← E.add_r, add_tsub_cancel_of_le hst]
  calc
    _ = (r t * ∫⁻ y, h y ∂Q.kernel s t x) / h a := by
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const (f := fun y => r t * h y) _ (measurable_const.mul E.measurable_h),
        lintegral_const_mul _ E.measurable_h]
    _ = (r s * (r (t-s) * ∫⁻ y, h y ∂Q.kernel s t x)) / h a := by rw [hrt, mul_assoc]
    _ = _ := by rw [E.eigen s t hst x]

set_option backward.isDefEq.respectTransparency false in
/-- Actual density-integral consistency on EVERY original natural-past
event, derived through the genuine retained-initial joint law and Fubini. -/
theorem processDoob_density_consistent_of_markov
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (Q : MarkovTransitionFamily A) (Z : ℝ≥0 → Ω → A)
    (hZ : ∀ t, StronglyMeasurable (Z t))
    (hMarkov : HasNaturalMarkovProperty μ Z hZ Q)
    (h : A → ℝ≥0∞) (r : ℝ≥0 → ℝ≥0∞) (E : ProcessDoobEigenData Q h r)
    (s t : ℝ≥0) (hst : s ≤ t) (C : Set Ω)
    (hC : MeasurableSet[Filtration.natural Z hZ s] C) :
    (∫⁻ ω in C, processDoobDensity Z h r t ω ∂μ) =
      ∫⁻ ω in C, processDoobDensity Z h r s ω ∂μ := by
  have hV : @Measurable Ω A (Filtration.natural Z hZ s) inferInstance (Z 0) :=
    ((Filtration.stronglyAdapted_natural hZ).stronglyMeasurable_le (show (0 : ℝ≥0) ≤ s from bot_le)).measurable
  have hjoint := natural_markov_retained_joint_law μ Q Z hZ hMarkov s t hst (Z 0) hV C hC
  let F : A × A → ℝ≥0∞ := fun z => r t * h z.2 / h z.1
  have hF : Measurable F := (measurable_const.mul (E.measurable_h.comp measurable_snd)).div
    (E.measurable_h.comp measurable_fst)
  have hmap : Measurable (fun z : (A × A) × A => (z.1.1,z.2)) := by fun_prop
  calc
    _ = ∫⁻ z, F z ∂(μ.restrict C).map (fun ω => (Z 0 ω,Z t ω)) :=
      (lintegral_map hF ((hZ 0).measurable.prodMk (hZ t).measurable)).symm
    _ = ∫⁻ z, F (z.1.1,z.2) ∂
        (((μ.restrict C).map (fun ω => (Z 0 ω,Z s ω))) ⊗ₘ
          (Q.kernel s t).comap Prod.snd measurable_snd) := by
      rw [hjoint, lintegral_map hF hmap]
    _ = ∫⁻ z : A × A, ∫⁻ y, F (z.1,y) ∂Q.kernel s t z.2 ∂
        (μ.restrict C).map (fun ω => (Z 0 ω,Z s ω)) := by
      exact Measure.lintegral_compProd (f := fun z : (A × A) × A => F (z.1.1,z.2))
        (hF.comp hmap)
    _ = ∫⁻ z : A × A, r s * h z.2 / h z.1 ∂
        (μ.restrict C).map (fun ω => (Z 0 ω,Z s ω)) := by
      apply lintegral_congr
      intro z
      exact E.lintegral_ratio s t hst z.1 z.2
    _ = _ := by
      exact lintegral_map (f := fun z : A × A => r s * h z.2 / h z.1)
        ((measurable_const.mul (E.measurable_h.comp measurable_snd)).div
          (E.measurable_h.comp measurable_fst))
        ((hZ 0).measurable.prodMk (hZ s).measurable)

/-- Full latent FDD supply the process Markov input to the actual density
consistency theorem; no observed moment or density martingale is a premise. -/
theorem processDoob_density_consistent
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure A) [IsProbabilityMeasure ν]
    (Q : MarkovTransitionFamily A) (Z : ℝ≥0 → Ω → A)
    (hZ : ∀ t, StronglyMeasurable (Z t))
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z ν Q)
    (h : A → ℝ≥0∞) (r : ℝ≥0 → ℝ≥0∞) (E : ProcessDoobEigenData Q h r)
    (s t : ℝ≥0) (hst : s ≤ t) (C : Set Ω)
    (hC : MeasurableSet[Filtration.natural Z hZ s] C) :
    (∫⁻ ω in C, processDoobDensity Z h r t ω ∂μ) =
      ∫⁻ ω in C, processDoobDensity Z h r s ω ∂μ :=
  processDoob_density_consistent_of_markov μ Q Z hZ
    (hasNaturalMarkovProperty_of_markovFDD μ ν Q Z hZ hFDD) h r E s t hst C hC


/-- The actual initial density equals1 almost surely using only the initial
positive support. h is allowed to vanish elsewhere and ν(h) may be infinite. -/
theorem processDoob_density_zero_ae
    (μ : Measure Ω) (ν : Measure A)
    (Q : MarkovTransitionFamily A) (Z : ℝ≥0 → Ω → A)
    (hZ : ∀ t, StronglyMeasurable (Z t))
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z ν Q)
    (h : A → ℝ≥0∞) (r : ℝ≥0 → ℝ≥0∞) (E : ProcessDoobEigenData Q h r)
    (hinit : ∀ᵐ a ∂ν, h a ≠ 0) :
    processDoobDensity Z h r 0 =ᵐ[μ] (fun _ => 1) := by
  have hm : ∀ᵐ a ∂μ.map (Z 0), h a ≠ 0 := by
    rw [hFDD.initial]
    exact hinit
  have hsample := ae_of_ae_map (hZ 0).measurable.aemeasurable hm
  filter_upwards [hsample] with ω hω
  simp only [processDoobDensity, E.zero_r, one_mul]
  exact ENNReal.div_self hω (E.finite_h _)

/-- Actual unit normalization is proved from the eigenrelation and genuine
process law. No unit-weight or h-moment hypothesis is assumed. -/
theorem lintegral_processDoobDensity
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure A) [IsProbabilityMeasure ν]
    (Q : MarkovTransitionFamily A) (Z : ℝ≥0 → Ω → A)
    (hZ : ∀ t, StronglyMeasurable (Z t))
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z ν Q)
    (h : A → ℝ≥0∞) (r : ℝ≥0 → ℝ≥0∞) (E : ProcessDoobEigenData Q h r)
    (hinit : ∀ᵐ a ∂ν, h a ≠ 0) (T : ℝ≥0) :
    (∫⁻ ω, processDoobDensity Z h r T ω ∂μ) = 1 := by
  have hc := processDoob_density_consistent μ ν Q Z hZ hFDD h r E
    0 T bot_le univ MeasurableSet.univ
  simp only [setLIntegral_univ] at hc
  rw [hc, lintegral_congr_ae (processDoob_density_zero_ae μ ν Q Z hZ hFDD h r E hinit)]
  simp

/-- The actual finite-horizon Doob change of law is a probability measure,
including h=0 at a cemetery state outside the initial support. -/
theorem isProbabilityMeasure_processDoobMeasure
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure A) [IsProbabilityMeasure ν]
    (Q : MarkovTransitionFamily A) (Z : ℝ≥0 → Ω → A)
    (hZ : ∀ t, StronglyMeasurable (Z t))
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z ν Q)
    (h : A → ℝ≥0∞) (r : ℝ≥0 → ℝ≥0∞) (E : ProcessDoobEigenData Q h r)
    (hinit : ∀ᵐ a ∂ν, h a ≠ 0) (T : ℝ≥0) :
    IsProbabilityMeasure (processDoobMeasure μ Z h r T) := by
  constructor
  rw [processDoobMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_processDoobDensity μ ν Q Z hZ hFDD h r E hinit T

/-- Finite-horizon Doob measures agree on every original natural-past event.
No global or infinite-horizon changed measure is asserted. -/
theorem processDoobMeasure_consistent
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure A) [IsProbabilityMeasure ν]
    (Q : MarkovTransitionFamily A) (Z : ℝ≥0 → Ω → A)
    (hZ : ∀ t, StronglyMeasurable (Z t))
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z ν Q)
    (h : A → ℝ≥0∞) (r : ℝ≥0 → ℝ≥0∞) (E : ProcessDoobEigenData Q h r)
    (s t : ℝ≥0) (hst : s ≤ t) (C : Set Ω)
    (hC : MeasurableSet[Filtration.natural Z hZ s] C) :
    processDoobMeasure μ Z h r t C = processDoobMeasure μ Z h r s C := by
  have hCm : MeasurableSet C := (Filtration.natural Z hZ).le s C hC
  rw [processDoobMeasure, processDoobMeasure, withDensity_apply _ hCm, withDensity_apply _ hCm]
  exact processDoob_density_consistent μ ν Q Z hZ hFDD h r E s t hst C hC

/-- Actual normalization, probability and full natural-past consistency from
full latent FDD and the exact all-time eigenintegral. Initial h integrability
and strict positivity away from the initial support are not assumed. -/
theorem processDoob_probability_and_consistency
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure A) [IsProbabilityMeasure ν]
    (Q : MarkovTransitionFamily A) (Z : ℝ≥0 → Ω → A)
    (hZ : ∀ t, StronglyMeasurable (Z t))
    (hFDD : HasMarkovFiniteDimensionalLaws μ Z ν Q)
    (h : A → ℝ≥0∞) (r : ℝ≥0 → ℝ≥0∞) (E : ProcessDoobEigenData Q h r)
    (hinit : ∀ᵐ a ∂ν, h a ≠ 0) :
    (∀ T, ∫⁻ ω, processDoobDensity Z h r T ω ∂μ = 1) ∧
    (∀ T, IsProbabilityMeasure (processDoobMeasure μ Z h r T)) ∧
    (∀ s t, s ≤ t → ∀ C : Set Ω, MeasurableSet[Filtration.natural Z hZ s] C →
      processDoobMeasure μ Z h r t C = processDoobMeasure μ Z h r s C) :=
  ⟨lintegral_processDoobDensity μ ν Q Z hZ hFDD h r E hinit,
    isProbabilityMeasure_processDoobMeasure μ ν Q Z hZ hFDD h r E hinit,
    processDoobMeasure_consistent μ ν Q Z hZ hFDD h r E⟩

end InterlacingDiffusions
