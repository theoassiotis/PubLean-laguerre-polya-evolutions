import InverseWishart.FactorialMeasure
import InverseWishart.LaguerreHardEdge
import Batteries.Tactic.OpenPrivate

/-! Compact factorial identities determine the companion inverse-Bessel
Borel measures and exclude positive collisions at rank two. These steps use
only the identities for the spectral law. Inverse-Wishart matrix recovery and
finite Weyl integration enter the proof of the identities upstream. -/

open scoped Classical ENNReal NNReal
open Filter MeasureTheory Set

namespace ISDE

open InverseWishart InverseWishart.Draft

-- These checked measure arguments are private in companion commit 2a6ddc4b.
open private lintegral_factorialMeasure finiteOnCompacts_of_lintegral_test
  positive_collision_null pairDiagonal pairDiagonal_null from InverseWishart.FactorialMeasure

/-- Equality of the compact real factorial integrals implies equality of
Borel factorial measures on the positive tuple space. -/
theorem inverseWishartFactorialMeasure_eq_inverseBessel_of_compactTests
    (η : ℝ) (hη : -1 < η) (m : ProbabilityMeasure Omega) (r : ℕ)
    (hTests : ∀ (φ : (Fin r → Positive) → ℝ), Continuous φ → HasCompactSupport φ →
      Integrable (factorialTest φ) m.toMeasure ∧
      Integrable (correlationTest (inverseBesselKernel η) φ)
        (Measure.pi fun _ : Fin r => positiveLebesgue) ∧
      (∫ ω, factorialTest φ ω ∂m.toMeasure) =
        ∫ x, correlationTest (inverseBesselKernel η) φ x ∂(Measure.pi fun _ : Fin r => positiveLebesgue)) :
    factorialMeasure r m.toMeasure = inverseBesselCorrelationMeasure η r := by
  let μ := factorialMeasure r m.toMeasure
  let ρ := inverseBesselCorrelationMeasure η r
  have hk := inverseLaguerreKernelLimit_of_hardEdge laguerreHardEdgeLimit
  have hn (x : Fin r → Positive) : 0 ≤ kernelDet (inverseBesselKernel η) x :=
    inverseBesselKernelDet_nonneg_of_limit hk η hη x
  have hmeas : Measurable (kernelDet (n := r) (inverseBesselKernel η)) := by
    have h := measurable_correlationTest (r := r) (φ := fun _ => 1)
      (measurable_inverseBesselKernel_of_limit hk η hη) measurable_const
    have heq : correlationTest (inverseBesselKernel η) (fun _ : Fin r → Positive => 1) =
        kernelDet (inverseBesselKernel η) := by
      funext x
      exact one_mul _
    rwa [heq] at h
  have hTest {φ : (Fin r → Positive) → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
      (hφn : ∀ x, 0 ≤ φ x) :
      (∫⁻ x, ENNReal.ofReal (φ x) ∂μ) = (∫⁻ x, ENNReal.ofReal (φ x) ∂ρ) ∧
        (∫⁻ x, ENNReal.ofReal (φ x) ∂ρ) < ⊤ := by
    obtain ⟨hI, hJ, hE⟩ := hTests φ hφ hs
    have he₁ := lintegral_factorialMeasure m.toMeasure hφ.measurable hs hφn hI
    have he₂ : (∫⁻ x, ENNReal.ofReal (φ x) ∂ρ) =
        ENNReal.ofReal (∫ x, correlationTest (inverseBesselKernel η) φ x
          ∂(Measure.pi fun _ : Fin r => positiveLebesgue)) := by
      unfold ρ inverseBesselCorrelationMeasure
      rw [lintegral_withDensity_eq_lintegral_mul _ hmeas.ennreal_ofReal hφ.measurable.ennreal_ofReal,
        ofReal_integral_eq_lintegral_ofReal hJ (Eventually.of_forall fun x => mul_nonneg (hφn x) (hn x))]
      apply lintegral_congr
      intro x
      change ENNReal.ofReal (kernelDet (inverseBesselKernel η) x) * ENNReal.ofReal (φ x) =
        ENNReal.ofReal (φ x * kernelDet (inverseBesselKernel η) x)
      rw [ENNReal.ofReal_mul (hφn x), mul_comm]
    exact ⟨he₁.trans ((congrArg ENNReal.ofReal hE).trans he₂.symm),
      he₂.trans_lt ENNReal.ofReal_lt_top⟩
  have : LocallyCompactSpace Positive := isOpen_Ioi.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts ρ :=
    finiteOnCompacts_of_lintegral_test ρ fun hφ hs hφn => (hTest hφ hs hφn).2
  have : IsFiniteMeasureOnCompacts μ :=
    finiteOnCompacts_of_lintegral_test μ fun hφ hs hφn =>
      (hTest hφ hs hφn).1.trans_lt (hTest hφ hs hφn).2
  change μ = ρ
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro f
  have hφ : Continuous (fun x => (f x : ℝ)) := NNReal.continuous_coe.comp f.continuous
  have hn' (x) : 0 ≤ (f x : ℝ) := NNReal.coe_nonneg _
  have hs : HasCompactSupport (fun x => (f x : ℝ)) := by
    have heq : Function.support (fun x => (f x : ℝ)) = Function.support f := by
      ext x
      simp [Function.support]
    simpa only [HasCompactSupport, tsupport, heq] using f.hasCompactSupport
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn') hφ.measurable.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn') hφ.measurable.aestronglyMeasurable,
    (hTest hφ hs hn').1]

/-- The two-point inverse-Bessel factorial measure is absolutely continuous,
so distinct positive labels have unequal locations almost surely. -/
theorem ae_injOn_positiveInverseWishart_of_rankTwoFactorialMeasure (η : ℝ)
    {m : Measure Omega} (h : factorialMeasure 2 m = inverseBesselCorrelationMeasure η 2) :
    ∀ᵐ ω ∂m, Set.InjOn (alphaPlus ω) {i | 0 < alphaPlus ω i} := by
  have hD : factorialMeasure 2 m pairDiagonal = 0 := by
    rw [h]
    exact withDensity_absolutelyContinuous _ _ pairDiagonal_null
  have hc : ∀ᵐ ω ∂m, ∀ i j : ℕ,
      i ≠ j → ¬(0 < alphaPlus ω i ∧ 0 < alphaPlus ω j ∧ alphaPlus ω i = alphaPlus ω j) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne => (hne hij).elim
    · exact (show ∀ᵐ ω ∂m,
        ¬(0 < alphaPlus ω i ∧ 0 < alphaPlus ω j ∧ alphaPlus ω i = alphaPlus ω j) from
          ae_iff.mpr (by simpa only [not_not] using positive_collision_null hD hij)).mono fun _ h _ => h
  filter_upwards [hc] with ω hω i hi j hj heq
  exact Classical.byContradiction fun hij => hω i j hij ⟨hi, hj, heq⟩

/-- Compact identities at every positive rank give the native determinantal
spectrum specification, including simplicity of the positive configuration. -/
theorem hasDeterminantalPositiveSpectrum_of_compactTests
    (η : ℝ) (hη : -1 < η) (m : ProbabilityMeasure Omega)
    (hTests : ∀ (n : ℕ) (φ : (Fin (n + 1) → Positive) → ℝ),
      Continuous φ → HasCompactSupport φ →
      Integrable (factorialTest φ) m.toMeasure ∧
      Integrable (correlationTest (inverseBesselKernel η) φ)
        (Measure.pi fun _ : Fin (n + 1) => positiveLebesgue) ∧
      (∫ ω, factorialTest φ ω ∂m.toMeasure) =
        ∫ x, correlationTest (inverseBesselKernel η) φ x ∂(Measure.pi fun _ : Fin (n + 1) => positiveLebesgue)) :
    HasDeterminantalPositiveSpectrum m (inverseBesselKernel η) :=
  ⟨ae_injOn_positiveInverseWishart_of_rankTwoFactorialMeasure η
    (inverseWishartFactorialMeasure_eq_inverseBessel_of_compactTests η hη m 2 (hTests 1)), hTests⟩

end ISDE
