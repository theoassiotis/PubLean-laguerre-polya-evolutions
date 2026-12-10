import ISDE.Intertwiners.BoundaryEquilibrium
import ISDE.Intertwiners.FellerNormContinuity
import ISDE.Intertwiners.SemigroupOrbit

/-! A probability law annihilating a Feller generator on a graph core
is stationary. -/

open MeasureTheory Set
open scoped ZeroAtInfty

namespace ISDE

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [PolishSpace E] [LocallyCompactSpace E]
  {P : MarkovSemigroup E}

theorem isInvariant_of_generatorCore_integral_eq_zero
    (hP : IsFeller P) (μ : ProbabilityMeasure E)
    {C : Submodule ℝ C₀(E, ℝ)} (hC : IsGeneratorCore hP.operator C)
    (hZero : ∀ {f g}, f ∈ C → HasGeneratorValue hP.operator f g →
      ∫ x, g x ∂μ.toMeasure = 0) :
    IsInvariant P μ := by
  let M := integralC0 μ.toMeasure
  have hClosed : IsClosed {v : C₀(E, ℝ) × C₀(E, ℝ) | M v.2 = 0} :=
    isClosed_eq (M.continuous.comp continuous_snd) continuous_const
  have hAll {f g} (h : HasGeneratorValue hP.operator f g) : M g = 0 := by
    have hv : (f, g) ∈ (generatorGraph hP.operator : Set (C₀(E, ℝ) × C₀(E, ℝ))) := h
    rw [← hC.2] at hv
    exact closure_minimal (fun _ hz => hZero hz.1 hz.2) hClosed hv
  intro t
  let _ := P.markov t
  apply measure_ext_of_integral_c0
  intro f
  have h := hAll (hasGeneratorValue_timeIntegral
    hP.continuous_operator hP.operator_add hP.operator_zero f t)
  have he : M (hP.operator t f) = M f := sub_eq_zero.mp (by simpa only [map_sub] using h)
  exact (integral_c0Kernel_measure_comp (P.kernel t) (hP.1 t) μ f).symm.trans he

end ISDE
