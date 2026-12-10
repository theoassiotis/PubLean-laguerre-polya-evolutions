module

public import HuaPickrell.DoobLocalizedLaw
public import HuaPickrell.DoobCutoffLimitLaw
public import HuaPickrell.InteriorLawAssembly
import Mathlib.Tactic

/-! The actual interacting SDE has the source strict Vandermonde transition law. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory BoundedContinuousFunction

namespace HuaPickrell

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The actual strict-start interacting law is the terminal law of the
normalized killed-product path measure. Both processes can use the same
arbitrary supplied Brownian basis. -/
theorem strongHP_terminal_eq_killedDoob
    (D : BrownianBasis n Ω μ) (s : ℂ) {x : Chamber n} (hx : Strict x)
    (X : Time → Ω → Chamber n) (hX : IsStrongHPPath s D x X)
    {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D (ScalarGauge.primalSlope s n) (ScalarGauge.primalIntercept s) x.val Z)
    (T : Time) (hT : 0 < T) :
    μ.map (fun ω => (X T ω).val) =
      (KilledDoobLaw.horizonMeasure (μ := μ) s x.val Z T).map (Z T) := by
  let f₁ : (Fin n → ℝ) →ᵇ ℝ := BoundedContinuousFunction.const _ (1 : ℝ)
  have hXχ (k : ℕ) : AEStronglyMeasurable
      (DoobCutoffLimitLaw.pathCutoff k (fun t ω => (X t ω).val) T) μ := by
    have hi := (DoobLocalizedLaw.localized_physical_tests s D x X hX hx Z hZ T hT k f₁).1
    change AEStronglyMeasurable (fun ω => DoobCutoffExhaustion.cutoff k
      (fun t i => Real.arsinh ((X t ω).val i)) T) μ
    simpa only [f₁, BoundedContinuousFunction.const_apply, mul_one] using hi.aestronglyMeasurable
  have hZχ (k : ℕ) : AEStronglyMeasurable (DoobCutoffLimitLaw.pathCutoff k Z T) μ := by
    have hi := (DoobLocalizedLaw.localized_physical_tests s D x X hX hx Z hZ T hT k f₁).2.1
    change AEStronglyMeasurable (fun ω => DoobCutoffExhaustion.cutoff k
      (fun t i => Real.arsinh (Z t ω i)) T) μ
    simpa only [f₁, BoundedContinuousFunction.const_apply, mul_one] using hi.aestronglyMeasurable
  exact DoobCutoffLimitLaw.strongHP_terminalLaw_eq D s hx X hX hZ T hXχ hZχ
    (fun k f => (DoobLocalizedLaw.localized_physical_tests s D x X hX hx Z hZ T hT k f).2.2)

/-- The strict endpoint identity on the canonical reference basis. -/
theorem strictEndpointLawIdentification : InteriorLawAssembly.StrictEndpointLawIdentification := by
  intro s n _ x hx X hX Z hZ T hT
  exact strongHP_terminal_eq_killedDoob (EndpointSemigroup.referenceBasis n) s hx X hX hZ T hT

theorem canonical_hasHPInteriorDensity (s : ℂ) (n : ℕ) (hn : 0 < n) :
    HasHPInteriorDensity s (ScalarGauge.primalDensity s n) (hpMarkovSemigroup s n hn) :=
  InteriorLawAssembly.canonical_hasHPInteriorDensity strictEndpointLawIdentification s n hn

universe u

 
theorem lemma42 : Lemma42.{u} :=
  InteriorLawAssembly.lemma42_of_strict_endpoint_law strictEndpointLawIdentification

end HuaPickrell
