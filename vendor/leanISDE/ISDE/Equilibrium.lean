import ISDE.Dynamics
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic




open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ISDE

/-- The numerator of the Bessel kernel evaluated at positive squared arguments. -/
noncomputable def besselNumerator (η x y : ℝ) : ℝ :=
  let J := fun (a z : ℝ) => (Complex.besselJ (a : ℂ) (z : ℂ)).re
  Real.sqrt x * J (η + 1) (Real.sqrt x) * J η (Real.sqrt y) -
    Real.sqrt y * J (η + 1) (Real.sqrt y) * J η (Real.sqrt x)

/-- The Bessel kernel of Definition 1.5, with its removable diagonal value. -/
noncomputable def besselKernel (η x y : ℝ) : ℝ :=
  if x = y then deriv (fun u => besselNumerator η u y) x / 2
  else besselNumerator η x y / (2 * (x - y))

noncomputable def inverseBesselKernel (η x y : ℝ) : ℝ :=
  4 / (x * y) * besselKernel η (4 / x) (4 / y)

noncomputable def inverseBesselCorrelation {n : ℕ} (η : ℝ) (y : Fin n → ℝ) : ℝ :=
  Matrix.det (fun i j => inverseBesselKernel η (y i) (y j))

/-- A decreasing labelling of a simple locally finite configuration on (0,∞).
Factorial-moment tests sum over ordered distinct labels and use Lebesgue measure
on the positive orthant. The determinant is interpreted as its nonnegative density. -/
def IsInverseBessel (η : ℝ) (ν : ProbabilityMeasure WPlus) : Prop :=
  (∀ᵐ x ∂(ν : Measure WPlus), IsStrict x ∧ Tendsto x.val atTop (𝓝 0)) ∧
  ∀ n : ℕ,
    let v := volume.restrict {y : Fin (n + 1) → ℝ | ∀ i, 0 < y i}
    (∀ᵐ y ∂v, 0 ≤ inverseBesselCorrelation η y) ∧
    ∀ (f : (Fin (n + 1) → ℝ) → ℝ≥0∞), Measurable f →
      (∫⁻ x : WPlus, ∑' e : Fin (n + 1) ↪ ℕ, f (fun i => x.val (e i)) ∂(ν : Measure WPlus)) =
        ∫⁻ y, f y * ENNReal.ofReal (inverseBesselCorrelation η y) ∂v

def IsEquilibriumLift (ν : ProbabilityMeasure WPlus) (μ : ProbabilityMeasure OmegaPlus) : Prop :=
  (∀ᵐ z ∂(μ : Measure OmegaPlus), MassIsExact z) ∧ particleLaw μ = ν

/-- Defined objects in Theorems 1.7 and 1.9, specified by Definitions 1.5 and 1.6. -/
structure BesselEquilibrium (η : ℝ) where
  inverseBessel : ProbabilityMeasure WPlus
  enhanced : ProbabilityMeasure OmegaPlus
  inverseBessel_spec : IsInverseBessel η inverseBessel
  inverseBessel_unique (ν : ProbabilityMeasure WPlus) :
    IsInverseBessel η ν → ν = inverseBessel
  enhanced_spec : IsEquilibriumLift inverseBessel enhanced
  enhanced_unique (μ : ProbabilityMeasure OmegaPlus) :
    IsEquilibriumLift inverseBessel μ → μ = enhanced

/-- Existence obligation for the objects denoted by IBes and M in the source. -/
def BesselEquilibriumExists : Prop := ∀ η : ℝ, -1 < η → Nonempty (BesselEquilibrium η)

end ISDE
