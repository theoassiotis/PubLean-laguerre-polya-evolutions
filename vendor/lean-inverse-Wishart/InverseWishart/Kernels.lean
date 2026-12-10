module

public import InverseWishart.State
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Tactic.NormNum

/-! Lebesgue-reference kernels and ordered factorial tests, Sections 1.4 and 4. -/

@[expose] public section

open scoped BigOperators Classical ENNReal
open MeasureTheory

namespace InverseWishart

abbrev Positive := Set.Ioi (0 : ℝ)

noncomputable def positiveLebesgue : Measure Positive :=
  (volume : Measure ℝ).comap Subtype.val

/-- Bessel J of real order at positive real arguments. -/
noncomputable def besselJ (ν z : ℝ) : ℝ :=
  (Complex.besselJ (ν : ℂ) (z : ℂ)).re

/-- Definition 1.5. The diagonal has the standard integral extension. -/
noncomputable def besselKernel (ν : ℝ) (x y : Positive) : ℝ :=
  if x = y then
    (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..1, (besselJ ν (Real.sqrt (t * x.val)))^2
  else
    (Real.sqrt x.val * besselJ (ν + 1) (Real.sqrt x.val) * besselJ ν (Real.sqrt y.val) -
      Real.sqrt y.val * besselJ (ν + 1) (Real.sqrt y.val) * besselJ ν (Real.sqrt x.val)) /
      (2 * (x.val - y.val))

noncomputable def reciprocalEight (x : Positive) : Positive :=
  ⟨8 / x.val, div_pos (by norm_num : (0 : ℝ) < 8) x.property⟩

/-- Theorem 1.6, relative to Lebesgue measure on (0,∞). -/
noncomputable def inverseBesselKernel (ν : ℝ) (x y : Positive) : ℝ :=
  (8 / (x.val * y.val)) * besselKernel ν (reciprocalEight x) (reciprocalEight y)

noncomputable def positiveConfiguration (ω : Omega) : Measure Positive :=
  Measure.sum fun i : ℕ =>
    if h : 0 < alphaPlus ω i then Measure.dirac ⟨alphaPlus ω i, h⟩ else 0

/-- Sum over ordered tuples of distinct particle labels. Zero padding contributes nothing. -/
noncomputable def factorialTest {n : ℕ} (φ : (Fin n → Positive) → ℝ) (ω : Omega) : ℝ :=
  ∑' labels : Fin n ↪ ℕ,
    if h : ∀ j, 0 < alphaPlus ω (labels j) then
      φ (fun j => ⟨alphaPlus ω (labels j), h j⟩)
    else 0

noncomputable def correlationTest {n : ℕ} (K : Positive → Positive → ℝ)
    (φ : (Fin n → Positive) → ℝ) (x : Fin n → Positive) : ℝ :=
  φ x * Matrix.det (Matrix.of fun i j : Fin n => K (x i) (x j))

/-- The law of the positive coordinates, viewed as a simple point process, satisfies (1.4). -/
def HasDeterminantalPositiveSpectrum (m : ProbabilityMeasure Omega)
    (K : Positive → Positive → ℝ) : Prop :=
  (∀ᵐ ω ∂(m : Measure Omega), Set.InjOn (alphaPlus ω) {i | 0 < alphaPlus ω i}) ∧
  ∀ (n : ℕ) (φ : (Fin (n + 1) → Positive) → ℝ), Continuous φ → HasCompactSupport φ →
    Integrable (factorialTest φ) (m : Measure Omega) ∧
    Integrable (correlationTest K φ) (Measure.pi fun _ : Fin (n + 1) => positiveLebesgue) ∧
    (∫ ω, factorialTest φ ω ∂(m : Measure Omega)) =
    ∫ x, correlationTest K φ x ∂(Measure.pi fun _ : Fin (n + 1) => positiveLebesgue)

noncomputable def indexPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2

noncomputable def vandermonde {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∏ p ∈ indexPairs N, (x p.1 - x p.2)

def positiveChamber (N : ℕ) : Set (Fin N → ℝ) :=
  {x | Antitone x ∧ ∀ i, 0 < x i}

noncomputable def inverseLaguerreWeight (ν : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  Real.rpow x (-ν - 2 * (N : ℝ)) * Real.exp (-2 / x)

noncomputable def laguerreWeight (ν : ℝ) (x : ℝ) : ℝ :=
  Real.rpow x ν * Real.exp (-x)

noncomputable def inverseLaguerreEigenvalueLaw (ν : ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  normalize ((volume.restrict (positiveChamber N)).withDensity
    (fun x => ENNReal.ofReal (vandermonde x ^ 2 * ∏ i, inverseLaguerreWeight ν N (x i))))

noncomputable def laguerreEigenvalueLaw (ν : ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  normalize ((volume.restrict (positiveChamber N)).withDensity
    (fun x => ENNReal.ofReal (vandermonde x ^ 2 * ∏ i, laguerreWeight ν (x i))))

end InverseWishart
