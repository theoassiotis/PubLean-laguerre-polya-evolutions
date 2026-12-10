module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Group.ZeroAtInfty
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Source conventions from arXiv:1703.01813v3, §§2–5. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology ZeroAtInfty

namespace HuaPickrell

abbrev Chamber (n : ℕ) := {x : Fin n → ℝ // Monotone x}

def Strict {n : ℕ} (x : Chamber n) : Prop := StrictMono x.val

noncomputable def chamberVolume (n : ℕ) : Measure (Chamber n) :=
  (volume : Measure (Fin n → ℝ)).comap Subtype.val

noncomputable def vandermonde {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (x j - x i)

def Interlaces {n : ℕ} (x : Chamber (n + 1)) (y : Chamber n) : Prop :=
  ∀ i : Fin n, x.val i.castSucc ≤ y.val i ∧ y.val i ≤ x.val i.succ

noncomputable def a (x : ℝ) : ℝ := 1 + x ^ 2

noncomputable def sigma (x : ℝ) : ℝ := Real.sqrt (2 * a x)

noncomputable def drift (s : ℂ) (n : ℕ) (x : ℝ) : ℝ :=
  (2 - 2 * (n : ℝ) - 2 * s.re) * x + 2 * s.im

noncomputable def particleDrift (s : ℂ) (n : ℕ) (i : Fin n) (x : Chamber n) : ℝ :=
  drift s n (x.val i) +
    ∑ j ∈ Finset.univ.erase i, 2 * a (x.val i) / (x.val i - x.val j)

noncomputable def dualDrift (s : ℂ) (n : ℕ) (x : ℝ) : ℝ :=
  (2 * (n : ℝ) + 2 * s.re) * x - 2 * s.im

noncomputable def generator (s : ℂ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  a x * deriv (deriv f) x + drift s n x * deriv f x

noncomputable def dualGenerator (s : ℂ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  a x * deriv (deriv f) x + dualDrift s n x * deriv f x

noncomputable def speed (s : ℂ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.rpow (a x) (-s.re - (n : ℝ)) * Real.exp (2 * s.im * Real.arctan x)

noncomputable def dualSpeed (s : ℂ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.rpow (a x) (s.re + (n : ℝ) - 1) * Real.exp (-2 * s.im * Real.arctan x)

noncomputable def dualEigenfunction (s : ℂ) (n : ℕ) (x : ℝ) : ℝ :=
  (dualSpeed s (n + 1) x)⁻¹

noncomputable def dualEigenvalue (s : ℂ) (n : ℕ) : ℝ := -2 * (n : ℝ) - 2 * s.re

noncomputable def eigenvalue (s : ℂ) (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1) * (-2 * (n : ℝ) + 1 - 3 * s.re) / 3

abbrev Time := ℝ≥0

abbrev TransitionDensity := Time → ℝ → ℝ → ℝ

noncomputable def karlinMcGregor {n : ℕ} (p : TransitionDensity) (t : Time)
    (x y : Chamber n) : ℝ :=
  Matrix.det (fun i j : Fin n => p t (x.val i) (y.val j))

noncomputable def hpDensity {n : ℕ} (s : ℂ) (p : TransitionDensity) (t : Time)
    (x y : Chamber n) : ℝ :=
  Real.exp (-eigenvalue s n * (t : ℝ)) *
    (vandermonde y.val / vandermonde x.val) * karlinMcGregor p t x y

structure MarkovSemigroup (X : Type*) [MeasurableSpace X] where
  kernel : Time → Kernel X X
  isMarkov : ∀ t, IsMarkovKernel (kernel t)
  zero : kernel 0 = Kernel.id
  add : ∀ t u, kernel (t + u) = (kernel u).comp (kernel t)

noncomputable def kernelAction {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) (f : Y → ℝ) (x : X) : ℝ := ∫ y, f y ∂K x

def MapsC0 {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] (K : Kernel X Y) : Prop :=
  ∀ f : C₀(Y, ℝ), ∃ g : C₀(X, ℝ), ∀ x, g x = kernelAction K f x

def IsFeller {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (P : MarkovSemigroup X) : Prop :=
  ∀ f : C₀(X, ℝ), ∃ u : Time → C₀(X, ℝ),
    (∀ t x, u t x = kernelAction (P.kernel t) f x) ∧ Tendsto u (𝓝 0) (𝓝 f)

def IsInvariant {X : Type*} [MeasurableSpace X] (P : MarkovSemigroup X)
    (μ : ProbabilityMeasure X) : Prop :=
  ∀ t, (P.kernel t) ∘ₘ (μ : Measure X) = (μ : Measure X)

def IsUniqueInvariant {X : Type*} [MeasurableSpace X] (P : MarkovSemigroup X)
    (μ : ProbabilityMeasure X) : Prop :=
  IsInvariant P μ ∧ ∀ ν : ProbabilityMeasure X, IsInvariant P ν → ν = μ

/-- The density specifies positive times and starts in the open chamber. The closed-chamber
kernel is characterized by the SDE in the main declaration. -/
def HasHPInteriorDensity {n : ℕ} (s : ℂ) (p : TransitionDensity)
    (P : MarkovSemigroup (Chamber n)) : Prop :=
  ∀ t : Time, 0 < t → ∀ x : Chamber n, Strict x →
    (∀ y, 0 ≤ hpDensity s p t x y) ∧
    P.kernel t x = (chamberVolume n).withDensity (fun y => ENNReal.ofReal (hpDensity s p t x y))

noncomputable def spectralLinkDensity {n : ℕ} (x : Chamber (n + 1)) (y : Chamber n) : ℝ := by
  classical
  exact if Interlaces x y then (n.factorial : ℝ) * vandermonde y.val / vandermonde x.val else 0

/-- The strict-start density and its weakly continuous extension, as in §2.2. -/
def IsSpectralLink {n : ℕ} (K : Kernel (Chamber (n + 1)) (Chamber n)) : Prop :=
  IsMarkovKernel K ∧
  (∀ x : Chamber (n + 1), Strict x →
    K x = (chamberVolume n).withDensity (fun y => ENNReal.ofReal (spectralLinkDensity x y))) ∧
  ∀ f : Chamber n →ᵇ ℝ, Continuous (kernelAction K f)

noncomputable def hpWeight (s : ℂ) (n : ℕ) (x : Chamber n) : ℝ :=
  (vandermonde x.val) ^ 2 * ∏ i : Fin n, speed s n (x.val i)

noncomputable def hpNormalizer (s : ℂ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (hpWeight s n x) ∂chamberVolume n

def IsFiniteHPLaw (s : ℂ) (n : ℕ) (μ : ProbabilityMeasure (Chamber n)) : Prop :=
  0 < hpNormalizer s n ∧ hpNormalizer s n < ∞ ∧
  (μ : Measure (Chamber n)) =
    (chamberVolume n).withDensity (fun x => (hpNormalizer s n)⁻¹ * ENNReal.ofReal (hpWeight s n x))

/-- Coordinates are ordered as α⁺, α⁻, γ₁, δ. The topology is the product subspace
topology in these coordinates, as in §2.1. -/
abbrev BoundaryCoordinates := (ℕ → ℝ) × (ℕ → ℝ) × ℝ × ℝ

abbrev Boundary :=
  {w : BoundaryCoordinates //
    Antitone w.1 ∧ Antitone w.2.1 ∧ (∀ k, 0 ≤ w.1 k) ∧ (∀ k, 0 ≤ w.2.1 k) ∧
    Summable (fun k => w.1 k ^ 2) ∧ Summable (fun k => w.2.1 k ^ 2) ∧
    (∑' k, w.1 k ^ 2) + (∑' k, w.2.1 k ^ 2) ≤ w.2.2.2}

noncomputable def Boundary.gamma2 (w : Boundary) : ℝ :=
  w.val.2.2.2 - (∑' k, w.val.1 k ^ 2) - (∑' k, w.val.2.1 k ^ 2)

noncomputable def Boundary.characteristic (w : Boundary) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (w.val.2.2.1 : ℂ) * (t : ℂ) -
    ((w.gamma2 * t ^ 2 / 2 : ℝ) : ℂ)) *
  (∏' k, Complex.exp (-Complex.I * (w.val.1 k : ℂ) * (t : ℂ)) /
    (1 - Complex.I * (w.val.1 k : ℂ) * (t : ℂ))) *
  (∏' k, Complex.exp (Complex.I * (w.val.2.1 k : ℂ) * (t : ℂ)) /
    (1 + Complex.I * (w.val.2.1 k : ℂ) * (t : ℂ)))

abbrev Hermitian (n : ℕ) := {H : Matrix (Fin n) (Fin n) ℂ // H.IsHermitian}

noncomputable instance (n : ℕ) : MeasurableSpace (Hermitian n) := borel _

instance (n : ℕ) : BorelSpace (Hermitian n) := ⟨rfl⟩

noncomputable def orderedSpectrum {n : ℕ} (H : Hermitian n) : Chamber n :=
  ⟨fun i => H.property.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev), by
    intro i j hij
    exact H.property.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)⟩

/-- The restriction of the ergodic matrix law to its n × n corner, specified at every
Hermitian Fourier argument by the spectral form of Theorem 2.1. -/
def IsBoundaryMatrixLaw {n : ℕ} (w : Boundary) (μ : ProbabilityMeasure (Hermitian n)) : Prop :=
  ∀ T : Hermitian n,
    (∫ H : Hermitian n, Complex.exp (Complex.I * ((Matrix.trace (T.val * H.val)).re : ℂ))
      ∂(μ : Measure (Hermitian n))) =
      ∏ i : Fin n, w.characteristic (T.property.eigenvalues i)

def IsBoundaryLink {n : ℕ} (K : Kernel Boundary (Chamber n)) : Prop :=
  IsMarkovKernel K ∧ ∀ w : Boundary, ∃ μ : ProbabilityMeasure (Hermitian n),
    IsBoundaryMatrixLaw w μ ∧ K w = (μ : Measure (Hermitian n)).map orderedSpectrum

/-- Index k refers to the positive level N = k + 1. -/
abbrev FiniteFamily := (k : ℕ) → MarkovSemigroup (Chamber (k + 1))
abbrev BoundaryLinks := (k : ℕ) → Kernel Boundary (Chamber (k + 1))

def BoundaryCompatible (links : BoundaryLinks) (P : FiniteFamily)
    (Q : MarkovSemigroup Boundary) : Prop :=
  ∀ (k : ℕ) (t : Time) (f : C₀(Chamber (k + 1), ℝ)) (w : Boundary),
    kernelAction (Q.kernel t) (kernelAction (links k) f) w =
      kernelAction (links k) (kernelAction ((P k).kernel t) f) w

def IsBoundaryHPLaw (s : ℂ) (links : BoundaryLinks) (μ : ProbabilityMeasure Boundary) : Prop :=
  ∀ k, ∃ ν : ProbabilityMeasure (Chamber (k + 1)),
    IsFiniteHPLaw s (k + 1) ν ∧
      (links k) ∘ₘ (μ : Measure Boundary) = (ν : Measure (Chamber (k + 1)))

end HuaPickrell
