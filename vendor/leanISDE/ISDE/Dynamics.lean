import ISDE.WeakSolution
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! Continuous Feller Markov laws and their projections.
See Definition 2.5 and Theorem 1.3 including footnote 6. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators NNReal ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

structure MarkovSemigroup (E : Type*) [MeasurableSpace E] where
  kernel : Time → Kernel E E
  markov (t : Time) : IsMarkovKernel (kernel t)
  zero : kernel 0 = Kernel.id
  add (s t : Time) : kernel (s + t) = kernel t ∘ₖ kernel s

/-- Probability kernels supply positivity, the contraction bound and conservativity. -/
def IsFeller {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (P : MarkovSemigroup E) : Prop :=
  (∀ (t : Time) (f : C₀(E, ℝ)), ∃ g : C₀(E, ℝ),
    ∀ x, g x = ∫ y, f y ∂P.kernel t x) ∧
  ∀ (f : C₀(E, ℝ)) x,
    Tendsto (fun t => ∫ y, f y ∂P.kernel t x) (𝓝 0) (𝓝 (f x))

def pathFiltration {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetrizableSpace E] [SecondCountableTopology E] :
    Filtration Time (inferInstance : MeasurableSpace (Path E)) :=
  Filtration.natural (fun t (p : Path E) => p t)
    (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)

noncomputable def mix {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (Q : Kernel E F) [IsMarkovKernel Q] (ν : ProbabilityMeasure E) : ProbabilityMeasure F :=
  ⟨Q ∘ₘ (ν : Measure E), inferInstance⟩

/-- The strong Markov equality tested on each event in the stopped natural filtration.
The canonical paths are continuous and times may be almost surely finite. -/
def StrongMarkovLaw {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetrizableSpace E] [SecondCountableTopology E] (P : MarkovSemigroup E)
    (μ : ProbabilityMeasure (Path E)) : Prop :=
  ∀ (τ : Path E → WithTop Time) (hτ : IsStoppingTime pathFiltration τ),
    (∀ᵐ p ∂(μ : Measure _), τ p ≠ ⊤) →
    ∀ (t : Time) (A : Set (Path E)), MeasurableSet[hτ.measurableSpace] A →
    ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      (∫ p in A, f (p ((τ p).untopA + t)) ∂(μ : Measure _)) =
        ∫ p in A, (∫ y, f y ∂P.kernel t (p (τ p).untopA)) ∂(μ : Measure _)

structure PathFamily {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetrizableSpace E] [SecondCountableTopology E] (P : MarkovSemigroup E) where
  kernel : Kernel E (Path E)
  markov : IsMarkovKernel kernel
  starts (x : E) : Measure.map (fun p : Path E => p 0) (kernel x) = Measure.dirac x
  strongMarkov (ν : ProbabilityMeasure E) : StrongMarkovLaw P (@mix _ _ _ _ kernel markov ν)

def pointLaw {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetrizableSpace E] [SecondCountableTopology E] {P : MarkovSemigroup E}
    (Q : PathFamily P) (x : E) : ProbabilityMeasure (Path E) :=
  ⟨Q.kernel x, @IsMarkovKernel.isProbabilityMeasure _ _ _ _ Q.kernel Q.markov x⟩

noncomputable def pathLaw {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetrizableSpace E] [SecondCountableTopology E] {P : MarkovSemigroup E}
    (Q : PathFamily P) (ν : ProbabilityMeasure E) : ProbabilityMeasure (Path E) :=
  @mix _ _ _ _ Q.kernel Q.markov ν

noncomputable def timeLaw {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : ProbabilityMeasure (Path E)) (t : Time) : ProbabilityMeasure E :=
  μ.map (fun p => p t)

noncomputable def projectedLaw (μ : ProbabilityMeasure (Path OmegaPlus)) :
    ProbabilityMeasure (Path WPlus) :=
  μ.map projectPath

noncomputable def particleLaw (μ : ProbabilityMeasure OmegaPlus) : ProbabilityMeasure WPlus :=
  μ.map particles

/-- The deterministic-time Markov property in the projected process's own filtration,
in the conditional expectation form (138). -/
def HasProjectedMarkovProperty (μ : ProbabilityMeasure (Path WPlus)) : Prop :=
  ∀ s t : Time, s ≤ t → ∀ B : Set WPlus, MeasurableSet B →
    let law : Measure (Path WPlus) := μ
    let Y := fun p : Path WPlus => B.indicator (fun _ => (1 : ℝ)) (p t)
    let m := MeasurableSpace.comap (fun p : Path WPlus => p s) inferInstance
    law[Y | pathFiltration s] =ᵐ[law] law[Y | m]

/-- The square distance in (12), on the particle coordinates. -/
noncomputable def particleSquareDistance (x y : OmegaPlus) : ℝ :=
  ∑' i : ℕ, ((particles x).val i - (particles y).val i) ^ 2

/-- The coupling in (12) is a joint law with all prescribed marginals.
A single full-probability event works on every compact time interval. -/
def HasL2Coupling (ν : ℕ → ProbabilityMeasure (Path OmegaPlus))
    (μ : ProbabilityMeasure (Path OmegaPlus)) : Prop :=
  ∃ c : ProbabilityMeasure ((ℕ → Path OmegaPlus) × Path OmegaPlus),
    (∀ n, c.map (fun p => p.1 n) = ν n) ∧
    c.map Prod.snd = μ ∧
    ∀ᵐ p ∂(c : Measure ((ℕ → Path OmegaPlus) × Path OmegaPlus)), ∀ T : Time,
      Tendsto (fun n : ℕ =>
        sSup ((fun t => particleSquareDistance (p.1 n t) (p.2 t)) '' Icc 0 T))
        atTop (𝓝 0)

/-- Path laws of the scaled finite diffusions embedded in the enhanced state. -/
noncomputable def scaledPathLaw {η : ℝ} (F : FiniteSystem η) (n : ℕ) (x : WFin (n + 1)) :
    ProbabilityMeasure (Path OmegaPlus) :=
  (F.law n x).map embedPath

/-- Equations (11) and (12) apply to every deterministic initial state and approximation. -/
def IsScalingLimit {η : ℝ} (F : FiniteSystem η) {P : MarkovSemigroup OmegaPlus}
    (Q : PathFamily P) : Prop :=
  ∀ (a : OmegaPlus) (x : (n : ℕ) → WFin (n + 1)),
    Tendsto (fun n : ℕ => embedScaled (x n)) atTop (𝓝 a) →
    let ν := fun n => scaledPathLaw F n (x n)
    Tendsto ν atTop (𝓝 (pointLaw Q a)) ∧ HasL2Coupling ν (pointLaw Q a)

def IsInvariant {E : Type*} [MeasurableSpace E] (P : MarkovSemigroup E)
    (ν : ProbabilityMeasure E) : Prop :=
  ∀ t, P.kernel t ∘ₘ (ν : Measure E) = (ν : Measure E)

end ISDE
