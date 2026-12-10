module

public import InterlacingDiffusions.Kernel.ObservationFiltration
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! Actual full-state finite-dimensional law input for a generic
Rogers–Pitman Markov-functions argument. The definitions below contain no
observation posterior or assumed observation-cylinder moment identities. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

/-- A nonnegative-real-time transition family. No time regularity is imposed;
only the actual Markov kernels, diagonal identity and ordered composition. -/
structure MarkovTransitionFamily (A : Type*) [MeasurableSpace A] where
  kernel : ℝ≥0 → ℝ≥0 → Kernel A A
  markov : ∀ s t, IsMarkovKernel (kernel s t)
  identity : ∀ s, kernel s s = Kernel.id
  composition : ∀ s t u, s ≤ t → t ≤ u → kernel t u ∘ₖ kernel s t = kernel s u

attribute [instance] MarkovTransitionFamily.markov

/-- Adjacent time pairs in a finite chronological schedule, starting at s. -/
def markovTimePairs (s : ℝ≥0) : List ℝ≥0 → List (ℝ≥0 × ℝ≥0)
  | [] => []
  | t :: ts => (s,t) :: markovTimePairs t ts

/-- Last observation time, or the supplied starting time for the empty list. -/
def markovLastTime (s : ℝ≥0) : List ℝ≥0 → ℝ≥0
  | [] => s
  | t :: ts => markovLastTime t ts

/-- Actual chronological transitions and terminal observation weights,
followed by an unweighted transition to the terminal time. -/
def markovFiniteObservationKernel {A : Type*} [MeasurableSpace A]
    (P : MarkovTransitionFamily A) (w : ℝ≥0 → A → ℝ≥0)
    (ts : List ℝ≥0) (t : ℝ≥0) : Kernel A A :=
  P.kernel (markovLastTime 0 ts) t ∘ₖ
    observedChain (fun i : ℝ≥0 × ℝ≥0 => P.kernel i.1 i.2)
      (fun i => w i.2) (markovTimePairs 0 ts)

instance {A : Type*} [MeasurableSpace A] (P : MarkovTransitionFamily A)
    (w : ℝ≥0 → A → ℝ≥0) (ts : List ℝ≥0) (t : ℝ≥0) :
    IsSFiniteKernel (markovFiniteObservationKernel P w ts t) := by
  unfold markovFiniteObservationKernel
  infer_instance

/-- The actual event of finitely many full-state observations. -/
def markovCylinder {Ω A : Type*} (Z : ℝ≥0 → Ω → A)
    (ts : List ℝ≥0) (U : ℝ≥0 → Set A) : Set Ω :=
  {ω | ∀ r ∈ ts, Z r ω ∈ U r}

/-- Full latent-state finite-dimensional distributions, expressed as
restricted terminal laws on arbitrary measurable latent cylinder rectangles.
There is no observation map, link, projected transition or posterior in this
input. The initial law is ν, and chronology includes time0 via P.kernel0t. -/
def HasMarkovFiniteDimensionalLaws {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (μ : Measure Ω) (Z : ℝ≥0 → Ω → A) (ν : Measure A)
    (P : MarkovTransitionFamily A) : Prop :=
  ∀ (ts : List ℝ≥0), ts.Pairwise (· ≤ ·) → ∀ t : ℝ≥0,
    (∀ r ∈ ts, r ≤ t) → ∀ U : ℝ≥0 → Set A, (∀ r, MeasurableSet (U r)) →
      (μ.restrict (markovCylinder Z ts U)).map (Z t) =
        markovFiniteObservationKernel P (fun r => (U r).indicator (fun _ => 1)) ts t ∘ₘ ν

/-- The genuine bounded-test Markov property in the original natural
filtration, including every nonnegative real past observation time. -/
def HasNaturalMarkovProperty {Ω A : Type*} [MeasurableSpace Ω]
    [TopologicalSpace A] [MetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure Ω) (X : ℝ≥0 → Ω → A) (hX : ∀ t, StronglyMeasurable (X t))
    (P : MarkovTransitionFamily A) : Prop :=
  ∀ s t : ℝ≥0, s ≤ t → ∀ f : A → ℝ, Measurable f →
    ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
      μ[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[μ]
        fun ω => ∫ a, f a ∂P.kernel s t (X s ω)

end InterlacingDiffusions
