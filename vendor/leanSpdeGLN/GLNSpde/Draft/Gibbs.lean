module

public import GLNSpde.Draft.Processes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.Pi

/-! The exponential Brownian Gibbs property in logarithmic coordinates, §2.2. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GLNSpde.Draft

abbrev Window (a b : Time) := Set.Icc a b
abbrev BridgePaths (a b : Time) (k : ℕ) := Fin k → C(Window a b, ℝ)

noncomputable def logCoordinate (p : Path UpsilonPlus) (i : ℕ) (t : Time) : ℝ :=
  Real.log ((p t).1.1 i)

noncomputable def bridgeFraction (a b : Time) (t : Window a b) : ℝ :=
  ((t.1 : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))

noncomputable def brownianBridge (a b : Time) (x y : ℝ) (p : Path ℝ) : C(Window a b, ℝ) :=
  ⟨fun t => x + bridgeFraction a b t * (y - x) + p (t.1 - a) -
    bridgeFraction a b t * p (b - a), by unfold bridgeFraction; fun_prop⟩

noncomputable def bridges (W : ProbabilityMeasure (Path ℝ)) (a b : Time) {k : ℕ}
    (x y : Fin k → ℝ) : Measure (BridgePaths a b k) :=
  (Measure.pi (fun _ : Fin k => (W : Measure (Path ℝ)))).map
    (fun p i => brownianBridge a b (x i) (y i) (p i))

@[instance_reducible]
noncomputable def external (l k : ℕ) (a b : Time) : MeasurableSpace (Path UpsilonPlus) :=
  ⨆ q : {q : ℕ × Time // ¬ (l ≤ q.1 ∧ q.1 < l + k ∧ a < q.2 ∧ q.2 < b)},
    MeasurableSpace.comap (fun p => (p q.1.2).1.1 q.1.1) (borel ℝ)

noncomputable def avoiding (p : Path UpsilonPlus) (l k : ℕ) (a b : Time) :
    Set (BridgePaths a b k) :=
  {q | ∀ t : Window a b, StrictAnti (fun i => q i t) ∧
    (∀ i, 0 < l → q i t < logCoordinate p (l - 1) t.1) ∧
    (∀ i, logCoordinate p (l + k) t.1 < q i t)}

noncomputable def bridgeLaw (W : ProbabilityMeasure (Path ℝ)) (p : Path UpsilonPlus)
    (l k : ℕ) (a b : Time) : Measure (BridgePaths a b k) :=
  bridges W a b (fun i => logCoordinate p (l + i.val) a)
    (fun i => logCoordinate p (l + i.val) b)

/-- The exterior σ-algebra includes both endpoints. The top block has no upper wall. -/
def exponentialBrownianGibbs (μ : PathLaw UpsilonPlus) : Prop :=
  ∃ W : ProbabilityMeasure (Path ℝ),
    IsBrownianReal (fun t p => p t) (W : Measure (Path ℝ)) ∧
    ∃ L : ℕ → (k : ℕ) → (a b : Time) → Path UpsilonPlus → BridgePaths a b k,
      (∀ (l k : ℕ) (a b : Time), Measurable (L l k a b)) ∧
      (∀ᵐ p ∂(μ : Measure (Path UpsilonPlus)), ∀ l k a b i t,
        L l k a b p i t = logCoordinate p (l + i.val) t.1) ∧
      ∀ (l k : ℕ) (a b : Time), 0 < k → a < b →
        (∀ᵐ p ∂(μ : Measure (Path UpsilonPlus)), bridgeLaw W p l k a b (avoiding p l k a b) ≠ 0) ∧
        ∀ f : BridgePaths a b k → ℝ, Measurable f → (∃ C : ℝ, ∀ q, |f q| ≤ C) →
          condExp (external l k a b) (μ : Measure (Path UpsilonPlus)) (fun p => f (L l k a b p)) =ᵐ[
            (μ : Measure (Path UpsilonPlus))]
            fun p => ∫ q, f q ∂(ProbabilityTheory.cond (bridgeLaw W p l k a b) (avoiding p l k a b))

end GLNSpde.Draft
