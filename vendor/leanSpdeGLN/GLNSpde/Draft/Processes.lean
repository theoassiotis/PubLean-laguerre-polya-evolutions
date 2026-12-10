module

public import GLNSpde.Draft.States
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

 

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology ZeroAtInfty

namespace GLNSpde.Draft

abbrev PathLaw (S : Type) [TopologicalSpace S] := ProbabilityMeasure (Path S)
abbrev PathFamily (S : Type) [TopologicalSpace S] := S → PathLaw S

abbrev Process (Ω A : Type) := Time → Ω → A

def startsAt {S : Type} [TopologicalSpace S] (μ : PathLaw S) (x : S) : Prop :=
  ∀ᵐ p ∂(μ : Measure (Path S)), p 0 = x

noncomputable def timeIntegral {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : Time → A) (t : Time) : A :=
  ∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal

noncomputable def pathFiltration {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] : Filtration Time (inferInstance : MeasurableSpace (Path S)) where
  seq t := ⨆ r : Set.Iic t, MeasurableSpace.comap (fun p : Path S => p r.1) ‹_›
  mono' := by
    intro s t h
    exact iSup_le (fun r => le_iSup_of_le ⟨r.1, r.2.trans h⟩ le_rfl)
  le' := by
    intro t
    exact iSup_le (fun r => (ContinuousMap.measurable_eval r.1).comap_le)

/-- A localizing sequence exhausts every finite time almost surely. -/
def isLocalMartingale {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration Time m) (X : Process Ω ℝ) : Prop :=
  ∃ τ : ℕ → Ω → WithTop Time,
    (∀ n, IsStoppingTime F (τ n)) ∧
    (∀ᵐ ω ∂μ, Monotone (fun n => τ n ω) ∧
      ∀ k : ℕ, ∀ᶠ n in atTop, ((k : Time) : WithTop Time) ≤ τ n ω) ∧
    (∀ n, Martingale (stoppedProcess X (τ n)) F μ)

def isComplexLocalMartingale {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration Time m) (X : Process Ω ℂ) : Prop :=
  isLocalMartingale μ F (fun t ω => (X t ω).re) ∧
    isLocalMartingale μ F (fun t ω => (X t ω).im)

/-- Continuous martingale characterization of the SPDE and its bilinear bracket. -/
def isSPDEMartingale {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (f : S → Entire) (μ : PathLaw S) (drift : Drift) (bracketScale : ℝ)
    (M : Path S → Path Entire) : Prop :=
  Measurable M ∧
    (∀ᵐ p ∂(μ : Measure (Path S)), ∀ t z,
      (f (p t)).1 z = (f (p 0)).1 z + (M p t).1 z +
        timeIntegral (fun r => drift (f (p r)).1 z) t) ∧
    (∀ z, isComplexLocalMartingale (μ : Measure (Path S)) pathFiltration
      (fun t p => (M p t).1 z)) ∧
    (∀ z w, isComplexLocalMartingale (μ : Measure (Path S)) pathFiltration
      (fun t p => (M p t).1 z * (M p t).1 w -
        timeIntegral (fun r => (bracketScale : ℂ) *
          covariationDensity (f (p r)).1 z w) t))

def solvesSPDE {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (f : S → Entire) (μ : PathLaw S) (drift : Drift) (bracketScale : ℝ) : Prop :=
  ∃ M, isSPDEMartingale f μ drift bracketScale M

def isBrownianFamily {I Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration Time m) (B : I → Ω → Path ℝ) : Prop :=
  (∀ i, Measurable (B i)) ∧ iIndepFun B μ ∧
  (∀ i, IsBrownianReal (fun t ω => B i ω t) μ) ∧
  (∀ i t, Measurable[F t] (fun ω => B i ω t)) ∧
  (∀ s, Indep
    (⨆ (i : I) (u : Time), MeasurableSpace.comap
      (fun ω => B i ω (s + u) - B i ω s) (borel ℝ)) (F s) μ)

noncomputable def grid (t : Time) (n j : ℕ) : Time := t * (j : Time) / (2 : Time) ^ n

/-- Dyadic left sums converge in probability to the Itô integral of a continuous adapted integrand. -/
noncomputable def itoSum {Ω : Type} (H B : Process Ω ℝ) (t : Time) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), H (grid t n j) ω *
    (B (grid t n (j + 1)) ω - B (grid t n j) ω)

/-- Weak solution with independent standard Brownian drivers and the given path law. -/
def solvesSDE {I S : Type} [TopologicalSpace S]
    (μ : PathLaw S) (coord : S → I → ℝ) (σ b : S → I → ℝ) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∃ (P : ProbabilityMeasure Ω) (F : Filtration Time m) (X : Ω → Path S) (B : I → Ω → Path ℝ),
    Measurable X ∧ (P : Measure Ω).map X = (μ : Measure (Path S)) ∧
    (∀ t, @Measurable Ω S (F t) (borel S) (fun ω => X ω t)) ∧
    (∀ i t, Measurable[F t] (fun ω => coord (X ω t) i)) ∧
    isBrownianFamily (P : Measure Ω) F B ∧
    (∀ᵐ ω ∂(P : Measure Ω), ∀ i t,
      IntervalIntegrable (fun r : ℝ => b (X ω r.toNNReal) i) volume 0 (t : ℝ)) ∧
    (∀ i t, TendstoInMeasure (P : Measure Ω)
      (fun n => itoSum (fun r ω => σ (X ω r) i) (fun r ω => B i ω r) t n) atTop
      (fun ω => coord (X ω t) i - coord (X ω 0) i -
        timeIntegral (fun r => b (X ω r) i) t))

def isMarkovLaw {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (K : Time → Kernel S S) (μ : PathLaw S) : Prop :=
  ∀ t u (f : S → ℝ), Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    condExp (pathFiltration t) (μ : Measure (Path S)) (fun p => f (p (t + u))) =ᵐ[(μ : Measure (Path S))]
      fun p => ∫ y, f y ∂(K u (p t))

def isStrongMarkovLaw {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (K : Time → Kernel S S) (μ : PathLaw S) : Prop :=
  ∀ (τ : Path S → WithTop Time) (hτ : IsStoppingTime pathFiltration τ),
    (∀ᵐ p ∂(μ : Measure (Path S)), τ p ≠ ⊤) →
    ∀ u (f : S → ℝ), Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      condExp hτ.measurableSpace (μ : Measure (Path S)) (fun p => f (p ((τ p).untopA + u))) =ᵐ[
        (μ : Measure (Path S))] fun p => ∫ y, f y ∂(K u (p (τ p).untopA))

def isFellerDiffusion {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (laws : PathFamily S) : Prop :=
  (∀ x, startsAt (laws x) x) ∧ ∃ K : Time → Kernel S S,
    (∀ t, IsMarkovKernel (K t)) ∧ (∀ x, isStrongMarkovLaw K (laws x)) ∧
    ∀ f : C₀(S, ℝ), ∃ g : Time → C₀(S, ℝ),
      (∀ t x, g t x = ∫ y, f y ∂(K t x)) ∧ Tendsto g (𝓝 0) (𝓝 f)

end GLNSpde.Draft
