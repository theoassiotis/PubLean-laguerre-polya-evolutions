import ISDE.State
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.Filtration

/-! Weak solutions in the sense of footnote 7 and equation (13).
The common filtered probability space is represented by the joint path law. -/

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators NNReal Topology

namespace ISDE

/-- Brownian coordinates relative to a single filtration. The drivers have continuous paths
by type. The vector of increments is independent of the common past. -/
def BrownianDrivers {S I : Type*} [MeasurableSpace S] (μ : Measure S)
    (F : Filtration Time ‹MeasurableSpace S›) (B : I → S → Path ℝ) : Prop :=
  (∀ i t, Measurable[F t] (fun ω => B i ω t)) ∧
  (∀ i, Measurable (B i)) ∧
  (∀ᵐ ω ∂μ, ∀ i, B i ω 0 = 0) ∧
  iIndepFun B μ ∧
  ∀ s t : Time, s ≤ t →
    (∀ i, Measure.map (fun ω => B i ω t - B i ω s) μ = gaussianReal 0 (t - s)) ∧
    Indep (MeasurableSpace.comap (fun ω i => B i ω t - B i ω s) inferInstance) (F s) μ

/-- Left-endpoint dyadic approximation on the fixed interval from zero to t. -/
noncomputable def itoSum (X B : Time → ℝ) (t : Time) (n : ℕ) : ℝ :=
  let u := fun k : ℕ => t * (k : Time) / (2 : Time) ^ n
  ∑ k ∈ Finset.range (2 ^ n), X (u k) * (B (u (k + 1)) - B (u k))

/-- A continuous adapted integrand is locally square-integrable in time. For it the
Itô integral at each time is the limit in probability of these sums.
The drift is integrated against Lebesgue time on the real interval from zero. -/
def SolvesSDE {E I : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MetrizableSpace E] [Countable I]
    (coord : I → E → ℝ) (drift : I → E → ℝ) (ν : ProbabilityMeasure (Path E)) : Prop :=
  ∃ μ : ProbabilityMeasure (Path E × (I → Path ℝ)),
    μ.map Prod.fst = ν ∧
    let Y := fun (t : Time) (ω : Path E × (I → Path ℝ)) =>
      (ω.1 t, fun i => ω.2 i t)
    ∃ hY : ∀ t, StronglyMeasurable (Y t),
      BrownianDrivers μ (Filtration.natural Y hY) (fun i ω => ω.2 i) ∧
      ∃ J : I → (Path E × (I → Path ℝ)) → Path ℝ,
        (∀ i, Measurable (J i)) ∧
        (∀ i t, TendstoInMeasure (μ : Measure _)
          (fun n ω => itoSum (fun s => coord i (ω.1 s)) (ω.2 i) t n) atTop
          (fun ω => J i ω t)) ∧
        (∀ᵐ ω ∂(μ : Measure (Path E × (I → Path ℝ))), ∀ i (t : Time),
          IntervalIntegrable (fun s : ℝ => drift i (ω.1 (Real.toNNReal s))) volume 0 (t : ℝ) ∧
          coord i (ω.1 t) = coord i (ω.1 0) + J i ω t +
            ∫ s in (0 : ℝ)..(t : ℝ), drift i (ω.1 (Real.toNNReal s)))

/-- The drift summand in (10) and (13), including omission of the diagonal. -/
noncomputable def interaction {I : Type*} [DecidableEq I] (x : I → ℝ) (i j : I) : ℝ :=
  if j = i then 0 else x i * x j / (x i - x j)

noncomputable def finiteDrift {N : ℕ} (η : ℝ) (i : Fin N) (x : WFin N) : ℝ :=
  -(η / 2) * x.val i + 1 / (2 * (N : ℝ)) + ∑ j, interaction x.val i j

noncomputable def infiniteDrift (η : ℝ) (i : ℕ) (x : WPlus) : ℝ :=
  -(η / 2) * x.val i + ∑' j, interaction x.val i j

/-- The weak solution property required of the projected laws in 1.4 and 1.9. -/
def IsISDELaw (η : ℝ) (ν : ProbabilityMeasure (Path WPlus)) : Prop :=
  (∀ᵐ p ∂(ν : Measure (Path WPlus)),
    ∀ t, IsStrict (p t) ∧ ∀ i, Summable (interaction (p t).val i)) ∧
  SolvesSDE (fun i (x : WPlus) => x.val i) (infiniteDrift η) ν

/-- The canonical law of (10), as specified using Lemma 3.1 and deterministic scaling. -/
def IsFiniteLaw {N : ℕ} (η : ℝ) (x : WFin N)
    (ν : ProbabilityMeasure (Path (WFin N))) : Prop :=
  (∀ᵐ p ∂(ν : Measure (Path (WFin N))), p 0 = x ∧ (∀ t > 0, StrictAnti (p t).val) ∧
    ((StrictAnti x.val ∧ ∀ i, 0 < x.val i) →
      ∀ t, StrictAnti (p t).val ∧ ∀ i, 0 < (p t).val i)) ∧
  SolvesSDE (fun i (y : WFin N) => y.val i) (finiteDrift η) ν

/-- The finite law notation used in 1.3 is justified by scaled finite well-posedness.
Encoding positive dimensions as n + 1 only renumbers the limit. -/
structure FiniteSystem (η : ℝ) where
  law (n : ℕ) (x : WFin (n + 1)) : ProbabilityMeasure (Path (WFin (n + 1)))
  spec (n : ℕ) (x : WFin (n + 1)) : IsFiniteLaw η x (law n x)
  unique (n : ℕ) (x : WFin (n + 1)) (ν : ProbabilityMeasure (Path (WFin (n + 1)))) :
    IsFiniteLaw η x ν → ν = law n x

/-- Existence obligation for the finite laws that occur in the source theorem statement. -/
def FiniteSystemExists : Prop := ∀ η : ℝ, Nonempty (FiniteSystem η)

end ISDE
