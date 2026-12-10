import ISDE.Finite.FiniteParticleLawUniqueness

/-! The source finite particle equation through one deterministic horizon.
The Brownian basis is defined for all times. The state equation and strict
positive ordering are imposed only through the horizon. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace ISDE.Finite

open LaguerreGeneral.Internal ISDE.Approximation CauchyMoments

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]

/-- An adapted continuous solution of (4) that is strict and solves the
equation up to a fixed deterministic horizon. -/
structure StrictParticleSolutionThrough (D : SourceBrownianBasis N Ω P) (η : ℝ)
    (x : strictPositiveFiniteChamber N) (T : ℝ≥0) where
  X : ℝ≥0 → Ω → Fin N → ℝ
  adapted : StronglyAdapted D.filtration X
  continuous : ∀ᵐ w ∂P, Continuous (fun t => X t w)
  strict : ∀ᵐ w ∂P, ∀ t ≤ T, X t w ∈ strictPositiveFiniteChamber N
  initial : X 0 =ᵐ[P] fun _ => x.val
  equation : ∀ᵐ w ∂P, ∀ t ≤ T, ∀ i, X t w i = x.val i +
    (∫ r in Ioc (0 : ℝ) (t : ℝ), unscaledInteractingDrift η (X r.toNNReal w) i) +
      unscaledParticleLocalIto D X adapted continuous i t w

/-- A global solution yields a solution through any fixed horizon. -/
def StrictParticleSolution.through {D : SourceBrownianBasis N Ω P} {η : ℝ}
    {x : strictPositiveFiniteChamber N} (X : StrictParticleSolution D η x) (T : ℝ≥0) :
    StrictParticleSolutionThrough D η x T where
  X := X.X
  adapted := X.adapted
  continuous := X.continuous
  strict := X.strict.mono fun _ hw t _ => hw t
  initial := X.initial
  equation := X.equation.mono fun _ hw t _ => hw t

/-- On the fixed horizon, the solution and its Brownian drivers have a
unique joint law on the product measurable path spaces. -/
theorem StrictParticleSolutionThrough.joint_identDistrib
    {D : SourceBrownianBasis N Ω P} {E : SourceBrownianBasis N Ω' Q}
    {η : ℝ} {x : strictPositiveFiniteChamber N} {T : ℝ≥0}
    (X : StrictParticleSolutionThrough D η x T) (Y : StrictParticleSolutionThrough E η x T)
    (hD : iIndepFun (fun i w t => D.B i t w) P)
    (hE : iIndepFun (fun i w t => E.B i t w) Q) :
    IdentDistrib
      (fun w => ((fun t => X.X (min t T) w), (fun p : Fin N × ℝ≥0 => D.B p.1 p.2 w)))
      (fun w => ((fun t => Y.X (min t T) w), (fun p : Fin N × ℝ≥0 => E.B p.1 p.2 w))) P Q :=
  strictParticle_joint_identDistrib_on_prefix_of T hD hE X.X Y.X X.adapted Y.adapted
    X.continuous Y.continuous X.initial Y.initial X.strict Y.strict X.equation Y.equation

/-- The particle law at any time through the fixed horizon is independent
of the probability space and Brownian basis. -/
theorem StrictParticleSolutionThrough.terminal_identDistrib
    {D : SourceBrownianBasis N Ω P} {E : SourceBrownianBasis N Ω' Q}
    {η : ℝ} {x : strictPositiveFiniteChamber N} {T : ℝ≥0}
    (X : StrictParticleSolutionThrough D η x T) (Y : StrictParticleSolutionThrough E η x T)
    (hD : iIndepFun (fun i w t => D.B i t w) P)
    (hE : iIndepFun (fun i w t => E.B i t w) Q) {t : ℝ≥0} (ht : t ≤ T) :
    IdentDistrib (X.X t) (Y.X t) P Q := by
  let get (p : (ℝ≥0 → Fin N → ℝ) × ((Fin N × ℝ≥0) → ℝ)) := p.1 t
  have hg : Measurable get := (measurable_pi_apply t).comp measurable_fst
  simpa only [get, Function.comp_def, min_eq_left ht] using (X.joint_identDistrib Y hD hE).comp hg

/-- The matrix spectral semigroup gives the terminal law at each time for
which the exact strict particle equation is known. -/
theorem StrictParticleSolutionThrough.terminal_law_eq_finiteMatrixEigenvalueSemigroup
    {D : SourceBrownianBasis N Ω P} {η : ℝ} {x : strictPositiveFiniteChamber N} {T : ℝ≥0}
    (X : StrictParticleSolutionThrough D η x T) (hD : iIndepFun (fun i w t => D.B i t w) P)
    {t : ℝ≥0} (ht : t ≤ T) :
    P.map (X.X t) = ((finiteMatrixEigenvalueSemigroup η N).kernel t
      ⟨x.val, x.property.1.antitone, fun i => (x.property.2 i).le⟩).map
        (Subtype.val : WFin N → Fin N → ℝ) := by
  obtain ⟨E, hE, Y, hY⟩ := exists_strictParticleSolution_realizing_finiteMatrixEigenvalueSemigroup η x
  exact (X.terminal_identDistrib (Y.through T) hD hE ht).map_eq.trans (hY t).symm

end ISDE.Finite
