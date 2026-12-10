module

public import OrbitalBeta.Draft.Statements





@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace OrbitalBeta.Draft

/-- A common Borel extractor, exact wherever
an O–V limit exists. Default values off that set carry no mathematical claim. -/
def MeasurableOVExtractor : Prop :=
  ∃ boundary : Array → Omega, Measurable boundary ∧
    ∀ (a : Array) (ω : Omega), OVLimit a ω → boundary a = ω

/-- General a.s. O-V corollary. Its existential ν is not a prescribed mixing
law; that stronger contract is PrescribedBoundaryExport below. -/
def AlmostSureOVExport : Prop :=
  ∀ (t : PositiveTheta) (K : Links), IsDixonAnderson (.finite t) K →
    ∀ M : Law, Coherent K M →
      ∃ (ν : ProbabilityMeasure Omega) (boundary : Array → Omega),
        Measurable boundary ∧
        Measure.map boundary (M : Measure Array) = (ν : Measure Omega) ∧
        (∀ᵐ a ∂(M : Measure Array), OVLimit a (boundary a))

/-- Bijection and prescribed mixing law, for finite θ=β/2. -/
structure BoundaryInterface (t : PositiveTheta) where
  links : Links
  links_spec : IsDixonAnderson (.finite t) links
  pure : Omega → Law
  mix : ProbabilityMeasure Omega → Law
  classification : Classification (.finite t) links pure
  mixture : MixtureClassification links pure mix
  recovery : BoundaryRecovery pure mix

/-- The prescribed-law statement required by Random entire's exists_boundary.
The same ν supplied to the mixture is recovered by the measurable limit. -/
def PrescribedBoundaryExport (t : PositiveTheta) (B : BoundaryInterface t) : Prop :=
  ∀ ν : ProbabilityMeasure Omega,
    ∃ boundary : Array → Omega, Measurable boundary ∧
      Measure.map boundary (B.mix ν : Measure Array) = (ν : Measure Omega) ∧
      (∀ᵐ a ∂(B.mix ν : Measure Array), OVLimit a (boundary a))

/-- Kept separate to mirror Random entire's separate diagonal input.
The eventual θ=1 adapter must transport the JOINT diagonal law. -/
def PureDiagonalExport (t : PositiveTheta) (B : BoundaryInterface t) : Prop :=
  ∀ ω, IIDDiagonal (.finite t) ω (B.pure ω) ∧
    GammaSeriesConverge t ω ∧
    ∀ n, Measure.map (fun a => diagonal a n) (B.pure ω : Measure Array) =
      finiteDiagonalLaw t ω

end OrbitalBeta.Draft
