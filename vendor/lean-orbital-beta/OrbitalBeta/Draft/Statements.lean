module

public import OrbitalBeta.Draft.Definitions

/-! Proposition-valued statements for the orbital boundary construction.
These definitions specify mathematical targets. A proposition definition alone
does not supply a proof. The construction and uniqueness of the Dixon–Anderson
links are proved in Theorem113. -/
@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Topology
namespace OrbitalBeta.Draft

/-- Theorem 1.13, pp.7–8, all assertions, subject to the two explicit errata
proposals recorded in docs/SOURCE_CORRESPONDENCE.md. -/
def Classification (θ : Theta) (K : Links) (pure : Omega → Law) : Prop :=
  (∀ ω, Extremal K (pure ω)) ∧
  Function.Injective pure ∧
  (∀ M, Extremal K M → ∃ ω, pure ω = M) ∧
  (∀ ω, IIDDiagonal θ ω (pure ω)) ∧
  match θ with
  | .finite t => ∀ ω,
      CharacteristicProductsConverge t ω ∧ GammaSeriesConverge t ω ∧
      ∀ n, Measure.map (fun a => diagonal a n) (pure ω : Measure Array) =
        finiteDiagonalLaw t ω
  | .infinity => ∀ ω, DeterministicBoundary ω (pure ω)

/-- Complete first target: no unproved link or classification assumption. -/
def Theorem113 : Prop :=
  ∀ θ : Theta,
    (∃! K : Links, IsDixonAnderson θ K) ∧
    ∃ (K : Links) (pure : Omega → Law), IsDixonAnderson θ K ∧ Classification θ K pure

/-- Theorem 1.16, p.9: eventwise measurability, mixture existence,
uniqueness and surjectivity onto ALL coherent laws, for the SAME pure family. -/
def MixtureClassification (K : Links) (pure : Omega → Law)
    (mix : ProbabilityMeasure Omega → Law) : Prop :=
  (∀ (E : Set Array), MeasurableSet E →
    Measurable (fun ω => (pure ω : Measure Array) E)) ∧
  (∀ ν, Coherent K (mix ν) ∧
    ∀ (E : Set Array), MeasurableSet E →
      (mix ν : Measure Array) E = ∫⁻ ω, (pure ω : Measure Array) E ∂(ν : Measure Omega)) ∧
  Function.Injective mix ∧
  (∀ M, Coherent K M → ∃ ν, mix ν = M)

/-- The witnesses for (9) include the same family's Theorem-1.13 assertions;
no universally quantified arbitrary reparametrisation is introduced. -/
def Theorem116 : Prop :=
  OmegaBorelCompatibility ∧ ∀ θ : Theta,
    ∃ (K : Links) (pure : Omega → Law),
      IsDixonAnderson θ K ∧ Classification θ K pure ∧
      ∃! mix : ProbabilityMeasure Omega → Law, MixtureClassification K pure mix

/-- Theorem 3.6, p.17, the additional boundary-recovery obligation needed by
Random entire. A measurable boundary map is supplied, not assumed. -/
def BoundaryRecovery (pure : Omega → Law) (mix : ProbabilityMeasure Omega → Law) : Prop :=
  ∃ limit : Array → Omega, Measurable limit ∧
    (∀ ω, ∀ᵐ a ∂(pure ω : Measure Array), OVLimit a ω) ∧
    ∀ ν, (∀ᵐ a ∂(mix ν : Measure Array), OVLimit a (limit a)) ∧
      Measure.map limit (mix ν : Measure Array) = (ν : Measure Omega)

def Theorem36 : Prop :=
  ∀ θ : Theta, ∃ (K : Links) (pure : Omega → Law)
    (mix : ProbabilityMeasure Omega → Law),
    IsDixonAnderson θ K ∧ Classification θ K pure ∧
    MixtureClassification K pure mix ∧ BoundaryRecovery pure mix

/-- The unconditional combined target; the same links/pure/mixture witnesses
are used throughout. This is NOT an assumed instance or a proved theorem. -/
def MainResults : Prop :=
  OmegaBorelCompatibility ∧
  ∀ θ : Theta,
    (∃! K : Links, IsDixonAnderson θ K) ∧
    ∃ (K : Links) (pure : Omega → Law) (mix : ProbabilityMeasure Omega → Law),
      IsDixonAnderson θ K ∧ Classification θ K pure ∧
      MixtureClassification K pure mix ∧ BoundaryRecovery pure mix ∧
      ∀ mix' : ProbabilityMeasure Omega → Law,
        MixtureClassification K pure mix' → mix' = mix

end OrbitalBeta.Draft
