module

public import OrbitalBeta.Boundary.JointDiagonalCharacteristic
public import OrbitalBeta.Boundary.JointDiagonalInjectivity
public import OrbitalBeta.Boundary.InfinityMixture




@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta
open Draft Foundations

def boundaryInterfaceOfOrbitalFourierAndInversion (t : PositiveTheta)
    (hfourier : OrbitalJointFourierLimit t)
    (hinverse : FiniteOrbitalDiagonalTransformInjective t) : BoundaryInterface t :=
  boundaryInterfaceOfJointDiagonalInputs t (orbitalJointDiagonalLimit_of_fourier t hfourier)
    (coherentJointDiagonalInjective_of_finiteOrbitalDiagonalTransformInjective t hinverse)

/-- All finite interfaces and the already proved infinity branch give the
unchanged combined target, including uniqueness of the SAME mixture operator. -/
theorem mainResults_of_boundaryInterfaces (hB : ∀ t : PositiveTheta, BoundaryInterface t) :
    MainResults := by
  refine ⟨omega_borelCompatibility, fun θ => ⟨existsUnique_dixonAnderson θ, ?_⟩⟩
  cases θ with
  | finite t =>
    let B := hB t
    refine ⟨B.links, B.pure, B.mix, B.links_spec, B.classification, B.mixture, B.recovery, ?_⟩
    intro mix' hmix'
    funext ν
    apply ProbabilityMeasure.toMeasure_injective
    ext E hE
    rw [(hmix'.2.1 ν).2 E hE, (B.mixture.2.1 ν).2 E hE]
  | infinity =>
    exact ⟨dixonAnderson .infinity, pureInfinity, mixInfinity, dixonAnderson_spec .infinity,
      classification_infinity, mixtureClassification_infinity, boundaryRecovery_infinity,
      mixInfinity_unique⟩

theorem mainResults_of_orbitalFourier_and_inversion
    (hfourier : ∀ t : PositiveTheta, OrbitalJointFourierLimit t)
    (hinverse : ∀ t : PositiveTheta, FiniteOrbitalDiagonalTransformInjective t) :
    MainResults :=
  mainResults_of_boundaryInterfaces
    (fun t => boundaryInterfaceOfOrbitalFourierAndInversion t (hfourier t) (hinverse t))

theorem theorem113_of_orbitalFourier_and_inversion
    (hfourier : ∀ t : PositiveTheta, OrbitalJointFourierLimit t)
    (hinverse : ∀ t : PositiveTheta, FiniteOrbitalDiagonalTransformInjective t) :
    Theorem113 := by
  intro θ
  obtain ⟨hK, K, pure, mix, hs, hc, _, _, _⟩ :=
    (mainResults_of_orbitalFourier_and_inversion hfourier hinverse).2 θ
  exact ⟨hK, K, pure, hs, hc⟩

theorem theorem116_of_orbitalFourier_and_inversion
    (hfourier : ∀ t : PositiveTheta, OrbitalJointFourierLimit t)
    (hinverse : ∀ t : PositiveTheta, FiniteOrbitalDiagonalTransformInjective t) :
    Theorem116 := by
  have h := mainResults_of_orbitalFourier_and_inversion hfourier hinverse
  refine ⟨h.1, fun θ => ?_⟩
  obtain ⟨_, K, pure, mix, hs, hc, hm, _, hu⟩ := h.2 θ
  exact ⟨K, pure, hs, hc, mix, hm, hu⟩

theorem theorem36_of_orbitalFourier_and_inversion
    (hfourier : ∀ t : PositiveTheta, OrbitalJointFourierLimit t)
    (hinverse : ∀ t : PositiveTheta, FiniteOrbitalDiagonalTransformInjective t) :
    Theorem36 := by
  intro θ
  obtain ⟨_, K, pure, mix, hs, hc, hm, hr, _⟩ :=
    (mainResults_of_orbitalFourier_and_inversion hfourier hinverse).2 θ
  exact ⟨K, pure, mix, hs, hc, hm, hr⟩

end OrbitalBeta
