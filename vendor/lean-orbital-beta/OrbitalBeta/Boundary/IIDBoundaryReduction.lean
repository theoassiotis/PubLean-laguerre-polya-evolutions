module

public import OrbitalBeta.Boundary.IIDDiagonalClassification
public import OrbitalBeta.Boundary.PairJointDiagonalReduction
public import OrbitalBeta.Boundary.BesselReduction

/-! The unchanged principal targets need only the pair Fourier limit and
uniqueness among coherent laws with a specified iid diagonal law. These
premises remain explicit here until actual proofs supply them. -/
@[expose] public section
noncomputable section
namespace OrbitalBeta
open Draft

def boundaryInterfaceOfPairFourierAndIIDUnique (t : PositiveTheta)
    (hp : OrbitalPairFourierLimit t) (hu : CoherentIIDDiagonalUnique t) :
    BoundaryInterface t :=
  boundaryInterfaceOfIIDDiagonalInputs t
    (orbitalJointDiagonalLimit_of_pairFourier t hp) hu

theorem mainResults_of_pairFourier_and_iidUnique
    (hp : ∀ t : PositiveTheta, OrbitalPairFourierLimit t)
    (hu : ∀ t : PositiveTheta, CoherentIIDDiagonalUnique t) : MainResults :=
  mainResults_of_boundaryInterfaces (fun t => boundaryInterfaceOfPairFourierAndIIDUnique t (hp t) (hu t))

theorem theorem113_of_pairFourier_and_iidUnique
    (hp : ∀ t : PositiveTheta, OrbitalPairFourierLimit t)
    (hu : ∀ t : PositiveTheta, CoherentIIDDiagonalUnique t) : Theorem113 := by
  intro θ
  obtain ⟨hK, K, pure, mix, hs, hc, _, _, _⟩ :=
    (mainResults_of_pairFourier_and_iidUnique hp hu).2 θ
  exact ⟨hK, K, pure, hs, hc⟩

theorem theorem116_of_pairFourier_and_iidUnique
    (hp : ∀ t : PositiveTheta, OrbitalPairFourierLimit t)
    (hu : ∀ t : PositiveTheta, CoherentIIDDiagonalUnique t) : Theorem116 := by
  have h := mainResults_of_pairFourier_and_iidUnique hp hu
  refine ⟨h.1, fun θ => ?_⟩
  obtain ⟨_, K, pure, mix, hs, hc, hm, _, hu⟩ := h.2 θ
  exact ⟨K, pure, hs, hc, mix, hm, hu⟩

theorem theorem36_of_pairFourier_and_iidUnique
    (hp : ∀ t : PositiveTheta, OrbitalPairFourierLimit t)
    (hu : ∀ t : PositiveTheta, CoherentIIDDiagonalUnique t) : Theorem36 := by
  intro θ
  obtain ⟨_, K, pure, mix, hs, hc, hm, hr, _⟩ :=
    (mainResults_of_pairFourier_and_iidUnique hp hu).2 θ
  exact ⟨K, pure, mix, hs, hc, hm, hr⟩
end OrbitalBeta
