module

public import OrbitalBeta.Boundary.PairFourierLimit
public import OrbitalBeta.Boundary.IIDDiagonalUniqueness
public import OrbitalBeta.Boundary.IIDBoundaryReduction
public import OrbitalBeta.Boundary.ConsumerExports




@[expose] public section
noncomputable section
namespace OrbitalBeta
open Draft

/-- The actual finite-positive boundary interface, constructed after pure-law
existence and uniqueness have been proved. -/
def boundaryInterface (t : PositiveTheta) : BoundaryInterface t :=
  boundaryInterfaceOfPairFourierAndIIDUnique t (orbitalPairFourierLimit t) (coherentIIDDiagonalUnique t)



theorem mainResults : MainResults :=
  mainResults_of_boundaryInterfaces boundaryInterface

/-- Theorem1.13: exact extremal classification, including the stated iid
real diagonal law and characteristic product. -/
theorem theorem113 : Theorem113 :=
  theorem113_of_pairFourier_and_iidUnique orbitalPairFourierLimit coherentIIDDiagonalUnique

/-- Theorem1.16: measurable unique boundary mixtures, including uniqueness
of the SAME actual mixture operator. -/
theorem theorem116 : Theorem116 :=
  theorem116_of_pairFourier_and_iidUnique orbitalPairFourierLimit coherentIIDDiagonalUnique

/-- Theorem3.6: the actual measurable O-V boundary recovers each prescribed
mixing distribution. -/
theorem theorem36 : Theorem36 :=
  theorem36_of_pairFourier_and_iidUnique orbitalPairFourierLimit coherentIIDDiagonalUnique

/-- Exact prescribed-boundary consumer export with the actual constructed
interface supplied. -/
theorem prescribedBoundary (t : PositiveTheta) : PrescribedBoundaryExport t (boundaryInterface t) :=
  boundaryWithLaw t (boundaryInterface t)

/-- Exact pure diagonal consumer export with the actual constructed interface
supplied, for every finite positive theta. -/
theorem pureBoundaryDiagonal (t : PositiveTheta) : PureDiagonalExport t (boundaryInterface t) :=
  pureDiagonal t (boundaryInterface t)

end OrbitalBeta
