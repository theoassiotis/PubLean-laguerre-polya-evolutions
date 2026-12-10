module

public import OrbitalBeta.Boundary.FiniteCoherentOV

/-! Exact projections from a supplied full boundary interface. These do not
assert that a finite-positive BoundaryInterface has been constructed. -/
@[expose] public section
noncomputable section
namespace OrbitalBeta
open Draft

theorem boundaryWithLaw (t : PositiveTheta) (B : BoundaryInterface t) :
    PrescribedBoundaryExport t B := by
  obtain ⟨boundary, hm, _, hrec⟩ := B.recovery
  intro ν
  exact ⟨boundary, hm, (hrec ν).2, (hrec ν).1⟩

theorem pureDiagonal (t : PositiveTheta) (B : BoundaryInterface t) :
    PureDiagonalExport t B := by
  intro ω
  exact ⟨B.classification.2.2.2.1 ω, (B.classification.2.2.2.2 ω).2.1,
    (B.classification.2.2.2.2 ω).2.2⟩

end OrbitalBeta
