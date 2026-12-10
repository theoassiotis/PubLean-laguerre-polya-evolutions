module

public import OrbitalBeta.Draft.Definitions
public import LaguerreGeneral.Frozen.InterlacingRegion
public import MatrixBougerol.ChamberReversal
public import LaguerreGeneral.Internal.ResiduePolynomial

/-! Exact-type consumers for the algebraic residue inverse.
The strict algebraic residue inverse is adopted; the unit-cube boundary
kernel is still a candidate rather than an input to our construction. -/
@[expose] public section

open MeasureTheory
namespace OrbitalBeta.Reuse

example (n : ℕ) (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) :
    y ∈ LaguerreGeneral.interlacingRegion n x ↔
      ∀ i : Fin n, x i.castSucc ≤ y i ∧ y i ≤ x i.succ := Iff.rfl

/-- The library's weak increasing convention applies to every source row,
including repeated entries, without a nonnegativity hypothesis. -/
theorem reversed_row_monotone {N : ℕ} (a : Draft.Row N) :
    Monotone (MatrixBougerol.reverseCoordinates a.val) :=
  (MatrixBougerol.monotone_reverseCoordinates_iff a.val).mpr a.property

example (N : ℕ) :
    MeasurePreserving (@MatrixBougerol.reverseCoordinates N) volume volume :=
  MatrixBougerol.measurePreserving_reverseCoordinates N

example (n : ℕ) (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (w : Fin (n+1) → ℝ) (hw : ∀ j, 0 < w j) (hsum : ∑ j, w j = 1) :
    ∃! y : Fin n → ℝ,
      (∀ i, x i.castSucc < y i ∧ y i < x i.succ) ∧
        LaguerreGeneral.Internal.residueWeightExpr n x y = w :=
  LaguerreGeneral.Internal.residueWeightExpr_existsUnique n x hx w hw hsum

example (n : ℕ) (x : Fin (n+1) → ℝ) (hx : StrictMono x) (y : Fin n → ℝ) :
    Lagrange.nodal Finset.univ y = ∑ j : Fin (n+1),
      Polynomial.C (LaguerreGeneral.Internal.residueWeightExpr n x y j) *
        Lagrange.nodal (Finset.univ.erase j) x :=
  LaguerreGeneral.Internal.lower_nodal_eq_residue_sum n x hx y

#print axioms LaguerreGeneral.interlacingRegion
#print axioms MatrixBougerol.monotone_reverseCoordinates_iff
#print axioms MatrixBougerol.measurePreserving_reverseCoordinates
#print axioms reversed_row_monotone
#print axioms LaguerreGeneral.Internal.residueWeightExpr_existsUnique
#print axioms LaguerreGeneral.Internal.lower_nodal_eq_residue_sum

end OrbitalBeta.Reuse
