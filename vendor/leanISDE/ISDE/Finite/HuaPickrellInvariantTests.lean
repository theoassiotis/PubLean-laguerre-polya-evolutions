import ISDE.Finite.HuaPickrellSymmetricTests
import ISDE.Finite.MatrixInvariantTests
import ISDE.Intertwiners.HuaPickrellSignedRow

/-! The C² compact invariant matrix tests used in the signed finite graph-core
argument of §5, after restriction to the decreasing spectrum. -/

open Matrix Set
open scoped ContDiff Matrix.Norms.L2Operator Topology ZeroAtInfty

namespace ISDE.Finite

open CauchyMoments (hermitianConjugate hermitianDiagonal)
open OrbitalBeta.Draft (Row)
open OV.MatrixModel (UnitaryMatrix)

variable {N : ℕ}

theorem isProperMap_huaPickrellMatrixRow : IsProperMap (@huaPickrellMatrixRow N) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_huaPickrellMatrixRow N, fun K hK => ?_⟩
  have h := isProperMap_orderedHermitianEigenvalues.isCompact_preimage
    (hK.image continuous_subtype_val)
  convert h using 1
  ext H
  change huaPickrellMatrixRow H ∈ K ↔ (huaPickrellMatrixRow H).val ∈ Subtype.val '' K
  exact ⟨fun hH => mem_image_of_mem _ hH, fun ⟨x, hx, he⟩ => Subtype.val_injective he ▸ hx⟩

theorem huaPickrellMatrixRow_conjugate (U : UnitaryMatrix N) (H : Hermitian N) :
    huaPickrellMatrixRow (hermitianConjugate U H) = huaPickrellMatrixRow H :=
  Subtype.ext (orderedHermitianEigenvalues_conjugate U H)

/-- Restriction to the signed chamber from the real diagonal section. -/
noncomputable def huaPickrellInvariantDiagonalTestC0 (f : Hermitian N → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) : C₀(Row N, ℝ) :=
  signedRowTestC0 (f ∘ hermitianDiagonal) (hf.comp (hermitianDiagonalCLM N).continuous)
    (hasCompactSupport_comp_hermitianDiagonal hc)

@[simp] theorem huaPickrellInvariantDiagonalTestC0_apply
    (f : Hermitian N → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (x : Row N) :
    huaPickrellInvariantDiagonalTestC0 f hf hc x = f (hermitianDiagonal x.val) := rfl

theorem huaPickrellInvariantDiagonalTestC0_matrixRow
    (f : Hermitian N → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hConj : ∀ (U : UnitaryMatrix N) H, f (hermitianConjugate U H) = f H) (H : Hermitian N) :
    huaPickrellInvariantDiagonalTestC0 f hf hc (huaPickrellMatrixRow H) = f H := by
  obtain ⟨U, hU⟩ := exists_unitary_conjugate_orderedDiagonal H
  change f (hermitianDiagonal (orderedHermitianEigenvalues H)) = f H
  rw [← hU, hConj]

/-- The dense initial family for the affine orbit argument on the signed chamber. -/
def huaPickrellMatrixInvariantDiagonalTests (N : ℕ) : Set C₀(Row N, ℝ) :=
  {v | ∃ (f : Hermitian N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f),
    (∀ (U : UnitaryMatrix N) H, f (hermitianConjugate U H) = f H) ∧
      huaPickrellInvariantDiagonalTestC0 f hf.continuous hc = v}

/-- Haar averaging of a smooth compact approximation to the spectral
pullback proves density for every decreasing row, including ties. -/
theorem dense_huaPickrellMatrixInvariantDiagonalTests (N : ℕ) :
    Dense (huaPickrellMatrixInvariantDiagonalTests N) := by
  intro v
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨f, hf, hc, hConj, hclose⟩ := exists_unitaryInvariant_approx_of_proper_spectrum
    (@huaPickrellMatrixRow N) isProperMap_huaPickrellMatrixRow huaPickrellMatrixRow_conjugate v (half_pos hε)
  let a := huaPickrellInvariantDiagonalTestC0 f hf.continuous hc
  refine ⟨a, ⟨f, hf, hc, hConj, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro x
  change ‖v x - f (hermitianDiagonal x.val)‖ ≤ ε / 2
  simpa only [huaPickrellMatrixRow_diagonal x] using hclose (hermitianDiagonal x.val)

end ISDE.Finite
