import ISDE.Finite.HuaPickrellFiniteOrbit
import ISDE.Finite.HuaPickrellSymmetricCutoff

/-! The graph core used for the signed approximation in Theorem 5.3.
The dense invariant matrix tests, their affine orbits and the compact
symmetric cutoffs implement the Proposition 3.7 argument on signed rows. -/

open Set
open scoped ContDiff Matrix.Norms.L2Operator ZeroAtInfty

namespace ISDE.Finite

open CauchyMoments (hermitianDiagonal)

theorem huaPickrellFinite_isGeneratorCore (s : ℂ) (n : ℕ) :
    IsGeneratorCore (huaPickrellFinite_isFeller s n).operator
      (huaPickrellSymmetricTests (n + 1)) := by
  refine huaPickrell_isGeneratorCore_of_dense_orbits s n
    (huaPickrellMatrixInvariantDiagonalTests (n + 1))
    (dense_huaPickrellMatrixInvariantDiagonalTests (n + 1)) ?_
  rintro _ ⟨f, hf, hc, hInv, rfl⟩
  let a := huaPickrellInvariantDiagonalTestC0 f hf.continuous hc
  let q := f ∘ hermitianDiagonal
  have hq : ContDiff ℝ 2 q := hf.comp (hermitianDiagonalCLM (n + 1)).contDiff
  have hqK : HasCompactSupport q := hasCompactSupport_comp_hermitianDiagonal hc
  have hqS (σ : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → ℝ) : q (z ∘ σ) = q z := by
    change f (hermitianDiagonal (z ∘ σ)) = f (hermitianDiagonal z)
    rw [← hermitianConjugate_matrixPermutationUnitary_diagonal, hInv]
  let b := huaPickrellSymmetricGeneratorC0 s hq hqS hqK
  have hab : HasGeneratorValue (huaPickrellFinite_isFeller s n).operator a b :=
    huaPickrellFinite_hasGeneratorValue_symmetric s n hq hqS hqK
  exact ⟨b, hab, fun t => huaPickrellFinite_orbit_regular s n t f hf hc hInv⟩

end ISDE.Finite
