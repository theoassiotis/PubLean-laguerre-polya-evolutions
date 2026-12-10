import ISDE.Finite.SymmetricCoreTests
import ISDE.Intertwiners.GeneratorCore

/-! The shifted range criterion for the actual finite symmetric test space of
Proposition 3.7 in arXiv:2408.00717v2. -/

open Set
open scoped ContDiff ZeroAtInfty

namespace ISDE.Finite

/-- The range of one minus the finite generator on the compactly supported
smooth symmetric ambient tests, restricted to the closed chamber. -/
def finiteSymmetricShiftedRange (η : ℝ) (N : ℕ) : Set C₀(WFin N, ℝ) :=
  {y | ∃ (f : (Fin N → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
      (hsym : ∀ (σ : Equiv.Perm (Fin N)) (z : Fin N → ℝ), f (z ∘ σ) = f z)
      (hK : HasCompactSupport f),
    finiteSymmetricTestC0 f hf.continuous hK -
      symmetricGeneratorC0 η f (hf.of_le (by norm_num)) hsym hK = y}

/-- The actual finite Feller generator has the symmetric tests as a graph
core precisely when their shifted range is dense in the closed-chamber C₀. -/
theorem finiteSymmetricCore_iff_dense_shiftedRange (η : ℝ) (N : ℕ) :
    IsGeneratorCore (isFeller_finiteMatrixEigenvalueSemigroup η N).operator
      (finiteSymmetricCoreTests N) ↔ Dense (finiteSymmetricShiftedRange η N) := by
  let F := isFeller_finiteMatrixEigenvalueSemigroup η N
  rw [F.generatorResolvent_one.isGeneratorCore_iff_dense_shiftedValues
      (finiteSymmetricCoreTests_le_generatorDomain η)]
  have hr : {y : C₀(WFin N, ℝ) | ∃ f ∈ finiteSymmetricCoreTests N,
      ∃ g, HasGeneratorValue F.operator f g ∧ (1 : ℝ) • f - g = y} =
      finiteSymmetricShiftedRange η N := by
    ext y
    constructor
    · rintro ⟨_, ⟨f, hf, hsym, hK, rfl⟩, g, hg, hy⟩
      refine ⟨f, hf, hsym, hK, ?_⟩
      rw [one_smul, hg.unique
        (finiteMatrixEigenvalueSemigroup_hasGeneratorValue_symmetric η hf hsym hK)] at hy
      exact hy
    · rintro ⟨f, hf, hsym, hK, hy⟩
      refine ⟨_, ⟨f, hf, hsym, hK, rfl⟩, _,
        finiteMatrixEigenvalueSemigroup_hasGeneratorValue_symmetric η hf hsym hK, ?_⟩
      simpa only [one_smul] using hy
  rw [hr]

end ISDE.Finite
