import ISDE.Finite.MatrixAffineOrbitDiagonal
import ISDE.Finite.PhysicalDoobIdentification
import ISDE.Finite.SymmetricOrbitCutoff
import ISDE.Finite.SymmetricOrbitGenerator
import ISDE.Intertwiners.OrbitGraphCore

/-! The finite Feller graph core and strict transition density of
Proposition 3.7 in arXiv:2408.00717v2. -/

open Set
open scoped ContDiff Matrix.Norms.L2Operator ZeroAtInfty

namespace ISDE.Finite

open CauchyMoments (hermitianDiagonal)
open LaguerreGeneral.Internal

variable {N : ℕ}

/-- The specified symmetric smooth compactly supported tests form a graph
core for the physical finite positive semigroup, at every parameter and rank. -/
theorem finiteMatrixEigenvalueSemigroup_isGeneratorCore_symmetric (η : ℝ) (N : ℕ) :
    IsGeneratorCore (isFeller_finiteMatrixEigenvalueSemigroup η N).operator
      (finiteSymmetricCoreTests N) := by
  let F := isFeller_finiteMatrixEigenvalueSemigroup η N
  refine isGeneratorCore_of_dense_orbit_graphClosure F.operator F.norm_operator_apply_le
    F.continuous_operator F.operator_add F.operator_zero (finiteSymmetricCoreTests N)
    (finiteSymmetricCoreTests_le_generatorDomain η) (matrixInvariantDiagonalTests N)
    (dense_matrixInvariantDiagonalTests N) ?_
  rintro _ ⟨f, hf, hfK, hfI, rfl⟩
  let a := invariantDiagonalTestC0 f hf.continuous hfK
  let q := f ∘ hermitianDiagonal
  have hq : ContDiff ℝ 2 q := hf.comp (hermitianDiagonalCLM N).contDiff
  have hqK : HasCompactSupport q := hasCompactSupport_comp_hermitianDiagonal hfK
  have hsym (σ : Equiv.Perm (Fin N)) (z : Fin N → ℝ) : q (z ∘ σ) = q z := by
    change f (hermitianDiagonal (z ∘ σ)) = f (hermitianDiagonal z)
    rw [← hermitianConjugate_matrixPermutationUnitary_diagonal, hfI]
  let b := symmetricGeneratorC0 η q hq hsym hqK
  have hab : HasGeneratorValue F.operator a b :=
    finiteMatrixEigenvalueSemigroup_hasGeneratorValue_symmetric_C2 η hq hsym hqK
  refine ⟨b, hab, fun t => ?_⟩
  let u := matrixCanonicalDiagonalOrbit η t f
  have hu := contDiff_two_matrixCanonicalDiagonalOrbit η t f hf hfK
  have huS := matrixCanonicalDiagonalOrbit_symmetric η t f hf.continuous.measurable hfI
  have hval (x : WFin N) : F.operator t a x = u x.val :=
    (matrixCanonicalDiagonalOrbit_eq_operator η t f hf.continuous hfK hfI x).symm
  have hcomm (s : Time) : (F.operator s).comp (F.operator t) = (F.operator t).comp (F.operator s) := by
    rw [← F.operator_add, ← F.operator_add, add_comm]
  have hgen := hab.intertwine (F.operator t) hcomm
  have hg := symmetricOrbit_generator_eq η hu huS hval hgen
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨v, hv, g, hvg, hvε, hgε⟩ := finiteSymmetricCoreTests_orbit_graph_approximation η hu huS
    (F.operator t a) (F.operator t b) hval hg
    (tendsto_weighted_vectorPartial_matrixCanonicalDiagonalOrbit_cocompact η t f hf hfK) hε
  refine ⟨(v,g), ⟨hv,hvg⟩, ?_⟩
  rw [dist_comm, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
  exact ⟨hvε, hgε⟩

/-- Generator invariance of the exact finite smooth symmetric test space. -/
theorem finiteSymmetricCoreTests_generator_invariant (η : ℝ)
    {f g : C₀(WFin N, ℝ)} (hf : f ∈ finiteSymmetricCoreTests N)
    (hg : HasGeneratorValue (isFeller_finiteMatrixEigenvalueSemigroup η N).operator f g) :
    g ∈ finiteSymmetricCoreTests N := by
  obtain ⟨q, hq, hqS, hqK, rfl⟩ := hf
  have hEq := hg.unique (finiteMatrixEigenvalueSemigroup_hasGeneratorValue_symmetric η hq hqS hqK)
  obtain ⟨hG, hGS, hGK⟩ := symmetricGeneratorExtension_preserves_smooth_test η q hq hqS hqK
  exact ⟨symmetricGeneratorExtension η q, hG, hGS, hGK, hEq.symm⟩

/-- Proposition 3.7, including generator invariance and (78) at positive
times from the strict positive chamber. -/
theorem proposition3_7 (η : ℝ) (N : ℕ) :
    IsGeneratorCore (isFeller_finiteMatrixEigenvalueSemigroup η N).operator (finiteSymmetricCoreTests N) ∧
    (∀ ⦃f g : C₀(WFin N, ℝ)⦄, f ∈ finiteSymmetricCoreTests N →
      HasGeneratorValue (isFeller_finiteMatrixEigenvalueSemigroup η N).operator f g →
        g ∈ finiteSymmetricCoreTests N) ∧
    (∀ (t : Time) (ht : 0 < t), HasFiniteDoobDensity (faithfulFilteredBrownianBasis 1) η N t ht
      ((finiteMatrixEigenvalueSemigroup η N).kernel t)) :=
  ⟨finiteMatrixEigenvalueSemigroup_isGeneratorCore_symmetric η N,
    by
      intro f g hf hg
      exact finiteSymmetricCoreTests_generator_invariant η hf hg,
    fun t ht => finiteMatrix_hasFiniteDoobDensity (faithfulFilteredBrownianBasis 1) η N t ht⟩

end ISDE.Finite
